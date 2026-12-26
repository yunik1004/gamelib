import Gamelib.Verification.Balance.Career

/-! A campaign with people who stay: a squad, a crew or a sports team over many missions. Members grow with each mission, get hurt and are lost for ever. Money pays members, recruits and upgrades. Your simulation plays the
missions. `Campaign` follows a player through levels with stars and lives, and `Career` buys upgrades between runs. Both forget who took part. This module keeps the people and uses the shop of `Career` for upgrades. -/

namespace Gamelib.Roster
open Lab Career

/-- One person. `served` counts missions that this person survived and `rest` the missions that a hurt person still misses. -/
structure Member (K : Type) where
  kind : K
  served : Nat := 0
  rest : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The state between two missions. `lost` holds everybody who fell, with the mission, and `gone` those who left for another reason. -/
structure State (K : Type) where
  members : List (Member K)
  stock : Stock
  lost : List (Nat × Member K) := []
  hired : Nat := 0
  earned : Nat := 0
  /-- Results of the missions, the last one first. -/
  results : List Bool := []
  /-- Money after each mission, the last one first. -/
  purse : List Nat := []
  deriving Repr, Inhabited

/-- The answer of one mission. `fate` has one entry for each member of the team in its order: `none` for a loss and otherwise the missions that the member must rest. A missing entry counts as a safe return. -/
structure Report where
  won : Bool
  coins : Nat
  fate : List (Option Nat)
  deriving Repr, BEq, Inhabited

/-- The rules of a campaign. `upkeep` is the pay for a member in each mission. If the money does not suffice, the player pays what is there. `strikes` lost missions end the campaign. -/
structure Rules (K : Type) where
  missions : Nat
  strikes : Nat
  team : Nat
  most : Nat
  shop : Shop := ⟨[]⟩
  /-- The price of a recruit before a mission. -/
  price : Nat → Member K → Nat
  upkeep : Member K → Nat := fun _ => 0

/-- What a player does between two missions. The functions see the whole state, so a player can react to a loss. -/
structure Boss (K : Type) where
  /-- The next recruit before this mission, or `none` to stop. -/
  hire : Nat → State K → Option (Member K)
  /-- The next upgrade of the shop, or `none` to save the money. -/
  wish : Nat → State K → Option Nat := fun _ _ => none
  /-- A greater number goes first into the team. -/
  rank : State K → Member K → Nat := fun _ m => m.served
  /-- The money that the player keeps before an upgrade. -/
  keep : Nat := 0

variable {K : Type}

/-- Pay some coins, at most those that are there. -/
def pay (s : State K) (n : Nat) : State K := let n := min n s.stock.coins; {s with stock := {s.stock with coins := s.stock.coins-n,spent := s.stock.spent+n}}
def hire? (r : Rules K) (mission : Nat) (s : State K) (m : Member K) : Option (State K) :=
  let p := r.price mission m
  if p ≤ s.stock.coins && s.members.length < r.most then some {pay s p with members := s.members ++ [m],hired := s.hired+1} else none
def hires (r : Rules K) (boss : Boss K) (mission : Nat) : Nat → State K → State K
  | 0,s => s
  | n+1,s => match (boss.hire mission s).bind (hire? r mission s) with | none => s | some t => hires r boss mission n t
/-- Upgrades leave the coins of `keep`. -/
def improves (r : Rules K) (boss : Boss K) (mission : Nat) : Nat → State K → State K
  | 0,s => s
  | n+1,s => match (boss.wish mission s).bind fun i => (r.shop.buy? s.stock i).bind fun t => if boss.keep ≤ t.coins then some t else none with
    | none => s
    | some t => improves r boss mission n {s with stock := t}

/-- Bring the team home. -/
def home (mission : Nat) : List (Member K) → List (Option Nat) → List (Member K) × List (Nat × Member K)
  | [],_ => ([],[])
  | m :: l,[] => let (a,b) := home mission l []; ({m with served := m.served+1} :: a,b)
  | m :: l,none :: f => let (a,b) := home mission l f; (a,(mission,m) :: b)
  | m :: l,some n :: f => let (a,b) := home mission l f; ({m with served := m.served+1,rest := n} :: a,b)

/-- Choose the team, play and bring it home. A member who rests stays on the bench. -/
def field (r : Rules K) (boss : Boss K) (play : Nat → List Nat → List (Member K) → Dice → Report) (seed n : Nat) (s : State K) : State K :=
  let line := s.members.mergeSort fun a b => boss.rank s b ≤ boss.rank s a
  let fit := line.filter (·.rest = 0)
  let team := fit.take r.team
  let bench := fit.drop r.team ++ (line.filter fun x => !decide (x.rest = 0)).map fun m => {m with rest := m.rest-1}
  let o := if team.isEmpty then ⟨false,0,[]⟩ else play n s.stock.levels team (.ofSeed (seed*1000+n))
  let x := home n team o.fate
  {s with members := x.1 ++ bench,lost := s.lost ++ x.2,earned := s.earned+o.coins,stock := ⟨s.stock.levels,s.stock.coins+o.coins,s.stock.spent⟩
          results := o.won :: s.results,purse := (s.stock.coins+o.coins) :: s.purse}
/-- One mission: hire, buy upgrades, pay everybody, choose the team, play and bring it home. `play` gets the mission, the levels of the upgrades, the team and dice. `struck` changes the state before the mission, for example to take two
veterans away and test a bad loss. -/
def mission (r : Rules K) (boss : Boss K) (play : Nat → List Nat → List (Member K) → Dice → Report) (seed : Nat) (struck : Nat → State K → State K) (s : State K) (n : Nat) : State K :=
  if r.strikes ≤ s.results.countP (!·) then s else
  let s := improves r boss n (r.shop.levels+1) (hires r boss n r.most (struck n s))
  field r boss play seed n (pay s (s.members.map r.upkeep).sum)
/-- A whole campaign from a first squad and first coins. -/
def run (r : Rules K) (boss : Boss K) (play : Nat → List Nat → List (Member K) → Dice → Report) (first : List (Member K)) (coins seed : Nat) (struck : Nat → State K → State K := fun _ s => s) : State K :=
  (List.range r.missions).foldl (mission r boss play seed struck) {members := first,stock := {r.shop.empty with coins}}
/-- Take the best `n` members away before one mission. They count as lost. -/
def rob (at_ n : Nat) (mission : Nat) (s : State K) : State K :=
  if mission ≠ at_ then s else
  let l := s.members.mergeSort fun a b => b.served ≤ a.served
  {s with members := l.drop n,lost := s.lost ++ (l.take n).map (at_,·)}

namespace State
variable (s : State K)
/-- The player played every mission and won the last one. -/
def finished (r : Rules K) : Bool := s.results.length = r.missions && s.results.head? == some true
/-- Money after each mission in the order of time, for `Lab.Health.check`. -/
def history : List Rat := s.purse.reverse.map fun (n : Nat) => (n : Rat)
end State

/-! ## Nothing gets lost -/

/-- Everybody in the team comes home or is in the list of losses. -/
theorem home_all (n : Nat) (l : List (Member K)) (f : List (Option Nat)) : (home n l f).1.length + (home n l f).2.length = l.length := by
  induction l generalizing f with
  | nil => simp [home]
  | cons m l ih =>
    match f with
    | [] => have := ih []; simp [home]; omega
    | none :: f => have := ih f; simp [home]; omega
    | some k :: f => have := ih f; simp [home]; omega

/-- Coins now and all coins that the player has paid. -/
def wealth (s : State K) : Nat := s.stock.coins+s.stock.spent
/-- Everybody who ever belonged to the squad. -/
def heads (s : State K) : Nat := s.members.length+s.lost.length

theorem pay_wealth (s : State K) (n : Nat) : wealth (pay s n) = wealth s := by simp [wealth,pay]; omega
theorem hires_keeps (r : Rules K) (boss : Boss K) (n k : Nat) (s : State K) :
    wealth (hires r boss n k s) = wealth s ∧ heads (hires r boss n k s) + s.hired = heads s + (hires r boss n k s).hired ∧ (hires r boss n k s).earned = s.earned := by
  induction k generalizing s with
  | zero => simp [hires]
  | succ k ih =>
    simp only [hires]
    split
    · simp
    · rename_i t eq
      obtain ⟨m,-,h⟩ := Option.bind_eq_some_iff.mp eq
      unfold hire? at h
      simp only at h
      split at h
      · cases h
        obtain ⟨a,b,c⟩ := ih {pay s (r.price n m) with members := s.members ++ [m],hired := s.hired+1}
        refine ⟨a.trans (pay_wealth s _),?_,c⟩
        simp [heads,pay] at b ⊢
        omega
      · cases h
theorem improves_keeps (r : Rules K) (boss : Boss K) (n k : Nat) (s : State K) :
    wealth (improves r boss n k s) = wealth s ∧ (improves r boss n k s).members = s.members ∧ (improves r boss n k s).lost = s.lost ∧ (improves r boss n k s).hired = s.hired ∧ (improves r boss n k s).earned = s.earned := by
  induction k generalizing s with
  | zero => simp [improves]
  | succ k ih =>
    simp only [improves]
    split
    · simp
    · rename_i t eq
      obtain ⟨i,-,h⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨u,buy,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
        obtain ⟨a,b,c,d,e⟩ := ih {s with stock := _}
        exact ⟨a.trans (r.shop.buy?_pays buy).1,b,c,d,e⟩
      · cases h

/-- A campaign in which money and people stay in the books: coins and paid coins are the first coins and all income, and members and losses are the first squad and all recruits. -/
def Fair (coins first : Nat) (s : State K) : Prop := wealth s = coins+s.earned ∧ heads s = first+s.hired

theorem field_fair (r : Rules K) (boss : Boss K) (play : Nat → List Nat → List (Member K) → Dice → Report) (seed n : Nat) {coins first : Nat} (s : State K) (h : Fair coins first s) :
    Fair coins first (field r boss play seed n s) := by
  obtain ⟨h1,h2⟩ := h
  unfold field
  extract_lets line fit team bench o x
  have back : x.1.length+x.2.length = team.length := home_all n team o.fate
  have len : line.length = s.members.length := List.length_mergeSort _
  have parts : fit.length+(line.filter fun x => !decide (x.rest = 0)).length = line.length := by
    have := List.length_eq_countP_add_countP (fun x : Member K => decide (x.rest = 0)) (l := line)
    simpa [fit,List.countP_eq_length_filter] using this.symm
  have cut : team.length+(fit.drop r.team).length = fit.length := by simp [team]; omega
  constructor
  · simp only [wealth] at *; omega
  · simp only [heads,bench,List.length_append,List.length_map] at *; omega

theorem mission_fair (r : Rules K) (boss : Boss K) (play : Nat → List Nat → List (Member K) → Dice → Report) (seed : Nat) (struck : Nat → State K → State K) {coins first : Nat}
    (honest : ∀ n s, Fair coins first s → Fair coins first (struck n s)) (s : State K) (n : Nat) (h : Fair coins first s) : Fair coins first (mission r boss play seed struck s n) := by
  unfold mission
  split
  · exact h
  · obtain ⟨h1,h2⟩ := honest n s h
    obtain ⟨a,b,c⟩ := hires_keeps r boss n r.most (struck n s)
    obtain ⟨d,e,f,g,i⟩ := improves_keeps r boss n (r.shop.levels+1) (hires r boss n r.most (struck n s))
    refine field_fair r boss play seed n _ ⟨?_,?_⟩
    · rw [pay_wealth,d,a,h1]; simp [pay,i,c]
    · simp only [heads,pay] at *; rw [e,f,g]; omega

theorem rob_fair (at_ k : Nat) {coins first : Nat} (n : Nat) (s : State K) (h : Fair coins first s) : Fair coins first (rob at_ k n s) := by
  unfold rob
  split
  · exact h
  · obtain ⟨a,b⟩ := h
    refine ⟨a,?_⟩
    have len := List.length_mergeSort (le := fun a b : Member K => decide (b.served ≤ a.served)) s.members
    simp only [heads,List.length_append,List.length_map,List.length_take,List.length_drop] at *
    omega

/-- No coin and no person gets lost in a campaign, whatever `play` and the player do. -/
theorem run_fair (r : Rules K) (boss : Boss K) (play : Nat → List Nat → List (Member K) → Dice → Report) (first : List (Member K)) (coins seed : Nat) (struck : Nat → State K → State K)
    (honest : ∀ n s, Fair coins first.length s → Fair coins first.length (struck n s)) : Fair coins first.length (run r boss play first coins seed struck) := by
  unfold run
  have start : Fair coins first.length ({members := first,stock := {r.shop.empty with coins}} : State K) := by simp [Fair,wealth,heads,Shop.empty]
  generalize ({members := first,stock := {r.shop.empty with coins}} : State K) = s at start
  induction List.range r.missions generalizing s with
  | nil => exact start
  | cons n l ih => exact ih _ (mission_fair r boss play seed struck honest s n start)

/-! ## Reading many campaigns -/

/-- The share of finished campaigns. -/
def rate (r : Rules K) (l : List (State K)) : Rat := (l.countP (·.finished r) : Nat)/(max 1 l.length : Nat)
/-- What a loss costs: the share of finished campaigns without the loss minus the share with it. A great number means that one bad day ends the campaign, and zero means that nobody has to fear a loss. -/
def sting (r : Rules K) (usual robbed : List (State K)) : Rat := rate r usual - rate r robbed
/-- Won and played games of each mission, for `Lab.offTarget`. -/
def scores (r : Rules K) (l : List (State K)) : List (Nat × Nat) :=
  (List.range r.missions).map fun n => let x := l.filterMap fun s => s.results.reverse[n]?; (x.countP id,x.length)

end Gamelib.Roster
