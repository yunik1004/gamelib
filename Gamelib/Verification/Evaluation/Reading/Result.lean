import Gamelib.Verification.Evaluation.Reading.Set

/-! Turn the answers of readers into opinions. The answers of a reader count for a theme only if this reader found every planted version of the theme, in both orders and in each round. Then all
readers who count must agree.
If they do not, the result is `undecided`. An opinion says what some readers said about one exact text. It is no measurement, no proof and no play test, and two readers of the same company can
share a mistake. -/

namespace Gamelib.Evaluation.Reading

/-- The answer of one reader to one question in one round. Rounds count from zero. An empty value means that the reader gave no answer. -/
structure Answer where
  judge : String
  round : Nat
  key : String
  value : String
  quote : String
  reason : String
  deriving Repr, DecidableEq, Inhabited

/-- What the caller asks for before an opinion counts. -/
structure Rule where
  /-- The fewest readers who found all planted versions. -/
  judges : Nat := 2
  /-- Each reader answers all questions so many times. -/
  rounds : Nat := 2
  /-- The fewest planted versions for each theme. A reader who guesses finds one of them by luck in half of the cases, and repeated rounds of the same model do not lower this. -/
  plants : Nat := 2
  /-- The fewest words of a quote. -/
  quote : Nat := 2
  deriving Repr, DecidableEq, Inhabited

/-- Why there is no opinion. -/
inductive Doubt where
  | plants (count : Nat)
  /-- Too few readers found all planted versions. -/
  | readers (count : Nat)
  /-- A reader changed the answer between rounds or with the order of the versions, or gave none. -/
  | unsteady
  /-- The readers do not agree. -/
  | split
  deriving Repr, DecidableEq, Inhabited

/-- The result for one version: in a pair, the better version, or for a mark, whether the text has enough of the quality. -/
inductive Outcome where
  | text | other | same
  | enough | lacking
  | undecided (why : Doubt)
  deriving Repr, DecidableEq, Inhabited

/-- Why an answer does not count. -/
inductive Problem where
  | unknownKey
  | unknownValue
  | repeated
  | noReason
  /-- The quote is too short, or it does not stand in the version that the reader chose. -/
  | quote
  deriving Repr, DecidableEq, Inhabited

/-- One result with the readers behind it. -/
structure Row where
  item : String
  theme : String
  /-- The other version of a pair. In a mark, an empty name means the text itself. -/
  version : String
  outcome : Outcome
  judges : List String
  quotes : List String
  deriving Repr, DecidableEq, Inhabited

structure Report where
  rows : List Row
  /-- For each theme the readers who found all planted versions. -/
  trusted : List (String × List String)
  /-- A planted version that a reader did not find: reader, scene and version. -/
  missed : List (String × String × String)
  /-- Answers that do not count: reader, round, question and problem. -/
  invalid : List (String × Nat × String × Problem)
  /-- The share of equal answers of one reader to the same question in two rounds, over all readers. `none` means that nothing can be compared. -/
  repeats : Option Rat
  /-- The share of pairs in which a reader takes the same version in both orders. A low share means that the place decides. -/
  orders : Option Rat
  /-- The share of equal answers of two readers to the same question in the same round. All readers count, also those who missed a planted version. -/
  between : Option Rat
  deriving Repr, DecidableEq, Inhabited

/-- The outcome from the steady answers of the readers who count. `none` stands for a reader without a steady answer. -/
def settle (rule : Rule) (plants : Nat) (picks : List (Option Outcome)) : Outcome :=
  if plants < rule.plants then .undecided (.plants plants) else if picks.length < max 1 rule.judges then .undecided (.readers picks.length) else
  if picks.any (·.isNone) then .undecided .unsteady else match picks.head?.join with
  | some o => if picks.all (· == some o) then o else .undecided .split
  | none => .undecided .unsteady

/-- An outcome that is not `undecided` has enough planted versions and enough readers, and each of them gave exactly this answer. -/
theorem settle_sound {rule : Rule} {plants : Nat} {picks : List (Option Outcome)} {o : Outcome} (h : settle rule plants picks = o) (sure : ∀ d, o ≠ .undecided d) :
    rule.plants ≤ plants ∧ rule.judges ≤ picks.length ∧ ∀ x ∈ picks, x = some o := by
  unfold settle at h
  split at h
  · exact absurd h.symm (sure _)
  split at h
  · exact absurd h.symm (sure _)
  split at h
  · exact absurd h.symm (sure _)
  split at h
  · split at h
    · rename_i all
      subst h
      refine ⟨by omega,by omega,fun x hx => ?_⟩
      simpa using List.all_eq_true.mp all x hx
    · exact absurd h.symm (sure _)
  · exact absurd h.symm (sure _)

/-- The share of equal pairs inside of the groups. -/
private def equal (groups : List (List String)) : Option Rat :=
  let pairs := groups.flatMap fun l => (List.range l.length).flatMap fun i => (l.drop (i+1)).map fun b => l[i]? == some b
  if pairs.isEmpty then none else some ((pairs.countP id : Rat)/pairs.length)

namespace Ask
variable (a : Ask)
/-- What an answer to this question says. -/
def means (mode : Mode) (value : String) : Option Outcome := match mode with
  | .pairs => if value == "same" then some .same else if value == "A" then some (if a.swapped then .other else .text) else if value == "B" then some (if a.swapped then .text else .other) else none
  | .marks => (a.criterion.choices.idxOf? value).map fun i => if i < a.criterion.accepted.length then .enough else .lacking
/-- The text that the quote must come from. -/
def quoted (mode : Mode) (value quote : String) : Bool := match a.means mode value with
  | some .other => a.other.contains quote
  | some .same => a.text.contains quote || a.other.contains quote
  | some _ => a.text.contains quote
  | none => false
def problem? (mode : Mode) (rule : Rule) (x : Answer) : Option Problem :=
  let words := ((x.quote.split Char.isWhitespace).toList.filter (!·.isEmpty)).length
  if (a.means mode x.value).isNone then some .unknownValue else if isBlank x.reason then some .noReason
  -- A language without spaces has few words, so letters count too.
  else if isBlank x.quote || (words < rule.quote && x.quote.length < 6*rule.quote) || !a.quoted mode x.value x.quote then some .quote else none
end Ask

namespace Set
variable (s : Set)

/-- Judge the answers to the questions of `Set.asks` with the same mode. -/
def report (mode : Mode) (rule : Rule) (answers : List Answer) : Report := Id.run do
  let asks := s.asks mode
  let mut valid : Array (Ask × Answer) := #[]
  let mut invalid := #[]
  for x in answers do
    -- A blank value is an honest "no answer" and no mistake. It makes the reader unsteady.
    if x.value.isEmpty then continue
    let problem := match asks.find? (·.criterion.key == x.key) with
      | none => some .unknownKey
      | some a => if 1 < answers.countP (fun y => y.judge == x.judge && y.round == x.round && y.key == x.key) then some .repeated else a.problem? mode rule x
    match problem,asks.find? (·.criterion.key == x.key) with
    | none,some a => valid := valid.push (a,x)
    | some p,_ => invalid := invalid.push (x.judge,x.round,x.key,p)
    | _,_ => pure ()
  let good := valid.toList
  let judges := (answers.map (·.judge)).eraseDups
  let rounds := List.range rule.rounds
  let value (j : String) (r : Nat) (a : Ask) : Option String := (good.find? fun (b,x) => x.judge == j && x.round == r && b.criterion.key == a.criterion.key).map (·.2.value)
  let about (item version : String) := asks.filter fun a => a.item == item && a.version == version
  -- The same answer in all rounds and orders.
  let steady (j item version : String) : Option Outcome :=
    let l := rounds.flatMap fun r => (about item version).map fun a => (value j r a).bind (a.means mode)
    match l with | some o :: rest => if rest.all (· == some o) then some o else none | _ => none
  let rank (j : String) (r : Nat) (item version : String) : Option Nat := (about item version).head?.bind fun a => (value j r a).bind a.criterion.choices.idxOf?
  let found (j item version : String) : Bool := match mode with
    | .pairs => steady j item version == some .text
    | .marks => rounds != [] && rounds.all fun r => match rank j r item "",rank j r item version with | some a,some b => a < b | _,_ => false
  let plants (theme : String) := (s.items.filter (·.theme.name == theme)).flatMap fun x => x.plants.map fun p => (x.key,p.name)
  let trusted := s.themes.map fun t => (t.name,judges.filter fun j => (plants t.name).all fun (k,v) => found j k v)
  let rows := s.items.flatMap fun x =>
    let t := (trusted.lookup x.theme.name).getD []
    ((match mode with | .pairs => [] | .marks => [""]) ++ x.rivals.map (·.name)).map fun v =>
      let o := settle rule (plants x.theme.name).length (t.map fun j => steady j x.key v)
      {item := x.key, theme := x.theme.name, version := v, outcome := o, judges := t
       quotes := (good.filter fun (a,y) => a.item == x.key && a.version == v && t.contains y.judge).map (fun (_,y) => s!"{y.judge}: {y.quote}") |>.eraseDups}
  let orders := judges.flatMap fun j => rounds.flatMap fun r => (asks.filter fun a => mode == .pairs && !a.swapped).map fun a =>
    (about a.item a.version).filterMap fun b => ((value j r b).bind (b.means mode)).map fun o => reprStr o
  return {
    rows, trusted, invalid := invalid.toList
    missed := judges.flatMap fun j => s.themes.flatMap fun t => (plants t.name).filterMap fun (k,v) => if found j k v then none else some (j,k,v)
    repeats := equal (judges.flatMap fun j => asks.map fun a => rounds.filterMap (value j · a))
    orders := equal orders
    between := equal (rounds.flatMap fun r => asks.map fun a => judges.filterMap (value · r a)) }

/-! ## Opinions in a brief -/

end Set

/-- A stored result. `mark` identifies the exact texts and questions, so the opinion expires when one of them changes. -/
structure Opinion where
  item : String
  version : String
  mode : Mode
  outcome : Outcome
  judges : List String
  date : String
  mark : String
  quotes : List String := []
  deriving Repr, DecidableEq, Inhabited

/-- Make opinions from a report. Call this once after the evaluation and write the result into the brief. A later call would connect old answers with a new text. -/
def Report.opinions (r : Report) (s : Set) (mode : Mode) (date : String) : List Opinion := r.rows.filterMap fun x =>
  (s.items.find? (·.key == x.item)).map fun i => ⟨x.item,x.version,mode,x.outcome,x.judges,date,i.mark mode,x.quotes⟩

/-- Opinions of a brief, sorted by their value for the present text. -/
structure Standing where
  /-- About the present text, and the readers agreed. -/
  fresh : List Opinion := []
  /-- About the present text, but without an agreement. -/
  open_ : List Opinion := []
  /-- About an older text, another question or a version that is gone. -/
  expired : List Opinion := []
  /-- Scenes without an opinion about the present text. -/
  unread : List String := []
  deriving Repr, DecidableEq, Inhabited

def Set.standing (s : Set) (l : List Opinion) : Standing :=
  let now (o : Opinion) := s.items.any fun x => x.key == o.item && x.mark o.mode == o.mark && (o.version.isEmpty || x.rivals.any (·.name == o.version))
  let (new,old) := l.partition now
  let (undecided,fresh) := new.partition (·.outcome matches .undecided _)
  ⟨fresh,undecided,old,(s.items.map (·.key)).filter fun k => !fresh.any (·.item == k)⟩

/-- An opinion about a changed text is never fresh. -/
theorem Set.standing_fresh {s : Set} {l : List Opinion} {o : Opinion} (h : o ∈ (s.standing l).fresh) : ∃ x ∈ s.items, x.key = o.item ∧ x.mark o.mode = o.mark := by
  simp only [Set.standing,List.partition_eq_filter_filter,List.mem_filter] at h
  have := h.1.2
  simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at this
  obtain ⟨x,hx,⟨a,b⟩,_⟩ := this
  exact ⟨x,hx,a,b⟩

end Gamelib.Evaluation.Reading
