import Gamelib.Interaction.LaneChart.Show

namespace GamelibTest.LaneChart.Show
open Gamelib LaneChart

/-! Judgment. Both ends belong to a window. -/
def windows : List Nat := [40,65,80]
#guard [0,40,-40,41,65,-66,80,81].map (grade windows) == [0,0,0,1,1,2,2,3]
def old : Rig := ⟨"old",50,50,false,60,0⟩
#guard old.blur == 40 && old.error == (60,100) && old.left 40 == -60
#guard old.calibrate.offset == 80 && old.calibrate.error == (-20,20) && old.calibrate.left 40 == 20
#guard (old.calibrate 50).offset == 100 && {old with stamped := true}.blur == 20
example {player device : Rat} (p : player.abs ≤ old.left 40) (l : old.error.1 ≤ device) (h : device ≤ old.error.2) : (player+device).abs ≤ (40 : Nat) := old.left_sound p l h
def hit (row start lane : Nat) : Hit := ⟨row,start,lane,[],false⟩
#guard contested 80 0 [hit 0 0 1,hit 1 160 1] == [(0,1)] && contested 80 0 [hit 0 0 1,hit 1 161 1] == []
#guard contested 80 0 [hit 0 0 1,hit 1 0 2] == [] && contested 80 1 [hit 0 0 1,hit 1 0 3] == [(0,1)]
#guard advice (List.replicate 30 12) == some 12 && advice (List.replicate 29 12) == none && advice (List.replicate 40 (-7)) == none

/-! Score, life and skills. -/
def rules : Rules := {windows,worth := [100,80,50,0],harm := [0,0,20,60],keeps := 2,chain := [(0,100),(3,150)],life := 100}
def card (name : String) (power bonus : Nat) (time : Nat := 1000) (heal : Nat := 0) (guard : Bool := false) : Card := ⟨name,power,⟨bonus,heal,guard,time⟩⟩
def times : List Nat := [0,500,1000,1500]
-- Two notes at 100 percent and two at 150 percent.
#guard (tally rules [card "a" 1000 0] [] times [0,0,0,0] 1).score == 1250
#guard (tally rules [card "a" 1000 0] [] times [0,0,0,0] 1).full
#guard (tally rules [card "a" 1000 0] [] times [0,2,0,0]).best == 2 && !(tally rules [card "a" 1000 0] [] times [0,2,0,0]).full
-- The skill covers its start and not its end.
#guard (tally rules [card "a" 1000 100] [500] times [0,0,0,0] 1).raw == 1000000*(1+2+3) + 1500000
#guard (tally rules [] [] times [3,3,0,0]).fell == some 500 && (tally rules [] [] times [3,0,0,0]).life == 40
#guard (tally rules [card "a" 1 0 1000 30] [500] times [3,3,0,0]).life == 10
#guard (tally rules [card "a" 1 0 1000 30] [0] times [3,3,0,0]).fell == some 500
#guard (tally rules [card "a" 1 0 2000 0 true] [0] times [3,3,3,3]).life == 100
#guard shares rules [0,500] times 1000 == [2/5,1/2]

/-! Teams. -/
#guard choose 2 [1,2,3] == [[1,2],[1,3],[2,3]] && choose 0 [1] == [[]] && choose 2 [1] == []
#guard (choose 5 (List.range 12)).length == 792 && (orders [1,2,3]).length == 6 && (orders [1,2,3]).eraseDups.length == 6
#guard bestTeam? (fun l => (l.map (·.power)).sum) 2 [card "a" 3 0,card "b" 9 0,card "c" 5 0] == some ([card "b" 9 0,card "c" 5 0],14)
#guard (bestTeam? (fun _ => 0) 2 [card "a" 3 0]).isNone
/-- The short formula agrees with the mean over all orders. Only rounding lies between them. -/
def three : List Card := [card "a" 4000 50,card "b" 5000 20 500,card "c" 3000 90 1500]
def long : List Nat := (List.range 60).map (· * 250)
def cues : List Nat := [1000,5000,9000]
def mean : Nat := let l := (orders three).map fun t => (tally rules t cues long (long.map fun _ => 0)).score; l.sum/l.length
def base : Ground := ground rules cues long [1000,500,1500]
#guard mean ≤ base.mean 3 three && base.mean 3 three ≤ mean+1
-- An unknown length gives no bonus.
#guard (ground rules cues long []).mean 3 three == base.mean 3 (three.map fun c => {c with skill := {c.skill with bonus := 0}})

/-! Simulated players. -/
def even_ : Array (Nat × Nat) := ((List.range 400).map fun i => (i*500,20)).toArray
def calm_ : Player := {name := "calm",spread := 15,limit := 200,slip := 0}
def missed (l : List (Option Int)) : Nat := l.countP (·.isNone)
#guard missed (calm_.perform even_ (.ofSeed 1)) == 0
#guard 380 ≤ missed ({calm_ with limit := 13}.perform even_ (.ofSeed 1))
/-- The measured deviation lies near the stated one, and a delay of the device moves the mean. -/
def errors (p : Player) (shift : Int) : List Int := (List.range 20).flatMap fun k => (p.perform even_ (.ofSeed k) shift).filterMap id
def average (l : List Int) : Rat := (l.sum : Rat)/l.length
def variance (l : List Int) : Rat := let m := average l; (l.map fun (x : Int) => ((x : Rat)-m)*((x : Rat)-m)).sum/l.length
#guard (average (errors calm_ 0)).abs < 1 && (average (errors calm_ 30) - 30).abs < 1
#guard 14*14 < variance (errors calm_ 0) && variance (errors calm_ 0) < 16*16
#guard (errors calm_ 0).all fun e => e.natAbs ≤ 4*13
-- A tired player misses more in the second half.
def tiring : Player := {calm_ with limit := 42,tire := 300}
def halves : List (Nat × Nat) := (List.range 20).map fun k => let l := tiring.perform even_ (.ofSeed k); (missed (l.take 200),missed (l.drop 200))
#guard 2*(halves.map (·.1)).sum < (halves.map (·.2)).sum
#guard rules.grades [some 0,some (-50),none] == [0,1,3]

/-! Shows with others. -/
def seats : List Seat := [⟨100,1⟩,⟨50,1/2⟩]
#guard Absence.keep.reached 100 seats == 3/4 && Absence.shrink.reached 100 seats == 1 && (Absence.stand 80).reached 100 seats == 19/20
#guard Absence.keep.reached 0 seats == 0 && rewards [1/2,3/4,1] (3/4) == 2 && rewards [1/2] (49/100) == 0
end GamelibTest.LaneChart.Show
