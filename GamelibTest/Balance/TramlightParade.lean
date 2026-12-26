import Gamelib.Interaction.LaneChart
import Gamelib.Interaction.Menu.Flash
import Gamelib.Interaction.Menu.Style
import Gamelib.Tactic.Brief.Rhythm
import Gamelib.Tactic.Brief.Probe
import Gamelib.Verification.Balance.Audit
import Gamelib.Verification.Balance.Edge

/-!
# Tramlight Parade | A music game about four bands in an old tram depot

Notes come down in seven lanes on a phone or a tablet. The player taps, flicks, holds and slides with two thumbs or two index fingers. Four songs have four charts each: Stroll, March, Sprint and Storm.
Five cards form a team, and their skills raise the score or fill the life bar for some seconds. Five people can share a show. An event runs for ten days, a story opens with the points of the band, and a draw gives cards
with a sure hit.

The songs are data about tempo, sections, strain and accents, and nobody has recorded them. The fingers and the players are models with assumed numbers. Ears and hands of real people must judge the charts, and
real clear rates must judge the levels.
-/
namespace GamelibTest.TramlightParade
open Gamelib LaneChart Lab Gamelib.DesignDoc

/-! ## Notation for one bar. Beats count from the start of the bar, and lanes from zero on the left. -/

abbrev Bar := List Note
/-- One tap for each pair of a beat and a lane. -/
def taps (l : List (Rat × Nat)) : Bar := l.map fun (b,x) => {beat := b,lane := x}
def flick (b : Rat) (x : Nat) : Note := {beat := b,lane := x,flick := true}
def hold (b : Rat) (x : Nat) (len : Rat) (flick : Bool := false) : Note := {beat := b,lane := x,path := [(len,x)],flick}
def slide (b : Rat) (x : Nat) (path : List (Rat × Nat)) (flick : Bool := false) : Note := {beat := b,lane := x,path,flick}
/-- The notes of a bar in the order of time. -/
def bar (l : Bar) : Bar := l.mergeSort fun a b => a.beat < b.beat || (a.beat = b.beat && a.lane ≤ b.lane)
def flip (l : List Bar) : List Bar := l.map fun b => bar (b.map (·.mirror 7))

/-! ## Songs. The composer states the strain of each section and the stressed places of its bars. -/

/-- A song and the beats at which the five skills start. -/
structure Track where
  song : Song
  band : String
  cues : List Rat

def depotDawn : Track := {band := "Rain Ledger",cues := [16,40,68,100,124],song := {name := "Depot Dawn",bpm := 100,preview := (48,80),sections := [
  ⟨"intro",16,2,[0,2]⟩,⟨"verse",32,3,[0,1,2,3]⟩,⟨"chorus",32,6,[0,1,2,3]⟩,⟨"bridge",16,1,[0,2]⟩,⟨"last verse",16,3,[0,1,2,3]⟩,⟨"last chorus",32,7,[0,1,2,3]⟩,⟨"outro",8,0,[0]⟩]}}
def copperRain : Track := {band := "Copper Owls",cues := [16,52,84,120,148],song := {name := "Copper Rain",bpm := 125,preview := (48,80),sections := [
  ⟨"intro",16,3,[0,2]⟩,⟨"verse",32,4,[0,1,2,3]⟩,⟨"chorus",32,7,[0,1,2,3,5/2]⟩,⟨"verse two",32,5,[0,1,2,3]⟩,⟨"bridge",16,2,[0]⟩,⟨"last chorus",32,8,[0,1,2,3,5/2]⟩,⟨"outro",8,1,[0]⟩]}}
def switchyard : Track := {band := "Velvet Switch",cues := [16,56,96,128,168],song := {name := "Switchyard",bpm := 150,preview := (64,96),sections := [
  ⟨"intro",16,4,[0,2]⟩,⟨"verse",48,5,[0,1,2,3]⟩,⟨"chorus",32,8,[0,1,2,3,3/2,7/2]⟩,⟨"bridge",24,2,[0]⟩,⟨"solo",32,7,[0,1,2,3,1/2,5/2]⟩,⟨"last chorus",48,9,[0,1,2,3,3/2,7/2]⟩,⟨"outro",8,1,[0]⟩]}}
def kilowatt : Track := {band := "Kilowatt Garden",cues := [16,64,112,160,200],song := {name := "Kilowatt",bpm := 180,preview := (80,112),sections := [
  ⟨"intro",16,4,[0,2]⟩,⟨"verse",64,5,[0,1,2,3]⟩,⟨"chorus",48,8,[0,1,2,3,3/2]⟩,⟨"bridge",32,3,[0,2]⟩,⟨"solo",32,9,[0,1,2,3,1/2,3/2]⟩,⟨"last chorus",48,10,[0,1,2,3,3/2]⟩,⟨"outro",8,1,[0]⟩]}}
def tracks : List Track := [depotDawn,copperRain,switchyard,kilowatt]
def music : List Song := tracks.map (·.song)

/-! ## Charts. One list of bars for each section. A list repeats until its section is full. -/

def make (t : Track) (name : String) (level : Nat) (parts : List (List Bar)) : Chart := {song := t.song,name,level,notes := t.song.fill parts}

/- Depot Dawn is the first song. Its easiest chart teaches the tap, the hold and the flick. -/
def dawn1 : Chart := make depotDawn "Stroll" 1 [
  [taps [(0,2)],taps [(0,4)]],
  [taps [(0,2),(2,3)],taps [(0,4),(2,3)],taps [(0,1),(2,2)],taps [(0,5),(2,4)],taps [(0,2),(2,4)],[hold 0 3 2],taps [(0,4),(2,2)],[hold 0 3 2]],
  [taps [(0,2),(1,3),(2,4)],taps [(0,4),(1,3),(2,2)],taps [(0,1),(1,2),(2,3)],[flick 0 3]],
  [[hold 0 2 3],[hold 0 4 3]],
  [taps [(0,2),(2,4)],taps [(0,4),(2,2)]],
  [taps [(0,2),(1,3),(2,4),(3,3)],taps [(0,4),(1,3),(2,2),(3,3)],taps [(0,1),(1,2),(2,3)],bar (flick 2 4 :: taps [(0,5),(1,4)])],
  [[hold 0 3 3],taps [(0,3)]]]
def dawn2 : Chart := make depotDawn "March" 3 [
  [taps [(0,2),(2,4)],taps [(0,4),(2,2)]],
  [taps [(0,1),(1,2),(2,3),(3,4)],taps [(0,5),(1,4),(2,3),(3,2)],[hold 0 2 2,{beat := 3,lane := 4}],[hold 0 4 2,{beat := 3,lane := 2}]],
  [taps [(0,1),(0,5),(1,3),(2,2),(3,4)],taps [(0,1),(0,5),(1,3),(2,4),(3,2)],taps [(0,2),(1,4),(2,2),(3,4)],bar (flick 3 3 :: taps [(0,2),(0,4),(1,3),(2,1),(2,5)])],
  [[slide 0 1 [(3,3)]],[slide 0 5 [(3,3)]]],
  [taps [(0,2),(1,3),(2,4)],taps [(0,4),(1,3),(2,2)]],
  [taps [(0,1),(0,5),(1,3),(2,2),(3,4)],taps [(0,1),(0,5),(1,3),(2,4),(3,2)],bar (hold 0 1 2 :: taps [(1,4),(2,5),(3,4),(3,2)]),bar (hold 0 5 2 :: flick 3 3 :: taps [(1,2),(2,1)])],
  [[slide 0 2 [(3,3)]],[flick 0 3]]]
def dawn3 : Chart := make depotDawn "Sprint" 6 [
  [taps [(0,2),(1,4),(2,2),(5/2,3),(3,4)],taps [(0,4),(1,2),(2,4),(5/2,3),(3,2)]],
  [taps [(0,1),(1/2,2),(1,3),(2,5),(5/2,4),(3,3)],bar (hold 0 1 2 :: taps [(1,4),(3/2,5),(3,3)]),taps [(0,5),(1/2,4),(1,3),(2,1),(5/2,2),(3,3)],bar (hold 0 5 2 :: taps [(1,2),(3/2,1),(3,3)])],
  [taps [(0,1),(0,5),(1,2),(3/2,4),(2,1),(2,5),(3,2),(7/2,4)],bar ([flick 3 3] ++ taps [(0,2),(1/2,4),(1,2),(3/2,4),(2,1),(2,5)]),
    taps [(0,1),(0,5),(1,4),(3/2,2),(2,1),(2,5),(3,4),(7/2,2)],bar ([flick 3 5,flick 3 1] ++ taps [(0,4),(1/2,2),(1,4),(3/2,2),(2,3)])],
  [[slide 0 1 [(1,2),(3,1)]],[slide 0 5 [(1,4),(3,5)]]],
  [taps [(0,2),(1,4),(2,2),(5/2,3),(3,4)],taps [(0,4),(1,2),(2,4),(5/2,3),(3,2)]],
  [taps [(0,1),(0,5),(1,2),(3/2,4),(2,1),(2,5),(3,2),(7/2,4)],bar ([slide 0 1 [(2,3)]] ++ taps [(1/2,5),(1,4),(3/2,5),(5/2,5),(3,2),(3,4),(7/2,3)]),
    taps [(0,1),(0,5),(1,4),(3/2,2),(2,1),(2,5),(3,4),(7/2,2)],bar ([slide 0 5 [(2,3)],flick 3 1,flick 3 5] ++ taps [(1/2,1),(1,2),(3/2,1),(5/2,1)])],
  [bar [hold 0 1 3,hold 0 5 3],[flick 0 3]]]
def dawn4 : Chart := make depotDawn "Storm" 13 [
  [taps [(0,2),(1/2,4),(1,2),(3/2,4),(2,1),(9/4,2),(5/2,3),(3,5)],taps [(0,4),(1/2,2),(1,4),(3/2,2),(2,5),(9/4,4),(5/2,3),(3,1)]],
  [taps [(0,1),(1/4,2),(1/2,3),(1,5),(3/2,1),(2,5),(9/4,4),(5/2,3),(3,1),(7/2,5)],bar (hold 0 1 2 :: taps [(1/2,4),(1,5),(3/2,4),(5/2,2),(3,1),(3,5),(7/2,3)]),
    taps [(0,5),(1/4,4),(1/2,3),(1,1),(3/2,5),(2,1),(9/4,2),(5/2,3),(3,5),(7/2,1)],bar (hold 0 5 2 :: taps [(1/2,2),(1,1),(3/2,2),(5/2,4),(3,1),(3,5),(7/2,3)])],
  [taps [(0,1),(0,5),(1/2,2),(3/4,4),(1,2),(3/2,4),(2,1),(2,5),(5/2,2),(11/4,4),(3,2),(7/2,4)],bar ([flick 3 1,flick 3 5] ++ taps [(0,1),(1/4,2),(1/2,3),(1,5),(5/4,4),(3/2,3),(2,2),(2,4),(5/2,3)]),
    taps [(0,1),(0,5),(1/2,4),(3/4,2),(1,4),(3/2,2),(2,1),(2,5),(5/2,4),(11/4,2),(3,4),(7/2,2)],bar ([flick (7/2) 3] ++ taps [(0,5),(1/4,4),(1/2,3),(1,1),(5/4,2),(3/2,3),(2,2),(2,4),(5/2,1),(5/2,5),(3,2),(3,4)])],
  [bar (slide 0 1 [(1,2),(3,0)] :: taps [(2,5)]),bar (slide 0 5 [(1,4),(3,6)] :: taps [(2,1)])],
  [taps [(0,2),(1/2,4),(1,2),(3/2,4),(2,1),(9/4,2),(5/2,3),(3,5)],taps [(0,4),(1/2,2),(1,4),(3/2,2),(2,5),(9/4,4),(5/2,3),(3,1)]],
  [taps [(0,0),(0,6),(1/2,2),(3/4,4),(1,2),(3/2,4),(2,1),(2,5),(5/2,2),(11/4,4),(3,2),(13/4,4),(7/2,2)],
    bar ([slide 0 1 [(2,3)],flick (7/2) 5] ++ taps [(1/2,5),(1,6),(3/2,5),(9/4,5),(5/2,2),(11/4,4),(3,1),(13/4,3)]),
    taps [(0,0),(0,6),(1/2,4),(3/4,2),(1,4),(3/2,2),(2,1),(2,5),(5/2,4),(11/4,2),(3,4),(13/4,2),(7/2,4)],
    bar ([slide 0 5 [(2,3)],flick (7/2) 1] ++ taps [(1/2,1),(1,0),(3/2,1),(9/4,1),(5/2,4),(11/4,2),(3,5),(13/4,3)])],
  [bar [slide 0 1 [(3,0)],slide 0 5 [(3,6)]],[flick 0 1,flick 0 5]]]

/- Copper Rain teaches two notes at once in its easiest chart. The chorus stresses the half after the third beat. -/
def rain1 : Chart := make copperRain "Stroll" 2 [
  [taps [(0,3)],taps [(0,2),(2,4)]],
  [taps [(0,1),(2,3)],taps [(0,2),(2,4)],taps [(0,3),(2,5)],[hold 0 4 2],taps [(0,5),(2,3)],taps [(0,4),(2,2)],taps [(0,3),(2,1)],[hold 0 2 2]],
  [taps [(0,1),(0,5),(2,3)],taps [(0,2),(1,3),(2,4)],taps [(0,1),(0,5),(2,3)],bar (flick 2 3 :: taps [(0,2)])],
  [taps [(0,2),(2,4)],[hold 0 4 2],taps [(0,4),(2,2)],[hold 0 2 2]],
  [[hold 0 3 3],taps [(0,2)],[hold 0 3 3],taps [(0,4)]],
  [taps [(0,1),(0,5),(2,2)],taps [(0,2),(1,3),(2,4)],taps [(0,1),(0,5),(2,4)],bar (flick 2 3 :: taps [(0,4),(1,2)])],
  [[hold 0 3 3],taps [(0,3)]]]
def rain2 : Chart := make copperRain "March" 5 [
  [taps [(0,2),(1,3),(2,4)],taps [(0,4),(1,3),(2,2)]],
  [taps [(0,1),(1,3),(2,2),(3,4)],taps [(0,5),(1,3),(2,4),(3,2)],[slide 0 1 [(2,3)],{beat := 3,lane := 5}],[slide 0 5 [(2,3)],{beat := 3,lane := 1}]],
  [taps [(0,1),(0,5),(1,3),(2,2),(5/2,4)],taps [(0,2),(1,4),(2,2),(5/2,4)],taps [(0,1),(0,5),(1,3),(2,4),(5/2,2)],bar (flick 3 3 :: taps [(0,4),(1,2),(2,1),(2,5)])],
  [taps [(0,2),(1,4),(2,1),(3,5)],bar (hold 0 1 2 :: taps [(1,4),(3,3)]),taps [(0,4),(1,2),(2,5),(3,1)],bar (hold 0 5 2 :: taps [(1,2),(3,3)])],
  [[slide 0 1 [(3,3)]],[slide 0 5 [(3,3)]]],
  [taps [(0,1),(0,5),(1,3),(2,2),(5/2,4),(3,3)],bar (flick 3 1 :: taps [(0,5),(1,4),(2,3),(5/2,2)]),taps [(0,1),(0,5),(1,3),(2,4),(5/2,2),(3,3)],bar (flick 3 5 :: taps [(0,1),(1,2),(2,3),(5/2,4)])],
  [bar [hold 0 1 3,hold 0 5 3],[flick 0 3]]]
def rain3 : Chart := make copperRain "Sprint" 11 [
  [taps [(0,2),(1,3),(3/2,4),(2,5),(3,3)],taps [(0,4),(1,3),(3/2,2),(2,1),(3,3)]],
  [taps [(0,1),(1/2,3),(1,5),(2,2),(5/2,4),(3,3)],bar (hold 0 1 2 :: taps [(1/2,4),(1,5),(3/2,4),(3,3)]),
    taps [(0,5),(1/2,3),(1,1),(2,4),(5/2,2),(3,3)],bar (hold 0 5 2 :: taps [(1/2,2),(1,1),(3/2,2),(3,3)])],
  [taps [(0,1),(0,5),(1/2,3),(1,2),(3/2,4),(2,1),(5/2,5),(3,2),(3,4)],bar ([flick (5/2) 5] ++ taps [(0,1),(1/2,2),(1,3),(3/2,4),(3,2),(7/2,1)]),
    taps [(0,1),(0,5),(1/2,3),(1,4),(3/2,2),(2,5),(5/2,1),(3,2),(3,4)],bar ([flick (5/2) 1] ++ taps [(0,5),(1/2,4),(1,3),(3/2,2),(3,4),(7/2,5)])],
  [bar (slide 0 1 [(1,2),(2,1)] :: taps [(1,5),(3/2,4),(5/2,3),(3,5)]),taps [(0,3),(1/2,5),(1,2),(3/2,4),(2,1),(3,5)],
    bar (slide 0 5 [(1,4),(2,5)] :: taps [(1,1),(3/2,2),(5/2,3),(3,1)]),taps [(0,3),(1/2,1),(1,4),(3/2,2),(2,5),(3,1)]],
  [bar (slide 0 1 [(3,3)] :: taps [(2,5)]),bar (slide 0 5 [(3,3)] :: taps [(2,1)])],
  [taps [(0,1),(0,5),(1/2,3),(1,2),(3/2,4),(2,1),(2,5),(5/2,3),(3,2),(7/2,4)],bar ([flick (5/2) 5,flick (7/2) 1] ++ taps [(0,1),(1/2,2),(1,3),(3/2,4),(3,2)]),
    taps [(0,1),(0,5),(1/2,3),(1,4),(3/2,2),(2,1),(2,5),(5/2,3),(3,4),(7/2,2)],bar ([flick (5/2) 1,flick (7/2) 5] ++ taps [(0,5),(1/2,4),(1,3),(3/2,2),(3,4)])],
  [bar [slide 0 1 [(3,2)],slide 0 5 [(3,4)]],[flick 0 1,flick 0 5]]]
def rain4 : Chart := make copperRain "Storm" 21 [
  [taps [(0,2),(1/2,4),(3/4,3),(1,2),(3/2,5),(2,1),(5/2,4),(11/4,3),(3,2)],taps [(0,4),(1/2,2),(3/4,3),(1,4),(3/2,1),(2,5),(5/2,2),(11/4,3),(3,4)]],
  [taps [(0,1),(1/2,5),(3/4,4),(1,2),(3/2,4),(2,1),(9/4,2),(5/2,3),(3,5),(7/2,1)],bar (hold 0 1 2 :: taps [(1/2,3),(1,5),(3/2,3),(5/2,2),(3,4),(7/2,5)]),
    taps [(0,5),(1/2,1),(3/4,2),(1,4),(3/2,2),(2,5),(9/4,4),(5/2,3),(3,1),(7/2,5)],bar (hold 0 5 2 :: taps [(1/2,3),(1,1),(3/2,3),(5/2,4),(3,2),(7/2,1)])],
  [taps [(0,1),(0,5),(1/2,3),(1,1),(5/4,2),(3/2,4),(2,1),(2,5),(5/2,2),(11/4,4),(3,3),(7/2,5)],bar ([flick (5/2) 5,flick (7/2) 1] ++ taps [(0,1),(1/4,3),(1/2,5),(1,2),(5/4,4),(3/2,1),(2,3),(3,4)]),
    taps [(0,1),(0,5),(1/2,3),(1,5),(5/4,4),(3/2,2),(2,1),(2,5),(5/2,4),(11/4,2),(3,3),(7/2,1)],bar ([flick (5/2) 1,flick (7/2) 5] ++ taps [(0,5),(1/4,3),(1/2,1),(1,4),(5/4,2),(3/2,5),(2,3),(3,2)])],
  [bar (slide 0 1 [(1,2),(2,0)] :: taps [(1/2,5),(1,4),(3/2,6),(5/2,2),(11/4,4),(3,1),(7/2,5)]),taps [(0,1),(0,5),(1/2,2),(3/4,4),(1,3),(3/2,5),(2,1),(5/2,4),(11/4,2),(3,5),(7/2,3)],
    bar (slide 0 5 [(1,4),(2,6)] :: taps [(1/2,1),(1,2),(3/2,0),(5/2,4),(11/4,2),(3,5),(7/2,1)]),taps [(0,1),(0,5),(1/2,4),(3/4,2),(1,3),(3/2,1),(2,5),(5/2,2),(11/4,4),(3,1),(7/2,3)]],
  [bar (slide 0 0 [(3,2)] :: taps [(1,5),(2,4)]),bar (slide 0 6 [(3,4)] :: taps [(1,1),(2,2)])],
  [taps [(0,1),(0,5),(1/4,3),(1/2,2),(1,5),(5/4,4),(3/2,1),(2,1),(2,5),(5/2,2),(11/4,4),(3,1),(13/4,3),(7/2,5)],
    bar ([flick (5/2) 5,flick (7/2) 1] ++ taps [(0,0),(1/4,2),(1/2,4),(1,6),(5/4,4),(3/2,2),(2,1),(2,3),(3,4),(13/4,3)]),
    taps [(0,1),(0,5),(1/4,3),(1/2,4),(1,1),(5/4,2),(3/2,5),(2,1),(2,5),(5/2,4),(11/4,2),(3,5),(13/4,3),(7/2,1)],
    bar ([flick (5/2) 1,flick (7/2) 5] ++ taps [(0,6),(1/4,4),(1/2,2),(1,0),(5/4,2),(3/2,4),(2,3),(2,5),(3,2),(13/4,3)])],
  [bar [slide 0 1 [(3,0)],slide 0 5 [(3,6)]],[flick 0 1,flick 0 5]]]

/- Switchyard is fast and changes sides often. Its easiest chart teaches the half beat. -/
def yard1 : Chart := make switchyard "Stroll" 3 [
  [taps [(0,2)],taps [(0,4)],taps [(0,3)],[hold 0 3 2]],
  [taps [(0,2),(2,4)],taps [(0,4),(2,2)],[hold 0 1 2],[hold 0 5 2]],
  [taps [(0,1),(0,5),(2,3)],taps [(0,2),(2,3),(3,4)],taps [(0,1),(0,5),(2,3)],taps [(0,3),(1,4),(3/2,2)]],
  [[hold 0 2 3],[hold 0 4 3]],
  [taps [(0,1),(1,2),(2,3)],taps [(0,5),(1,4),(2,3)],taps [(0,2),(1,3),(2,4)],taps [(0,1),(0,5),(2,3)]],
  [taps [(0,1),(0,5),(3/2,3),(2,4)],taps [(0,2),(1,3),(2,4)],taps [(0,1),(0,5),(3/2,3),(2,2)],bar (flick 2 3 :: taps [(0,4),(1,2)])],
  [taps [(0,1),(0,5)],[hold 0 3 2]]]
def yard2 : Chart := make switchyard "March" 6 [
  [taps [(0,2),(2,4)],taps [(0,4),(2,2)],taps [(0,1),(0,5)],[slide 0 2 [(2,3)]]],
  [taps [(0,1),(1,3),(2,5),(3,3)],[slide 0 1 [(2,3)],{beat := 3,lane := 5}],taps [(0,5),(1,3),(2,1),(3,3)],[slide 0 5 [(2,3)],{beat := 3,lane := 1}]],
  [taps [(0,1),(0,5),(1,2),(3/2,4),(3,3)],taps [(0,2),(1,4),(2,2),(3,4)],taps [(0,1),(0,5),(1,4),(3/2,2),(3,3)],bar (flick 3 3 :: taps [(0,1),(1,5),(2,1),(2,5)])],
  [[slide 0 1 [(3,3)]],[slide 0 5 [(3,3)]]],
  [taps [(0,1),(1/2,2),(1,3),(2,5),(3,3)],bar (hold 0 1 2 :: taps [(1,4),(3,3)]),taps [(0,5),(1/2,4),(1,3),(2,1),(3,3)],bar (hold 0 5 2 :: taps [(1,2),(3,3)])],
  [taps [(0,1),(0,5),(1,2),(3/2,4),(2,3),(3,1),(3,5)],bar (flick 3 5 :: taps [(0,2),(1,4),(2,1)]),taps [(0,1),(0,5),(1,4),(3/2,2),(2,3),(3,1),(3,5)],bar (flick 3 1 :: taps [(0,4),(1,2),(2,5)])],
  [bar [hold 0 1 3,hold 0 5 3],[flick 0 3]]]
def yard3 : Chart := make switchyard "Sprint" 15 [
  [taps [(0,2),(1/2,4),(1,2),(2,5),(5/2,3),(3,1)],taps [(0,4),(1/2,2),(1,4),(2,1),(5/2,3),(3,5)]],
  [taps [(0,1),(1/2,4),(1,2),(3/2,5),(2,3),(3,1),(7/2,5)],bar (hold 0 1 2 :: taps [(1/2,4),(1,5),(3/2,4),(5/2,2),(3,4)]),
    taps [(0,5),(1/2,2),(1,4),(3/2,1),(2,3),(3,5),(7/2,1)],bar (hold 0 5 2 :: taps [(1/2,2),(1,1),(3/2,2),(5/2,4),(3,2)])],
  [taps [(0,1),(0,5),(1/2,3),(1,2),(3/2,4),(2,1),(2,5),(3,2),(7/2,4)],bar ([flick (3/2) 5,flick (7/2) 1] ++ taps [(0,2),(1/2,3),(1,4),(2,2),(5/2,4),(3,3)]),
    taps [(0,1),(0,5),(1/2,3),(1,4),(3/2,2),(2,1),(2,5),(3,4),(7/2,2)],bar ([flick (3/2) 1,flick (7/2) 5] ++ taps [(0,4),(1/2,3),(1,2),(2,4),(5/2,2),(3,3)])],
  [bar (slide 0 1 [(3,3)] :: taps [(2,5)]),bar (slide 0 5 [(3,3)] :: taps [(2,1)])],
  [taps [(0,1),(1/2,2),(1,3),(3/2,4),(2,5),(5/2,3),(3,1),(7/2,4)],taps [(0,1),(0,5),(1,2),(1,4),(2,1),(5/2,5),(3,2),(7/2,4)],
    taps [(0,5),(1/2,4),(1,3),(3/2,2),(2,1),(5/2,3),(3,5),(7/2,2)],taps [(0,1),(0,5),(1,2),(1,4),(2,5),(5/2,1),(3,4),(7/2,2)]],
  [taps [(0,1),(0,5),(1/2,3),(1,2),(3/2,4),(2,1),(2,5),(5/2,3),(3,2),(7/2,4)],bar ([slide 0 1 [(1,2),(2,1)],flick (7/2) 3] ++ taps [(1/2,5),(1,4),(3/2,5),(5/2,4),(3,2)]),
    taps [(0,1),(0,5),(1/2,3),(1,4),(3/2,2),(2,1),(2,5),(5/2,3),(3,4),(7/2,2)],bar ([slide 0 5 [(1,4),(2,5)],flick (7/2) 3] ++ taps [(1/2,1),(1,2),(3/2,1),(5/2,2),(3,4)])],
  [bar [slide 0 1 [(3,2)],slide 0 5 [(3,4)]],[flick 0 1,flick 0 5]]]
def yard4 : Chart := make switchyard "Storm" 26 [
  [taps [(0,2),(1/2,4),(1,2),(5/4,4),(3/2,2),(2,5),(5/2,1),(3,4),(13/4,2),(7/2,4)],taps [(0,4),(1/2,2),(1,4),(5/4,2),(3/2,4),(2,1),(5/2,5),(3,2),(13/4,4),(7/2,2)]],
  [taps [(0,1),(1/2,4),(3/4,2),(1,5),(3/2,1),(2,3),(5/2,5),(11/4,2),(3,4),(7/2,1)],bar (hold 0 1 2 :: taps [(1/2,4),(1,5),(3/2,3),(9/4,5),(5/2,2),(3,1),(3,5),(7/2,3)]),
    taps [(0,5),(1/2,2),(3/4,4),(1,1),(3/2,5),(2,3),(5/2,1),(11/4,4),(3,2),(7/2,5)],bar (hold 0 5 2 :: taps [(1/2,2),(1,1),(3/2,3),(9/4,1),(5/2,4),(3,1),(3,5),(7/2,3)])],
  [taps [(0,1),(0,5),(1/2,4),(3/4,2),(1,5),(5/4,1),(3/2,4),(2,1),(2,5),(5/2,3),(11/4,5),(3,1),(13/4,4),(7/2,2)],bar ([flick (3/2) 5,flick (7/2) 1] ++ taps [(0,1),(1/4,4),(1/2,2),(1,3),(2,2),(9/4,4),(5/2,1),(3,5)]),
    taps [(0,1),(0,5),(1/2,2),(3/4,4),(1,1),(5/4,5),(3/2,2),(2,1),(2,5),(5/2,3),(11/4,1),(3,5),(13/4,2),(7/2,4)],bar ([flick (3/2) 1,flick (7/2) 5] ++ taps [(0,5),(1/4,2),(1/2,4),(1,3),(2,4),(9/4,2),(5/2,5),(3,1)])],
  [bar (slide 0 1 [(1,2),(3,0)] :: taps [(1,5),(2,4)]),bar (slide 0 5 [(1,4),(3,6)] :: taps [(1,1),(2,2)])],
  [taps [(0,1),(1/4,4),(1/2,2),(3/4,5),(1,1),(3/2,4),(2,2),(9/4,5),(5/2,3),(3,1),(3,5),(7/2,3)],bar ([slide 0 0 [(2,2)]] ++ taps [(1/2,4),(1,6),(3/2,4),(5/2,5),(11/4,2),(3,4),(7/2,1)]),
    taps [(0,5),(1/4,2),(1/2,4),(3/4,1),(1,5),(3/2,2),(2,4),(9/4,1),(5/2,3),(3,1),(3,5),(7/2,3)],bar ([slide 0 6 [(2,4)]] ++ taps [(1/2,2),(1,0),(3/2,2),(5/2,1),(11/4,4),(3,2),(7/2,5)])],
  [taps [(0,0),(0,6),(1/2,4),(3/4,1),(1,5),(5/4,2),(3/2,4),(2,1),(2,5),(5/2,1),(11/4,5),(3,2),(13/4,4),(7/2,1)],
    bar ([flick (3/2) 6,flick (7/2) 0] ++ taps [(0,1),(1/4,5),(1/2,2),(3/4,4),(1,1),(2,2),(9/4,4),(5/2,1),(11/4,5),(3,2)]),
    taps [(0,0),(0,6),(1/2,2),(3/4,5),(1,1),(5/4,4),(3/2,2),(2,1),(2,5),(5/2,5),(11/4,1),(3,4),(13/4,2),(7/2,5)],
    bar ([flick (3/2) 0,flick (7/2) 6] ++ taps [(0,5),(1/4,1),(1/2,4),(3/4,2),(1,5),(2,4),(9/4,2),(5/2,5),(11/4,1),(3,4)])],
  [bar [slide 0 1 [(3,0)],slide 0 5 [(3,6)]],[flick 0 1,flick 0 5]]]

/- Kilowatt is the last song. Its easiest chart teaches the slide, and its third one teaches the triplet. -/
def watt1 : Chart := make kilowatt "Stroll" 4 [
  [taps [(0,2)],taps [(0,4)],[slide 0 2 [(2,3)]],[slide 0 4 [(2,3)]]],
  [taps [(0,1),(2,3)],taps [(0,5),(2,3)],taps [(0,2),(2,4)],[slide 0 5 [(2,4)]],taps [(0,1),(2,3)],taps [(0,5),(2,3)],taps [(0,4),(2,2)],[slide 0 1 [(2,2)]]],
  [taps [(0,1),(0,5),(2,3)],taps [(0,2),(3/2,3),(3,4)],taps [(0,1),(0,5),(2,3)],bar (flick 2 3 :: taps [(0,4),(1,2)])],
  [[slide 0 1 [(3,3)]],taps [(0,5)],[slide 0 5 [(3,3)]],taps [(0,1)]],
  [taps [(0,1),(1,3),(2,5)],taps [(0,1),(0,5),(3/2,3)],taps [(0,5),(1,3),(2,1)],taps [(0,1),(0,5),(3/2,3)]],
  [taps [(0,1),(0,5),(3/2,3),(2,4)],taps [(0,2),(1,4),(2,2),(3,4)],taps [(0,1),(0,5),(3/2,3),(2,2)],bar (flick 2 3 :: taps [(0,4),(1,2)])],
  [taps [(0,1),(0,5)],[hold 0 3 2]]]
def watt2 : Chart := make kilowatt "March" 8 [
  [taps [(0,2),(1,4),(2,2)],taps [(0,4),(1,2),(2,4)]],
  [taps [(0,1),(1,4),(2,2),(3,5)],bar (hold 0 1 2 :: taps [(1,4),(3,3)]),taps [(0,5),(1,2),(2,4),(3,1)],bar (hold 0 5 2 :: taps [(1,2),(3,3)])],
  [taps [(0,1),(0,5),(1,3),(3/2,4),(3,2)],taps [(0,1),(1,4),(2,2),(3,5)],taps [(0,1),(0,5),(1,3),(3/2,2),(3,4)],bar (flick 3 3 :: taps [(0,5),(1,2),(2,4)])],
  [[slide 0 1 [(2,3)]],[slide 0 5 [(2,3)]]],
  [taps [(0,1),(1/2,3),(1,5),(2,2),(3,4)],taps [(0,1),(0,5),(1,3),(3/2,3),(3,2)],taps [(0,5),(1/2,3),(1,1),(2,4),(3,2)],taps [(0,1),(0,5),(1,3),(3/2,3),(3,4)]],
  [taps [(0,1),(0,5),(1,3),(3/2,4),(2,2),(3,1),(3,5)],bar (flick 3 5 :: taps [(0,2),(1,4),(2,1)]),taps [(0,1),(0,5),(1,3),(3/2,2),(2,4),(3,1),(3,5)],bar (flick 3 1 :: taps [(0,4),(1,2),(2,5)])],
  [bar [hold 0 1 3,hold 0 5 3],[flick 0 3]]]
def watt3 : Chart := make kilowatt "Sprint" 18 [
  [taps [(0,2),(1/2,4),(1,2),(2,4),(3,2)],taps [(0,4),(1/2,2),(1,4),(2,2),(3,4)]],
  [taps [(0,1),(1,4),(3/2,2),(2,5),(3,3),(7/2,1)],bar (hold 0 1 2 :: taps [(1/2,4),(1,5),(3/2,4),(3,2)]),taps [(0,5),(1,2),(3/2,4),(2,1),(3,3),(7/2,5)],bar (hold 0 5 2 :: taps [(1/2,2),(1,1),(3/2,2),(3,4)])],
  [taps [(0,1),(0,5),(1/2,2),(1,4),(3/2,2),(2,1),(2,5),(3,3),(7/2,4)],bar ([flick 1 5,flick 3 1] ++ taps [(0,2),(1/2,4),(3/2,2),(2,4),(5/2,2),(7/2,4)]),
    taps [(0,1),(0,5),(1/2,4),(1,2),(3/2,4),(2,1),(2,5),(3,3),(7/2,2)],bar ([flick 1 1,flick 3 5] ++ taps [(0,4),(1/2,2),(3/2,4),(2,2),(5/2,4),(7/2,2)])],
  [[slide 0 1 [(2,3)],{beat := 3,lane := 5}],[slide 0 5 [(2,3)],{beat := 3,lane := 1}]],
  [taps [(0,1),(0,5),(1,2),(4/3,4),(5/3,2),(2,5),(3,2)],taps [(0,1),(1/2,4),(1,2),(3/2,5),(2,1),(5/2,4),(3,2),(7/2,5)],
    taps [(0,1),(0,5),(1,4),(4/3,2),(5/3,4),(2,1),(3,4)],taps [(0,5),(1/2,2),(1,4),(3/2,1),(2,5),(5/2,2),(3,4),(7/2,1)]],
  [taps [(0,1),(0,5),(1/2,2),(1,4),(3/2,2),(2,1),(2,5),(5/2,4),(3,2),(7/2,4)],bar ([slide 0 1 [(1,2),(2,1)],flick 3 5] ++ taps [(1/2,5),(1,4),(3/2,5),(5/2,2),(7/2,1)]),
    taps [(0,1),(0,5),(1/2,4),(1,2),(3/2,4),(2,1),(2,5),(5/2,2),(3,4),(7/2,2)],bar ([slide 0 5 [(1,4),(2,5)],flick 3 1] ++ taps [(1/2,1),(1,2),(3/2,1),(5/2,4),(7/2,5)])],
  [bar [slide 0 1 [(3,2)],slide 0 5 [(3,4)]],[flick 0 1,flick 0 5]]]
def watt4 : Chart := make kilowatt "Storm" 28 [
  [taps [(0,2),(1/2,4),(1,2),(5/4,4),(3/2,1),(2,5),(5/2,2),(3,4),(7/2,1)],taps [(0,4),(1/2,2),(1,4),(5/4,2),(3/2,5),(2,1),(5/2,4),(3,2),(7/2,5)]],
  [taps [(0,1),(1/2,4),(1,2),(3/2,5),(2,1),(9/4,4),(5/2,2),(3,5),(7/2,1)],bar (hold 0 1 2 :: taps [(1/2,4),(1,5),(3/2,4),(5/2,2),(3,1),(3,5),(7/2,3)]),
    taps [(0,5),(1/2,2),(1,4),(3/2,1),(2,5),(9/4,2),(5/2,4),(3,1),(7/2,5)],bar (hold 0 5 2 :: taps [(1/2,2),(1,1),(3/2,2),(5/2,4),(3,1),(3,5),(7/2,3)])],
  [taps [(0,1),(0,5),(1/2,2),(3/4,4),(1,1),(3/2,5),(2,1),(2,5),(5/2,3),(3,1),(13/4,4),(7/2,2)],bar ([flick 1 5,flick 3 1] ++ taps [(0,1),(1/4,4),(1/2,2),(3/2,2),(2,4),(9/4,2),(5/2,5),(7/2,4)]),
    taps [(0,1),(0,5),(1/2,4),(3/4,2),(1,5),(3/2,1),(2,1),(2,5),(5/2,3),(3,5),(13/4,2),(7/2,4)],bar ([flick 1 1,flick 3 5] ++ taps [(0,5),(1/4,2),(1/2,4),(3/2,4),(2,2),(9/4,4),(5/2,1),(7/2,2)])],
  [bar (slide 0 0 [(3,2)] :: taps [(1,5),(2,4)]),bar (slide 0 6 [(3,4)] :: taps [(1,1),(2,2)])],
  [taps [(0,1),(1/3,4),(2/3,2),(1,5),(4/3,1),(5/3,4),(2,2),(5/2,5),(3,1),(3,5),(7/2,3)],taps [(0,1),(1/4,4),(1/2,2),(3/4,5),(1,1),(3/2,4),(2,2),(9/4,5),(5/2,1),(11/4,4),(3,2),(7/2,5)],
    taps [(0,5),(1/3,2),(2/3,4),(1,1),(4/3,5),(5/3,2),(2,4),(5/2,1),(3,1),(3,5),(7/2,3)],taps [(0,5),(1/4,2),(1/2,4),(3/4,1),(1,5),(3/2,2),(2,4),(9/4,1),(5/2,5),(11/4,2),(3,4),(7/2,1)]],
  [taps [(0,0),(0,6),(1/2,4),(3/4,1),(1,5),(3/2,2),(2,1),(2,5),(5/2,3),(3,1),(13/4,4),(7/2,2)],bar ([flick 1 6,flick 3 0] ++ taps [(0,1),(1/4,5),(1/2,2),(3/2,2),(2,5),(9/4,1),(5/2,4),(7/2,5)]),
    taps [(0,0),(0,6),(1/2,2),(3/4,5),(1,1),(3/2,4),(2,1),(2,5),(5/2,3),(3,5),(13/4,2),(7/2,4)],bar ([flick 1 0,flick 3 6] ++ taps [(0,5),(1/4,1),(1/2,4),(3/2,4),(2,1),(9/4,5),(5/2,2),(7/2,1)])],
  [bar [slide 0 1 [(3,0)],slide 0 5 [(3,6)]],[flick 0 1,flick 0 5]]]

/-! ## Screens and hands. Lengths are tenths of a millimeter. The speeds are assumptions of the designer. -/

def small : LaneChart.Screen := {name := "small phone",first := 175,pitch := 150,fall := 430}
def large : LaneChart.Screen := {name := "large phone",first := 230,pitch := 190,fall := 520}
def tablet : LaneChart.Screen := {name := "tablet",first := 340,pitch := 270,fall := 1150}
/-- Two thumbs on a phone that the hands hold at its short sides. Each thumb reaches 85 millimeters. -/
def thumbs (width : Int) : Hands := {name := "two thumbs",speed := 450,glide := 350,again := 110,flick := 60,cross := 160,apart := 120,fingers := [
  {name := "left thumb",root := (-50,60),low := 0,high := 850},{name := "right thumb",root := (width+50,60),low := width-850,high := width}]}
/-- Two index fingers over a device that lies on a table. -/
def index_ (width : Int) : Hands := {name := "two index fingers",speed := 700,glide := 500,again := 120,flick := 60,cross := 0,apart := 150,fingers := [
  {name := "left index finger",root := (width/4,-900),low := 0,high := width,half := 80},{name := "right index finger",root := (width*3/4,-900),low := 0,high := width,half := 80}]}
def oneHand (width : Int) : Hands := {index_ width with name := "one index finger",fingers := ((index_ width).fingers.drop 1)}
def ways : List (LaneChart.Screen × Hands) := [(small,thumbs 1250),(large,thumbs 1600),(tablet,index_ 2300)]

/-! ## Rules, cards and players -/

def rules : Rules := {windows := [40,65,80],worth := [100,80,50,0],harm := [0,0,20,60],keeps := 2,chain := [(0,100),(50,103),(100,106),(200,110)]}

/-- The cards of one version of the game. The first five cards are a gift for new players, and five cards in a row belong to one band. `own` is the power in percent of a card in a song of its own band. -/
structure Edition where
  cards : List Card
  own : Nat
def bands : List String := ["Rain Ledger","Copper Owls","Velvet Switch","Kilowatt Garden"]
def member (name : String) (stars bonus time : Nat) (heal : Nat := 0) (guard : Bool := false) : Card := {name,power := 1000*(stars+1),skill := {bonus,time,heal,guard}}
/-- The first version of the cards. Four stars have two thirds more power than two stars. -/
def firstCards : List Card := [member "Ona, voice" 2 20 5000,member "Pell, guitar" 2 20 5000,member "Tibor, bass" 2 10 5000 100,member "Wim, drums" 2 20 5000,member "Yuna, keys" 2 15 6000,
  member "Carla, voice" 2 20 5000,member "Dov, guitar" 3 35 5000,member "Enzo, bass" 3 20 5000 200,member "Fenna, drums" 3 30 6000,member "Gus, keys" 4 55 6000,
  member "Hale, voice" 4 60 5500,member "Ivo, guitar" 2 15 6000,member "Juno, bass" 3 0 6000 0 true,member "Kaya, drums" 3 35 5000,member "Lior, keys" 3 20 5000 200,
  member "Maren, voice" 3 35 5000,member "Nils, guitar" 4 45 6000,member "Orla, bass" 2 10 5000 100,member "Pia, drums" 4 60 5500,member "Quin, keys" 3 30 6000]
def firstEdition : Edition := ⟨firstCards,150⟩
/-- The present version keeps the names, the lengths and the healing. A star adds little power, and the bonuses lie nearer together. -/
def edition : Edition := ⟨firstCards.map fun c => {c with power := 5000+200*(c.power/1000-1),skill := {c.skill with bonus := 14+c.skill.bonus/3}},110⟩
def Edition.starters (e : Edition) : List Card := e.cards.take 5
def starters : List Card := edition.starters
def pool : List Card := edition.cards
def bandOf (c : Card) : String := (bands[((firstCards.findIdx? (·.name == c.name)).getD 99)/5]?).getD ""
/-- The card as it counts in a song of this band. -/
def tuned (band : String) (c : Card) (own : Nat := edition.own) : Card := if bandOf c == band then {c with power := c.power*own/100} else c

/-- The first seed of all random checks. No number of the design was chosen with it. -/
def fresh : Nat := 201000000

def newcomer : Player := {name := "newcomer",spread := 34,limit := 60,slip := 300}
def weekOld : Player := {name := "after a week",spread := 28,limit := 110,slip := 120}
def regular : Player := {name := "regular",spread := 22,limit := 170,slip := 60}
def skilled : Player := {name := "skilled",spread := 17,limit := 240,slip := 20}
def master : Player := {name := "master",spread := 13,limit := 320,slip := 5}
def people : List Player := [newcomer,weekOld,regular,skilled,master]

/-- What a simulation reads of a chart: the loads of the notes on one device, and the start of each skill. -/
structure Stage where
  chart : Chart
  loads : Array (Nat × Nat)
  starts : List Nat
  cues : List Nat
  band : String
  deriving Inhabited
def stage? (d : LaneChart.Screen × Hands) (t : Track) (c : Chart) : Option Stage := (plan? d.2 d.1 c.hits).map fun p =>
  ⟨c,(c.loads p).toArray,c.hits.map (·.start),t.cues.map c.song.clock.due,t.band⟩
def songs : List (Track × List Chart) := [(depotDawn,[dawn1,dawn2,dawn3,dawn4]),(copperRain,[rain1,rain2,rain3,rain4]),(switchyard,[yard1,yard2,yard3,yard4]),(kilowatt,[watt1,watt2,watt3,watt4])]
def stagesOn (d : LaneChart.Screen × Hands) : List Stage := (songs.flatMap fun (t,l) => l.filterMap (stage? d t)).mergeSort fun a b => a.chart.level ≤ b.chart.level
def phone : LaneChart.Screen × Hands := (large,thumbs 1600)
def onPhone : List Stage := stagesOn phone
def plays (s : Stage) (p : Player) (team : List Card) (n : Nat) (first : Nat := fresh) (own : Nat := edition.own) : List Result :=
  let team := team.map (tuned s.band · own)
  sweep n fun k => tally rules team s.cues s.starts (rules.grades (p.perform s.loads (.ofSeed (first+k)))) 1
def cleared (l : List Result) : Rat := (l.countP (·.fell.isNone) : Nat)/(l.length : Rat)
def fullCombos (l : List Result) : Rat := (l.countP (·.full) : Nat)/(l.length : Rat)
/-- A player between the newcomer and the master. The strength runs from 0 to 26. -/
def trainee (k : Nat) : Player := {name := s!"trainee {k}",spread := 34-21*k/26,limit := 60+10*k,slip := 300-295*k/26}

/-! ## Checks of charts -/

def charts : List Chart := (songs.flatMap (·.2)).mergeSort fun a b => a.level ≤ b.level
def title (c : Chart) : String := s!"{c.song.name} {c.name}"
def charted (name : String) : List Chart := charts.filter (·.name == name)
/-- Charts without a plan for a pair of hands, with the first note that nobody reaches. -/
def unplayable (d : LaneChart.Screen × Hands) (l : List Chart) : List (String × Option Nat) :=
  l.filterMap fun c => if (plan? d.2 d.1 c.hits).isSome then none else some (title c,stuck? d.2 d.1 c.hits)
/-- An early bar with a slide from one side to the other, and one with a sixteenth right after two notes. -/
def wideSlide : Chart := make depotDawn "draft" 3 [[[slide 0 2 [(3,4)]],[]]]
def rushed : Chart := make switchyard "draft" 20 [[taps [(0,1),(0,5),(1/4,2),(1/2,4)]]]
/-- The strain of the section with the hardest second. -/
def peakStrain (s : Stage) : Nat :=
  let t := (peak s.loads.toList).1
  let row := (s.starts.findIdx? (· = t)).getD 0
  ((s.chart.notes[row]?).bind fun n => s.chart.song.sectionAt? n.beat).elim 0 (·.1.strain)
def resting (s : Stage) : Bool := let l := s.loads.toList; !(calm l (max 20 ((peak l).2/3)) 4).isEmpty

/-- The game shows each note for this many milliseconds. The player chooses one of these times. -/
def sights : List Nat := [1200,900,700,550]
def buried (d : LaneChart.Screen × Hands) (sight need : Nat) (c : Chart) : Nat := ((plan? d.2 d.1 c.hits).map fun p => (p.hidden d.2 d.1 c.hits sight need).length).getD 9999
/-- A draft with thumbs that come from the upper half of the screen. -/
def highThumbs : LaneChart.Screen × Hands := (large,{thumbs 1600 with fingers := (thumbs 1600).fingers.map fun f => {f with root := (f.root.1,330)}})

/-! ## Levels -/

def scale : Scale := ⟨10,7⟩
def entries (st : List Stage) : List Entry := st.map fun s => ⟨title s.chart,s.chart.level,climbOf s.loads.toList⟩
/-- The first guess for the levels, in the order of the songs. -/
def guess : List Nat := [1,5,10,15,2,5,10,17,3,6,12,20,4,7,14,23]
def guessed (st : List Stage) : List Entry := (entries st).map fun e => {e with level := (guess[((songs.flatMap (·.2)).findIdx? fun c => title c == e.name).getD 0]?).getD 0}
/-- The cards that protect the life bar. -/
def healing (l : List Card) : List Card := l.filter fun c => 0 < c.skill.heal || c.skill.guard
/-- A chart that this team clears sometimes but not always, or plays without a break in the combo sometimes but not always. -/
def openGoal (s : Stage) (p : Player) (team : List Card) (n : Nat) : Bool :=
  let l := plays s p team n
  let ok (r : Rat) : Bool := 1/20 ≤ r && r ≤ 19/20
  ok (cleared l) || ok (fullCombos l)
/-- The player has an open goal with the gift cards or with the cards that protect the life bar. -/
def hasGoal (st : List Stage) (p : Player) : Bool := [starters,healing pool].any fun team => st.any (openGoal · p team 200)

/-! ## Devices -/

def rigs : List Rig := [⟨"old phone",60,60,false,45,0⟩,⟨"phone with 90 hertz",90,90,true,30,0⟩,⟨"phone with 120 hertz",120,120,true,20,0⟩,⟨"phone with wireless headphones",60,60,true,190,0⟩]
/-- The game with the sound off. The player follows the picture, which comes one frame late. -/
def muted : Rig := ⟨"sound off",60,60,true,17,0⟩

/-! ## Life -/

/-- Every second note is missed. -/
def halfMissed (s : Stage) : List Nat := s.starts.mapIdx fun i _ => if i % 2 = 0 then 3 else 0
def fallsAlways (l : List Card) (s : Stage) : Bool := (choose 5 l).all fun team => (orders team).all fun o => (tally rules o s.cues s.starts (halfMissed s) 1).fell.isSome
/-- One missed note in the middle of a perfect show. -/
def oneMiss (s : Stage) : Result := tally rules starters s.cues s.starts (s.starts.mapIdx fun i _ => if i = s.starts.length/2 then 3 else 0) 1

/-! ## Teams and score. A harder chart gives more points. -/

def points (c : Chart) : Nat := 10+2*c.level
def base (s : Stage) : Ground := ground rules s.cues s.starts (pool.map (·.skill.time))
def perfect (s : Stage) (team : List Card) (own : Nat := edition.own) : Nat := (base s).mean (points s.chart) (team.map (tuned s.band · own))
def bestFor (s : Stage) (cards : List Card := pool.map (tuned s.band ·)) : List Card × Nat := let g := base s; (bestTeam? (g.mean (points s.chart)) 5 cards).getD ([],0)
/-- The mean score of a player who plays a chart many times. A show that ends early counts with its points. -/
def usual (s : Stage) (p : Player) (team : List Card) (n : Nat) (first : Nat := fresh) (own : Nat := edition.own) : Rat :=
  ((plays s p team n first own).map fun r => (r.score*points s.chart : Nat)).sum/(n : Rat)
/-- The best order of the skills against the worst one, as a factor. -/
def swing (s : Stage) (team : List Card) : Rat :=
  let l := (orders team).map fun o => (tally rules o s.cues s.starts (s.starts.map fun _ => 0) 100).score
  (l.foldl max 0 : Nat)/((l.min?).getD 1 : Rat)
/-- One chart of each song stands for the search of the best team. -/
def marches (st : List Stage) : List Stage := st.filter (·.chart.name == "March")
/-- Cards that belong to the best team in each song. Then the player has no choice. -/
def forced (st : List Stage) (cards : Stage → List Card := fun s => pool.map (tuned s.band ·)) : List String := shared ((marches st).map fun s => (bestFor s (cards s)).1.map (·.name))
/-- The highest mean score of a player over all charts. -/
def record (st : List Stage) (p : Player) (team : Stage → List Card) (first : Nat := fresh) (own : Nat := edition.own) : Rat := (st.map fun s => usual s p (team s) 40 first own).foldl max 0
/-- The four strongest cards and the best partner on the drums. -/
def Edition.bought (e : Edition) : List Card := e.cards.filter fun c => ["Gus, keys","Hale, voice","Nils, guitar","Pia, drums","Kaya, drums"].contains c.name
def bought : List Card := edition.bought
/-- The best team of one version for a song. The cards carry their names back, so `plays` adds the power for the own band only once. -/
def Edition.best (e : Edition) (s : Stage) : List Card := let names := (bestFor s (e.cards.map (tuned s.band · e.own))).1.map (·.name); e.cards.filter fun c => names.contains c.name
/-- The records of all players with four kinds of teams: the gift, four strong cards, the cards that protect the life bar and the best team of each song. -/
def ladder (st : List Stage) (e : Edition := edition) (first : Nat := fresh) : Ladder :=
  .of (people.map fun p => (p.name,p)) [("gift",fun _ => e.starters),("bought",fun _ => e.bought),("healing",fun _ => healing e.cards),("best",e.best)] fun p team => record st p team first e.own

/-- The rank depends on the share of the perfect score of the own team, so strong cards do not buy it. -/
def ranks : List (String × Rat) := [("C",1/2),("B",13/20),("A",4/5),("S",19/20)]
def share (s : Stage) (p : Player) (team : List Card) (n : Nat := 200) (first : Nat := fresh) : Rat := usual s p team n first/(perfect s team : Nat)
def rankOf (x : Rat) : String := ((ranks.filter (·.2 ≤ x)).getLast?.map (·.1)).getD "D"
def ranksIn (st : List Stage) (name : String) (p : Player) (team : List Card) (first : Nat := fresh) : List String := (st.filter (·.chart.name == name)).map fun s => rankOf (share s p team 200 first)

/-! ## Shows with others. Each player chooses an own chart, and the goal counts the share of the own perfect score. -/

def tiers : List Rat := ranks.map (·.2)
def leaving : Absence := .shrink
/-- The rewards of five players, given in percent of the own goal, with the share of the show that each one stayed. -/
def group (a : Absence) (l : List (Nat × Rat)) : Nat := rewards tiers (a.reached 100 (l.map fun (x,t) => ⟨x,t⟩))
def four : List (Nat × Rat) := [(98,1),(97,1),(96,1),(98,1)]

/-! ## Event and card draw. The price of a draw is in gems. Money buys the same gems and no event points. -/

/-- One show takes three minutes with the menus. -/
def showsPerHour : Nat := 20
def eventPoints (reached : Rat) : Nat := 100+30*rewards tiers reached
/-- Event points in an hour for a player who repeats one chart. -/
def income (s : Stage) (p : Player) (first : Nat := fresh) : Nat := showsPerHour*eventPoints (share s p starters 200 first)
def onChart (st : List Stage) (name : String) : Stage := (st.find? fun s => title s.chart == name).getD default
def visitors (st : List Stage) : List Visitor := [
  ⟨"newcomer with half an hour",10,30,income (onChart st "Copper Rain Stroll") newcomer,0⟩,
  ⟨"regular with an hour",10,60,income (onChart st "Depot Dawn Storm") regular,0⟩,
  ⟨"skilled with ninety minutes",10,90,income (onChart st "Kilowatt Sprint") skilled,0⟩]
def prizes : List Prize := [⟨"stickers",1500⟩,⟨"300 gems",5000⟩,⟨"event card",15000⟩,⟨"700 gems",25000⟩,⟨"second copy",35000⟩,⟨"stage light",50000⟩,⟨"title",60000⟩]
/-- The featured card with four stars. The chance is 8 of 1000, and the draw after 79 misses always gives the card. -/
def banner : Banner := ⟨8,1000,79,250⟩
/-- Gems of a player with one hour a day in two months: 300 for each hour and 2500 as a gift at the start. -/
def saver : Visitor := ⟨"one hour a day",60,60,300,2500⟩

/-! ## Story. A chapter opens with the points of the band, and a show gives 30 of them. -/

def reader : Visitor := ⟨"half an hour a day",7,30,30*showsPerHour,0⟩
def chapters : List Prize := [⟨"The last tram",0⟩,⟨"A key for the depot",60⟩,⟨"Rust on the strings",200⟩,⟨"Two bands, one stage",450⟩,⟨"The letter from the city",800⟩,⟨"Power cut",1200⟩,⟨"Parade",1800⟩]
/-- The longest play time in minutes between two chapters. -/
def longestWait (l : List Prize) : Nat := let t := l.map fun c => (reader.need? c.price).getD 9999; ((t.zip t.tail).map fun (a,b) => b-a).foldl max 0

/-! ## Settings, colors and health -/

/-- The version for one finger. Each chart has one. -/
def alone (c : Chart) : Chart := c.single 1 2
def token (name : String) (value : RGB) (means : String) : Menu.Token RGB := ⟨name,value,means⟩
/-- Each kind of note has a color and a shape of its own: a bar, an arrow, a bar with a tail and a bar with a bent tail. -/
def paint : Menu.Style := {colors := [token "stage" ⟨18,16,30⟩ "the ground under the notes",token "tap" ⟨40,95,215⟩ "a tap",token "flick" ⟨255,115,150⟩ "a flick",token "tail" ⟨255,240,150⟩ "a hold or a slide",
  token "glow" ⟨70,66,110⟩ "a lane after a hit"],faces := [],turns := []}
def kinds : List (String × String) := [("tap","flick"),("tap","tail"),("flick","tail"),("stage","tap"),("stage","flick"),("stage","tail")]
/-- The light of one lane after each hit, at 60 ticks a second. The lane shows at most one light in `gap` ticks. -/
def lights (c : Chart) (lane : Nat) (bright : RGB) (gap : Nat) : List (Nat × RGB) :=
  let hits := (c.hits.filter (·.lane = lane)).map fun h => h.start*60/1000
  (0,⟨18,16,30⟩) :: (Menu.Flash.paced gap 0 hits).flatMap fun t => [(t,bright),(t+6,⟨18,16,30⟩)]
/-- The whole screen flashes white with each note in this draft. -/
def strobe (c : Chart) : List (Nat × RGB) := (0,⟨18,16,30⟩) :: (Menu.Flash.paced 7 0 (c.hits.map fun h => h.start*60/1000)).flatMap fun t => [(t,⟨255,255,255⟩),(t+3,⟨18,16,30⟩)]
def flashes (l : List (List (Nat × RGB))) : Nat := (l.map fun x => max (Menu.Flash.general x 60) (Menu.Flash.red x 60)).foldl max 0
def lit (bright : RGB) (gap : Nat) : Nat := flashes (charts.flatMap fun c => (List.range 7).map fun x => lights c x bright gap)
/-- After this many minutes the game proposes a break and pauses the loop of songs. -/
def breakAfter : Nat := 40
/-- Touches of one thumb until the break, if the player repeats the chart with the most notes. -/
def touches : Nat := breakAfter*showsPerHour/60*((charts.map (·.notes.length)).foldl max 0)/2

/-! ## Flow of the first evening and of the first week. The strain and the times without a measure are estimates of the designer. -/

def evening : Flow := {quiet := 180,push := 240,beats := [
  {name := "Depot at night",seconds := 60,role := .story,strain := 0,reward := "five gift cards",story := "Ona has a key for the closed depot, and the old tram still has power.",art := ["dark hall","tram lights","warm-up of a band"]},
  {name := "Tap on the beat",seconds := 40,role := .teach,skill := "tap on the beat",strain := 1,reward := "a sound for each good tap",art := ["one lane","bass drum"]},
  {name := "Depot Dawn",seconds := 110,role := .teach,skill := "hold and flick",strain := 2,reward := "the first rank",art := ["stage in the hall","song at 100 beats"]},
  {name := "First draws",seconds := 60,role := .rest,strain := 0,reward := "ten cards",art := ["ticket machine","paper tickets"]},
  {name := "Copper Rain",seconds := 100,role := .test,skill := "hold and flick",strain := 3,reward := "300 gems",art := ["rain on the roof","song at 125 beats"]},
  {name := "A key for the depot",seconds := 90,role := .story,strain := 0,reward := "a second band",story := "The Copper Owls wait outside and want the hall too.",art := ["wet jackets","talk page"]},
  {name := "Switchyard",seconds := 100,role := .teach,skill := "play the half beat",strain := 4,reward := "a card of the new band",art := ["signals","song at 150 beats"]},
  {name := "Kilowatt",seconds := 100,role := .test,skill := "play the half beat",strain := 5,reward := "300 gems",art := ["big lamps","song at 180 beats"]},
  {name := "Tea on the step",seconds := 40,role := .rest,strain := 0,reward := "a chat with Pell",art := ["steam","quiet radio"]},
  {name := "Show with others",seconds := 110,role := .test,skill := "tap on the beat",strain := 4,reward := "event points",art := ["five names","crowd"]}]}
/-- Each beat of a song with its stage and the players who meet it. The time is the length of the song, and a player who falls tries again. -/
def eveningMeasures (st : List Stage) : List Flow.Measure :=
  let one (beat chart : String) (p : Player) : Flow.Measure :=
    let s := onChart st chart
    let l := plays s p starters 60
    let time := s.chart.song.length.toFloat/1000
    let ok := l.countP (·.fell.isNone)
    {beat,best := some time,usual := if ok = 0 then none else some (time*60/ok.toFloat),trouble := some ((60-ok).toFloat/60),stuck := ok = 0}
  [one "Depot Dawn" "Depot Dawn Stroll" newcomer,one "Copper Rain" "Copper Rain Stroll" newcomer,one "Switchyard" "Switchyard Stroll" newcomer,
    one "Kilowatt" "Kilowatt Stroll" newcomer,one "Show with others" "Depot Dawn Stroll" newcomer]

/-- One beat stands for the play time of one day. -/
def week : Flow := {quiet := 1800,push := 3600,beats := [
  {name := "Day one",seconds := 900,role := .story,strain := 1,reward := "all four songs",story := "Two bands share one hall.",art := ["depot","four stages"]},
  {name := "Day two",seconds := 1800,role := .teach,skill := "two hands at once",strain := 3,reward := "chapter three",art := ["March charts"]},
  {name := "Day three",seconds := 1500,role := .test,skill := "two hands at once",strain := 4,reward := "chapter four and stickers",story := "A letter says that the city sells the depot.",art := ["letter","empty stage"]},
  {name := "Free evening",seconds := 600,role := .rest,strain := 0,reward := "a gift by mail",art := ["mail page"]},
  {name := "Day five",seconds := 1800,role := .teach,skill := "sixteenth notes",strain := 6,reward := "ten draws",art := ["Sprint charts"]},
  {name := "Day six",seconds := 1500,role := .test,skill := "sixteenth notes",strain := 7,reward := "gems and chapter six",story := "The power fails, and the bands play by hand lamps.",art := ["hand lamps","drums without a speaker"]},
  {name := "Parade",seconds := 1800,role := .twist,skill := "two hands at once",strain := 7,reward := "the event card",story := "The last tram drives out with all four bands on its roof.",art := ["parade","fireworks without flashes"]}]}

/-! ## Saved results -/

def marks : List Mark := [⟨"newcomer on Copper Rain March",83/100,8/100⟩,⟨"after a week on Depot Dawn Storm",15/100,8/100⟩,⟨"regular on Copper Rain Storm",90/100,8/100⟩]
def now (st : List Stage) (first : Nat := fresh) : List (String × Rat) := [("newcomer on Copper Rain March",cleared (plays (onChart st "Copper Rain March") newcomer starters 400 first)),
  ("after a week on Depot Dawn Storm",cleared (plays (onChart st "Depot Dawn Storm") weekOld starters 400 first)),("regular on Copper Rain Storm",cleared (plays (onChart st "Copper Rain Storm") regular starters 400 first))]

/-! ## Combined checks. Each one takes the design as an argument, so a draft can run through the same check. -/

def clean (l : List Chart) : Bool := l.all fun c => c.faults 7 [4,3] == []
def onBeat (l : List Chart) : Bool := l.all fun c => 95/100 ≤ c.onAccent
def follows (l : List Chart) : Bool := l.all fun c => c.against (2/3) == []
def loops (l : List Song) : Bool := l.all fun s => s.previewFaults 10000 25000 == []
def climbs (st : List Stage) : Bool := let l := entries st; inverted l == [] && gaps l (7/5) == []
/-- All players between a newcomer and a master, in steps of two. -/
def alwaysNext (st : List Stage) : Bool := (List.range 14).all fun k => hasGoal st (trainee (2*k))
/-- No finger covers a note for more than a quarter of its way. The charts run side by side to save time. -/
def uncovered (l : List Chart) : Bool := (sweep l.length fun k => (l[k]?).all fun c => sights.all fun n => ways.all fun d => buried d n (n*3/4) c = 0).all id
def fair (l : List Rig) : Bool := l.all fun r => 20 ≤ r.calibrate.left 40
def survivesOne (st : List Stage) (r : Rules := rules) : Bool :=
  st.all fun s => (tally r [] [] s.starts (s.starts.mapIdx fun i _ => if i = s.starts.length/2 then 3 else 0)).fell.isNone
/-- A newcomer clears each of the easiest charts at least at this rate. -/
def eased (st : List Stage) (r : Rat) : Bool := (st.filter (·.chart.name == "Stroll")).all fun s => r ≤ cleared (plays s newcomer starters 400)
/-- A player clears at most one of twenty shows on the three hardest charts. -/
def walled (st : List Stage) (p : Player) : Bool := (st.filter fun s => s.chart.name == "Storm" && 20 < s.chart.level).all fun s => cleared (plays s p starters 100) ≤ 1/20
/-- No listed team moves a player past somebody who stands more than one step higher. -/
def oneStep (l : Ladder) : Bool := l.complete && l.overtakes 1 == []
/-- For each player, the best of the listed teams gives at least this much more than the worst one. -/
def useful (l : Ladder) (least : Rat) : Bool := l.complete && l.worth.all fun x => x.2.any (least ≤ ·)
def skilful (l : Ladder) (least : Rat) : Bool := l.split.any (least ≤ ·.skill)
def guests : List Visitor := visitors onPhone
def table : Ladder := ladder onPhone
def firstTable : Ladder := ladder onPhone firstEdition
/-- A draft in which all cards are equal. -/
def equals : Edition := ⟨firstCards.map fun c => {c with power := 5000,skill := {bonus := 20,time := 5000}},100⟩
/-- In how many of 200 shows the game tells this player to move the timing by at least eight milliseconds, and in how many it gives any hint. -/
def hints (s : Stage) (p : Player) : Nat × Nat :=
  let l := (List.range 200).filterMap fun k => advice ((p.perform s.loads (.ofSeed (fresh+k))).filterMap id)
  (l.countP (8 ≤ ·),l.length)
def late : Player := {weekOld with lean := 15}
def told (s : Stage) (late steady : Player) : Bool := 180 ≤ (hints s late).1 && (hints s steady).2 ≤ 20
def sameRanks (st : List Stage) (team : List Card) : Bool :=
  ["Stroll","March"].all fun n => ranksIn st n regular starters == ranksIn st n regular team
def steady (st : List Stage) (team : List Card) : Bool := st.all fun s => swing s (team.map (tuned s.band ·)) ≤ 21/20
def noIdleHour (l : List Prize) : Bool := l.all fun c => reader.reaches c.price
def readable (s : Menu.Style) : Bool := s.confused kinds 20 == []

def brief : List (Brief Nat) := [
  ⟨1,"Charts",[``songs,``charts],[
    .sample "The check of the data finds no fault in the 16 charts" (charts.length == 16 && clean charts),
    .review "Play each chart with its song. Note each note that feels wrong."]⟩,
  ⟨2,"Notes and music",[``tracks,``music],[
    .sample "At least 95 percent of the notes in the two easier rows lie on an accent" (onBeat (charted "Stroll" ++ charted "March")),
    .sample "No section with more strain has less than two thirds of the notes of a calmer one" (follows charts),
    .sample "Each chart has a rest of four seconds with a third of its greatest load" (onPhone.all resting),
    .review "Ask a musician whether the stated accents and strains fit the songs."]⟩,
  ⟨3,"Song preview",[``music],[
    .sample "Each preview is a whole number of bars and samples and takes 10 to 25 seconds" (loops music),
    .review "Listen to the seam of each loop with headphones."]⟩,
  ⟨4,"Fingers on the screen",[``thumbs,``index_,``plan?_least,``stuck?_sound],[
    .sample "Two thumbs can play all charts on both phones, and two index fingers on the tablet" (ways.all fun d => unplayable d charts == []),
    .sample "This check finds the slide from side to side on the large phone and the sixteenth after two notes"
      (unplayable phone [wideSlide,rushed] == [("Depot Dawn draft",some 0),("Switchyard draft",some 2)]),
    .sample "Thumbs reach no chart on the tablet, so the game proposes index fingers there" ((unplayable (tablet,thumbs 2300) charts).length == 16),
    .review "Measure the reach and the speed of ten players on the three devices."]⟩,
  ⟨5,"Hardest second",[``peakStrain,``phone],[
    .sample "The hardest second of each chart lies in a section with a strain of at least six" (onPhone.all (6 ≤ peakStrain ·)),
    .sample "No second has more than ten notes" (charts.all fun c => (peak (c.hits.map fun n => (n.start,1))).2 ≤ 10)]⟩,
  ⟨6,"Notes under a hand",[``buried,``sights],[
    .sample "On all three devices each note stays visible for three quarters of its way at each note speed" (uncovered charts),
    .sample "This check finds notes under thumbs that come from the upper half" (charts.any fun c => 0 < buried highThumbs 900 675 c),
    .review "Film the hands of players from above and count hidden notes."]⟩,
  ⟨7,"Levels",[``scale,``entries],[
    .sample "Each shown level lies at most one level away from the model" (scale.mislabeled (entries onPhone) == []),
    .sample "A chart with a higher level is never easier, and no step is larger than two fifths" (climbs onPhone),
    .sample "This check finds six wrong orders in the first guess of the levels" ((inverted (guessed onPhone)).length == 6),
    .review "Compare the order with the clear rates of real players through `Lab.agree`."]⟩,
  ⟨8,"Lessons in order",[``charts],[
    .sample "Each new pattern appears at least four beats away from any other new one" (tangled charts == []),
    .review "Watch a new player at each first appearance."]⟩,
  ⟨9,"Learning curve",[``trainee,``newcomer],[
    .sample "Each of 14 players from newcomer to master has a chart with an open result with gift cards or healing cards" (alwaysNext onPhone),
    .sample "A newcomer clears each Stroll chart in at least 97 of 100 shows" (eased onPhone (97/100)),
    .sample "A player after a week does not clear the three hardest charts" (walled onPhone weekOld),
    .review "Replace the numbers of the simulated players with records of touches."]⟩,
  ⟨10,"Judgment and devices",[``rigs,``contested_nil,``Rig.left_sound],[
    .sample "After calibration each device leaves at least 20 of the 40 milliseconds of the best window" (fair rigs),
    .sample "Wireless headphones without calibration leave nothing" (rigs.any fun r => r.left 40 < 0),
    .sample "No two notes claim the same touch" (charts.all fun c => contested 80 0 c.hits == []),
    .sample "Windows of 110 milliseconds make notes claim the same touch" (charts.any fun c => contested 110 0 c.hits != []),
    .sample "A player who is 15 milliseconds late gets a hint in at least 180 of 200 shows, and a player without a lean in at most 20" (told (onChart onPhone "Depot Dawn March") late weekOld),
    .review "Measure the delay of the sound on real devices."]⟩,
  ⟨11,"Life bar",[``rules,``fallsAlways],[
    .sample "One missed note ends no show" (survivesOne onPhone),
    .sample "A player who misses each second note falls with all healing cards in each order" (onPhone.all (fallsAlways (healing pool)))]⟩,
  ⟨12,"Teams and skills",[``starters,``bestFor,``bestTeam?_most],[
    .sample "No card belongs to the best team in every song" ((forced onPhone).isEmpty),
    .sample "This check finds five forced cards without the bonus for the own band" ((forced onPhone (fun _ => pool)).length == 5),
    .sample "The order of the skills moves a perfect score by at most five percent" (steady onPhone starters && steady onPhone bought),
    .review "Ask players why they chose their team."]⟩,
  ⟨13,"Skill of the player against cards",[``people,``ladder,``edition,``firstEdition,``Ladder.overtakes_nil],[
    .sample "No listed team moves a player past somebody more than one step higher" (oneStep table),
    .sample "This check finds players who pass somebody two steps higher with the first version of the cards" (firstTable.overtakes 1 != []),
    .sample "For each player the best listed team gives at least a twentieth more than the worst one" (useful table (21/20)),
    .sample "The player explains at least nine tenths of the spread between the records" (skilful table (9/10)),
    .review "Compare the records of real players with their cards."]⟩,
  ⟨14,"Score ranks",[``ranks,``ranksIn],[
    .sample "A newcomer reaches rank A in each Stroll chart with gift cards" (ranksIn onPhone "Stroll" newcomer starters == ["A","A","A","A"]),
    .sample "Bought cards do not change the rank of a regular player in the two easier rows" (sameRanks onPhone bought)]⟩,
  ⟨15,"Shows with others",[``leaving,``group],[
    .sample "One player with half of the goal costs a group at most two rewards" (group leaving four ≤ group leaving ((50,1) :: four) + 2),
    .sample "A player who leaves costs the others nothing" (group leaving ((20,1/5) :: four) = group leaving four),
    .review "Test a show of five with a player who loses the connection."]⟩,
  ⟨16,"Event rewards",[``prizes,``visitors],[
    .sample "A listed player without payment reaches each event reward in ten days" (paywalled guests prizes == []),
    .sample "Half an hour a day brings the event card" ((guests.head?).any (·.reaches 15000)),
    .review "Compare the shows in an hour with real sessions."]⟩,
  ⟨17,"Card draw",[``banner,``saver,``Banner.worst_sure],[
    .sample "The chance table is sound, and the worst price is 20000 gems" (!banner.broken && banner.worst == 20000),
    .sample "One hour a day for two months pays the worst price" (saver.reaches banner.worst),
    .sample "The gift and one event give a chance of at least 15 percent" (15/100 ≤ banner.chance 5500),
    .review "Show the exact chance and the count to the sure draw to players before the first payment."]⟩,
  ⟨18,"Story",[``chapters,``reader],[
    .sample "Half an hour a day opens all chapters in a week" (noIdleHour chapters),
    .sample "No chapter waits for more than an hour of play" (longestWait chapters ≤ 60)]⟩,
  ⟨19,"Note speed and other settings",[``paint,``alone,``muted],[
    .sample "All charts also work with swapped hands" (charts.all fun c => (plan? phone.2 phone.1 (c.mirror 7).hits).isSome),
    .sample "One finger can play the simple version of each chart" (charts.all fun c => (alone c).faults 7 [4,3] == [] && (plan? (oneHand 1600) large (alone c).hits).isSome),
    .sample "The kinds of notes differ in five kinds of color vision" (readable paint),
    .sample "Without sound the picture alone leaves at least 20 milliseconds of the best window" (20 ≤ muted.calibrate.left 40),
    .review "Test the game with players who play with one hand, without sound or with a color vision deficiency."]⟩,
  ⟨20,"Flashes",[``lit,``strobe],[
    .sample "No lane flashes more than three times in a second" (lit ⟨70,66,110⟩ 20 ≤ 3 && lit ⟨200,200,255⟩ 20 ≤ 3),
    .sample "This check finds a draft with a white flash for each note" (3 < flashes (charts.map strobe)),
    .review "Run the finished video through a test tool for photosensitivity."]⟩,
  ⟨21,"Breaks",[``breakAfter,``touches],[
    .sample "A thumb touches the screen at most 4000 times until the break" (touches ≤ 4000),
    .sample "The skilled visitor needs at most 90 minutes a day for the whole event"
      ((guests.getLast?).any fun v => v.minutes ≤ 90 && prizes.all fun p => v.reaches p.price),
    .review "Ask players about pain in the hands after a week."]⟩,
  ⟨22,"First evening",[``evening],[
    .sample "Each beat of the evening has a time, a role and a strain" evening.complete,
    .sample "The simulation contradicts no song of the evening" ((evening.clashes (eveningMeasures onPhone)).filter (· != .unmeasured "Tap on the beat") == []),
    .review "Watch one new player for the whole evening."]⟩,
  ⟨23,"First week",[``week],[
    .sample "Each day has a time, a role and a strain" week.complete,
    .review "Ask ten players on day seven what they want to do next."]⟩,
  ⟨24,"Saved results",[``marks,``now],[
    .sample "No saved result moved since the last review" (moved marks (now onPhone) == [])]⟩]

/-! ## Aims. No person has played this game yet, so no aim is confirmed. -/

def version : String := Brief.version (charts,(rules,edition.cards,edition.own),people,(prizes,banner))
def fit : Brief.Basis := .fitted "The limit was set after the calculation showed the value."
def wish : Brief.Basis := .assumed "A choice of the designer. No play test supports it yet."
def must (n : Lean.Name) (why : String) : Brief.Basis := .derived [n] why
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Trusts that each missed note is an own mistake.",[.limit "The check of the data finds no fault in the 16 charts" (must ``Chart.faults "Such a note cannot be played or drawn.")],["No song has a recording yet."]⟩,
  ⟨2,"Feels that the fingers play the music.",[.limit "At least 95 percent of the notes in the two easier rows lie on an accent" wish,
    .limit "No section with more strain has less than two thirds of the notes of a calmer one" fit,.limit "Each chart has a rest of four seconds with a third of its greatest load" fit],
    ["The accents and the strain are statements of the designer. No check hears the song."]⟩,
  ⟨3,"Hears the best part of a song in the menu without a gap.",[.limit "Each preview is a whole number of bars and samples and takes 10 to 25 seconds" wish],["No check hears a tail of reverb at the seam."]⟩,
  ⟨4,"Can play each chart with the own hands.",[.limit "Two thumbs can play all charts on both phones, and two index fingers on the tablet" (must ``plan?_least "A plan names a finger for each note."),
    .limit "This check finds the slide from side to side on the large phone and the sixteenth after two notes" fit,
    .limit "Thumbs reach no chart on the tablet, so the game proposes index fingers there" fit],["The reach and the speed of the fingers are assumptions, and hands differ."]⟩,
  ⟨5,"Remembers the chorus as the hardest place.",[.limit "The hardest second of each chart lies in a section with a strain of at least six" wish,.limit "No second has more than ten notes" fit],[]⟩,
  ⟨6,"Sees each note in time.",[.limit "On all three devices each note stays visible for three quarters of its way at each note speed" wish,.limit "This check finds notes under thumbs that come from the upper half" fit],
    ["The model knows no palm, and the lanes have no perspective."]⟩,
  ⟨7,"Finds a chart of the right strength by its number.",[.limit "Each shown level lies at most one level away from the model" fit,.limit "A chart with a higher level is never easier, and no step is larger than two fifths" fit,
    .limit "This check finds six wrong orders in the first guess of the levels" fit],["No real clear rate supports the difficulty model."]⟩,
  ⟨8,"Meets one new thing at a time.",[.limit "Each new pattern appears at least four beats away from any other new one" wish],["The order assumes that players climb by level. A player can open any chart."]⟩,
  ⟨9,"Always sees a next goal within reach.",[.limit "Each of 14 players from newcomer to master has a chart with an open result with gift cards or healing cards" wish,.limit "A newcomer clears each Stroll chart in at least 97 of 100 shows" fit,
    .limit "A player after a week does not clear the three hardest charts" fit],
    ["The simulated players clear a chart almost always or almost never. Real results spread wider.","Held notes are easier in the simulation than in play, because it ignores their end. Charts with many of them have too high a clear rate.","With gift cards alone, a player with a strength of about 90 clears level 11 almost always and level 13 almost never. The healing cards close this step, but the gift holds only one of them.","Above a strength of 220 only a full combo is an open goal, so a master needs harder charts."]⟩,
  ⟨10,"Gets the same judgment on each device.",[.limit "After calibration each device leaves at least 20 of the 40 milliseconds of the best window" wish,.limit "Wireless headphones without calibration leave nothing" fit,
    .limit "No two notes claim the same touch" (must ``contested_nil "Then a touch belongs to one note."),.limit "Windows of 110 milliseconds make notes claim the same touch" fit,
    .limit "A player who is 15 milliseconds late gets a hint in at least 180 of 200 shows, and a player without a lean in at most 20" wish],["The delays of the devices are assumptions.","A few players without a lean get a hint too.","The simulation does not judge the end of a held note, so held notes are easier in the simulation than in play."]⟩,
  ⟨11,"Fears a bad stretch and forgets a single mistake.",[.limit "One missed note ends no show" wish,.limit "A player who misses each second note falls with all healing cards in each order" wish],[]⟩,
  ⟨12,"Builds another team for another band.",[.limit "No card belongs to the best team in every song" fit,.limit "This check finds five forced cards without the bonus for the own band" fit,
    .limit "The order of the skills moves a perfect score by at most five percent" wish],["The search covers one chart of each song and perfect play."]⟩,
  ⟨13,"Knows that practice beats payment.",[.limit "No listed team moves a player past somebody more than one step higher" wish,.limit "This check finds players who pass somebody two steps higher with the first version of the cards" fit,
    .limit "For each player the best listed team gives at least a twentieth more than the worst one" wish,.limit "The player explains at least nine tenths of the spread between the records" wish],
    ["The promise allows one step. A skilled player with bought cards passes a master with gift cards.","The table covers five players and four kinds of teams, not every team. The best team is the best one for perfect play.",
     "The share of the player depends on the listed players. Players of nearly equal skill differ more by their cards."]⟩,
  ⟨14,"Reaches a good rank on the first evening.",[.limit "A newcomer reaches rank A in each Stroll chart with gift cards" fit,.limit "Bought cards do not change the rank of a regular player in the two easier rows" wish],["The border of rank A moved from 85 to 80 percent, because a newcomer on the hardest Stroll chart reaches about 86 percent."]⟩,
  ⟨15,"Is glad about each stranger in a show.",[.limit "One player with half of the goal costs a group at most two rewards" fit,.limit "A player who leaves costs the others nothing" wish],["A player who stays and does not play still costs rewards."]⟩,
  ⟨16,"Plans an event without a payment.",[.limit "A listed player without payment reaches each event reward in ten days" wish,.limit "Half an hour a day brings the event card" wish],["Only the player with ninety minutes a day reaches the last two rewards."]⟩,
  ⟨17,"Knows the price of a wanted card before the first draw.",[.limit "The chance table is sound, and the worst price is 20000 gems" (must ``Banner.worst_sure "The card is certain at this price."),
    .limit "One hour a day for two months pays the worst price" wish,.limit "The gift and one event give a chance of at least 15 percent" fit],["The law on paid draws differs between countries. No check covers it."]⟩,
  ⟨18,"Reads a new chapter after most evenings.",[.limit "Half an hour a day opens all chapters in a week" wish,.limit "No chapter waits for more than an hour of play" wish],[]⟩,
  ⟨19,"Plays with the own eyes, ears and hands.",[.limit "All charts also work with swapped hands" wish,.limit "One finger can play the simple version of each chart" wish,
    .limit "The kinds of notes differ in five kinds of color vision" wish,.limit "Without sound the picture alone leaves at least 20 milliseconds of the best window" wish],["The version for one finger is made by a rule. Nobody checked its music."]⟩,
  ⟨20,"Plays without a health risk from light.",[.limit "No lane flashes more than three times in a second" (must ``lit "The limit is the general flash threshold of WCAG 2.1."),.limit "This check finds a draft with a white flash for each note" fit],
    ["The check adds no flashes of several lanes together."]⟩,
  ⟨21,"Stops before the hands hurt.",[.limit "A thumb touches the screen at most 4000 times until the break" fit,.limit "The skilled visitor needs at most 90 minutes a day for the whole event" fit],["No medical source supports the limit for touches."]⟩,
  ⟨22,"Ends the first evening with a show and a wish for another one.",[.limit "Each beat of the evening has a time, a role and a strain" (must ``evening "The flow needs these entries."),
    .limit "The simulation contradicts no song of the evening" wish],evening.gaps ++ (evening.clashes (eveningMeasures onPhone)).map (·.describe)⟩,
  ⟨23,"Has learned three skills after a week and wants to stay.",[.limit "Each day has a time, a role and a strain" (must ``week "The flow needs these entries.")],"No simulation covers a day of play." :: week.gaps⟩,
  ⟨24,"Finds the game as it was after a repair.",[.limit "No saved result moved since the last review" fit],[]⟩]

/-- A stage with all loads made three times as large. -/
def heavy (s : Stage) : Stage := {s with loads := s.loads.map fun (t,x) => (t,3*x)}
/-- Only the four easiest charts. -/
def fewer (st : List Stage) : List Stage := st.take 4
/-- A life bar with cards that heal too much. -/
def nurses : List Card := (List.range 3).map (fun k => member s!"nurse {k}" 2 0 9000 1000 true) ++ [member "nurse x" 3 0 9000 1000 true,member "nurse y" 3 0 9000 1000 true]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 24) rows
  guardBriefSamples rows ``brief (broken := (([
      ("The check of the data finds no fault in the 16 charts",clean [{dawn1 with notes := dawn1.notes ++ [{beat := 152,lane := 7}]}]),
      ("At least 95 percent of the notes in the two easier rows lie on an accent",onBeat (charted "Sprint")),
      ("No section with more strain has less than two thirds of the notes of a calmer one",
        follows [{dawn2 with song := {dawn2.song with sections := dawn2.song.sections.map fun x => {x with strain := 10-x.strain}}}]),
      ("Each chart has a rest of four seconds with a third of its greatest load",
        (onPhone.map fun s => {s with loads := ((List.range 60).map fun k => (k*500,20)).toArray}).all resting),
      ("Each preview is a whole number of bars and samples and takes 10 to 25 seconds",loops [{copperRain.song with bpm := 126}]),
      ("Two thumbs can play all charts on both phones, and two index fingers on the tablet",unplayable phone (rushed :: charted "Stroll") == []),
      ("This check finds the slide from side to side on the large phone and the sixteenth after two notes",(unplayable phone [dawn1,yard1]).length == 2),
      ("Thumbs reach no chart on the tablet, so the game proposes index fingers there",(unplayable (large,thumbs 1600) charts).length == 16),
      ("The hardest second of each chart lies in a section with a strain of at least six",
        ((fewer onPhone).map fun s => {s with loads := s.loads.mapIdx fun i (t,x) => (t,if i < 4 then 90 else x)}).all (6 ≤ peakStrain ·)),
      ("No second has more than ten notes",[watt4].all fun c => (peak (c.hits.map fun n => (n.start*3/4,1))).2 ≤ 10),
      ("On all three devices each note stays visible for three quarters of its way at each note speed",charts.all fun c => buried highThumbs 900 675 c = 0),
      ("This check finds notes under thumbs that come from the upper half",charts.any fun c => 0 < buried phone 900 675 c),
      ("Each shown level lies at most one level away from the model",scale.mislabeled (guessed onPhone) == []),
      ("A chart with a higher level is never easier, and no step is larger than two fifths",climbs (onPhone.filter (·.chart.level ≠ 8))),
      ("This check finds six wrong orders in the first guess of the levels",(inverted (entries onPhone)).length == 6),
      ("Each new pattern appears at least four beats away from any other new one",tangled charts.reverse == []),
      ("Each of 14 players from newcomer to master has a chart with an open result with gift cards or healing cards",alwaysNext (onPhone.filter (15 < ·.chart.level))),
      ("A newcomer clears each Stroll chart in at least 97 of 100 shows",eased (onPhone.map heavy) (97/100)),
      ("A player after a week does not clear the three hardest charts",walled onPhone skilled),
      ("After calibration each device leaves at least 20 of the 40 milliseconds of the best window",fair [⟨"slow",30,30,false,0,0⟩]),
      ("Wireless headphones without calibration leave nothing",(rigs.map (·.calibrate)).any fun r => r.left 40 < 0),
      ("No two notes claim the same touch",charts.all fun c => contested 80 1 c.hits == []),
      ("Windows of 110 milliseconds make notes claim the same touch",(charted "Stroll").any fun c => contested 110 0 c.hits != []),
      ("A player who is 15 milliseconds late gets a hint in at least 180 of 200 shows, and a player without a lean in at most 20",told (onChart onPhone "Depot Dawn March") weekOld weekOld),
      ("One missed note ends no show",survivesOne onPhone {rules with harm := [0,0,100,1000]}),
      ("A player who misses each second note falls with all healing cards in each order",onPhone.all (fallsAlways nurses)) ] : List (String × Bool)) ++ ([
      ("No card belongs to the best team in every song",(forced onPhone (fun _ => pool)).isEmpty),
      ("This check finds five forced cards without the bonus for the own band",(forced onPhone).length == 5),
      ("The order of the skills moves a perfect score by at most five percent",
        steady (fewer onPhone) [member "a" 2 300 9000,member "b" 2 0 1000,member "c" 2 0 1000,member "d" 2 0 1000,member "e" 2 0 1000]),
      ("No listed team moves a player past somebody more than one step higher",oneStep firstTable),
      ("This check finds players who pass somebody two steps higher with the first version of the cards",table.overtakes 1 != []),
      ("For each player the best listed team gives at least a twentieth more than the worst one",useful (ladder (fewer onPhone) equals) (21/20)),
      ("The player explains at least nine tenths of the spread between the records",skilful firstTable (9/10)),
      ("A newcomer reaches rank A in each Stroll chart with gift cards",ranksIn onPhone "March" newcomer starters == ["A","A","A","A"]),
      ("Bought cards do not change the rank of a regular player in the two easier rows",
        (onPhone.filter (·.chart.name == "Stroll")).all fun s => usual s regular bought 60 ≤ usual s regular starters 60),
      ("One player with half of the goal costs a group at most two rewards",group leaving four ≤ group leaving ((0,1) :: (0,1) :: four) + 2),
      ("A player who leaves costs the others nothing",group .keep ((20,1/5) :: four) = group .keep four),
      ("A listed player without payment reaches each event reward in ten days",paywalled guests (⟨"money only",90000⟩ :: prizes) == []),
      ("Half an hour a day brings the event card",((visitors (onPhone.map heavy)).head?).any (·.reaches 15000)),
      ("One hour a day for two months pays the worst price",{saver with days := 30}.reaches banner.worst),
      ("The gift and one event give a chance of at least 15 percent",15/100 ≤ ({banner with wins := 4} : Banner).chance 5500),
      ("All charts also work with swapped hands",[wideSlide].all fun c => (plan? phone.2 phone.1 (c.mirror 7).hits).isSome),
      ("One finger can play the simple version of each chart",charts.all fun c => (plan? (oneHand 1600) large c.hits).isSome),
      ("No lane flashes more than three times in a second",lit ⟨200,200,255⟩ 1 ≤ 3),
      ("This check finds a draft with a white flash for each note",3 < lit ⟨200,200,255⟩ 20),
      ("A thumb touches the screen at most 4000 times until the break",2*touches ≤ 4000),
      ("The skilled visitor needs at most 90 minutes a day for the whole event",
        ((visitors (onPhone.map heavy)).getLast?).any fun v => v.minutes ≤ 90 && prizes.all fun p => v.reaches p.price),
      ("The simulation contradicts no song of the evening",(evening.clashes (eveningMeasures (onPhone.map heavy))).filter (· != .unmeasured "Tap on the beat") == []),
      ("No saved result moved since the last review",moved marks (now (onPhone.map heavy)) == [])] : List (String × Bool)) : List (String × Bool)))
    (tools := [``fresh])
  guardBriefMap rows (Brief.RhythmTopic.lanes ++ Brief.RhythmTopic.cards ++ Brief.RhythmTopic.groups ++ Brief.MapTopic.direction) [("Charts",[1]),("Notes and music",[2]),("Song preview",[3]),
    ("Fingers on the screen",[4]),("Hardest second",[5]),("Notes under a hand",[6]),("Levels",[7]),("Lessons in order",[8]),("Learning curve",[9]),("Judgment and devices",[10]),("Life bar",[11]),
    ("Note speed and other settings",[19]),("Flashes",[20]),("Teams and skills",[12]),("Skill of the player against cards",[13]),("Score ranks",[14]),("Card draw",[17]),("Event rewards",[16]),
    ("Shows with others",[15]),("Flow of play",[22,23])]
  guardBriefFlow aims 22 evening (eveningMeasures onPhone)
  guardBriefFlow aims 23 week
  guardBriefAims rows aims version (admitted := List.range' 1 24)
end GamelibTest.TramlightParade
