import VersoManual
import Gamelib.World
import Gamelib.World.Show.Caption
import Gamelib.World.Show.Cue
import Gamelib.World.Show.Figure
import Gamelib.World.Show.Input
import Gamelib.World.Show.Number
import Gamelib.World.Show.Screen
import Gamelib.World.Show.Text

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Add controls, sounds and screens" =>
%%%
tag := "world-show"
%%%

Controls give orders, and everything that a player sees or hears is a view of the world. The rules of the game do not know the views. So you can play the same game with a pad, a mouse or a headset. Put the blocks of this chapter into one file.

# Read the controls
%%%
tag := "show-input"
%%%

{name Gamelib.World.Show.Scheme}`Scheme` binds the controls of a device to verbs. {name Gamelib.World.Show.input}`input` is the rule that gives the orders. Test it with {name Gamelib.World.Show.recorded}`recorded` presses.

Import `Gamelib.World`, `Gamelib.World.Show.Caption`, `Gamelib.World.Show.Cue`, `Gamelib.World.Show.Figure`, `Gamelib.World.Show.Input`, `Gamelib.World.Show.Number`, `Gamelib.World.Show.Screen`, `Gamelib.World.Show.Text`.

```lean
namespace Signs
open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Show
open Gamelib.World.Rules.Fight (Attack)
open Blockout (Vec)

def person (name side : String) (at_ : Vec) (facts : List (String × String) := []) : Thing where
  name
  side
  facts
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4, grip := 0}]
  frame := {at_}
  stats := [("walk",5),("jump",5),("sight",20)]
  meters := [("health",⟨100,100,0⟩)]
def floor : Thing where
  name := "floor"
  frame := {at_ := ⟨0,0,-0.5⟩}
  parts := #[{shape := .box ⟨60,60,1⟩}]

def pad : Scheme where
  name := "pad"
  devices := ["pad"]
  bindings := [
    {control := "left", verb := "go", on := .stick, aim := .stick},
    {control := "a", verb := "jump", early := 0.3},
    {control := "b", verb := "map", on := .hold 0.5}]
def press (control : String) (time : Float) (down : Bool := true) : Show.Input := {
  time, player := 0, device := "pad", control, down}
def yard : World := {things := #[person "ann" "red" ⟨0,0,1.1⟩ [("player","0")], floor]}
def typed (l : List Show.Input) : Array World := reel (walk ++ input [pad] (recorded l.toArray)) yard 90
def jumps (second : Float) : Nat := ((happened (typed [press "a" 0.5, press "a" 0.6 false,
  press "a" second, press "a" (second+0.05) false])).filter (·.2.kind == "jump")).size

-- A press a little before the landing still counts. A much earlier one does not.
#guard jumps 1.4 == 2 && jumps 1.1 == 1
-- The pad has no control for a punch.
#guard missing [pad] ["go","jump","punch"] == [("pad","punch")]
```

# Give each event a sound or an effect
%%%
tag := "show-cues"
%%%

{name Gamelib.World.Show.Row}`Row` connects an event, a state or a threat with a sound, an effect or a caption. {name Gamelib.World.Show.cues}`cues` plays the table. Ask which events have no sign and which hits come without a warning.

Continue in the same file.

```lean
def punch : Attack := {verb := "punch", amount := 10, reach := 1, windup := 0.3}
def blows : Rule Unit := .of "blows" fun w =>
  if w.steps == 20 || w.steps == 60 then #[.order {who := 0, verb := "punch"}] else #[]
def fight : Array World := reel (walk ++ strikes [punch] ++ mortal ++ blows) {things := #[
  person "ann" "red" ⟨0,0,1.1⟩, person "bo" "blue" ⟨1.5,0,1.1⟩, floor]} 120
def table : List Row := [
  {on := .event "swing", channel := "sound", asset := "whoosh", priority := 2},
  {on := .event "hit", channel := "sound", asset := "thud", spot := .whom}]
def shown := (cues table [("sound",2)]).over fight

#guard ((shown.flatMap (·.begins)).map (·.asset)) == #["whoosh","thud","whoosh","thud"]
-- The whoosh warns a quarter of a second before the hit, but not 0.4 seconds.
#guard unwarned fight shown 0.25 == [] && (unwarned fight shown 0.4).length == 2
#guard ((uncued (table.take 1) fight).map (·.1)).contains "hit"
```

# Move the figures
%%%
tag := "show-figures"
%%%

{name Gamelib.World.Show.Clip}`Clip` tells when an animation plays. {name Gamelib.World.Show.figures}`figures` chooses and mixes the clips. {name Gamelib.World.Show.slides}`slides` finds feet that slide over the ground, and {name Gamelib.World.Show.misses}`misses` finds blows that look too early or too late.

Continue in the same file.

```lean
def clips (stride : Float) : List Clip := [
  {name := "run", on := .speed 0.5, stride}, {name := "stand", on := .stands}]
def running : Array World := reel
  (walk ++ Rule.of "ahead" fun _ => #[.order {who := 0, verb := "go", aim := ⟨1,0,0⟩}]) yard 60
def sliding (stride : Float) : Nat :=
  (slides (clips stride) running ((figures (clips stride)).over running)).length
#guard sliding 4 == 0 && sliding 1 == 1
```

# Write texts in several languages
%%%
tag := "show-texts"
%%%

{name Gamelib.World.Show.Texts}`Texts` holds the texts of all languages with slots for values. {name Gamelib.World.Show.Form}`Form` writes numbers. {name Gamelib.World.Show.Reader}`Reader` tells how long a caption must stand.

Continue in the same file.

```lean
def texts : Texts := .read [
  ("en",[("offer","{name} sells {count} {good}."),("end","The end")]),
  ("fr",[("offer","{name} vend {count} {good}.")])]
#guard texts.say "en" "offer" [("name","Cy"),("good","maps")] (some 2) == "Cy sells 2 maps."
-- The French table has no text for the end.
#guard texts.issues.length == 1
#guard Form.short.say 1234 == "1.23K" && Form.clock.say 65.9 == "1:05"
#guard ({} : Reader).needs "A short text" < ({} : Reader).needs "A text with many more words in it"
end Signs
```

For pages with lists and buttons, use {name Gamelib.World.Show.Leaf}`Leaf` and {name Gamelib.World.Show.screens}`screens`. {name Gamelib.World.Show.faults}`faults` finds cut texts and pages that nobody can open. An order from a page reaches the same rules as an order from a pad.
