import Gamelib.World.Rules.PeopleStage
import Gamelib.Verification.Evaluation.Reading.Set

/-! Give a played scene of free talk to readers. The planted versions come from the record itself, so nobody must write them. -/

namespace Gamelib.Evaluation.Reading
open World.Rules.People.Stage

/-- The same talk with the words of two sides exchanged. Each side speaks with the voice, the wish and the knowledge of the other one. -/
def exchanged (s : Scene) (turns : List Line) : Version :=
  ⟨"exchanged",s.script (turns.map fun t => if t.who < 2 then {t with who := 1-t.who} else t),"The first two sides have exchanged their words."⟩

/-- A scene for readers from the turns that count. Name what the readers must know in `context`, and give only facts that they may see: a reader of a lie needs the truth, and a reader of a fright
does not. The planted
versions are the talk in the reverse order and the talk with exchanged voices. Both are easy to find, so add a finer one in `plants`. -/
def ofTalk (key : String) (theme : Theme) (s : Scene) (turns : List Line) (context : String) (facts : List String := []) (plants : List Version := []) : Item :=
  let text := s.script turns
  {key,theme,context,facts,text,plants := [backwards text,exchanged s turns] ++ plants}

end Gamelib.Evaluation.Reading
