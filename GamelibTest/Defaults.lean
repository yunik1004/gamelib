import Gamelib.Space.Rect
import Gamelib.Time.Schedule.Window
import Gamelib.Space.Space3
import Gamelib.World.Map.House
import Gamelib.Time.Recharge.Basic
import Gamelib.Interaction.Grasp
import Gamelib.Space.AreaMap

/-! Records that a design keeps in lists can be read by their number with `[i]!`. -/

namespace GamelibTest.Defaults
open Gamelib

private def width (l : Array Rect) (i : Nat) : Nat := l[i]!.width
#guard width #[⟨0,0,7,2⟩] 0 == 7
private def pick {A : Type} [Inhabited A] (l : List A) : A := l[0]!
#guard (pick [Window.mk 2 5]).stop == 5
#guard (default : Window).start < (default : Window).stop
example (pool : Recharge) : (default : Recharge.State pool).debt = 0 := rfl
example : Inhabited Vec3 × Inhabited Box3 × Inhabited (Grasp String) × Inhabited (AreaMap String String) × Inhabited World.Map.House := ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩
end GamelibTest.Defaults
