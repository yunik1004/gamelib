import Gamelib.Simulation.Combat
import Gamelib.Space.Space3
import Gamelib.Space.Blockout.Plan
import Gamelib.Time.Wave
import Gamelib.Time.Recharge
import Gamelib.Interaction.Grasp
import Gamelib.Space.AreaMap

/-! Records that a design keeps in lists can be read by their number with `[i]!`. -/

namespace GamelibTest.Defaults
open Gamelib

private def frames (l : List Combat.Action) (i : Nat) : Nat := l[i]!.duration
#guard frames [{startup := 4, active := 3, recovery := 9}] 0 == 16
private def width (l : Array Rect) (i : Nat) : Nat := l[i]!.width
#guard width #[⟨0,0,7,2⟩] 0 == 7
private def pick {A : Type} [Inhabited A] (l : List A) : A := l[0]!
#guard (pick [Window.mk 2 5]).stop == 5
#guard (default : Window).start < (default : Window).stop
example (pool : Recharge) : (default : Recharge.State pool).debt = 0 := rfl
example : Inhabited Vec3 × Inhabited Box3 × Inhabited (Grasp String) × Inhabited (AreaMap String String) × Inhabited (Plan String String) := ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩
end GamelibTest.Defaults
