namespace Gamelib

abbrev Region (Point : Type) := Point → Prop

structure Transform (Local World : Type) where
  apply : Local → World

structure Camera (World View : Type) where
  projection : Transform World View
  visible : Region World

structure Layout (Widget Point : Type) where
  elements : List Widget
  bounds : Widget → Region Point

def Layout.contained {W P : Type} (l : Layout W P) (viewport : Region P) : Prop :=
  ∀ w ∈ l.elements, ∀ p, l.bounds w p → viewport p

end Gamelib
