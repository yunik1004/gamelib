import Gamelib.Presentation.Puppet.Acting
import Gamelib.Presentation.Puppet.Moves

/-! Flat puppets: characters that move because layered pictures deform. Use `Puppet.Model` for a portrait with parameters and `Puppet.Skeleton` for a figure with bones.
The checks compute flips, gaps, conflicts, loops, mixes, hits and the paint under moving layers from the data. They do not judge the appeal, the style or the expression of a face. -/
