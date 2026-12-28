import Gamelib.Core.Decimal
/-! Degrees and radians. Designs and briefs use degrees, and `Float.sin` and its relatives use radians. -/

namespace Gamelib.Angle

def radians (degrees : Float) : Float := degrees*3.141592653589793/180
def degrees (radians : Float) : Float := radians*180/3.141592653589793

end Gamelib.Angle
