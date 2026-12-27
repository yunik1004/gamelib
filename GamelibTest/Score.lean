import Gamelib.Presentation.Score

/-! Tests of `Gamelib.Presentation.Score`: reading, pitches of each key, lengths of bars, range, foreign tones, rough chords and the seam of a loop. -/

namespace GamelibTest.Score
open Gamelib.Score

#guard (read? ⟨60,major⟩ "1 3 5.4 | 8.8").any fun l => pitches l == [60,64,67,72] && uneven 8 l == [] && uneven 9 l == [0,1] && seam l == 12 && within 60 72 l && !within 61 72 l
#guard (read? ⟨60,major⟩ "1 #4 b7 _").any fun l => foreign ⟨60,major⟩ l == [2]
#guard read? ⟨60,major⟩ "1 x" == none && read? ⟨60,major⟩ "1.2.3" == none
#guard (⟨60,minor⟩ : Key).pitch 0 == 58 && (⟨60,minor⟩ : Key).pitch 8 == 72 && (⟨60,minor⟩ : Key).pitch (-6) == 48
#guard (figure? ⟨48,major⟩ [1,5] "1.8 3.4 4.4").any fun l => pitches l == [48,55,60,55,62,67]
#guard (do let a ← read? ⟨60,major⟩ "1 3 _ 5"; let b ← read? ⟨62,major⟩ "1 3 _ 5"; some (shape a == shape b && shape a == [(0,2),(4,2),(100,2),(3,2)])) == some true
#guard (read? ⟨60,major⟩ "1 2 | 2 3").any fun l => rough ⟨60,major⟩ [1,1] l == [1]
#guard (read? ⟨60,major⟩ "1.16 | 1.16").any fun l => seconds 120 4 l == 4
end GamelibTest.Score
