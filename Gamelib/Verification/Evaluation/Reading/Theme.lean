import Gamelib.Verification.Evaluation.Basic

/-! Questions for readers of a scene: whether it is frightening, moving, romantic or funny, whether a lie or an argument is believable, and whether a voice stays the same. Code cannot answer them.
A reader is a person or a
language model, and each answer is an opinion. This module asks nobody. -/

namespace Gamelib.Evaluation.Reading

/-- A quality of a text. `question` asks about one text and has the fixed `choices`, from the strongest effect to none. The first `enough` choices meet the wish of the author. `pair` asks which of
two versions has more of the quality.
`plant` tells an author what to spoil in a planted worse version. -/
structure Theme where
  name : String
  question : String
  choices : List String
  enough : Nat := 2
  pair : String
  plant : String
  deriving Repr, DecidableEq, Inhabited

namespace Theme
def fear : Theme := {
  name := "fear", question := "How frightening is this scene for a reader who wants a horror story?"
  choices := ["I want to look away","it makes me uneasy","I see that it should frighten, but it does not","it is calm"]
  pair := "Which version is more frightening?"
  plant := "Keep the events and explain the threat early, or give the person in danger a calm voice."}
def tension : Theme := {
  name := "tension", question := "How much does the reader want to know what happens next at the end of this scene?"
  choices := ["I must read on at once","I am curious","I can stop here","I know already what comes"]
  pair := "Which version makes a reader want more to know what happens next?"
  plant := "Tell the result first, or remove what can go wrong."}
def relief : Theme := {
  name := "relief", question := "How strongly does this scene let a reader breathe again after a danger?"
  choices := ["the weight is gone","a little easier","nothing changes","it feels like one more threat"]
  pair := "Which version gives more relief after the danger?"
  plant := "Let a doubt about the danger stay, or jump over the moment in which the people notice that it is over."}
def grief : Theme := {
  name := "grief", question := "How strongly does a reader feel the loss of the person in this scene?"
  choices := ["it hurts me too","I feel with the person","I understand it, but I feel nothing","it feels false or too sweet"]
  pair := "In which version does a reader feel the loss more?"
  plant := "Name the feeling in place of showing it, or exchange the one exact memory for a general one."}
def romance : Theme := {
  name := "romance", question := "How strongly does a reader believe that these two people are drawn to each other?"
  choices := ["I wish that they stay together","there is something between them","they are only polite","it feels forced or unpleasant"]
  pair := "In which version are the two people drawn to each other more believably?"
  plant := "Let them say that they love each other without a reason, or take away what one notices about the other."}
def humor : Theme := {
  name := "humor", question := "How funny is this scene?"
  choices := ["I laugh","I smile","I see the joke, but I do not smile","there is no joke, or it is unpleasant"]
  pair := "Which version is funnier?"
  plant := "Explain the joke, or move the surprising word away from the end."}
def persuasion : Theme := {
  name := "persuasion", question := "Would the listener in this scene, with what this person wants and knows, change their mind because of these words?"
  choices := ["yes, at once","yes, after some doubt","no, but the listener thinks about it","no, it works against the speaker"]
  pair := "In which version is it more believable that the words change the mind of the listener?"
  plant := "Exchange the reason that fits this listener for one that fits anybody, or let the listener agree before the reason comes."}
def lies : Theme := {
  name := "lies", question := "Would a careful listener who knows the facts above believe the speaker?"
  choices := ["yes","yes, with a small doubt","no, something is wrong","no, it contradicts a fact"]
  pair := "In which version would a careful listener who knows the facts above believe the speaker more?"
  plant := "Let the lie contradict one of the facts above."}
def tone : Theme := {
  name := "tone", question := "Does the tone of this text fit the moment that the lines above describe?"
  choices := ["it fits in each line","it fits with a small slip","it slips several times","it belongs to another story"]
  pair := "Which version has the tone that fits the moment better?"
  plant := "Put one cheerful, modern or official sentence into it."}
def voice : Theme := {
  name := "voice", question := "Does the speaker sound like the person that the lines above describe, and like no other person?"
  choices := ["I know this person from each line","mostly","anybody could say this","this person would never say this"]
  pair := "In which version does the speaker sound more like the person that the lines above describe?"
  plant := "Say the same things in flat sentences without the habits of this person."}
def clarity : Theme := {
  name := "clarity", question := "Can a player act correctly after reading this rule one time?"
  choices := ["yes","yes, after a second reading","only with a guess","no, two readings are possible"]
  pair := "After which version can a player act correctly with fewer doubts?"
  plant := "Remove the case that the rule needs, or use two words for one thing."}
def weight : Theme := {
  name := "weight", question := "How hard is this choice for a player who cares about the people in the scene?"
  choices := ["both ways cost something that I care about","one way is a little better","the right answer is clear","nothing depends on it"]
  pair := "In which version is the choice harder for a player who cares about the people?"
  plant := "Make one way free of any cost."}
/-- All ready themes. A design can write its own ones in the same form. -/
def all : List Theme := [fear,tension,relief,grief,romance,humor,persuasion,lies,tone,voice,clarity,weight]
end Theme
end Gamelib.Evaluation.Reading
