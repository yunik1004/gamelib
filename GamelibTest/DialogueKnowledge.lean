import Gamelib.Verification.DialogueKnowledge

namespace GamelibTest.DialogueKnowledge
open Gamelib Gamelib.Dialogue

private def story : Script Nat Bool Bool String String Unit Unit where
  start := 0
  initial := false
  page
    | 0 => .menu "Scout" "route" [
        ⟨true,"inspect",1,[Effect.update fun _ => true]⟩,⟨false,"skip",1,[]⟩,
        ⟨false,"secret",1,[Effect.require fun _ => false]⟩]
    | 1 => .line "Scout" "secret" 0
    | _ => .ending "Scout" "unused" ()

private def memory : Knowledge Bool String String Nat where
  knows s _ _ := s
  requires _ k := if k == "secret" then [(1,true)] else []

#guard story.conflict? memory (0,false) == none
#guard story.conflict? memory (1,true) == none
#guard story.conflict? memory (1,false) == some ⟨"Scout","secret",1,true⟩
#guard story.auditKnowledge memory 0 == .cutoff
#guard story.auditKnowledge memory 1 == .found [.choose false]
#guard story.auditKnowledge {memory with requires := fun _ _ => []} 3 == .unreachable
#guard story.auditKnowledge {memory with requires := fun _ k =>
  if k == "inspect" then [(1,true)] else []} 0 == .found []

private def saga (n : Nat) : Script Nat Unit Bool Unit Bool Unit Unit where
  start := 0
  initial := ()
  page i := if i == n then .ending () true () else
    .menu () false [⟨true,false,i+1,[]⟩,⟨false,false,i+1,[]⟩]

-- Both choices rejoin at the next page. There are 2^10000 histories.
#guard match (saga 10000).auditKnowledge
    (⟨fun _ _ _ => false,fun _ k => [((),k)]⟩ : Knowledge Unit Unit Bool Unit) 10000 with
  | .found path => path.length == 10000
  | _ => false

private def wide (n : Nat) (duplicate : Bool) : Script Nat Unit Nat Unit Bool Unit Unit where
  start := 0
  initial := ()
  page i := if i == 0 then .menu () false
    ((List.range n).map (fun a => ⟨a,false,1,[]⟩) ++
      [⟨n,false,2,[]⟩,⟨n,false,2,[Effect.require fun _ => duplicate]⟩])
    else .ending () (i == 2) ()

private def secret : Knowledge Unit Unit Bool Unit :=
  ⟨fun _ _ _ => false,fun _ k => [((),k)]⟩

-- The last visible action leads to a conflict only if its duplicate is hidden.
#guard (wide 10000 false).auditKnowledge secret 1 == .found [.choose 10000]
#guard (wide 10000 true).auditKnowledge secret 1 == .unreachable
#guard (List.range 16).all fun n => [true,false].all fun duplicate => [0,1,2].all fun limit =>
  let d := wide n duplicate
  d.auditKnowledge secret limit ==
    if duplicate && (n == 0 || limit != 0) then .unreachable
    else if limit == 0 then .cutoff else .found [.choose n]
#guard story.auditKnowledge memory 1 == .found [.choose false]
#guard (wide 10000 false).auditKnowledge secret 0 == .cutoff
#guard (saga 5).auditKnowledge secret 5 == .found (List.replicate 5 (.choose true))

/-- The player tells Bram a secret or hides it. With `fault` Bram speaks of it in both cases. The state is true after the player told him. -/
private def bread (fault : Bool) : Script (Bool × Bool) Unit Bool String String Unit Empty :=
  .contextual false false fun met told => if met then .line "Bram" (if told || fault then "bread" else "lamp") true
    else .menu "Ines" "ask" [⟨true,"tell",true,[Effect.update fun _ => true]⟩,⟨false,"hide",true,[]⟩]
private def needs (_ key : String) : List (String × Bool) := if key == "bread" then [("secret",true)] else []
private def told (s : (Bool × Bool) × Unit) (_ : String) (_ : String) : Bool := s.1.2

-- The memory sees the node, so the audit finds the bad branch and accepts the good one.
#guard (bread true).auditKnowledgeAt told needs 9 == .found [.choose false]
#guard (bread false).auditKnowledgeAt told needs 9 == .unreachable
#guard (bread true).conflictAt? told needs ((true,false),()) == some ⟨"Bram","bread","secret",true⟩
#guard (bread true).conflictAt? told needs ((true,true),()) == none
-- A memory of the state alone sees `Unit`. One constant misses the fault, and the other blames the good branch.
#guard (bread true).auditKnowledge ⟨fun _ _ _ => true,needs⟩ 9 == .unreachable
#guard (bread false).auditKnowledge ⟨fun _ _ _ => false,needs⟩ 9 == .found [.choose true]
#guard story.auditKnowledgeAt (fun s => memory.knows s.2) memory.requires 1 == story.auditKnowledge memory 1

end GamelibTest.DialogueKnowledge
