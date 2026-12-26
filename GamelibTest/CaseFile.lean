import Gamelib.Simulation.CaseFile

namespace GamelibTest.CaseFile
open Gamelib

inductive Who where | ada | ben | cy deriving Repr, DecidableEq
inductive Room where | hall | attic | yard deriving Repr, DecidableEq
open Who Room

/-- The attic is five minutes from the hall. No way leads from the yard to the attic. The hall sees the yard. -/
def night : CaseFile Who Room where
  night := [⟨ada,hall,0,30⟩,⟨ada,attic,35,50⟩,⟨ben,hall,0,60⟩,⟨cy,yard,0,20⟩,⟨cy,hall,25,60⟩]
  travel := fun
    | .hall, .attic | .attic, .hall => some 5
    | .yard, .attic | .attic, .yard => none
    | .hall, .yard | .yard, .hall => some 2
    | _, _ => some 0
  sees := fun a b => a = .hall && b = .yard
  hears := fun a b => a = .attic && b = .hall

#guard night.issues == []
-- Five minutes are exactly enough. Four are not.
#guard {night with night := [⟨ada,hall,0,30⟩,⟨ada,attic,34,50⟩]}.issues == [.clash 0 1]
-- No way at all, an empty time, and the same time twice.
#guard {night with night := [⟨cy,yard,0,20⟩,⟨cy,attic,59,60⟩]}.issues == [.clash 0 1]
#guard {night with night := [⟨cy,yard,20,20⟩]}.issues == [.empty 0]
#guard {night with night := [⟨cy,yard,0,20⟩,⟨cy,yard,10,30⟩]}.issues == [.clash 0 1]
-- Two people can be anywhere at one time.
#guard {night with night := [⟨ada,yard,0,20⟩,⟨cy,attic,0,20⟩]}.issues == []
-- Cy takes five minutes for a way of two.
#guard night.gaps == [(cy,20,25,3)]
#guard night.gaps 3 == []

#guard night.holds ⟨ada,hall,10,30⟩
#guard !night.holds ⟨ada,hall,10,31⟩
#guard night.spent ada hall 20 40 == 10
#guard night.contradicts ⟨ada,hall,30,40⟩ ⟨ada,attic,35,50⟩
-- An overlap in one place is no contradiction.
#guard !night.contradicts ⟨ada,hall,30,40⟩ ⟨ada,hall,35,50⟩
#guard !night.contradicts ⟨ada,hall,30,40⟩ ⟨ben,attic,35,50⟩

-- Ben sits in the hall, which sees the yard. Ada hears the hall from the attic, but not the yard.
#guard night.onlookers ⟨cy,yard,0,20⟩ == [(ada,20),(ben,20)]
#guard night.onlookers ⟨ben,hall,30,40⟩ == [(ada,5),(cy,10)]
#guard night.onlookers ⟨ada,attic,35,50⟩ == []

abbrev Said := CaseFile.Statement String Who Room

def talk : List Said := [
  {key := "ben saw ada",speaker := ben,claim := ⟨ada,hall,0,30⟩,source := .saw},
  {key := "ada stayed",speaker := ada,claim := ⟨ada,hall,0,45⟩,kind := .lie "Ada went for the letters."},
  {key := "ben saw cy",speaker := ben,claim := ⟨cy,yard,0,20⟩,source := .saw},
  {key := "cy late",speaker := cy,claim := ⟨cy,yard,0,40⟩,kind := .mistake "The clock was wrong."},
  {key := "ada told",speaker := ben,claim := ⟨ada,hall,0,20⟩,source := .told ada 25}]

#guard night.statementFaults talk == []
def one (s : Said) := night.faults s
#guard one {key := "",speaker := ben,claim := ⟨ada,attic,35,50⟩,source := .saw} == [.notKnown]
#guard one {key := "",speaker := ada,claim := ⟨ben,hall,36,49⟩,source := .heard} == []
#guard one {key := "",speaker := ada,claim := ⟨ben,hall,34,49⟩,source := .heard} == [.notKnown]
#guard one {key := "",speaker := ada,claim := ⟨ada,hall,0,31⟩} == [.notTrue]
#guard one {key := "",speaker := ada,claim := ⟨ada,hall,0,30⟩,kind := .lie ""} == [.notFalse,.noReason]
#guard one {key := "",speaker := cy,claim := ⟨ben,hall,0,30⟩} == [.notKnown]
-- They are not in one place at that tick, or nobody can report it yet.
#guard one {key := "",speaker := cy,claim := ⟨ada,hall,0,20⟩,source := .told ada 10} == [.notKnown]
#guard one {key := "",speaker := ben,claim := ⟨ada,attic,35,50⟩,source := .told ada 30} == [.notKnown]

def traces : List (String × Stay Who Room) := [("letter",⟨ada,attic,40,41⟩)]
#guard night.exposes talk traces == [("ada stayed","letter")]
#guard night.unexposed talk traces == ["cy late"]
#guard night.pairFaults talk traces [("ada stayed","letter")] == []
#guard night.pairFaults talk traces [("ada stayed","ben saw ada")] == [.wrong "ada stayed" "ben saw ada",.refused "ada stayed" "letter"]
#guard night.tangles (talk ++ [{key := "cy up",speaker := cy,claim := ⟨cy,attic,10,20⟩,kind := .lie "x"}]) == [("cy late","cy up")]

/-- The deed takes ten minutes in the attic. -/
def deed : CaseFile.Deed Room := ⟨attic,20,60,10⟩
#guard night.present deed ada
#guard !night.present {deed with need := 16} ada
-- Nothing is known, so everybody has the chance. A stay in the hall until 45 leaves 10 of the 15 minutes after the way.
#guard [ada,ben,cy].all (night.chance [] deed)
#guard night.chance [⟨ben,hall,0,45⟩] deed ben
#guard !night.chance [⟨ben,hall,0,46⟩] deed ben
#guard night.doers [⟨ada,["key"],["debt"]⟩,⟨ben,["key"],["debt"]⟩,⟨cy,[],["debt"]⟩] deed == [ada]
#guard night.doers [⟨ada,["key"],([] : List String)⟩] deed == []

example (d : CaseFile.Deed Room) (h : night.present d ada = true) : night.chance [⟨ada,attic,40,50⟩] d ada = true :=
  CaseFile.chance_of_present (by decide +kernel) (by decide) h
end GamelibTest.CaseFile
