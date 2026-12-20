import Init

/-! Check failures from the offline evaluation suites. -/

namespace Tests

/-- Check the error from the action. Keep assertion failures outside its handler. -/
def expectError (action : IO α) (reason : String)
    (forbidden : Option String := none) : IO Unit := do
  try
    discard action
  catch err =>
    if forbidden.any (fun text => err.toString.contains text) then
      throw (IO.userError "The error includes private output")
    unless err.toString.contains reason do
      throw (IO.userError s!"Expected '{reason}', got '{err}'")
    return
  throw (IO.userError s!"Expected an error containing '{reason}'")

end Tests
