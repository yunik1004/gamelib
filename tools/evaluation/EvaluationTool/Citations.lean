import EvaluationTool.Common

/-! Select passages outside literal review instructions and check quote boundaries. -/

namespace EvaluationTool
open Gamelib.Evaluation

private def lineBreak (c : Char) : Bool :=
  c == '\n' || c == '\r' || c.toNat == 0x85 || c.toNat == 0x2028 || c.toNat == 0x2029

private inductive ScanMode where
  | source | argument | quoted | escaped | rest | lineComment
  | blockComment (depth : Nat)
  | rawStart (hashes : Nat)
  | raw (hashes : Nat)

-- Keep scanning after a closing quote. A line can contain several instructions.
private def scan (mode : ScanMode) (current : String) (done : List String) :
    List Char → List String
  | [] => (current :: done).reverse
  | c :: cs =>
    match mode with
    | .source | .rest =>
      let visible := match mode with
        | .source => true
        | _ => lineBreak c
      match _h : cs with
      | 'r' :: 'e' :: 'v' :: 'i' :: 'e' :: 'w' :: tail =>
        if c == '.' && tail.head?.all (fun d => d.isWhitespace || "\"(/-".contains d || lineBreak d) then
          scan .argument "" (current :: done) tail
        else if visible then scan .source (current.push c) done cs
        else scan .rest current done cs
      | _ => if visible then scan .source (current.push c) done cs else scan .rest current done cs
    | .argument =>
      match c, _h : cs with
      | '-', '-' :: tail => scan .lineComment current done tail
      | '/', '-' :: tail => scan (.blockComment 1) current done tail
      | '"', _ => scan .quoted current done cs
      | 'r', _ => scan (.rawStart 0) current done cs
      | _, _ => scan (if c.isWhitespace || c == '(' || lineBreak c then .argument else .rest)
          current done cs
    | .lineComment => scan (if lineBreak c then .argument else .lineComment) current done cs
    | .blockComment n =>
      match c, _h : cs with
      | '/', '-' :: tail => scan (.blockComment (n+1)) current done tail
      | '-', '/' :: tail =>
        scan (if n == 1 then .argument else .blockComment (n-1)) current done tail
      | _, _ => scan mode current done cs
    | .rawStart n =>
      scan (if c == '#' then .rawStart (n+1) else if c == '"' then .raw n
            else if lineBreak c then .source else .rest) current done cs
    | .raw n =>
      scan (if c == '"' && (List.replicate n '#').isPrefixOf cs then .rest else mode)
        current done cs
    | .quoted => scan (if c == '\\' then .escaped else if c == '"' then .rest else .quoted)
        current done cs
    | .escaped => scan .quoted current done cs
termination_by xs => xs.length
decreasing_by all_goals simp_all <;> omega

/-- Exclude each literal review instruction through the end of its line.
The scanner recognizes a quoted argument and its escapes. -/
def citationPassages (text : String) : List String :=
  if !text.contains ".review" then [text] else scan .source "" [] text.toList

private def hasContent (quote : String) : Bool :=
  quote.toList.any fun c =>
    let n := c.toNat
    c.isAlphanum || (n > 127 && !isBlank (String.singleton c) &&
      !(0x2000 ≤ n && n ≤ 0x206f || 0x3000 ≤ n && n ≤ 0x303f ||
        0xff01 ≤ n && n ≤ 0xff0f || 0xff1a ≤ n && n ≤ 0xff20 ||
        0xff3b ≤ n && n ≤ 0xff40 || 0xff5b ≤ n && n ≤ 0xff65) && c != '·')

/-- Count whitespace-separated tokens. Keep punctuation attached to its word. -/
def quoteLength (quote : String) : Nat := Id.run do
  let mut count := 0
  let mut gap := true
  for c in quote.toList do
    let n := c.toNat
    if (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xa0 || n == 0x1680 ||
        (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 ||
        n == 0x202f || n == 0x205f || n == 0x3000 then
      gap := true
    else if gap then
      count := count + 1
      gap := false
  return count

/-- Accept a single-line passage outside a review instruction. An explicit
excerpt can name a symbol. This check cannot establish meaning. -/
def substantive (lines : List String) (quote : String) (symbol := false) : Bool :=
  !isBlank quote && !quote.toList.any lineBreak &&
    (hasContent quote || (symbol && quote.length == 1 && !".．。".contains quote)) &&
    lines.any (·.contains quote)

/-- Accept a quote when its word count lies between the two limits, inclusive. -/
def withinWordLimits (quote : String) (lo hi : Nat) : Bool :=
  let size := quoteLength quote
  lo ≤ size && size ≤ hi

end EvaluationTool
