import Lean.Elab.Term

/-! # Literal syntax for long packed words -/

open Lean Elab Term

/-- Interpret hexadecimal digits, ignoring line breaks. The result is a Nat literal. -/
elab "word% " txt:str : term => do
  let mut v := 0
  for c in txt.getString.toList do
    if c == '\n' then continue
    let x := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
    unless c.isDigit || ('a' ≤ c && c ≤ 'f') do throwError "invalid hex digit"
    v := (v <<< 4) + x
  return mkRawNatLit v
