import Lean.Elab.Term
import RamseySeven.OrderEight.Gram.Tables

/-! # Produce candidate row tables from decimal factor lists

The output contains only lists of natural numbers and a binary decision
tree of natural literals. Acceptance requires a separate kernel proof of
`Gram.verified` on the resulting term.
-/

open Lean Elab Term

namespace RamseySeven.Proposal

private partial def branching (xs : Array Nat) (l r : Nat) : Expr :=
  if l+1 >= r then mkRawNatLit xs[l]!
  else
    let m := (l+r)/2
    let le := mkApp2 (mkConst ``Nat.ble) (mkBVar 0) (mkRawNatLit (m-1))
    mkApp4 (mkConst ``cond [.succ .zero]) (mkConst ``Nat) le
      (branching xs l m) (branching xs m r)

private def factors (w : Nat) (txt : String) : TermElabM (Array Nat) := do
  let mut vals := #[]
  for row in txt.splitOn "\n" do
    let mut x := 0
    let mut pos := 0
    for tok in row.splitOn " " do
      if tok.isEmpty then continue
      let some z := tok.toInt? | throwError "invalid integer"
      let v := z + 8796093022208
      unless 0 ≤ v && v < 17592186044416 do throwError "factor out of range"
      x := x + (v.toNat <<< pos)
      pos := pos + 384
    if pos > 0 then
      unless pos == w*384 do throwError "incorrect width"
      vals := vals.push x
  return vals

private def predict (pad : Nat) (xs : Array Nat) : Nat → Nat :=
  let sum := xs.foldl (· + ·) 0
  let fixed := pad * ((1 <<< 96) + (xs.size <<< 86))
  fun i =>
    let pos := 384*i
    let row := xs.foldl (fun acc x => acc + x * ((x >>> pos) % (1 <<< 44))) 0
    fixed + row - (((pad * ((sum >>> pos) % (1 <<< 52))) + sum) <<< 43)

elab "rows% " width:num a:str b:str c:str : term => do
  let w := width.getNat
  unless w > 0 do throwError "empty table"
  let x ← factors w a.getString
  let y ← factors w b.getString
  let z ← factors w c.getString
  let pad := ((1 <<< (384*w)) - 1) / ((1 <<< 384) - 1)
  let px := predict pad x
  let py := predict pad y
  let pz := predict pad z
  let mut vals := #[]
  for i in [:w] do
    vals := vals.push (px i + (py i <<< 128) + (pz i <<< 256))
  let tree := mkLambda `i .default (mkConst ``Nat) (branching vals 0 w)
  let emit := fun xs : Array Nat => Meta.mkListLit (mkConst ``Nat) (xs.map mkRawNatLit).toList
  return mkApp5 (mkConst ``Gram.Tables.mk) (mkRawNatLit w) (← emit x) (← emit y) (← emit z) tree

end RamseySeven.Proposal
