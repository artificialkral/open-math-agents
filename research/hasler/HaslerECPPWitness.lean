import Lean
import Mathlib.Data.Int.GCD
import HaslerECPP

/-! The elaborator computes a list of inverse witnesses for the binary scalar
multiplication. Its output consists exclusively of natural-number literals.
The mathematical proof uses `HaslerECPP.prime_of_replay` and checks each
literal by modular multiplication in the kernel. -/

namespace HaslerECPP.Witness

private def add (n a : Nat) (P Q : Option (Nat × Nat)) (ws : Array Nat) :
    Option (Nat × Nat) × Array Nat := Id.run do
  let some (x,y) := P | return (Q, ws)
  let some (r,t) := Q | return (P, ws)
  if x = r && (y+t)%n = 0 then return (none, ws)
  let d := if x = r then 2*y%n else modSub n r x
  let c := if x = r then (3*x*x+a)%n else modSub n t y
  let u := (Nat.gcdA d n % (n : Int)).toNat
  let l := c*u%n
  let X := modSub n (modSub n (l*l%n) x) r
  let Y := modSub n (l*(modSub n x X)%n) y
  return (some (X,Y), ws.push u)

private def inverses (n a x y q : Nat) : Array Nat := Id.run do
  let Q := some (x,y)
  let mut R := none
  let mut ws := #[]
  for i in [:q.log2+1] do
    let (D,w₁) := add n a R R ws
    if q.testBit (q.log2-i) then
      let (S,w₂) := add n a D Q w₁
      R := S
      ws := w₂
    else
      R := D
      ws := w₁
  return ws

open Lean Elab Term Meta in
elab "ecppInverses%" n:num a:num x:num y:num q:num : term => do
  let ws := inverses n.getNat a.getNat x.getNat y.getNat q.getNat
  mkListLit (mkConst ``Nat) (ws.toList.map mkNatLit)

end HaslerECPP.Witness
