import HaslerH1ReducedCharacters
import HaslerTopCofactorTest

namespace HaslerH1ThreeLayerObstruction
open private modtest from HaslerTopCofactorTest
open private order_test from HaslerOrderInterface
open Mathlib.Tactic.Primality (powMod)

def k : ℕ := 218092230756

/-- An exact 4·3^4 predecessor passes the linear successor test and all
five indicated reduced gcd tests, yet fails at the quadratic successor. -/
theorem obstruction :
    orderOf (2:ZMod (k-1))=324 ∧ 324∣k ∧ k-1∣2^k-1 ∧ k+1∣2^k-1 ∧
      [4,12,36,108,324].map (fun b ↦ (k-1).gcd (2^b-1))=[5,35,1295,1295,k-1] ∧
      317∣k^2+1 ∧ powMod 2 k 317=251 ∧ ¬k^4-1∣2^k-1 := by
  have hgt : 1<k-1 := by decide
  let d := orderOf (2:ZMod (k-1))
  have hdiv : d∣324 := (modtest hgt).mp (by decide +kernel)
  have hd : d=324 := by
    by_contra hn
    have D : ∀ u∈Nat.divisors 324, u≠324 → u∣162 ∨ u∣108 := by decide +kernel
    rcases D _ (Nat.mem_divisors.mpr ⟨hdiv,by decide⟩) hn with h|h
    · exact (by decide +kernel : powMod 2 162 (k-1)≠1) ((modtest hgt).mpr h)
    · exact (by decide +kernel : powMod 2 108 (k-1)≠1) ((modtest hgt).mpr h)
  have hdk : 324∣k := by decide +kernel
  have hlin := (modtest (by decide : 1<k+1)).mp (by decide +kernel : powMod 2 k (k+1)=1)
  have hq : 317∣k^2+1 := by decide +kernel
  have hres : powMod 2 k 317=251 := by decide +kernel
  refine ⟨hd,hdk,(order_test (k-1) k).mp (hdiv.trans hdk),(order_test (k+1) k).mp hlin,
    by decide +kernel,hq,hres,?_⟩
  intro ha
  have hpass := (modtest (by decide : 1<317)).mpr ((order_test 317 k).mpr
    (hq.trans (HaslerPartial.square_add_one_dvd_of_divisibility ha)))
  exact (by decide : (251:ℕ)≠1) (hres.symm.trans hpass)

end HaslerH1ThreeLayerObstruction
#print axioms HaslerH1ThreeLayerObstruction.obstruction
