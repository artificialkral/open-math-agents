import HaslerChain
import Mathlib.Tactic.Primality.Lucas

namespace HaslerOddDescentBoundary
open HaslerLayerSupport
open private order_test from HaslerOrderInterface
open Mathlib.Tactic.Primality (powMod powMod_def)

private theorem period {n d : ℕ} (hd : 0<d) (h : n∣2^d-1)
    (hh : ∀ b∈Finset.range d, 0<b → b∣d → ¬n∣2^b-1) :
    orderOf (2:ZMod n)=d := by
  have hx := (order_test n d).mpr h
  have hpos := Nat.pos_of_dvd_of_pos hx hd
  have hle := Nat.le_of_dvd hd hx
  by_contra he
  exact hh _ (Finset.mem_range.mpr (by omega)) hpos hx ((order_test n _).mp (dvd_refl _))

private theorem powMod_test {m k : ℕ} (hm : 1<m) :
    orderOf (2:ZMod m)∣k ↔ powMod 2 k m=1 := by
  rw [order_test,powMod_def,←Nat.modEq_iff_dvd' (Nat.one_le_pow k 2 (by decide))]
  change 1%m=2^k%m ↔ _
  rw [Nat.mod_eq_of_lt hm,eq_comm]

/-- Deleting the only prime having the largest local order can preserve
the entire odd predecessor period and destroy a passing linear-successor test. -/
theorem boundary :
    let k : ℕ := 31085118792
    let x : ℕ := 1526850
    k-1=(x-1)*20359 ∧ x-1=233*6553 ∧ Nat.Prime 233 ∧ Nat.Prime 6553 ∧ Nat.Prime 20359 ∧
    orderOf (2:ZMod 233)=29 ∧ orderOf (2:ZMod 6553)=117 ∧ orderOf (2:ZMod 20359)=3393 ∧
    orderOf (2:ZMod (x-1))=3393 ∧ orderOf (2:ZMod (k-1))=3393 ∧ 3393∣x ∧ 3393∣k ∧
    orderOf (2:ZMod (k+1))∣k ∧ ¬orderOf (2:ZMod (x+1))∣x ∧
    Nat.Prime 2753 ∧ 2753∣k^2+1 ∧ ¬orderOf (2:ZMod 2753)∣k := by
  dsimp only
  refine ⟨by decide,by decide,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_,?_,
    by decide,by decide,(powMod_test (by decide)).mpr (by decide +kernel),
    fun hh => (by decide +kernel : powMod 2 1526850 1526851≠1) ((powMod_test (by decide)).mp hh),
    by norm_num,by decide,
    fun hh => (by decide +kernel : powMod 2 31085118792 2753≠1) ((powMod_test (by decide)).mp hh)⟩
  all_goals exact period (by decide) (by decide +kernel) (by decide +kernel)

end HaslerOddDescentBoundary
#print axioms HaslerOddDescentBoundary.boundary