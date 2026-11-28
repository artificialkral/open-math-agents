import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace HaslerPolynomialBound
open Polynomial

/-- A positive integral obstruction for common roots of an integral polynomial
and the fixed period equation. The modulus need not be prime or squarefree. -/
theorem periodic_roots (P : ℤ[X]) {R : ℕ} (hR : 0 < R)
    (hP : ∀ z : ℂ, z^R=1 → aeval z P ≠ 0) :
    ∃ B : ℕ, 0 < B ∧ ∀ (d : ℕ) (x : ZMod d), x^R=1 → aeval x P=0 → d ∣ B := by
  classical
  let F := (X^R-1 : ℤ[X])
  let T := F.resultant P
  let φ := algebraMap ℤ ℂ
  have hF : F.natDegree = R := by simpa [F] using (natDegree_X_pow_sub_C (n := R) (1 : ℤ))
  have hFm : (F.map φ).Monic := (monic_X_pow_sub_one hR.ne').map φ
  have hdeg : (F.map φ).natDegree = F.natDegree :=
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ) _
  have hT : T ≠ 0 := by
    have hprod : (((F.map φ).roots).map (P.map φ).eval).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro hz
      obtain ⟨z,hz,hroot⟩ := Multiset.mem_map.mp hz
      have hFr := (mem_roots hFm.ne_zero).mp hz
      have hp : z^R=1 := by
        apply sub_eq_zero.mp
        simpa [IsRoot,F,φ] using hFr
      apply hP z hp
      simpa only [eval_map,aeval_def] using hroot
    have hnon := resultant_eq_prod_eval (F.map φ) (P.map φ) P.natDegree natDegree_map_le
      (IsAlgClosed.splits _)
    rw [hdeg,resultant_map_map,hFm.leadingCoeff,one_pow,one_mul] at hnon
    intro hz
    apply hprod
    change F.resultant P=0 at hz
    rw [←hnon,hz,map_zero]
  refine ⟨T.natAbs,Int.natAbs_pos.mpr hT,?_⟩
  intro d x hx hp
  obtain ⟨a,b,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant F P le_rfl le_rfl
    (Or.inl (hF ▸ hR.ne'))
  have hFx : aeval x F=0 := by simp [F,hx]
  have hev := congrArg (aeval x : ℤ[X] →ₐ[ℤ] ZMod d) he
  simp only [map_add,map_mul,hFx,hp,zero_mul,zero_add,aeval_C] at hev
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd T d).mp hev.symm
  simpa using Int.natAbs_dvd_natAbs.mpr hd

/-- A polynomial with no complex zero on the unit circle has an integral
obstruction at each fixed positive period. -/
theorem unit_circle (P : ℤ[X]) (hP : ∀ z : ℂ, ‖z‖=1 → aeval z P ≠ 0)
    {R : ℕ} (hR : 0 < R) :
    ∃ B : ℕ, 0 < B ∧ ∀ (d : ℕ) (x : ZMod d), x^R=1 → aeval x P=0 → d ∣ B :=
  periodic_roots P hR (fun z hz => hP z (Complex.norm_eq_one_of_pow_eq_one hz hR.ne'))

#print axioms periodic_roots
#print axioms unit_circle
end HaslerPolynomialBound