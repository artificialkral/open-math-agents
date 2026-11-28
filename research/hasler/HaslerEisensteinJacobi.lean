import HaslerCubicJacobi
import HaslerEisensteinPrime
import Mathlib.NumberTheory.NumberField.Cyclotomic.Three

open NumberField
namespace HaslerEisensteinJacobi

private theorem real_unit {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3) {x : 𝓞 K} (hu : IsUnit x) (hc : (3:𝓞 K)∣x+1) :
    x=1 ∨ x= -1 := by
  obtain ⟨u,rfl⟩ := hu
  have hlambda : (hζ.toInteger-1)^2 ∣ (3:𝓞 K) := by
    refine ⟨-hζ.toInteger^2,?_⟩
    have hroot := hζ.toInteger_isPrimitiveRoot.geom_sum_eq_zero (by decide : 1<3)
    simp [Finset.sum_range_succ] at hroot
    have hc3 := hζ.toInteger_cube_eq_one
    linear_combination (hζ.toInteger-2)*hc3+hroot
  have hh := IsCyclotomicExtension.Rat.Three.eq_one_or_neg_one_of_unit_of_congruent hζ u
    ⟨-1,by simpa using hlambda.trans hc⟩
  rcases hh with h|h <;> simp [h]

private theorem star_sum {q : ℕ} [Fact q.Prime] (χ : MulChar (ZMod q) ℂ) :
    star (jacobiSum χ χ) = jacobiSum χ⁻¹ χ⁻¹ := by
  simp [jacobiSum,star_mul,MulChar.star_apply',mul_comm]

/-- Each odd split rational prime in the quartic admits two prime
Eisenstein factors with prescribed residues at both 2 and 3. -/
theorem normalized_of_period {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {k q : ℕ} (hp : q.Prime) (ho : q≠2) (h3 : ¬3∣k) (hdiv : 3∣q-1)
    (hqk : q∣2^k-1) :
    ∃ J L : 𝓞 K, (q:𝓞 K)=J*L ∧ Prime J ∧ Prime L ∧
      (2:𝓞 K)∣J-1 ∧ (2:𝓞 K)∣L-1 ∧ (3:𝓞 K)∣J+1 ∧ (3:𝓞 K)∣L+1 := by
  let : Fact q.Prime := ⟨hp⟩
  let hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  obtain ⟨χ,_,hprod,hJ,hL⟩ := HaslerCubicJacobi.factors_of_period ho h3 hdiv hqk hζ.toInteger_isPrimitiveRoot
  let J := jacobiSum χ χ
  let L := jacobiSum χ⁻¹ χ⁻¹
  obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  let φ := σ.comp (algebraMap (𝓞 K) K)
  have hconj : star (φ J)=φ L := by
    dsimp only [J,L]
    rw [←jacobiSum_ringHomComp,star_sum,←jacobiSum_ringHomComp,MulChar.ringHomComp_inv]
  have hprod' : φ J * φ L=(q:ℂ) := by simpa only [map_mul,map_natCast,J,L] using congrArg φ hprod
  have hne : (q:ℂ)≠1 := by exact_mod_cast hp.ne_one
  have obstruction (a b : 𝓞 K) (hc : (3:𝓞 K)∣a+1) (hs : star (φ a)=φ b)
      (hm : φ a * φ b=(q:ℂ)) : ¬ IsUnit a := by
    intro hu
    rcases real_unit hζ hu hc with h|h <;> rw [h] at hs hm <;>
      simp only [map_one,map_neg,star_one,star_neg] at hs hm <;> rw [←hs] at hm <;>
      exact hne (by simpa using hm.symm)
  have hnJ := obstruction J L hJ.2 hconj hprod'
  have hnL := obstruction L J hL.2 (by rw [←hconj,star_star]) ((mul_comm (φ L) (φ J)).trans hprod')
  obtain ⟨hj,hl⟩ := HaslerEisensteinPrime.factors hp hprod hnJ hnL
  exact ⟨J,L,hprod.symm,hj,hl,hJ.1,hL.1,hJ.2,hL.2⟩

theorem normalized {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {k q : ℕ} (hp : q.Prime) (ho : q≠2) (h3 : ¬3∣k) (hdiv : 3∣q-1)
    (hqk : q∣k^4-1) (hk : k^4-1∣2^k-1) :
    ∃ J L : 𝓞 K, (q:𝓞 K)=J*L ∧ Prime J ∧ Prime L ∧
      (2:𝓞 K)∣J-1 ∧ (2:𝓞 K)∣L-1 ∧ (3:𝓞 K)∣J+1 ∧ (3:𝓞 K)∣L+1 :=
  normalized_of_period hp ho h3 hdiv (hqk.trans hk)

end HaslerEisensteinJacobi
#print axioms HaslerEisensteinJacobi.normalized