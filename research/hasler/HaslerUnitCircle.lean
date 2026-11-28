import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HaslerUnitCircle

private theorem unit_coordinates {z : ℂ} (hz : ‖z‖=1) : z.re^2+z.im^2=1 := by
  have h := Complex.sq_norm z
  rw [hz,one_pow,Complex.normSq_apply] at h
  nlinarith only [h]

/-- Neither successor polynomial vanishes on the unit circle, including
the removable point at -1 with its prescribed value. -/
theorem excludes {H : ℕ} {z w : ℂ} (hH : 4 ≤ H) (h4 : 4 ∣ H)
    (hz : ‖z‖=1) (he : w*(z+1)=z^H+z) (hm : z = -1 → w=(1:ℂ)-H) :
    w ≠ -1 ∧ w^2+1 ≠ 0 := by
  by_cases hminus : z = -1
  · rw [hm hminus]
    have hhr : (4:ℝ) ≤ H := by exact_mod_cast hH
    constructor
    · intro heq; have h := congrArg Complex.re heq
      simp at h; linarith
    · intro heq; have h := congrArg Complex.re heq
      simp [pow_two,Complex.mul_re] at h
      nlinarith [sq_nonneg (1-(H:ℝ))]
  have hnorm : ‖w+(w-1)*z‖=1 := by
    rw [show w+(w-1)*z=z^H by linear_combination he,Complex.norm_pow,hz,one_pow]
  have hc := unit_coordinates hz
  have ht := unit_coordinates hnorm
  constructor
  · rintro rfl
    simp [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] at ht
    have hr : z.re = -1 := by nlinarith only [ht,hc]
    have hi : z.im = 0 := by rw [hr] at hc; nlinarith only [hc]
    apply hminus
    apply Complex.ext <;> simp [hr,hi]
  intro hbad
  have hw : w^2 = -1 := by linear_combination hbad
  have hzw : z ≠ w := by
    rintro rfl
    obtain ⟨n,hn⟩ := h4
    have hp : z^H=1 := by
      rw [hn,pow_mul,show (4:ℕ)=2*2 by decide,pow_mul,hw]
      simp
    rw [hp] at he
    have hfalse : (2:ℂ)=0 := by linear_combination hw-he
    exact (by norm_num : (2:ℂ) ≠ 0) hfalse
  have hroot : w=Complex.I ∨ w= -Complex.I := sq_eq_sq_iff_eq_or_eq_neg.mp
    (hw.trans Complex.I_sq.symm)
  rcases hroot with rfl | rfl
  · simp [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] at ht
    have hxy : z.im = z.re+1 := by nlinarith only [ht,hc]
    have hprod : z.re*(z.re+1) = 0 := by rw [hxy] at hc; nlinarith only [hc]
    rcases mul_eq_zero.mp hprod with h0|hn
    · apply hzw; apply Complex.ext <;> simp [h0,hxy]
    · have h1 : z.re = -1 := by linarith
      apply hminus; apply Complex.ext <;> simp [h1,hxy]
  · simp [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] at ht
    have hxy : z.im = -(z.re+1) := by nlinarith only [ht,hc]
    have hprod : z.re*(z.re+1) = 0 := by rw [hxy] at hc; nlinarith only [hc]
    rcases mul_eq_zero.mp hprod with h0|hn
    · apply hzw; apply Complex.ext <;> simp [h0,hxy]
    · have h1 : z.re = -1 := by linarith
      apply hminus; apply Complex.ext <;> simp [h1,hxy]

end HaslerUnitCircle
#print axioms HaslerUnitCircle.excludes
