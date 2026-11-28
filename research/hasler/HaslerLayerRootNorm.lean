import HaslerLayerPolynomial
import HaslerResultantHeight
import Mathlib.Analysis.Polynomial.MahlerMeasure

namespace HaslerLayerRootNorm

open Polynomial HaslerLayerPolynomial

/-- A root of either successor comes from a value of K of absolute value one.
The multiplied identity thus bounds the high power using only a linear term. -/
private theorem root_power_linear {H : ℕ} (h4 : 4 ∣ H) {z : ℂ} (hz : aeval z (P H)=0) :
    ‖z‖^H ≤ 2*‖z‖+1 := by
  let w := aeval z (K H)
  have hw : (w+1)*(w^2+1)=0 := by simpa only [P,map_mul,map_add,map_one,map_pow] using hz
  have hu : ‖w‖=1 := by
    rcases mul_eq_zero.mp hw with h | h
    · rw [eq_neg_of_add_eq_zero_left h]
      simp
    · have h2 := eq_neg_of_add_eq_zero_left h
      have h4w : w^4=1 := by rw [show 4=2*2 by decide,pow_mul,h2]; norm_num
      exact Complex.norm_eq_one_of_pow_eq_one h4w (by decide)
  have hi := congrArg (aeval z : ℤ[X] →ₐ[ℤ] ℂ) (K_identity h4)
  simp only [map_mul,aeval_X,map_add,map_one,map_pow] at hi
  change w*(z+1)=z^H+z at hi
  have he : z^H = w*(z+1)-z := by linear_combination -hi
  calc
    ‖z‖^H = ‖z^H‖ := (norm_pow ..).symm
    _ = ‖w*(z+1)-z‖ := by rw [he]
    _ ≤ ‖w*(z+1)‖+‖z‖ := norm_sub_le _ _
    _ = ‖z+1‖+‖z‖ := by rw [norm_mul,hu,one_mul]
    _ ≤ (‖z‖+‖(1:ℂ)‖)+‖z‖ := by gcongr; exact norm_add_le _ _
    _ = 2*‖z‖+1 := by rw [norm_one]; ring

/-- The powers of all successor roots approach the unit disk uniformly as H
grows. Together with the degree this also bounds the Mahler measure by 27. -/
theorem norm_pow_le_three {H : ℕ} (hH : 4 ≤ H) (h4 : 4 ∣ H) {z : ℂ}
    (hz : aeval z (P H)=0) : ‖z‖^(H-1) ≤ 3 := by
  by_cases hr : ‖z‖ ≤ 1
  · exact (pow_le_one₀ (norm_nonneg _) hr).trans (by norm_num)
  · have hmul := root_power_linear h4 hz
    rw [show H = (H-1)+1 by omega,pow_succ] at hmul
    by_contra! hb
    have hp := mul_pos (sub_pos.mpr hb) (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_of_not_ge hr))
    linarith

theorem norm_lt_two {H : ℕ} (hH : 4 ≤ H) (h4 : 4 ∣ H) {z : ℂ} (hz : aeval z (P H)=0) :
    ‖z‖ < 2 := by
  have h := norm_pow_le_three hH h4 hz
  by_contra! hn
  have hpow : (2:ℝ)^2 ≤ ‖z‖^(H-1) :=
    (pow_le_pow_left₀ (by norm_num) hn 2).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  linarith

theorem degree_P {H : ℕ} (hH : 4 ≤ H) (h4 : 4 ∣ H) :
    (P H).natDegree = 3*(H-1) := by
  have hlt : (X : ℤ[X]).natDegree < (X^H : ℤ[X]).natDegree := by simp; omega
  have hm : (X+1 : ℤ[X]).Monic := by simpa using (monic_X_add_C (1:ℤ))
  have hpow := (monic_X_pow (R := ℤ) H).add_of_left (degree_lt_degree hlt)
  have hk := hm.of_mul_monic_right ((K_identity h4).symm ▸ hpow)
  have hd := congrArg natDegree (K_identity h4)
  rw [natDegree_mul hk.ne_zero hm.ne_zero,natDegree_add_eq_left_of_natDegree_lt hlt] at hd
  have hlin : (X+1 : ℤ[X]).natDegree = 1 := by simp
  rw [hlin,natDegree_X_pow] at hd
  have hK : 0 < (K H).natDegree := by omega
  have hK2 : 0 < ((K H)^2).natDegree := by rw [natDegree_pow]; omega
  have h1 : (1:ℤ[X]).natDegree < (K H).natDegree := by simpa using hK
  have h2 : (1:ℤ[X]).natDegree < ((K H)^2).natDegree := by simpa using hK2
  have hL := hk.add_of_left (degree_lt_degree h1)
  have hQ := (hk.pow 2).add_of_left (degree_lt_degree h2)
  rw [P,natDegree_mul hL.ne_zero hQ.ne_zero,natDegree_add_eq_left_of_natDegree_lt h1,
    natDegree_add_eq_left_of_natDegree_lt h2,natDegree_pow]
  omega

/-- The Mahler measure of the entire successor polynomial is bounded by an
absolute constant for every allowed layer exponent. -/
theorem mahler_le {H : ℕ} (hH : 4 ≤ H) (h4 : 4 ∣ H) :
    ((P H).map (algebraMap ℤ ℂ)).mahlerMeasure ≤ 27 := by
  let F := (P H).map (algebraMap ℤ ℂ)
  have hm : F.Monic := (P_monic hH h4).map _
  have hc : F.roots.card = 3*(H-1) := by
    rw [splits_iff_card_roots.mp (IsAlgClosed.splits F)]
    exact (natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ) _).trans
      (degree_P hH h4)
  have hs (S : Multiset ℂ) (hS : ∀ z ∈ S, z ∈ F.roots) :
      (S.map (fun z => max 1 ‖z‖)).prod^(H-1) ≤ 3^S.card := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons z S IH =>
      have hz := (mem_roots hm.ne_zero).mp (hS z (by simp))
      have he : aeval z (P H)=0 := by
        simpa only [F,IsRoot,eval_map,aeval_def] using hz
      have hb : (max 1 ‖z‖)^(H-1) ≤ 3 := by
        rcases le_total ‖z‖ 1 with h|h
        · rw [max_eq_left h,one_pow]; norm_num
        · rw [max_eq_right h]; exact norm_pow_le_three hH h4 he
      have ht := IH (fun a ha => hS a (Multiset.mem_cons_of_mem ha))
      simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,mul_pow,pow_succ']
      exact mul_le_mul hb ht (pow_nonneg (Multiset.prod_nonneg (by
        intro a ha
        obtain ⟨w,_,rfl⟩ := Multiset.mem_map.mp ha
        exact zero_le_one.trans (le_max_left _ _))) _) (by norm_num)
  have hprod := hs F.roots (fun _ h => h)
  rw [hc,mul_comm 3,pow_mul] at hprod
  change F.mahlerMeasure ≤ 27
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,hm.leadingCoeff,norm_one,one_mul]
  by_contra! hlt
  have hstrict := pow_lt_pow_left₀ hlt (by norm_num : (0:ℝ)≤27) (by omega : H-1≠0)
  rw [show (27:ℝ)=3^3 by norm_num,←pow_mul,mul_comm,pow_mul] at hstrict
  exact (not_lt_of_ge hprod) hstrict

/-- Explicit height bound on the actual common divisor for every positive
base exponent, uniformly in its nonnegative power-of-two shift. -/
theorem affine_bound {H a b d k x : ℕ} (hH : 4 ≤ H) (h4 : 4 ∣ H) (ha : 0<a)
    (hk : 1 < k) (hx : 1 ≤ x) (hC : x^H-1=(k-1)*(x+1))
    (hper : (2 : ZMod d)^b*(x:ZMod d)^a=1) (hd : d ∣ (k+1)*(k^2+1)) :
    d ≤ 2^(3*(H-1)*(a+b+1)) := by
  have h := HaslerResultantHeight.affine_bound_explicit (P H) (P_monic hH h4)
    (P_unit_circle hH h4) (fun _ hz => (norm_lt_two hH h4 hz).le) a b d x ha hper
    ((eval_P h4 hk hx hC).trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
  rwa [degree_P hH h4] at h

/-- The sharper height estimate separates the base exponent from the layer
width. Its factor 27 per unit of the base exponent is absolute. -/
theorem affine_bound_sharp {H a b d k x : ℕ} (hH : 4 ≤ H) (h4 : 4 ∣ H) (ha : 0<a)
    (hk : 1 < k) (hx : 1 ≤ x) (hC : x^H-1=(k-1)*(x+1))
    (hper : (2 : ZMod d)^b*(x:ZMod d)^a=1) (hd : d ∣ (k+1)*(k^2+1)) :
    d ≤ 2^(3*(H-1)*(b+1)+5*a) := by
  have h := HaslerResultantHeight.affine_bound_root_power (P H) (P_monic hH h4)
    (P_unit_circle hH h4) (M:=3) (j:=H-1) (r:=3) (by decide) (by omega)
    (by rw [degree_P hH h4,mul_comm]) (fun _ hz => norm_pow_le_three hH h4 hz)
    a b d x ha hper ((eval_P h4 hk hx hC).trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
  calc
    d ≤ (2^((H-1)*(b+1))*3^a)^3 := h
    _ = 2^(3*(H-1)*(b+1))*27^a := by
      rw [mul_pow,←pow_mul,←pow_mul,mul_comm a 3,pow_mul 3 3 a]
      congr 2; ring
    _ ≤ 2^(3*(H-1)*(b+1))*(2^5)^a := by gcongr; decide
    _ = _ := by rw [←pow_mul,←pow_add]

#print axioms affine_bound_sharp
#print axioms affine_bound
#print axioms mahler_le
#print axioms norm_pow_le_three
#print axioms norm_lt_two
#print axioms degree_P
end HaslerLayerRootNorm