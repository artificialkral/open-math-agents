import HaslerUnitCircle
import HaslerPolynomialBound
import HaslerNonunitRoots

namespace HaslerLayerPolynomial
open Polynomial

/-- Integer polynomial taking the value of the candidate at the Fermat base. -/
noncomputable def K (H : ℕ) : ℤ[X] := 1-∑ i ∈ Finset.range H, (-X)^i

/-- Both successor factors, with their multiplicities. -/
noncomputable def P (H : ℕ) : ℤ[X] := (K H+1)*((K H)^2+1)

theorem K_identity {H : ℕ} (h4 : 4 ∣ H) : K H*(X+1)=X^H+X := by
  have he : Even H := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)
  have hg := geom_sum_mul (-X : ℤ[X]) H
  rw [he.neg_pow] at hg
  dsimp [K]
  linear_combination hg

theorem P_zero {H : ℕ} (hH : 4 ≤ H) (h4 : 4 ∣ H) : (P H).eval 0 = 1 := by
  have he := congrArg (eval (0:ℤ)) (K_identity h4)
  have hk : (K H).eval 0=0 := by simpa [zero_pow (by omega : H ≠ 0)] using he
  simp [P,hk]

theorem P_monic {H : ℕ} (hH : 4 ≤ H) (h4 : 4 ∣ H) : (P H).Monic := by
  have hlt : (X : ℤ[X]).natDegree < (X^H : ℤ[X]).natDegree := by simp; omega
  have hm : (X+1 : ℤ[X]).Monic := by simpa using (monic_X_add_C (1:ℤ))
  have hpow := (monic_X_pow (R := ℤ) H).add_of_left (degree_lt_degree hlt)
  have hk := hm.of_mul_monic_right ((K_identity h4).symm ▸ hpow)
  have hd := congrArg natDegree (K_identity h4)
  rw [natDegree_mul hk.ne_zero hm.ne_zero,natDegree_add_eq_left_of_natDegree_lt hlt] at hd
  have hlin : (X+1 : ℤ[X]).natDegree = 1 := by simp
  rw [hlin,natDegree_X_pow] at hd
  have hK : 0 < (K H).natDegree := by omega
  apply Monic.mul
  · apply hk.add_of_left
    apply degree_lt_degree
    simpa using hK
  · apply (hk.pow 2).add_of_left
    apply degree_lt_degree
    simp only [natDegree_one,natDegree_pow]
    omega

theorem P_unit_circle {H : ℕ} (hH : 4 ≤ H) (h4 : 4 ∣ H) :
    ∀ z : ℂ, ‖z‖=1 → aeval z (P H) ≠ 0 := by
  intro z hz
  have he := congrArg (aeval z : ℤ[X] →ₐ[ℤ] ℂ) (K_identity h4)
  simp only [map_mul,map_add,aeval_X,map_one,map_pow] at he
  have hm : z = -1 → aeval z (K H) = (1:ℂ)-H := by
    rintro rfl
    simp [K]
  obtain ⟨h₁,h₂⟩ := HaslerUnitCircle.excludes hH h4 hz he hm
  simpa only [P,map_mul,map_add,map_pow,map_one] using
    mul_ne_zero (fun he : aeval z (K H)+1=0 => h₁ (eq_neg_of_add_eq_zero_left he)) h₂

/-- At the integer base x the polynomial evaluates to the natural candidate
and hence gives its true value modulo every modulus, even if x+1 vanishes there. -/
theorem eval_P {H k x d : ℕ} (h4 : 4 ∣ H) (hk : 1 < k) (hx : 1 ≤ x)
    (hC : x^H-1=(k-1)*(x+1)) :
    aeval (x : ZMod d) (P H) = ((k+1)*(k^2+1) : ℕ) := by
  have hn : k*(x+1)=x^H+x := by
    have := Nat.sub_add_cancel hk.le
    have := Nat.sub_add_cancel (Nat.one_le_pow H x hx)
    nlinarith
  have hi : (K H).eval (x : ℤ)=k := by
    have h := congrArg (eval (x:ℤ)) (K_identity h4)
    simp only [eval_mul,eval_add,eval_X,eval_one,eval_pow] at h
    apply mul_right_cancel₀ (by positivity : (x:ℤ)+1≠0)
    exact h.trans (by exact_mod_cast hn.symm)
  have hm : aeval (x : ZMod d) (K H) = k := by
    have h := aeval_algebraMap_apply_eq_algebraMap_eval (A := ZMod d) (x:ℤ) (K H)
    rw [hi] at h
    simpa using h
  simp [P,hm]

/-- Uniform integral bound for the entire common divisor with any fixed
period, as the integer base and the corresponding candidate vary. -/
theorem circle_bound {H R : ℕ} (hH : 4 ≤ H) (h4 : 4 ∣ H) (hR : 0 < R) :
    ∃ B : ℕ, 0<B ∧ ∀ {k x d : ℕ}, 1 < k → 1 ≤ x → x^H-1=(k-1)*(x+1) →
      (x:ZMod d)^R=1 → d ∣ (k+1)*(k^2+1) → d ∣ B := by
  obtain ⟨B,hB,h⟩ := HaslerPolynomialBound.unit_circle (P H) (P_unit_circle hH h4) hR
  refine ⟨B,hB,?_⟩
  intro k x d hk hx hC hper hd
  apply h d x hper
  rw [eval_P h4 hk hx hC]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hd

/-- The analogous uniform obstruction when a positive power of two multiplies
the power of the base in the period equation. -/
theorem nonunit_bound {H a b : ℕ} (hH : 4 ≤ H) (h4 : 4 ∣ H) (ha : 0 < a) (hb : 0 < b) :
    ∃ B : ℕ, Odd B ∧ 0<B ∧ ∀ {k x d : ℕ}, 1 < k → 1 ≤ x → x^H-1=(k-1)*(x+1) →
      (2 : ZMod d)^b*(x:ZMod d)^a=1 → d ∣ (k+1)*(k^2+1) → d ∣ B := by
  obtain ⟨B,ho,hB,h⟩ := HaslerNonunitRoots.nonunit_roots_odd (P H) (P_monic hH h4) ha hb
  refine ⟨B,ho,hB,?_⟩
  intro k x d hk hx hC hper hd
  apply h d x hper
  rw [eval_P h4 hk hx hC]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hd

/-- The reverse power equation also has an odd integral obstruction, since
the successor polynomial has constant coefficient one. -/
theorem power_bound {H a b : ℕ} (hH : 4 ≤ H) (h4 : 4 ∣ H) (ha : 0 < a) (hb : 0 < b) :
    ∃ B : ℕ, Odd B ∧ 0<B ∧ ∀ {k x d : ℕ}, 1 < k → 1 ≤ x → x^H-1=(k-1)*(x+1) →
      (x:ZMod d)^a=(2 : ZMod d)^b → d ∣ (k+1)*(k^2+1) → d ∣ B := by
  have hp : Odd ((P H).coeff 0) := by rw [coeff_zero_eq_eval_zero,P_zero hH h4]; exact odd_one
  obtain ⟨B,ho,hB,h⟩ := HaslerNonunitRoots.power_roots_odd (P H) hp ha hb
  refine ⟨B,ho,hB,?_⟩
  intro k x d hk hx hC hper hd
  apply h d x hper
  rw [eval_P h4 hk hx hC]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hd

#print axioms power_bound
#print axioms nonunit_bound
#print axioms P_zero
#print axioms P_monic
#print axioms P_unit_circle
#print axioms eval_P
#print axioms circle_bound
end HaslerLayerPolynomial