import Mathlib
import OMAStatements.S_mo_124959

/-!
The non-Noetherian pullback was proposed by Neil Strickland in the comments
to MathOverflow 124959. Its ideal of zero-constant-term polynomials is not
finitely generated. Modulo 4, multiplication by a pullback element acts on
this ideal coefficientwise by the multiplier's constant term.
-/

open Polynomial OMA.S_mo_124959

namespace NonNoetherianPullback

private theorem coeff_even (f : pullback) (i : ℕ) (hi : i ≠ 0) :
    (2 : ℤ) ∣ f.val.1.coeff i := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  have hf : f.val.1.map (Int.castRingHom (ZMod 2)) = C f.val.2 := f.property
  have h := congrArg (fun p : Polynomial (ZMod 2) => p.coeff i) hf
  simpa [Polynomial.coeff_map, Polynomial.coeff_C, hi] using h

private def constantZero : Ideal pullback where
  carrier := {f | f.val.1.coeff 0 = 0}
  zero_mem' := Polynomial.coeff_zero 0
  add_mem' {f g} hf hg := by
    change (f.val.1 + g.val.1).coeff 0 = 0
    rw [Polynomial.coeff_add, show f.val.1.coeff 0 = 0 from hf,
      show g.val.1.coeff 0 = 0 from hg, add_zero]
  smul_mem' r f hf := by
    change (r.val.1 * f.val.1).coeff 0 = 0
    rw [Polynomial.mul_coeff_zero, show f.val.1.coeff 0 = 0 from hf, mul_zero]

private def coefficientDivisible (n : ℕ) : Ideal pullback where
  carrier := {f | f.val.1.coeff 0 = 0 ∧ (4 : ℤ) ∣ f.val.1.coeff n}
  zero_mem' := ⟨Polynomial.coeff_zero 0, by change (4 : ℤ) ∣ (0 : Polynomial ℤ).coeff n; simp⟩
  add_mem' {f g} hf hg := by
    change f.val.1.coeff 0 = 0 ∧ (4 : ℤ) ∣ f.val.1.coeff n at hf
    change g.val.1.coeff 0 = 0 ∧ (4 : ℤ) ∣ g.val.1.coeff n at hg
    change (f.val.1 + g.val.1).coeff 0 = 0 ∧ (4 : ℤ) ∣ (f.val.1 + g.val.1).coeff n
    simp only [Polynomial.coeff_add]
    exact ⟨by rw [hf.1, hg.1, add_zero], dvd_add hf.2 hg.2⟩
  smul_mem' r f hf := by
    change f.val.1.coeff 0 = 0 ∧ (4 : ℤ) ∣ f.val.1.coeff n at hf
    change (r.val.1 * f.val.1).coeff 0 = 0 ∧ (4 : ℤ) ∣ (r.val.1 * f.val.1).coeff n
    refine ⟨by rw [Polynomial.mul_coeff_zero, hf.1, mul_zero], ?_⟩
    rw [Polynomial.coeff_mul]
    apply Finset.dvd_sum
    rintro ⟨i, j⟩ hij
    have hsum : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hj : j = 0
    · subst j
      simp [hf.1]
    by_cases hi : i = 0
    · have hje : j = n := by omega
      rw [hje]
      exact dvd_mul_of_dvd_right hf.2 _
    · obtain ⟨a, ha⟩ := coeff_even r i hi
      obtain ⟨b, hb⟩ := coeff_even f j hj
      rw [ha, hb]
      exact ⟨a * b, by ring⟩

private noncomputable def evenMonomial (n : ℕ) : pullback :=
  ⟨(monomial n 2, 0), by
    change (monomial n (2 : ℤ)).map (Int.castRingHom (ZMod 2)) = C 0
    rw [Polynomial.map_monomial]
    have hzero : (Int.castRingHom (ZMod 2)) 2 = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd 2 2).2 (by decide)
    rw [hzero]
    simp⟩

theorem _root_.OMA.solution : type_of% @OMA.S_mo_124959.main := by
  intro h
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg _).mp h constantZero
  let n := s.sup (fun f => f.val.1.natDegree) + 1
  have hspan : Ideal.span (s : Set pullback) ≤ coefficientDivisible n := by
    apply Ideal.span_le.mpr
    intro f hf
    have hmem : f ∈ constantZero := hs ▸ Ideal.subset_span hf
    change f.val.1.coeff 0 = 0 at hmem
    change f.val.1.coeff 0 = 0 ∧ (4 : ℤ) ∣ f.val.1.coeff n
    have hdeg : f.val.1.natDegree < n :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun g : pullback => g.val.1.natDegree) hf)
    exact ⟨hmem, by rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]; exact dvd_zero _⟩
  have hw : evenMonomial n ∈ constantZero := by
    change (monomial n (2 : ℤ)).coeff 0 = 0
    have hn : n ≠ 0 := Nat.succ_ne_zero _
    simp [Polynomial.coeff_monomial, hn]
  have hbad : evenMonomial n ∈ coefficientDivisible n := hspan (hs.symm ▸ hw)
  have hdiv : (4 : ℤ) ∣ (monomial n (2 : ℤ)).coeff n := hbad.2
  norm_num [Polynomial.coeff_monomial] at hdiv

end NonNoetherianPullback

#print axioms OMA.solution
