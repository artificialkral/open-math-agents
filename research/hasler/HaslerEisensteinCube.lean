import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

open NumberField IsCyclotomicExtension

namespace HaslerEisensteinCube

abbrev K := CyclotomicField 3 ℚ
local instance : IsCyclotomicExtension {3} ℚ K := by
  let : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension (n := 3) (K := ℚ)

noncomputable abbrev eta : 𝓞 K := (zeta_spec 3 ℚ K).toInteger

private abbrev residue {R : Type*} [CommRing R] (p : R) :=
  Ideal.Quotient.mk (Ideal.span ({p} : Set R))

private theorem residue_eq_zero {R : Type*} [CommRing R] (p x : R) :
    residue p x = 0 ↔ p ∣ x := by
  exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

private theorem residue_eq {R : Type*} [CommRing R] (p x y : R) :
    residue p x = residue p y ↔ p ∣ x - y := by
  rw [← residue_eq_zero, map_sub, sub_eq_zero]

private theorem two_not_dvd_one : ¬ (2 : 𝓞 K) ∣ 1 := by
  intro h
  have h' := (isUnit_of_dvd_one h).map (Algebra.norm ℤ)
  have he : Module.finrank ℤ (𝓞 K) ≠ 0 := by
    rw [RingOfIntegers.rank]
    exact Module.finrank_pos.ne'
  have hu : IsUnit ((2 : ℤ) ^ Module.finrank ℤ (𝓞 K)) := by
    have hN : Algebra.norm ℤ (2 : 𝓞 K) = (2 : ℤ) ^ Module.finrank ℤ (𝓞 K) :=
      Algebra.norm_natCast ℤ 2
    rwa [hN] at h'
  have := (isUnit_pow_iff he).mp hu
  norm_num [Int.isUnit_iff] at this

/-- The primary congruence modulo 3 and the residue 1 modulo 2 cannot
simultaneously normalize an associate of w + ζ in the indicated class of w. -/
theorem no_normalized_factorization_int
    (w : ℤ) (hw2 : (2 : ℤ) ∣ w) (hw3 : (3 : ℤ) ∣ w - 1)
    (u : (𝓞 K)ˣ) (β : 𝓞 K)
    (hα : (w : 𝓞 K) + eta = (u : 𝓞 K) * β)
    (hβ2 : (2 : 𝓞 K) ∣ β - 1)
    (hβ3 : ∃ n : ℤ, (3 : 𝓞 K) ∣ β - n) : False := by
  let e : (𝓞 K)ˣ := ((zeta_spec 3 ℚ K).toInteger_isPrimitiveRoot.isUnit (by decide)).unit
  have he : (e : 𝓞 K) = eta := rfl
  have heq : eta ^ 2 + eta + 1 = 0 :=
    Rat.Three.eta_sq_add_eta_add_one (zeta_spec 3 ℚ K)
  let f := residue (3 : 𝓞 K)
  have hf : f 3 = 0 := (residue_eq_zero _ _).2 dvd_rfl
  obtain ⟨v3, hv3⟩ := hw3
  have hw' : (w : 𝓞 K) = 3 * (v3 : 𝓞 K) + 1 := by exact_mod_cast (show w = 3 * v3 + 1 by omega)
  have hwf : f w = 1 := by rw [hw', map_add, map_mul, hf, zero_mul, map_one, zero_add]
  obtain ⟨n, hn⟩ := hβ3
  have hn' := (residue_eq _ _ _).2 hn
  change f β = f (n : 𝓞 K) at hn'
  have hprod := congrArg f hα
  rw [map_add, map_mul, hwf, hn'] at hprod
  have hpoly := congrArg f heq
  simp only [map_add, map_pow, map_zero, map_one] at hpoly
  let Z := f ((e * u : (𝓞 K)ˣ) : 𝓞 K)
  let N := f (n : 𝓞 K)
  have hzn : Z * N = -1 := by
    dsimp only [Z, N, Units.val_mul]
    rw [map_mul, he]
    linear_combination hpoly - f eta * hprod
  have hn3 : (3 : ℤ) ∣ n ^ 3 - n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simp only [Int.cast_sub, Int.cast_pow, ZMod.pow_card, sub_self]
  obtain ⟨c, hc⟩ := hn3
  have hc' : (n : 𝓞 K) ^ 3 - (n : 𝓞 K) = 3 * (c : 𝓞 K) := by exact_mod_cast hc
  have hcube : N ^ 3 = N := by
    have h := congrArg f hc'
    rw [map_sub, map_pow, map_mul, hf, zero_mul, sub_eq_zero] at h
    exact h
  have hNsq : N ^ 2 = 1 := by linear_combination (N ^ 2 - 1) * hzn - Z * hcube
  have hZ : Z = -N := by linear_combination N * hzn - Z * hNsq
  have h3dvd : (3 : 𝓞 K) ∣ ((e * u : (𝓞 K)ˣ) : 𝓞 K) - ((-n : ℤ) : 𝓞 K) := by
    apply (residue_eq _ _ _).1
    simpa only [Int.cast_neg, map_neg] using hZ
  have hlam : (eta - 1) ^ 2 ∣ (3 : 𝓞 K) := by
    refine ⟨-eta ^ 2, ?_⟩
    have he3 : eta ^ 3 = 1 := (zeta_spec 3 ℚ K).toInteger_cube_eq_one
    linear_combination eta ^ 2 * heq - 3 * he3
  have hunit := Rat.Three.eq_one_or_neg_one_of_unit_of_congruent
    (zeta_spec 3 ℚ K) (e * u) ⟨-n, hlam.trans h3dvd⟩
  let g := residue (2 : 𝓞 K)
  have hg : g 2 = 0 := (residue_eq_zero _ _).2 dvd_rfl
  obtain ⟨v, hv⟩ := hw2
  have hwg : g w = 0 := by
    have hwv : (w : 𝓞 K) = 2 * (v : 𝓞 K) := by exact_mod_cast hv
    rw [hwv, map_mul, hg, zero_mul]
  have hbg : g β = 1 := by
    simpa only [map_one] using (residue_eq _ _ _).2 hβ2
  have hgu := congrArg g hα
  rw [map_add, map_mul, hwg, hbg, zero_add, mul_one] at hgu
  have hgu2 : g (((e * u : (𝓞 K)ˣ)) : 𝓞 K) = g eta ^ 2 := by
    rw [Units.val_mul, map_mul, he, ← hgu, pow_two]
  have hg2 : (2 : 𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)}) = 0 := by
    calc (2 : 𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)}) = g (1 + 1) := by rw [map_add, map_one]; norm_num
         _ = 0 := by simpa only [one_add_one_eq_two] using hg
  have hgq := congrArg g heq
  simp only [map_add, map_pow, map_one, map_zero] at hgq
  have hsq : g eta ^ 2 = 1 := by
    rcases hunit with h | h
    · rw [← hgu2, h, Units.val_one, map_one]
    · rw [← hgu2, h, Units.val_neg, Units.val_one, map_neg, map_one]
      linear_combination -hg2
  have hzero : g eta = 0 := by linear_combination hgq - hsq - hg2
  have hone : g 1 = 0 := by rw [map_one, ← hsq, hzero, zero_pow (by decide)]
  exact two_not_dvd_one ((residue_eq_zero _ _).1 hone)

theorem no_normalized_factorization
    (w : ℕ) (hw2 : Even w) (hw3 : w % 3 = 1)
    (u : (𝓞 K)ˣ) (β : 𝓞 K)
    (hα : (w : 𝓞 K) + eta = (u : 𝓞 K) * β)
    (hβ2 : (2 : 𝓞 K) ∣ β - 1)
    (hβ3 : ∃ n : ℤ, (3 : 𝓞 K) ∣ β - n) : False := by
  apply no_normalized_factorization_int (w : ℤ) _ _ u β _ hβ2 hβ3
  · obtain ⟨t, ht⟩ := hw2
    exact ⟨t, by exact_mod_cast (show w = 2 * t by omega)⟩
  · exact ⟨(w / 3 : ℕ), by omega⟩
  · exact_mod_cast hα

#print axioms no_normalized_factorization_int
#print axioms no_normalized_factorization

end HaslerEisensteinCube