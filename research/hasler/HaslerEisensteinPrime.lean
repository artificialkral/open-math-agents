import HaslerCubicJacobi
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

namespace HaslerEisensteinPrime
open NumberField

private theorem two_factors {p a b : ℕ} (hp : p.Prime) (h : a*b=p^2)
    (ha : a≠1) (hb : b≠1) : a=p ∧ b=p := by
  have hd : a∣p^2 := h ▸ dvd_mul_right _ _
  obtain ⟨e,he,hae⟩ := (Nat.dvd_prime_pow hp).mp hd
  interval_cases e
  · simp_all
  · rw [pow_one] at hae
    refine ⟨hae,?_⟩
    rw [hae,pow_two] at h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  · rw [hae] at h
    have H : p^2*b=p^2*1 := by simpa using h
    exact (hb (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) H)).elim

/-- In a quadratic number field, two nonunit integral factors of a rational
prime both have absolute ideal norm equal to that prime and hence are prime elements. -/
theorem quadratic_factors {K : Type*} [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K=2) {q : ℕ} (hq : q.Prime) {J L : 𝓞 K}
    (hprod : J*L=(q:𝓞 K)) (hJ : ¬ IsUnit J) (hL : ¬ IsUnit L) :
    (Ideal.span {J}).absNorm=q ∧ (Ideal.span {L}).absNorm=q ∧ Prime J ∧ Prime L := by
  have h : (Ideal.span {J}).absNorm * (Ideal.span {L}).absNorm=q^2 := by
    rw [←map_mul,Ideal.span_singleton_mul_span_singleton,hprod,Ideal.absNorm_span_natCast,
      RingOfIntegers.rank,hdegree]
  have nonunit (v : 𝓞 K) (hv : ¬IsUnit v) : (Ideal.span {v}).absNorm≠1 :=
    fun H => hv (Ideal.span_singleton_eq_top.mp (Ideal.absNorm_eq_one_iff.mp H))
  obtain ⟨hv,hw⟩ := two_factors hq h (nonunit J hJ) (nonunit L hL)
  have hir : Irreducible q := Nat.irreducible_iff_prime.mpr (Nat.prime_iff.mp hq)
  exact ⟨hv,hw,Ideal.prime_of_irreducible_absNorm_span (hv ▸ hir),
    Ideal.prime_of_irreducible_absNorm_span (hw ▸ hir)⟩

/-- Prime transfer for the two Jacobi factors in the Eisenstein integers. -/
theorem factors {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {q : ℕ} (hq : q.Prime) {J L : 𝓞 K} (hp : J*L=(q:𝓞 K))
    (hJ : ¬ IsUnit J) (hL : ¬ IsUnit L) : Prime J ∧ Prime L := by
  have H : Module.finrank ℚ K=2 := by
    rw [IsCyclotomicExtension.Rat.finrank 3 K,Nat.totient_prime Nat.prime_three]
  exact (quadratic_factors H hq hp hJ hL).2.2

end HaslerEisensteinPrime
#print axioms HaslerEisensteinPrime.quadratic_factors
#print axioms HaslerEisensteinPrime.factors