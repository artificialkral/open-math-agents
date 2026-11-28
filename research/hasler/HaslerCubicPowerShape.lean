import HaslerSquareStrip

namespace HaslerCubicPowerShape

/-- A square with prime root successor admits no odd proper power
representation. The proof transfers the odd exponent through the square
and factors the successor by its base plus one. -/
theorem not_odd_power {s t j : ℕ} (hs : 1<s) (hprime : (s+1).Prime)
    (hj : Odd j) (hj1 : 1<j) : s^2 ≠ t^j := by
  intro h
  have hsq : IsSquare (t^j) := ⟨s, by rw [←h,pow_two]⟩
  have hroot : IsSquare t := by
    apply Nat.isSquare_iff_even_factorization.mpr
    intro l hl
    have he := Nat.isSquare_iff_even_factorization.mp hsq l hl
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at he
    exact (Nat.even_mul.mp he).resolve_left (Nat.not_even_iff_odd.mpr hj)
  obtain ⟨b,hb⟩ := hroot
  have hs_eq : s=b^j := by
    apply (Nat.pow_left_inj (by decide : 2≠0)).mp
    simpa only [hb,←pow_two,←pow_mul,Nat.mul_comm] using h
  have hb1 : 1<b := by
    by_contra! hh
    have hle := Nat.pow_le_pow_left hh j
    rw [one_pow,←hs_eq] at hle
    omega
  have hd : b+1∣s+1 := by simpa [hs_eq] using hj.nat_add_dvd_pow_add_pow b 1
  rcases (Nat.dvd_prime hprime).mp hd with he|he
  · omega
  · have ht := (Nat.pow_lt_pow_iff_right hb1).mpr hj1
    rw [pow_one,←hs_eq] at ht
    omega

/-- Every exponent of a nontrivial perfect-power representation in the
strict cubic exception is a power of two. -/
theorem dyadic_exponent {k p e t j : ℕ} (hk : 1<k) (hh : k^4-1∣2^k-1)
    (hp : p.Prime) (hp2 : p≠2) (he : 0<e) (hd : p^e∣orderOf (2:ZMod (k-1)))
    (hp2k : (p^e)^2∣k) (hsmall : k<(2*p^e)^3) (ht : k=t^j) :
    ∃ a : ℕ, j=2^a := by
  obtain ⟨s,_,hks,hprime,_,_⟩ := HaslerSquareStrip.cubic_exception_strip hk hh hp hp2 he hd hp2k hsmall
  have hs : 1<s := by
    by_contra! hs
    have hl := Nat.pow_le_pow_left hs 2
    rw [one_pow,←hks] at hl
    omega
  have hj : j≠0 := by rintro rfl; simp at ht; omega
  refine ⟨j.primeFactorsList.length,Nat.eq_prime_pow_of_unique_prime_dvd hj (p:=2) ?_⟩
  intro q hq hqj
  by_contra hq2
  obtain ⟨z,hz⟩ := hqj
  apply not_odd_power (t:=t^z) hs hprime (hq.odd_of_ne_two hq2) hq.one_lt
  rw [←hks,ht,hz,Nat.mul_comm q z,pow_mul]

/-- The cubic H1 bound holds for any odd proper power, including powers
that are also perfect squares. -/
theorem cubic_bound {k p e t j : ℕ} (hk : 1<k) (hh : k^4-1∣2^k-1)
    (hp : p.Prime) (hp2 : p≠2) (he : 0<e) (hd : p^e∣orderOf (2:ZMod (k-1)))
    (hp2k : (p^e)^2∣k) (ht : k=t^j) (ho : Odd j) (hj : 1<j) :
    (2*p^e)^3≤k := by
  by_contra! hsmall
  obtain ⟨a,ha⟩ := dyadic_exponent hk hh hp hp2 he hd hp2k hsmall ht
  cases a with
  | zero => simp at ha; omega
  | succ a =>
    have hodd := Nat.not_even_iff_odd.mpr ho
    apply hodd
    rw [ha,pow_succ]; exact even_iff_two_dvd.mpr (dvd_mul_left _ _)

#print axioms not_odd_power
#print axioms dyadic_exponent
#print axioms cubic_bound
end HaslerCubicPowerShape