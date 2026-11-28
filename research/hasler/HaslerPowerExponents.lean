import HaslerMergedLadder
import Mathlib.NumberTheory.Fermat

namespace HaslerPowerExponents

private theorem cast_one {x p : ℕ} (hx : 0 < x) :
    p ∣ x-1 ↔ (x : ZMod p) = 1 := by
  rw [← Nat.modEq_iff_dvd' hx]
  exact (ZMod.natCast_eq_natCast_iff 1 x p).symm.trans (by simp [eq_comm])

/-- Each p-th powering adds a factor p to a difference already divisible by p. -/
private theorem amplify {x p : ℕ} (hx : 0 < x) (hp : p ∣ x-1) (e : ℕ) :
    p^(e+1) ∣ x^(p^e)-1 := by
  induction e with
  | zero => simpa using hp
  | succ e ih =>
    let y := x^(p^e)
    have hy : 0 < y := pow_pos hx _
    have hy1 : (y : ZMod p) = 1 :=
      (cast_one hy).mp ((dvd_pow_self p (by omega : e+1 ≠ 0)).trans ih)
    let S := ∑ i ∈ Finset.range p, y^i
    have hS : p ∣ S := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simp [S, Nat.cast_sum, hy1]
    have hfact := geom_sum_mul_of_one_le (show 1 ≤ y from hy) p
    calc
      p^(e+1+1) = p * p^(e+1) := pow_succ' _ _
      _ ∣ S*(y-1) := Nat.mul_dvd_mul hS ih
      _ = y^p-1 := hfact
      _ = x^(p^(e+1))-1 := by rw [pow_succ p e, pow_mul]

/-- Reverse Frobenius from the exponent and then lift from the base. -/
theorem power_exponent_lift {s j p e : ℕ} (hs : 0 < s) (hp : p.Prime)
    (he : p^e ∣ j) (h : p ∣ s^j-1) : p^(e+1) ∣ s^j-1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, hb⟩ := he
  have hej : j = b*p^e := hb.trans (Nat.mul_comm _ _)
  rw [hej,pow_mul] at h ⊢
  apply amplify (pow_pos hs _)
  apply (cast_one (pow_pos hs _)).mpr
  have h1 := (cast_one (pow_pos (pow_pos hs b) (p^e))).mp h
  rw [Nat.cast_pow,ZMod.pow_card_pow] at h1
  exact h1

/-- A common prime of the power exponent and the Hasler modulus must
have at least the stated multiplicity in its own base-two Fermat quotient. -/
theorem hasler_power_exponent {k s j p e : ℕ} (hk : 1 < k) (hks : k = s^j)
    (hh : k^4-1 ∣ 2^k-1) (hp : p.Prime) (he : p^e ∣ j) (h : p ∣ k^4-1) :
    p^(e+1) ∣ 2^(p-1)-1 := by
  have hs : 0 < s := by
    by_contra! hn
    have hz : s = 0 := by omega
    rcases j with _ | j <;> simp [hks,hz] at hk
  apply HaslerPartial.hasler_prime_power_fermat hk hp (by omega) _ hh
  have hkj : k^4 = (s^4)^j := by rw [hks, ← pow_mul, ← pow_mul, Nat.mul_comm j 4]
  rw [hkj] at h ⊢
  exact power_exponent_lift (pow_pos hs _) hp he h


/-- A prime power in a dyadic Mersenne number belongs to a single Fermat layer. -/
private theorem layer {p e t : ℕ} (hp : p.Prime)
    (h : p^(e+1) ∣ 2^(2^t)-1) : ∃ i < t, p^(e+1) ∣ Nat.fermatNumber i := by
  let R := Finset.range t
  have hprod : ∏ i ∈ R, Nat.fermatNumber i = 2^(2^t)-1 := by
    rw [Nat.prod_fermatNumber, Nat.fermatNumber]
    omega
  rw [← hprod] at h
  obtain ⟨i,hi,hpi⟩ := (hp.prime.dvd_finsetProd_iff Nat.fermatNumber).mp
    ((dvd_pow_self p (by omega : e+1 ≠ 0)).trans h)
  refine ⟨i,Finset.mem_range.mp hi,?_⟩
  have hcop : p.Coprime (∏ j ∈ R.erase i, Nat.fermatNumber j) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    exact (Nat.coprime_fermatNumber_fermatNumber (Finset.ne_of_mem_erase hj).symm).coprime_dvd_left hpi
  rw [← Finset.mul_prod_erase R Nat.fermatNumber hi] at h
  exact (hcop.pow_left (e+1)).dvd_mul_right.mp h

/-- For a dyadic predecessor, the extra multiplicity occurs in one Fermat number. -/
theorem predecessor_exponent_layer {s j k p e t : ℕ} (hk : 1 < k) (hks : k = s^j)
    (hd : orderOf (2 : ZMod (k-1)) = 2^t) (hp : p.Prime)
    (hej : p^e ∣ j) (hpk : p ∣ k-1) : ∃ i < t, p^(e+1) ∣ Nat.fermatNumber i := by
  have hs : 0 < s := by
    by_contra! hn
    have hz : s = 0 := by omega
    rcases j with _ | j <;> simp [hks,hz] at hk
  have hpower := power_exponent_lift hs hp hej (hks ▸ hpk)
  exact layer hp ((hks ▸ hpower : p^(e+1) ∣ k-1).trans
    (HaslerPartial.predecessor_dvd_mersenne_of_dyadic_order hd le_rfl))

/-- No Fermat prime in the predecessor can divide a power exponent of k. -/
theorem fermat_prime_avoids_exponent {s j k t b : ℕ} (hk : 1 < k) (hks : k = s^j)
    (hd : orderOf (2 : ZMod (k-1)) = 2^t) (hp : (Nat.fermatNumber b).Prime)
    (hpk : Nat.fermatNumber b ∣ k-1) : ¬ Nat.fermatNumber b ∣ j := by
  intro hj
  obtain ⟨i,_,h⟩ := predecessor_exponent_layer hk hks hd hp (by simpa using hj :
    Nat.fermatNumber b ^ 1 ∣ j) hpk
  have hdvd := (dvd_pow_self (Nat.fermatNumber b) (by decide : 1+1 ≠ 0)).trans h
  by_cases hbi : b = i
  · subst i
    have hle := Nat.le_of_dvd hp.pos h
    exact (not_lt_of_ge hle) (by simpa using
      (Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 1+1)))
  · exact hp.not_dvd_one (by simpa [(Nat.coprime_fermatNumber_fermatNumber hbi).gcd_eq_one]
                              using Nat.dvd_gcd (dvd_refl _) hdvd)

/-- Only the predecessor hypotheses of R2.H2 enter this exponent exclusion. -/
theorem h2_exponent_coprime {s j k t : ℕ} (hk : 1 < k) (hks : k = s^j)
    (ht : 5 ≤ t) (hd : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k) :
    j.Coprime 255 := by
  have h255 := HaslerPartial.h2_predecessor_dvd_255 hk ht hd hdk
  have h3 := fermat_prime_avoids_exponent (b := 0) hk hks hd (by decide)
    ((by decide : Nat.fermatNumber 0 ∣ 255).trans h255)
  have h5 := fermat_prime_avoids_exponent (b := 1) hk hks hd (by decide)
    ((by decide : Nat.fermatNumber 1 ∣ 255).trans h255)
  have h17 := fermat_prime_avoids_exponent (b := 2) hk hks hd (by decide)
    ((by decide : Nat.fermatNumber 2 ∣ 255).trans h255)
  change j.Coprime ((3*5)*17)
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.mul_right
    · exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).2 h3).symm
    · exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).2 h5).symm
  · exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 17)).2 h17).symm

end HaslerPowerExponents
#print axioms HaslerPowerExponents.power_exponent_lift
#print axioms HaslerPowerExponents.hasler_power_exponent
#print axioms HaslerPowerExponents.predecessor_exponent_layer
#print axioms HaslerPowerExponents.fermat_prime_avoids_exponent
#print axioms HaslerPowerExponents.h2_exponent_coprime
