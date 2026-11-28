import HaslerFermatSubsetPeriod
import HaslerLocalWitness

namespace HaslerWholeWitness
open HaslerWholeSuccessor HaslerFermatSubsetPeriod
open private order_test from HaslerOrderInterface

/-- A short multiple of the predecessor period misses an actual prime
order whenever the successor passes at a coprime exponent. -/
theorem escape (S : Finset ℕ) {a v c i k : ℕ} (hv : 0<v) (hc : 0<c)
    (h0 : 0∉S) (ha : a∈S) (hmax : ∀ b∈S, b≤a)
    (hN : ((value S (2^v))^(2^i)+1).Coprime k)
    (hpass : (value S (2^v))^(2^i)+1 ∣ 2^k-1)
    (hshort : 2*(2^i*(S.card+2)+1)*c ≤ v*2^i) :
    ∃ q : ℕ, q.Prime ∧ q∣(value S (2^v))^(2^i)+1 ∧ orderOf (2:ZMod q)∣k ∧
      ¬orderOf (2:ZMod q) ∣ c*(2*(v*2^a)) := by
  let D := 2*(v*2^a)
  have hD : 0<D := by dsimp [D]; positivity
  have hprev : value S (2^v)-1 ∣ 2^(c*D)-1 := (order_test _ _).mp (by
    rw [predecessor S hv ha hmax]; exact dvd_mul_left D c)
  apply HaslerLocalWitness.failure hN hpass
  intro h
  have hh := ratio S hv (Nat.mul_pos hc hD) h0 ha hmax hprev h
  change v*2^i < 2*(2^i*(S.card+2)+1)*(c*D/D) at hh
  rw [Nat.mul_div_cancel _ hD] at hh
  omega

/-- At a dyadic full successor order, some prime attains the entire
quadratic lower bound. No Hasler divisibility is assumed. -/
theorem dyadic_prime (S : Finset ℕ) {a u e i : ℕ} (h0 : 0∉S) (ha : a∈S)
    (hmax : ∀ b∈S, b≤a) (hshort : 2*(2^i*(S.card+2)+1) ≤ 2^u*2^i)
    (hdy : orderOf (2:ZMod ((value S (2^(2^u)))^(2^i)+1))=2^e) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (value S (2^(2^u)))^(2^i)+1 ∧ orderOf (2:ZMod q)=2^e ∧
      (2^u)^2*(∑ b ∈ S, 2^b)*2^i < (2^i*(S.card+2)+1)*orderOf (2:ZMod q) := by
  let v := (2:ℕ)^u
  let D := 2*(v*2^a)
  have hv : 0<v := pow_pos (by decide) _
  have hD : 0<D := by dsimp [D]; positivity
  have hpow : D=2^(u+a+1) := by dsimp [D,v]; rw [pow_succ,pow_add]; ring
  have hprev : value S (2^v)-1 ∣ 2^D-1 := (order_test _ _).mp ((predecessor S hv ha hmax) ▸ dvd_refl D)
  have hbig : u+a+1<e := by
    by_contra! hsmall
    have hpass : (value S (2^v))^(2^i)+1 ∣ 2^D-1 := (order_test _ _).mp (by
      rw [hdy,hpow]; exact pow_dvd_pow 2 hsmall)
    have hh := ratio S hv hD h0 ha hmax hprev hpass
    change v*2^i < 2*(2^i*(S.card+2)+1)*(D/D) at hh
    rw [Nat.div_self hD,mul_one] at hh
    exact (Nat.not_lt_of_ge hshort) hh
  have hdv : v∣2^e := pow_dvd_pow 2 (by omega : u≤e)
  have hpass : (value S (2^v))^(2^i)+1 ∣ 2^(2^e)-1 := (order_test _ _).mp (hdy ▸ dvd_refl _)
  obtain ⟨q,hq,hqN,hqD⟩ := HaslerLocalWitness.dyadic_exact (by omega : 0<e) hdy
  exact ⟨q,hq,hqN,hqD,hqD ▸ aligned S ⟨a,ha⟩ h0 hv (by positivity) hdv hpass⟩

end HaslerWholeWitness
#print axioms HaslerWholeWitness.escape
#print axioms HaslerWholeWitness.dyadic_prime