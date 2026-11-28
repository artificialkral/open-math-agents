import HaslerWholeWitness

namespace HaslerWholeRouting
open HaslerWholeSuccessor HaslerFermatSubsetPeriod
open private order_test from HaslerOrderInterface

/-- A predecessor assembled entirely from Fermat layers always misses
the entire quadratic successor at its own exact period. -/
theorem quadratic_fails (S : Finset ℕ) {v a : ℕ} (hv : 0<v)
    (ha : a∈S) (hmax : ∀ b∈S, b≤a) :
    let k := value S (2^v)
    ¬k^2+1 ∣ 2^orderOf (2:ZMod (k-1))-1 := by
  let x := (2:ℕ)^v
  let k := value S x
  have hx : 1<x := one_lt_pow₀ (by decide) hv.ne'
  have hk : 1<k := by
    dsimp [k,value]
    have hprod : 0 < ∏ s ∈ S, (x^(2^s)+1) := Finset.prod_pos (fun i _ => Nat.succ_pos _)
    have := Nat.mul_pos (by omega : 0<x-1) hprod
    omega
  have hmem := Finset.dvd_prod_of_mem (fun s : ℕ => x^(2^s)+1) ha
  have hd : x^(2^a)+1 ∣ k-1 := by
    simpa only [k,value,Nat.add_sub_cancel] using hmem.trans (dvd_mul_left _ (x-1))
  have hlt : x^(2^a)<k := by have := Nat.le_of_dvd (by omega : 0<k-1) hd; omega
  have hsq := Nat.pow_lt_pow_left hlt (by decide : 2≠0)
  change ¬k^2+1 ∣ 2^orderOf (2:ZMod (value S (2^v)-1))-1
  rw [predecessor S hv ha hmax,mul_comm 2 (v*2^a),pow_mul,pow_mul]
  intro he
  have hp : 0 < (x^(2^a))^2-1 := by
    have h1 : 1<x^(2^a) := one_lt_pow₀ hx (pow_ne_zero _ (by decide))
    have := Nat.pow_lt_pow_left h1 (by decide : 2≠0)
    omega
  have hh := Nat.le_of_dvd hp he
  omega

/-- Whenever a coprime exponent passes the quadratic successor,
a prime of that successor already detects the failure at the exact
predecessor order. No lower bound on v relative to the number of layers. -/
theorem prime_outside (S : Finset ℕ) {v a m : ℕ} (hv : 0<v)
    (ha : a∈S) (hmax : ∀ b∈S, b≤a)
    (hc : ((value S (2^v))^2+1).Coprime m)
    (hm : (value S (2^v))^2+1 ∣ 2^m-1) :
    ∃ q : ℕ, q.Prime ∧ q∣(value S (2^v))^2+1 ∧ orderOf (2:ZMod q)∣m ∧
      ¬ orderOf (2:ZMod q)∣2*(v*2^a) := by
  rw [←predecessor S hv ha hmax]
  exact HaslerLocalWitness.failure hc hm (quadratic_fails S hv ha hmax)

end HaslerWholeRouting
#print axioms HaslerWholeRouting.quadratic_fails
#print axioms HaslerWholeRouting.prime_outside