import HaslerPrimeResidue

namespace HaslerTwoSuccessorRank

/-- A product of powers of the two integer bases A = 2^D and B = (k−1)^(2D). -/
def mixed (k D u v : ℕ) : ℕ := (2^D)^u * ((k-1)^(2*D))^v

private theorem coprime_successors {k : ℕ} (hk : 1 ≤ k) (he : 2 ∣ k) :
    (k+1).Coprime (k^2+1) := by
  by_contra h
  obtain ⟨l,hl,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hprod : l ∣ (k+1)*(k-1) := h₁.trans (dvd_mul_right _ _)
  have hid : k^2+1=(k+1)*(k-1)+2 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring
  rw [hid] at h₂
  have hl2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp
    ((Nat.dvd_add_iff_right hprod).mpr h₂)
  subst l
  omega

private theorem adjacent_linear {k D : ℕ} (hk : 1 ≤ k) :
    ((k-1:ℕ):ZMod (k+1))^(2*D) = ((2:ZMod (k+1))^D)^2 := by
  have h : (k:ZMod (k+1))+1=0 := ZMod.natCast_self' k
  have he : ((k:ZMod (k+1))-1)^2=(2:ZMod (k+1))^2 := by
    rw [show (k:ZMod (k+1))=-1 by linear_combination h]
    norm_num
  rw [Nat.cast_sub hk, Nat.cast_one, pow_mul, he, ←pow_mul, Nat.mul_comm 2 D, pow_mul]

private theorem adjacent_quadratic {k D : ℕ} (hk : 1 ≤ k) (hD : 4 ∣ D) :
    ((k-1:ℕ):ZMod (k^2+1))^(2*D) = (2:ZMod (k^2+1))^D := by
  have hh := ZMod.natCast_self (k^2+1)
  push_cast at hh
  have hk2 : (k:ZMod (k^2+1))^2=-1 := by linear_combination hh
  have h4 : (-(k:ZMod (k^2+1)))^4=1 := by
    calc
      _ = ((k:ZMod (k^2+1))^2)^2 := by ring
      _ = 1 := by rw [hk2]; norm_num
  have hkill : (-(k:ZMod (k^2+1)))^D=1 := by
    obtain ⟨d,hd⟩ := hD
    rw [hd,pow_mul,h4,one_pow]
  have hsq : ((k:ZMod (k^2+1))-1)^2=2*(-(k:ZMod (k^2+1))) := by
    linear_combination hh
  rw [Nat.cast_sub hk,Nat.cast_one,pow_mul,hsq,mul_pow,hkill,mul_one]

private theorem local_test {k D m u v e : ℕ}
    (he : ((k-1:ℕ):ZMod m)^(2*D)=((2:ZMod m)^D)^e) :
    mixed k D u v ≡ 1 [MOD m] ↔ orderOf ((2:ZMod m)^D) ∣ u+e*v := by
  rw [←ZMod.natCast_eq_natCast_iff,orderOf_dvd_iff_pow_eq_one]
  simp only [mixed,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,he,
    ←pow_mul ((2:ZMod m)^D) e v,←pow_add]

/-- If A has the same order n at the two successors, the only products
    A^u B^v equal to one modulo their product have both exponents divisible
    by n. The two successors can be composite. -/
theorem exponent_kernel {k D n : ℕ} (hk : 1 ≤ k) (he : 2 ∣ k) (hD : 4 ∣ D)
    (hr : orderOf ((2:ZMod (k+1))^D)=n)
    (hq : orderOf ((2:ZMod (k^2+1))^D)=n) (u v : ℕ) :
    mixed k D u v ≡ 1 [MOD (k+1)*(k^2+1)] ↔ n ∣ u ∧ n ∣ v := by
  have hq' : ((k-1:ℕ):ZMod (k^2+1))^(2*D)=((2:ZMod (k^2+1))^D)^1 := by
    simpa using adjacent_quadratic hk hD
  rw [←Nat.modEq_and_modEq_iff_modEq_mul (coprime_successors hk he),
    local_test (adjacent_linear hk),local_test hq',hr,hq,one_mul]
  constructor
  · rintro ⟨h₁,h₂⟩
    have hv : n ∣ v := by
      simpa only [show u+2*v-(u+v)=v by omega] using Nat.dvd_sub h₁ h₂
    exact ⟨(Nat.dvd_add_iff_left hv).mpr h₂,hv⟩
  · rintro ⟨hu,hv⟩
    exact ⟨dvd_add hu (hv.trans (dvd_mul_left _ _)),dvd_add hu hv⟩

/-- The exponent kernel on the full top Fermat branch with prime odd cofactor. -/
theorem maximal_h2 {k t p : ℕ} (ht : 5 ≤ t) (hp : p.Prime) (hodd : p ≠ 2)
    (hk : k=2^t*p) (hF : 2^(2^(t-1))+1 ∣ k-1) (ha : k^4-1 ∣ 2^k-1)
    (u v : ℕ) :
    mixed k (2^t) u v ≡ 1 [MOD (k+1)*(k^2+1)] ↔ p ∣ u ∧ p ∣ v := by
  have hD : 2*2^(t-1)=(2:ℕ)^t := by
    rw [mul_comm,←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ t)]
  have hb : 16 ≤ (2:ℕ)^(t-1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ t-1)
  obtain ⟨_,_,hr,hq⟩ := HaslerPrimeResidue.same_prime_order hb hp hodd (hD ▸ hk) hF ha
  rw [hD] at hr hq
  have h4 : 4 ∣ (2:ℕ)^t := pow_dvd_pow 2 (by omega : 2 ≤ t)
  have he : 2 ∣ k := hk ▸ (dvd_pow_self 2 (by omega : t ≠ 0)).trans (dvd_mul_right _ _)
  have hpos : 0 < k := hk ▸ Nat.mul_pos (pow_pos (by decide) _) hp.pos
  exact exponent_kernel hpos he h4 hr hq u v

end HaslerTwoSuccessorRank

#print axioms HaslerTwoSuccessorRank.exponent_kernel
#print axioms HaslerTwoSuccessorRank.maximal_h2
