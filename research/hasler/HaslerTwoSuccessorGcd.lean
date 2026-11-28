import HaslerTwoSuccessorWitness

namespace HaslerTwoSuccessorGcd

open private coprime_successors adjacent_linear adjacent_quadratic from HaslerTwoSuccessorRank

private theorem local_powers {a b m i u v : ℕ} (ha : IsOfFinOrder (a:ZMod m))
    (hb : (b:ZMod m)=(a:ZMod m)^i) :
    a^u ≡ b^v [MOD m] ↔ u ≡ i*v [MOD orderOf (a:ZMod m)] := by
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,hb,←pow_mul,
    ha.pow_eq_pow_iff_modEq]

private theorem simultaneous {a b m n e v : ℕ} (hcop : m.Coprime n)
    (hm : IsOfFinOrder (a:ZMod m)) (hn : IsOfFinOrder (a:ZMod n))
    (h₁ : (b:ZMod m)=(a:ZMod m)^(2*e)) (h₂ : (b:ZMod n)=(a:ZMod n)^e) :
    (∃ u : ℕ, a^u ≡ b^v [MOD m*n]) ↔
      (orderOf (a:ZMod m)).gcd (orderOf (a:ZMod n)) ∣ e*v := by
  let r := orderOf (a:ZMod m)
  let q := orderOf (a:ZMod n)
  have bridge (u : ℕ) :
      a^u ≡ b^v [MOD m*n] ↔ u ≡ (2*e)*v [MOD r] ∧ u ≡ e*v [MOD q] := by
    rw [←Nat.modEq_and_modEq_iff_modEq_mul hcop,local_powers hm h₁,local_powers hn h₂]
  have diff : (2*e)*v=e*v+e*v := by ring
  have hiff : (2*e)*v ≡ e*v [MOD r.gcd q] ↔ r.gcd q ∣ e*v := by
    rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' (by rw [diff];omega),diff,Nat.add_sub_cancel]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨hr,hq⟩ := (bridge u).mp hu
    exact hiff.mp ((hr.of_dvd (Nat.gcd_dvd_left r q)).symm.trans
      (hq.of_dvd (Nat.gcd_dvd_right r q)))
  · intro h
    obtain ⟨u,hu⟩ := Nat.chineseRemainder' (hiff.mpr h)
    exact ⟨u,(bridge u).mpr hu⟩

private theorem local_units {k : ℕ} (he : 2 ∣ k) :
    IsUnit (2:ZMod (k+1)) ∧ IsUnit (2:ZMod (k^2+1)) := by
  have hsq := he.trans (dvd_pow_self k (by decide : 2 ≠ 0))
  constructor <;> simpa only [Nat.cast_ofNat] using
    (ZMod.isUnit_iff_coprime 2 _).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))

/-- For unequal local orders of A=2^D, the order of B=(k−1)^(2D) modulo
    the powers of A is exactly their greatest common divisor. -/
theorem quotient_period {k D : ℕ} (hk : 1 ≤ k) (he : 2 ∣ k) (hD : 4 ∣ D) (v : ℕ) :
    (∃ u : ℕ, (2^D)^u ≡ ((k-1)^(2*D))^v [MOD (k+1)*(k^2+1)]) ↔
      (orderOf ((2:ZMod (k+1))^D)).gcd (orderOf ((2:ZMod (k^2+1))^D)) ∣ v := by
  obtain ⟨h₁,h₂⟩ := local_units he
  have H := simultaneous (a:=2^D) (b:=(k-1)^(2*D)) (e:=1) (v:=v) (coprime_successors hk he)
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using (h₁.pow D).isOfFinOrder)
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using (h₂.pow D).isOfFinOrder)
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat,mul_one] using adjacent_linear (D:=D) hk)
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat,pow_one] using adjacent_quadratic hk hD)
  simpa only [Nat.cast_pow,Nat.cast_ofNat,one_mul] using H

/-- If the comparison allows every power of two, the same criterion uses
    the original local orders and the exponent Dv. -/
theorem powers_of_two {k D : ℕ} (hk : 1 ≤ k) (he : 2 ∣ k) (hD : 4 ∣ D) (v : ℕ) :
    (∃ u : ℕ, 2^u ≡ ((k-1)^(2*D))^v [MOD (k+1)*(k^2+1)]) ↔
      (orderOf (2:ZMod (k+1))).gcd (orderOf (2:ZMod (k^2+1))) ∣ D*v := by
  obtain ⟨h₁,h₂⟩ := local_units he
  have H := simultaneous (a:=2) (b:=(k-1)^(2*D)) (e:=D) (v:=v) (coprime_successors hk he)
    (by simpa only [Nat.cast_ofNat] using h₁.isOfFinOrder)
    (by simpa only [Nat.cast_ofNat] using h₂.isOfFinOrder)
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat,←pow_mul,mul_comm D 2] using adjacent_linear (D:=D) hk)
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using adjacent_quadratic hk hD)
  simpa only [Nat.cast_ofNat] using H

/-- A shared order component surviving D E forces one prime divisor of k−1
    outside the powers of two modulo the two successors together. -/
theorem predecessor_witness {k D E : ℕ} (hk : 1 < k) (he : 2 ∣ k) (hD : 4 ∣ D)
    (hd : ¬ (orderOf (2:ZMod (k+1))).gcd (orderOf (2:ZMod (k^2+1))) ∣ D*E) :
    ∃ s : ℕ, s.Prime ∧ s ∣ k-1 ∧ ∀ j : ℕ,
      ¬ s^((k-1).factorization s*(2*D*E)) ≡ 2^j [MOD (k+1)*(k^2+1)] := by
  classical
  let R := (k+1)*(k^2+1)
  let T := Submonoid.powers (2:ZMod R)
  have hz : ((k-1:ℕ):ZMod R)^(2*D*E) ∉ T := by
    intro H
    obtain ⟨j,hj⟩ := (Submonoid.mem_powers_iff _ _).mp H
    apply hd ((powers_of_two hk.le he hD E).mp ⟨j,?_⟩)
    apply (ZMod.natCast_eq_natCast_iff _ _ R).mp
    simpa only [Nat.cast_pow,Nat.cast_ofNat,←pow_mul] using hj
  have hfac : (∏ s∈(k-1).primeFactors, (s:ZMod R)^((k-1).factorization s))
      = ((k-1:ℕ):ZMod R) := by
    have hh : (∏ s∈(k-1).primeFactors, s^((k-1).factorization s))=k-1 :=
      Nat.prod_factorization_pow_eq_self (by omega : k-1 ≠ 0)
    simpa only [Nat.cast_prod,Nat.cast_pow] using congrArg (fun z : ℕ ↦ (z:ZMod R)) hh
  have hfactor : ∃ s ∈ (k-1).primeFactors,
      ((s:ZMod R)^((k-1).factorization s))^(2*D*E) ∉ T := by
    by_contra! hall
    apply hz
    rw [←hfac,←Finset.prod_pow]
    exact T.prod_mem hall
  obtain ⟨s,hs,hw⟩ := hfactor
  obtain ⟨hsp,hsd,_⟩ := Nat.mem_primeFactors.mp hs
  refine ⟨s,hsp,hsd,fun j hj ↦ hw ((Submonoid.mem_powers_iff _ _).mpr ⟨j,?_⟩)⟩
  have hh := (ZMod.natCast_eq_natCast_iff _ _ R).mpr hj
  simpa only [Nat.cast_pow,Nat.cast_ofNat,pow_mul] using hh.symm

end HaslerTwoSuccessorGcd

#print axioms HaslerTwoSuccessorGcd.quotient_period
#print axioms HaslerTwoSuccessorGcd.powers_of_two
#print axioms HaslerTwoSuccessorGcd.predecessor_witness
