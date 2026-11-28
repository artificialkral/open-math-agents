import HaslerSemiprimeTop

namespace HaslerLowerSurplus
open private order_test from HaslerOrderInterface
open private top_order from HaslerInternalTop

private theorem period_gap {k q z d a m : ℕ} (hq : 0<q) (hsmall : q<2^d)
    (hk : k=2^a*m) (hm : 1<m)
    (he : (k^4-1)*z=q*(2^d-1)) : 4*a<d := by
  have hkpos : 0<k := hk ▸ Nat.mul_pos (pow_pos (by decide) _) (by omega)
  have hK := Nat.sub_add_cancel (Nat.one_le_pow 4 k hkpos)
  have hY := Nat.sub_add_cancel (Nat.one_le_pow d 2 (by decide))
  have hid : k^4*z+q=q*2^d+z := by nlinarith only [he,congrArg (·*z) hK,congrArg (q*·) hY]
  by_contra! hl
  have hfac : k^4=2^(4*a)*m^4 := by rw [hk,mul_pow,←pow_mul,Nat.mul_comm a 4]
  have hd : 2^d∣k^4 := hfac ▸ (pow_dvd_pow 2 hl).trans (dvd_mul_right _ _)
  have hlt : 2^d<k^4 := by
    have hle := Nat.pow_le_pow_right (by decide : 0<2) hl
    have hm4 : 1<m^4 := one_lt_pow₀ hm (by decide)
    have hp : 0<(2:ℕ)^(4*a) := by positivity
    nlinarith only [hfac,hle,Nat.mul_le_mul_left (2^(4*a)) (show 2≤m^4 by omega),hp]
  have hle : z≤q := by
    by_contra! hh
    have := Nat.mul_le_mul (show 2^d-1≤k^4-1 by omega) (show q+1≤z by omega)
    nlinarith only [this,he,hsmall,hq,hY]
  have hmod : q ≡ z [MOD 2^d] := calc
    q ≡ k^4*z+q [MOD 2^d] := by simpa using (Nat.modEq_zero_iff_dvd.mpr (hd.trans (dvd_mul_right _ z))).symm.add_right q
    _ = q*2^d+z := hid
    _ ≡ z [MOD 2^d] := by simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (2^d) q)).add_right z
  change q%2^d=z%2^d at hmod
  rw [Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt (hle.trans_lt hsmall)] at hmod
  subst z
  rw [mul_comm q] at he
  have := Nat.eq_of_mul_eq_mul_right hq he
  omega

/-- The lower cofactor and the top prime differ at precisely the first
binary digit beyond the dyadic part of the fourth power. -/
theorem residue {k q z d a m : ℕ} (hq : Odd q) (hsmall : q<2^d)
    (hk : k=2^a*m) (ha : 0<a) (hm : 1<m) (ho : Odd m)
    (he : (k^4-1)*z=q*(2^d-1)) :
    4*a<d ∧ z ≡ q+2^(4*a) [MOD 2^(4*a+1)] := by
  have hqp : 0<q := by obtain ⟨u,hu⟩ := hq; omega
  have hgap := period_gap hqp hsmall hk hm he
  refine ⟨hgap,?_⟩
  let A := (2:ℕ)^(4*a)
  have hA : 2^(4*a+1)=2*A := by simp [A,pow_succ,mul_comm]
  have hfac : k^4=A*m^4 := by dsimp [A]; rw [hk,mul_pow,←pow_mul,Nat.mul_comm a 4]
  have hkpos : 0<k := hk ▸ Nat.mul_pos (pow_pos (by decide) _) (by omega)
  have hK := Nat.sub_add_cancel (Nat.one_le_pow 4 k hkpos)
  have hY := Nat.sub_add_cancel (Nat.one_le_pow d 2 (by decide))
  have hid : k^4*z+q=q*2^d+z := by nlinarith only [he,congrArg (·*z) hK,congrArg (q*·) hY]
  have hD : 2*A∣2^d := hA ▸ pow_dvd_pow 2 hgap
  have hAe : 2∣A := dvd_pow_self 2 (by omega : 4*a≠0)
  have h2K : 2∣k^4 := hfac ▸ hAe.trans (dvd_mul_right _ _)
  have h2Y : 2∣2^d := dvd_pow_self 2 (by omega : d≠0)
  have hmo : q ≡ z [MOD 2] := calc
    q ≡ k^4*z+q [MOD 2] := by simpa using (Nat.modEq_zero_iff_dvd.mpr (h2K.trans (dvd_mul_right _ z))).symm.add_right q
    _ = q*2^d+z := hid
    _ ≡ z [MOD 2] := by simpa using (Nat.modEq_zero_iff_dvd.mpr (h2Y.trans (dvd_mul_left _ q))).add_right z
  have hz : Odd z := by rw [Nat.odd_iff]; exact Eq.trans (show z%2=q%2 from hmo.symm) (Nat.odd_iff.mp hq)
  obtain ⟨u,hu⟩ := (ho.pow (n:=4)).mul hz
  have hred : k^4*z ≡ A [MOD 2*A] := by
    rw [hfac,mul_assoc,hu]
    have eqn : A*(2*u+1)=2*A*u+A := by ring
    rw [eqn]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (2*A) u)).add_right A
  rw [hA]
  exact (calc
    q+A ≡ k^4*z+q [MOD 2*A] := by simpa [add_comm] using hred.symm.add_right q
    _ = q*2^d+z := hid
    _ ≡ z [MOD 2*A] := by simpa using (Nat.modEq_zero_iff_dvd.mpr (hD.trans (dvd_mul_left _ q))).add_right z).symm


/-- The surplus divides the lower Mersenne layer. Any prime reused by the
quartic there must satisfy the base-two Wieferich congruence. -/
private theorem reused {p t n z : ℕ} (hp : p.Prime) (hpz : p∣z) (hpn : p∣n)
    (hf : n*z∣2^(2^t)-1) : p^2∣2^(p-1)-1 := by
  have hs : p^2∣2^(2^t)-1 := (by simpa [pow_two] using Nat.mul_dvd_mul hpn hpz : p^2∣n*z).trans hf
  have hp1 : p∣2^(2^t)-1 := ((dvd_pow_self p (by decide : 2≠0)).trans hs)
  have htwo : ¬p∣2 := by
    intro h
    have eqp := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    subst p
    have hn := dvd_pow_self 2 (pow_ne_zero t (by decide : (2:ℕ)≠0))
    have hle := Nat.one_le_pow (2^t) 2 (by decide)
    omega
  have hnp : ¬p∣2^t := fun h => htwo (hp.dvd_of_dvd_pow h)
  have hs' := HaslerPartial.prime_power_dvd_mersenne_order (pow_pos (by decide) t) hp
    (by decide : 0<2) hnp hs
  let : Fact p.Prime := ⟨hp⟩
  have hne : (2:ZMod p)≠0 := by
    intro he
    exact htwo ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he))
  obtain ⟨u,hu⟩ := ZMod.orderOf_dvd_card_sub_one hne
  rw [hu,pow_mul]
  exact hs'.trans (Nat.sub_one_dvd_pow_sub_one _ _)

/-- In a semiprime top layer the unused lower cofactor either supplies
another prime of strictly lower order, or its disappearance forces the
small top prime to be at least one more than the dyadic part of k^4. -/
theorem alternative {k t C q r a m : ℕ} (hk : 1<k) (hd : orderOf (2:ZMod (k-1))=2^(t+2))
    (hdk : 2^(t+2)∣k) (hC : 2^(2^(t+2))-1=(k-1)*C) (hi : (k+1)*(k^2+1)∣C)
    (hq : q.Prime) (hr : r.Prime) (hqr : q≤r) (hF : ((2:ℕ)^(2^t))^2+1=q*r)
    (hkf : k=2^a*m) (ha : 0<a) (hm : 1<m) (ho : Odd m) :
    ∃ z : ℕ, C=((k+1)*(k^2+1))*(r*z) ∧
      4*a<2^(t+1) ∧ z ≡ q+2^(4*a) [MOD 2^(4*a+1)] ∧
      ((z=1 ∧ 2^(4*a)<q) ∨
       ∃ p : ℕ, p.Prime ∧ p∣z ∧ p≠q ∧ p≠r ∧ orderOf (2:ZMod p)∣2^(t+1) ∧
         (p∣k^4-1 → p^2∣2^(p-1)-1)) := by
  let X := (2:ℕ)^(2^t)
  let Y := (2:ℕ)^(2^(t+1))
  have hy : Y=X^2 := by dsimp [X,Y]; rw [pow_succ,pow_mul]
  have hY : 1<Y := one_lt_pow₀ (by decide) (pow_ne_zero _ (by decide))
  obtain ⟨b,z,hb,hcz,hbz,_,_⟩ := HaslerSemiprimeTop.descend hk hd hdk hC hi hq hr hqr hF
  change X^2-1=b*((k+1)*(k^2+1))*z at hbz
  rw [←hy] at hbz
  have hk1 := Nat.sub_add_cancel hk.le
  have hfac : k^4-1=(k-1)*((k+1)*(k^2+1)) := by
    apply Nat.sub_eq_of_eq_add
    generalize k-1=w at hk1 ⊢
    rw [←hk1]; ring
  have he : (k^4-1)*z=q*(Y-1) := by rw [hfac,hb,hbz]; ring
  have hFY : Y+1=q*r := hy ▸ hF
  have hsmall : q<Y := by nlinarith only [hFY,hq.one_lt,Nat.mul_le_mul_left q hr.two_le]
  have hqodd : Odd q := hq.odd_of_ne_two (by
    intro h; subst q
    have hEven : 2∣Y := dvd_pow_self 2 (pow_ne_zero _ (by decide))
    omega)
  obtain ⟨hgap,hres⟩ := residue hqodd hsmall hkf ha hm ho he
  refine ⟨z,hcz,hgap,hres,?_⟩
  by_cases hz : z=1
  · left
    refine ⟨hz,?_⟩
    let A := (2:ℕ)^(4*a)
    change A<q
    by_contra! hle
    have hAe : 2∣A := dvd_pow_self 2 (by omega : 4*a≠0)
    have hlt : q<A := lt_of_le_of_ne hle (fun h => hqodd.not_two_dvd_nat (h ▸ hAe))
    have hmod : 1%(2*A)=(q+A)%(2*A) := by simpa [hz,pow_succ,A,mul_comm,Nat.ModEq] using hres
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  · right
    obtain ⟨p,hp,hpz⟩ := Nat.exists_prime_and_dvd hz
    have hdiv : p∣Y-1 := hbz ▸ hpz.trans (dvd_mul_left _ _)
    have ord := (order_test _ _).mpr hdiv
    have sep {v : ℕ} (_hv : v.Prime) (hvf : v∣X^2+1) : p≠v := by
      intro heq; subst v
      have hpair : p∣(Y-1)+2 := by rw [show Y-1+2=Y+1 by omega,hy]; exact hvf
      have : p∣2 := (Nat.dvd_add_iff_right hdiv).mpr hpair
      have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
      subst p
      have hEven : 2∣Y := dvd_pow_self 2 (pow_ne_zero _ (by decide))
      omega
    refine ⟨p,hp,hpz,sep hq (hF ▸ dvd_mul_right _ _),sep hr (hF ▸ dvd_mul_left _ _),ord,?_⟩
    intro hd4
    have hqnp := sep hq (hF ▸ dvd_mul_right _ _)
    have hn : p∣b*((k+1)*(k^2+1)) := by
      rw [hfac,hb,show b*q*((k+1)*(k^2+1))=q*(b*((k+1)*(k^2+1))) by ring] at hd4
      exact (hp.dvd_mul.mp hd4).resolve_left (fun h => hqnp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
    exact reused hp hpz hn (show b*((k+1)*(k^2+1))*z∣Y-1 by rw [hbz])

end HaslerLowerSurplus
#print axioms HaslerLowerSurplus.residue
#print axioms HaslerLowerSurplus.alternative