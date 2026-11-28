import HaslerLowerSurplus

namespace HaslerEmptySurplus

/-- If the unused lower cofactor equals one, the smaller top prime and
the odd part of k obey a simultaneous size obstruction. -/
theorem odd_part {k a m q r b d : ℕ} (hk : 1<k) (hf : k=2^a*m)
    (ha : 0<a) (hm : 1<m) (ho : Odd m) (hq : Odd q) (hp : q.Prime)
    (hs : q<2^d) (ht : 2^d+1=q*r) (hb : k-1=b*q)
    (he : k^4-1=q*(2^d-1)) :
    q ≡ 2^(4*a)+1 [MOD 2^(4*a+1)] ∧
    (2*2^a-1)*(2^a)^7 < 2*m := by
  let B := (2:ℕ)^a
  let A := B^4
  have hB : 1<B := one_lt_pow₀ (by decide) ha.ne'
  have hA : 2^(4*a)=A := by dsimp [A,B]; rw [←pow_mul,Nat.mul_comm]
  have hK : k=b*q+1 := by omega
  obtain ⟨_,hres⟩ := HaslerLowerSurplus.residue (z:=1) hq hs hf ha hm ho (by simpa using he)
  have hmod : q≡A+1 [MOD 2^(4*a+1)] := by
    apply Nat.ModEq.add_right_cancel' A
    calc
      q+A ≡ 1 [MOD 2^(4*a+1)] := by simpa [hA] using hres.symm
      _ ≡ (A+1)+A [MOD 2^(4*a+1)] := by
        rw [pow_succ,hA,show A+1+A=A*2+1 by ring]
        simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (A*2))).symm.add_right 1
  refine ⟨hA ▸ hmod,?_⟩
  have hbig : A<q := by
    have ha1 : 1<A := one_lt_pow₀ hB (by decide)
    have hineq := Nat.mod_le q (2^(4*a+1))
    change q%2^(4*a+1)=(A+1)%2^(4*a+1) at hmod
    rw [pow_succ,hA,Nat.mod_eq_of_lt (a:=A+1) (by omega)] at hmod
    rw [pow_succ,hA,hmod] at hineq
    omega
  have hsmallmod : q≡1 [MOD 2*B] := by
    have hBA : 2*B∣A := by
      dsimp [A,B]
      rw [←pow_mul,←pow_succ']
      exact pow_dvd_pow 2 (by omega)
    have hm' := hmod.of_dvd (hBA.trans (by rw [pow_succ,hA]; exact dvd_mul_right _ 2))
    exact hm'.trans (by simpa using (Nat.modEq_zero_iff_dvd.mpr hBA).add_right 1)
  have hY : 0<(2:ℕ)^d := by positivity
  have hYb : 2^d-1=b*((k+1)*(k^2+1)) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [←he]
    apply Nat.sub_eq_of_eq_add
    rw [hK]; ring
  have htwo : q∣2*(2*b+1) := by
    have ht' := congrArg (fun n : ℕ => (n:ZMod q)) ht
    have hlin : 2^d=b*((k+1)*(k^2+1))+1 := by omega
    have hl := congrArg (fun n : ℕ => (n:ZMod q)) hlin
    have hk' := congrArg (fun n : ℕ => (n:ZMod q)) hK
    push_cast at ht' hl hk'
    simp only [ZMod.natCast_self,mul_zero,zero_add,zero_mul] at ht' hk'
    rw [hk'] at hl
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination ht'-hl
  have hq2 : ¬q∣2 := by
    intro h
    have hqeq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    exact hq.not_two_dvd_nat (by rw [hqeq])
  obtain ⟨J,hJ⟩ := (hp.dvd_mul.mp htwo).resolve_left hq2
  have hbmod : b+1 ≡ k [MOD 2*B] := by
    rw [hK]
    simpa using (hsmallmod.symm.mul_left b).add_right 1
  have hJmod : J+1 ≡ 0 [MOD 2*B] := calc
    J+1 ≡ q*J+1 [MOD 2*B] := by simpa using (hsmallmod.symm.mul_right J).add_right 1
    _ = 2*(b+1) := by rw [←hJ]; ring
    _ ≡ 2*k [MOD 2*B] := hbmod.mul_left 2
    _ ≡ 0 [MOD 2*B] := Nat.modEq_zero_iff_dvd.mpr ⟨m,by rw [hf]; dsimp [B]; ring⟩
  have hJb := Nat.le_of_dvd (Nat.succ_pos J) (Nat.modEq_zero_iff_dvd.mp hJmod)
  have hlow : (2*B-1)*A^2 ≤ J*A^2 := Nat.mul_le_mul_right _ (by omega)
  have hqq : A^2 + q ≤ q^2 := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show A+1≤q by omega)
    rw [hl]; nlinarith only [Nat.zero_le l,Nat.zero_le (A*l),Nat.zero_le (l^2),Nat.zero_le A]
  have hJpos : 0<J := by omega
  have hlarge := Nat.mul_le_mul_left J hqq
  have hql := Nat.le_mul_of_pos_left q hJpos
  have hmul : J*q^2+2=2*k+q := by
    have h := congrArg (·*q) hJ
    rw [hK]
    nlinarith only [h]
  have hlt : (2*B-1)*A^2 < 2*k := by nlinarith only [hlow,hlarge,hql,hmul]
  have hprod : B*((2*B-1)*B^7)=(2*B-1)*A^2 := by dsimp [A]; ring
  change (2*B-1)*B^7<2*m
  apply Nat.lt_of_mul_lt_mul_left (a:=B)
  rw [hprod]
  simpa [hf,B,mul_left_comm,mul_comm,mul_assoc] using hlt

end HaslerEmptySurplus
#print axioms HaslerEmptySurplus.odd_part