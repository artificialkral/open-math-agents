import HaslerLayerDescent

namespace HaslerReciprocalAttachment

open private fermat_factor_residue from HaslerLayerDescent

/-- Removing the top cofactor from both successors leaves a divisor of the
lower Mersenne factor. -/
private theorem lower {A B C X k : ℕ} (hB : 0<B) (hX : 0<X)
    (hBC : B*C=X+1) (hk : k=A*B+1) (ha : k^4-1∣X^2-1) :
    let S := (k+1)*(k^2+1)
    S/S.gcd C ∣ X-1 := by
  let S := (k+1)*(k^2+1)
  let G := S.gcd C
  have hN : k^4-1=B*(A*S) := by
    apply Nat.sub_eq_of_eq_add
    dsimp [S]
    rw [hk]; ring
  have hpair : X^2-1=B*(C*(X-1)) := by
    have h := Nat.sub_add_cancel hX
    generalize X-1=y at h ⊢
    rw [←mul_assoc,hBC,←h]; exact Nat.sub_eq_of_eq_add (by ring)
  rw [hN,hpair,mul_dvd_mul_iff_left hB.ne'] at ha
  have hx : S∣(X-1)*C := by simpa [mul_comm] using (dvd_mul_left S A).trans ha
  have hdiv : S∣(X-1)*G := dvd_mul_gcd_of_dvd_mul hx
  have hG : 0<G := Nat.gcd_pos_of_pos_left _ (by dsimp [S]; positivity)
  have hfac : S/G*G=S := Nat.div_mul_cancel (Nat.gcd_dvd_left S C)
  exact (mul_dvd_mul_iff_right hG.ne').mp (hfac.symm ▸ hdiv : S/G*G∣(X-1)*G)

/-- The surviving lower part of both successors divides a short
reciprocal polynomial in the complementary attachment C. -/
private theorem reciprocal {A B C X k H : ℕ} (hX : 0<X)
    (hBC : B*C=X+1) (hk : k=A*B+1) (hs : H∣(k+1)*(k^2+1))
    (hh : H∣X-1) (ho : H.Coprime 2) : H∣2*C+A*(k^2+2*k+3) := by
  have hx : (X:ZMod H)=1 := by
    have he := ((Nat.modEq_iff_dvd' hX).mpr hh).symm
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  have hbc := congrArg (fun n : ℕ => (n:ZMod H)) hBC
  have hk' := congrArg (fun n : ℕ => (n:ZMod H)) hk
  have hs' := (ZMod.natCast_eq_zero_iff _ _).mpr hs
  push_cast at hbc hk' hs'
  rw [hx] at hbc
  have hbase : ((k:ZMod H)-1)*C=2*A := by
    linear_combination (C:ZMod H)*hk' + (A:ZMod H)*hbc
  apply ho.dvd_of_dvd_mul_left
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination (C:ZMod H)*hs' - ((k:ZMod H)^2+2*k+3)*hbase

/-- Every internal candidate forces the positive reciprocal quotient J
to be minus one modulo the exact top period, uniformly in A, B and C. -/
theorem quotient {A B C k t : ℕ} (hB : 0<B) (hBC : B*C=2^(2^t)+1)
    (hk : k=A*B+1) (hD : 2^(t+1)∣k)
    (ha : k^4-1∣(2^(2^t))^2-1) :
    let S := (k+1)*(k^2+1)
    let H := S/S.gcd C
    ∃ J : ℕ, H*J=2*C+A*(k^2+2*k+3) ∧ 2^(t+1)∣J+1 ∧
      (2^(t+1)-1)*H≤2*C+A*(k^2+2*k+3) := by
  let S := (k+1)*(k^2+1)
  let G := S.gcd C
  let H := S/G
  let D := 2^(t+1)
  have hx : 0<(2:ℕ)^(2^t) := by positivity
  have hF : G*H=S := by rw [mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left S C)
  have hs : H∣S := hF ▸ dvd_mul_left _ _
  have hh : H∣2^(2^t)-1 := lower hB hx hBC hk ha
  have h2k : 2∣k := (dvd_pow_self 2 (Nat.succ_ne_zero t)).trans hD
  have ho : H.Coprime 2 := by
    apply Nat.Coprime.coprime_dvd_left hs
    apply Nat.coprime_two_right.mpr
    obtain ⟨n,hn⟩ := h2k
    dsimp [S]
    rw [hn]
    exact (show Odd (2*n+1) from ⟨n,rfl⟩).mul (show Odd ((2*n)^2+1) from ⟨2*n^2,by ring⟩)
  obtain ⟨J,hJ⟩ := reciprocal hx hBC hk hs hh ho
  have hC := fermat_factor_residue (t:=t) (hBC ▸ dvd_mul_left C B)
  have hG := fermat_factor_residue (t:=t) ((Nat.gcd_dvd_right S C).trans (hBC ▸ dvd_mul_left C B))
  have hBb := fermat_factor_residue (t:=t) (hBC ▸ dvd_mul_right B C)
  have cC : (C:ZMod D)=1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hC
  have cG : (G:ZMod D)=1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hG
  have cB : (B:ZMod D)=1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hBb
  have ck : (k:ZMod D)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hD
  have ca := congrArg (fun n : ℕ => (n:ZMod D)) hk
  have ch := congrArg (fun n : ℕ => (n:ZMod D)) hF
  change (G*H:ℕ)=(k+1)*(k^2+1) at hF
  change ((G*H:ℕ):ZMod D)=(((k+1)*(k^2+1):ℕ):ZMod D) at ch
  have cj := congrArg (fun n : ℕ => (n:ZMod D)) hJ
  push_cast at ca ch cj
  simp [ck,cB] at ca
  simp [ck,cG] at ch
  rw [cC,ck,ch] at cj
  have hjD : D∣J+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast
    linear_combination -cj - 3*ca)
  have hmin := Nat.le_of_dvd (Nat.succ_pos J) hjD
  exact ⟨J,hJ.symm,hjD,by rw [hJ,mul_comm H]; exact Nat.mul_le_mul_right H (by omega)⟩

#print axioms quotient
end HaslerReciprocalAttachment