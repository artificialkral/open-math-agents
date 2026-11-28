import HaslerInternalTop

namespace HaslerSemiprimeTop
open private order_test from HaslerOrderInterface
open private top_order from HaslerInternalTop

/-- A prime of the top Fermat factor above the square root cannot divide
either successor at a smaller even candidate. -/
theorem large_avoids {X k r : ℕ} (hk : 1<k) (hlt : k<X) (hke : Even k)
    (hXe : Even X) (hr : r.Prime) (hbig : X<r) (hf : r∣X^2+1) :
    ¬r∣(k+1)*(k^2+1) := by
  intro h
  rcases hr.dvd_mul.mp h with hl|hq
  · have := Nat.le_of_dvd (Nat.succ_pos _) hl; omega
  let : Fact r.Prime := ⟨hr⟩
  have hx0 := (ZMod.natCast_eq_zero_iff _ _).mpr hf
  have hk0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq
  push_cast at hx0 hk0
  have he : (X:ZMod r)^2=(k:ZMod r)^2 := by linear_combination hx0-hk0
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
  · have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    change X%r=k%r at hz
    rw [Nat.mod_eq_of_lt hbig,Nat.mod_eq_of_lt (hlt.trans hbig)] at hz
    omega
  · have hd : r∣X+k := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; linear_combination he)
    obtain ⟨u,hu⟩ := hXe
    obtain ⟨v,hv⟩ := hke
    have hs : X+k=2*(u+v) := by omega
    rw [hs] at hd
    rcases hr.dvd_mul.mp hd with htwo|hhalf
    · have := Nat.le_of_dvd (by decide : 0<2) htwo; omega
    · have := Nat.le_of_dvd (by omega : 0<u+v) hhalf; omega

/-- For a semiprime top layer, the small prime belongs to the
predecessor, the large prime goes to the unused cofactor, and both
successors already pass at half the predecessor period. -/
theorem descend {k t C q r : ℕ} (hk : 1<k) (hd : orderOf (2:ZMod (k-1))=2^(t+2))
    (hdk : 2^(t+2)∣k) (hC : 2^(2^(t+2))-1=(k-1)*C) (hi : (k+1)*(k^2+1)∣C)
    (hq : q.Prime) (hr : r.Prime) (hqr : q≤r) (hF : ((2:ℕ)^(2^t))^2+1=q*r) :
    let X := (2:ℕ)^(2^t)
    ∃ b z : ℕ, k-1=b*q ∧ C=((k+1)*(k^2+1))*(r*z) ∧
      X^2-1=b*((k+1)*(k^2+1))*z ∧ 2^(t+2)-1≤b ∧ ¬r∣(k+1)*(k^2+1) := by
  let X := (2:ℕ)^(2^t)
  let S := (k+1)*(k^2+1)
  let D := (2:ℕ)^(t+2)
  have hx : 1<X := one_lt_pow₀ (by decide) (pow_ne_zero _ (by decide))
  have hDr : 0<D := by dsimp [D]; positivity
  have hD2 : 2∣D := dvd_pow_self 2 (by omega : t+2≠0)
  obtain ⟨hkX,A,B,p,l,hab,ha,has,hbs,had,hbd,_,_,_,_,_⟩ := HaslerInternalTop.split hk hd hC hi
  change k≤X at hkX
  change X^2+1=A*B at hab
  change X^2+1=q*r at hF
  have hlt : k<X := by
    apply lt_of_le_of_ne hkX
    intro heq
    have hh : k-1∣2^(2^t)-1 := by rw [heq]
    have hv := Nat.le_of_dvd (pow_pos (by decide) _) ((order_test _ _).mpr hh)
    rw [hd,pow_add] at hv
    have hp : 0<(2:ℕ)^t := by positivity
    norm_num at hv
  have hlarge : X<r := by
    by_contra! hg
    have hm := Nat.mul_le_mul (hqr.trans hg) hg
    nlinarith only [hm,hF]
  have hqA : A=q := by
    have hrd : r∣A*B := (hF.symm.trans hab) ▸ dvd_mul_left r q
    rcases hr.dvd_mul.mp hrd with h|h
    · have := Nat.le_of_dvd (by omega : 0<A) h
      change A<X at has; omega
    obtain ⟨c,hc⟩ := h
    have hh : q*r = (A*c)*r := by rw [←hF,hab,hc]; ring
    have he := Nat.eq_of_mul_eq_mul_right hr.pos hh
    exact ((Nat.dvd_prime hq).mp (show A∣q from ⟨c,he⟩)).resolve_left (by omega)
  rw [hqA] at had hab
  have hBr := Nat.eq_of_mul_eq_mul_left hq.pos (hab.symm.trans hF)
  rw [hBr] at hbd
  have hnr := large_avoids hk hlt (even_iff_two_dvd.mpr (hD2.trans hdk))
    (even_iff_two_dvd.mpr (dvd_pow_self 2 (pow_ne_zero _ (by decide)))) hr hlarge
    (hF ▸ dvd_mul_left r q)
  obtain ⟨b,hb⟩ := had
  obtain ⟨T,hT⟩ := hi
  rw [hT] at hbd
  obtain ⟨z,hz⟩ := (hr.dvd_mul.mp hbd).resolve_left hnr
  have hX4 : 2^(2^(t+2))=X^4 := by rw [pow_add,pow_mul]; rfl
  have hm : (X^2+1)*(X^2-1)=X^4-1 := by
    symm; apply Nat.sub_eq_of_eq_add
    have he := Nat.sub_add_cancel (Nat.one_le_pow 2 X hx.le)
    generalize X^2-1=y at he ⊢; rw [show X^4=(X^2)^2 by ring,←he]; ring
  have hfac : (q*r)*(X^2-1)=(q*r)*(b*S*z) := by
    calc
      _ = (X^2+1)*(X^2-1) := by rw [hF]
      _ = _ := by rw [hm,←hX4,hC,hb,hT,hz]; dsimp [S]; ring
  have hidx := top_order hq (hF ▸ dvd_mul_right q r)
  let : Fact q.Prime := ⟨hq⟩
  have hq2 : (2:ZMod q)≠0 := by
    intro hh
    have hh' := pow_orderOf_eq_one (2:ZMod q)
    rw [hidx,hh,zero_pow (pow_ne_zero _ (by decide))] at hh'
    exact zero_ne_one hh'
  have hDq : D∣q-1 := by change 2^(t+2)∣q-1; rw [←hidx]; exact ZMod.orderOf_dvd_card_sub_one hq2
  have hq1 := (Nat.modEq_iff_dvd' hq.one_le).mpr hDq
  have hq1' : q≡1 [MOD D] := hq1.symm
  have hrem : D∣b+1 := Nat.modEq_zero_iff_dvd.mp (calc
    b+1 ≡ q*b+1 [MOD D] := by simpa using (hq1'.symm.mul_right b).add_right 1
    _ = k := by omega
    _ ≡ 0 [MOD D] := Nat.modEq_zero_iff_dvd.mpr hdk)
  exact ⟨b,z,by simpa [mul_comm] using hb,by rw [hT,hz],
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq.pos hr.pos) hfac,
    by have := Nat.le_of_dvd (Nat.succ_pos b) hrem; omega,hnr⟩


/-- The digit after division by Q in 2T+1 is again -1 modulo H.
This gives a fourth-root constraint for any odd top factor Q carried
by the predecessor when the whole successor product is carried below it. -/
theorem fourth_gap {X k Q H b T : ℕ} (hH : 2≤H) (hQ : 1<Q) (ho : Q.Coprime 2)
    (hF : Q∣X^2+1) (hb : k=Q*b+1) (hM : X^2=((k+1)*(k^2+1))*T+1)
    (hHk : H∣k) (hHX : H∣X^2) (hHQ : H∣Q-1) :
    (Q*(H-1))^4 < 2*X^2 := by
  have hQr : Q≡1 [MOD H] := ((Nat.modEq_iff_dvd' hQ.le).mpr hHQ).symm
  have hQz : (Q:ZMod H)=1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hQr
  have hkz := (ZMod.natCast_eq_zero_iff _ _).mpr hHk
  have hXz := (ZMod.natCast_eq_zero_iff _ _).mpr hHX
  have hkb := congrArg (fun n : ℕ => (n:ZMod H)) hb
  push_cast at hkb
  rw [hQz,one_mul,hkz] at hkb
  have hbd : H∣b+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hkb.symm)
  have hble : H-1≤b := by have := Nat.le_of_dvd (Nat.succ_pos b) hbd; omega
  have hkQ := congrArg (fun n : ℕ => (n:ZMod Q)) hb
  push_cast at hkQ
  simp only [ZMod.natCast_self,zero_mul,zero_add] at hkQ
  have hmQ := congrArg (fun n : ℕ => (n:ZMod Q)) hM
  have hfQ := (ZMod.natCast_eq_zero_iff _ _).mpr hF
  push_cast at hmQ hfQ
  rw [hkQ] at hmQ
  have hQT : Q∣2*(2*T+1) := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast; linear_combination hfQ-hmQ)
  obtain ⟨J,hJ⟩ := ho.dvd_of_dvd_mul_left hQT
  have hmH := congrArg (fun n : ℕ => (n:ZMod H)) hM
  push_cast at hmH hXz
  rw [hXz,hkz] at hmH
  simp at hmH
  have hjH := congrArg (fun n : ℕ => (n:ZMod H)) hJ
  push_cast at hjH
  rw [hQz,one_mul] at hjH
  have hJd : H∣J+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast; linear_combination -hjH-2*hmH)
  have hJle : H-1≤J := by have := Nat.le_of_dvd (Nat.succ_pos J) hJd; omega
  let n := Q*(H-1)
  have hn2 : 2≤n := hQ.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have hnk : n<k := by have hh := Nat.mul_le_mul_left Q hble; dsimp [n]; omega
  have hnT : n-1 ≤ 2*T := by have hh := Nat.mul_le_mul_left Q hJle; dsimp [n]; omega
  have hpoly : n^4 < (n-1)*((n+2)*((n+1)^2+1)) := by
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hn2
    rw [hs,show 2+s-1=1+s by omega]
    nlinarith only [Nat.zero_le s,Nat.zero_le (s^2),Nat.zero_le (s^3)]
  calc
    _ < _ := hpoly
    _ ≤ (2*T)*((k+1)*(k^2+1)) := Nat.mul_le_mul hnT (Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega : n+1≤k) 2) 1))
    _ ≤ 2*X^2 := by rw [hM]; nlinarith only [Nat.zero_le (((k+1)*(k^2+1))*T)]

/-- A balanced semiprime top layer is impossible in the internal
branch. The inequality is quantitative in the full predecessor period. -/
theorem unbalanced {k t C q r : ℕ} (hk : 1<k) (hd : orderOf (2:ZMod (k-1))=2^(t+2))
    (hdk : 2^(t+2)∣k) (hC : 2^(2^(t+2))-1=(k-1)*C) (hi : (k+1)*(k^2+1)∣C)
    (hq : q.Prime) (hr : r.Prime) (hqr : q≤r) (hF : ((2:ℕ)^(2^t))^2+1=q*r) :
    (q*(2^(t+2)-1))^4 < 2*((2:ℕ)^(2^t))^2 := by
  let X := (2:ℕ)^(2^t)
  have hxq : q∣X^2+1 := hF ▸ dvd_mul_right q r
  obtain ⟨b,z,hb,_,hm,_,_⟩ := descend hk hd hdk hC hi hq hr hqr hF
  have hx : 1≤X^2 := Nat.one_le_pow 2 X (Nat.one_le_pow _ _ (by decide))
  have hform : X^2=((k+1)*(k^2+1))*(b*z)+1 := by
    have hh := Nat.sub_add_cancel hx
    change X^2-1=b*((k+1)*(k^2+1))*z at hm
    rw [hm] at hh; rw [←hh]; ring
  have hidx := top_order hq hxq
  let : Fact q.Prime := ⟨hq⟩
  have htwo : (2:ZMod q)≠0 := by
    intro he
    have h := pow_orderOf_eq_one (2:ZMod q)
    rw [hidx,he,zero_pow (pow_ne_zero _ (by decide))] at h
    exact zero_ne_one h
  have hqd : 2^(t+2)∣q-1 := by rw [←hidx]; exact ZMod.orderOf_dvd_card_sub_one htwo
  have hodd : q.Coprime 2 := hq.coprime_iff_not_dvd.mpr (by
    intro hh; exact htwo (by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hh))
  have hX : 2^(t+2)∣X^2 := by
    dsimp only [X]; rw [←pow_mul,←pow_succ]
    exact pow_dvd_pow 2 (show t+1<2^(t+1) from Nat.lt_two_pow_self)
  exact fourth_gap (by exact Nat.le_of_dvd (by positivity) (dvd_pow_self 2 (by omega : t+2≠0)))
    hq.one_lt hodd hxq (by rw [mul_comm q b,←hb]; omega) hform hdk hX hqd

end HaslerSemiprimeTop
#print axioms HaslerSemiprimeTop.large_avoids
#print axioms HaslerSemiprimeTop.descend
#print axioms HaslerSemiprimeTop.fourth_gap
#print axioms HaslerSemiprimeTop.unbalanced