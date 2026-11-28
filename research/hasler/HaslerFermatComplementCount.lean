import HaslerReciprocalPair
import HaslerSemiprimeTop
import HaslerFermatWitnesses

set_option exponentiation.threshold 16384
set_option maxRecDepth 20000

namespace HaslerFermatComplementCount
open private strict_size from HaslerReciprocalPair
open private no_common from HaslerFermatWitnesses
open private fermat_factor_residue from HaslerLayerDescent

/-- A prime complementary Fermat divisor must be unused, even when the
attachment B on the other side is composite. The entire successor product
and the lower part A of the predecessor must then fit in the lower layer. -/
theorem prime_quotient {A B C k b : ℕ} (hb : 0<b) (hA : 0<A) (hB : 1<B)
    (hf : B*C=(2^b)^2+1) (hk : k=A*B+1) (he : Even k) (hc : C.Prime)
    (hi : k^4-1∣((2^b)^2)^2-1) :
    ¬C∣(k+1)*(k^2+1) ∧ A*((k+1)*(k^2+1))∣(2^b)^2-1 := by
  let T := (2:ℕ)^b
  have hX : (2:ℕ)^(2*b)=T^2 := by dsimp [T]; rw [mul_comm 2 b,pow_mul]
  have hs := strict_size (Nat.mul_pos (by decide) hb) hB (hX ▸ hf) hk (hX ▸ hi)
  rw [hX] at hs
  have hlt : k<T := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h 2)) hs
  have hBk : B<k := by have h := Nat.le_mul_of_pos_left B hA; omega
  have hbig : T<C := by
    by_contra! hh
    have h := Nat.mul_le_mul (hBk.le.trans hlt.le) hh
    nlinarith only [h,hf,show T=2^b from rfl]
  have hskip := HaslerSemiprimeTop.large_avoids (by omega : 1<k) hlt he
    (even_iff_two_dvd.mpr (dvd_pow_self 2 hb.ne')) hc hbig (hf ▸ dvd_mul_left C B)
  have hCA : ¬C∣A := by
    intro h
    have hle := Nat.le_of_dvd hA h
    have h' := Nat.le_mul_of_pos_right A (show 0<B by omega)
    omega
  have cop := (hc.coprime_iff_not_dvd.mpr (fun h => (hc.dvd_mul.mp h).elim hCA hskip)).symm
  let S := (k+1)*(k^2+1)
  have hN : k^4-1=B*(A*S) := by
    apply Nat.sub_eq_of_eq_add
    dsimp [S]; rw [hk]; ring
  have hx : 0<T^2 := by dsimp [T]; positivity
  have hpair : (T^2)^2-1=B*(C*(T^2-1)) := by
    rw [←mul_assoc,hf]
    have h := Nat.sub_add_cancel hx
    change (T^2)^2-1=(T^2+1)*(T^2-1)
    generalize T^2=v at h ⊢
    generalize v-1=u at h ⊢
    rw [←h]; exact Nat.sub_eq_of_eq_add (by ring)
  change k^4-1∣(T^2)^2-1 at hi
  rw [hN,hpair,mul_dvd_mul_iff_left (show B≠0 by omega)] at hi
  exact ⟨hskip,cop.dvd_of_dvd_mul_left hi⟩

/-- A prime shared between the top Fermat factor and the quadratic
successor divides one of two dyadically reduced odd differences. -/
theorem signs {T k E u m q : ℕ} (hq : q.Prime) (hf : q∣T^2+1)
    (hn : q∣k^2+1) (he : T=E*u) (hk : k=E*m) (hlt : k<T) :
    (q∣u-m ∨ q∣u+m) ∧ E*q≤T+k := by
  let : Fact q.Prime := ⟨hq⟩
  have hx := (ZMod.natCast_eq_zero_iff _ _).mpr hf
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hn
  rw [he] at hx
  rw [hk] at hz
  push_cast at hx hz
  have hE : (E:ZMod q)≠0 := by intro h; simp [h] at hx
  have hsq : ((u:ZMod q))^2=((m:ZMod q))^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hE)
    linear_combination hx-hz
  have hlt' : m<u := Nat.lt_of_mul_lt_mul_left (he ▸ hk ▸ hlt)
  have hcase : q∣u-m ∨ q∣u+m := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
    · left
      exact (Nat.modEq_iff_dvd' hlt'.le).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).symm
    · right
      exact (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; linear_combination h)
  have hle : q≤u+m := by
    rcases hcase with h|h
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt') h; omega
    · exact Nat.le_of_dvd (by omega) h
  exact ⟨hcase,by rw [he,hk,←mul_add]; exact Nat.mul_le_mul_left _ hle⟩

/-- With arbitrary multiplicities of the unlisted factors of F12 there
are two different primes in the complementary factor. Removing the
two mandatory primes leaves W; W is one modulo 8192 and satisfies the
explicit size inequality below. -/
theorem at_8192 {B C k a m : ℕ} (hb : 1<B)
    (hf : B*C=HaslerFivePartial.layer 13) (hk : k=65535*B+1)
    (ha : k^4-1∣2^k-1) (hi : k^4-1∣2^8192-1) (hkm : k=2^a*m) (hm : Odd m) :
    let T := (2:ℕ)^2048
    ∃ q r W : ℕ, q.Prime ∧ r.Prime ∧ q≠r ∧ q∣HaslerFivePartial.remainder 13 ∧
      r∣HaslerFivePartial.remainder 13 ∧ q∣k+1 ∧ r∣k^2+1 ∧ C=q*r*W ∧
      W ≡ 1 [MOD 8192] ∧ 2^a*r≤T+k ∧ 2^a*(T^2+1)≤B*(k+1)*(T+k)*W := by
  let T := (2:ℕ)^2048
  have hgt : 1<k := by omega
  have hev := even_iff_two_dvd.mp (HaslerPartial.even_of_divisibility hgt ha)
  have hB : B∣HaslerFivePartial.layer 13 := hf ▸ dvd_mul_right _ _
  obtain ⟨_,q,r,_,hq,hr,_,_,hqr,_,hqk,hrk,_,hqu,hru⟩ :=
    HaslerFermatWitnesses.three_8192 hb hB hk ha hi
  have hdu : HaslerFivePartial.remainder 13∣HaslerFivePartial.layer 13 :=
    (HaslerFivePartial.data (t:=13) (by decide) (by decide)).1 ▸ dvd_mul_left _ _
  have hbp : B∣k-1 := by rw [hk,Nat.add_sub_cancel]; exact dvd_mul_left _ _
  have hqc := (hq.dvd_mul.mp (hf.symm ▸ hqu.trans hdu)).resolve_left
    (fun h => (no_common hgt hev hq).1 (h.trans hbp) hqk)
  have hrc := (hr.dvd_mul.mp (hf.symm ▸ hru.trans hdu)).resolve_left
    (fun h => (no_common hgt hev hr).2.1 (h.trans hbp) hrk)
  obtain ⟨W,hW⟩ := (hq.coprime_iff_not_dvd.mpr (fun h => hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h))).mul_dvd_of_dvd_of_dvd hqc hrc
  have hrf : HaslerFivePartial.layer 13=T^2+1 := by
    change (2:ℕ)^4096+1=((2:ℕ)^2048)^2+1
    rw [←pow_mul]
  have hid : (2:ℕ)^8192=(2^4096)^2 := by rw [←pow_mul]
  have hs := strict_size (by decide : 0<4096) hb (show B*C=2^4096+1 from hf) hk (hid ▸ hi)
  have hsq : (2:ℕ)^4096=T^2 := by
    change (2:ℕ)^4096=(2^2048)^2
    rw [←pow_mul]
  rw [hsq] at hs
  have ht : k<T := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h 2)) hs
  have hm0 : 0<m := by obtain ⟨v,h⟩ := hm; omega
  have hE : 2^a≤k := hkm ▸ Nat.le_mul_of_pos_right _ hm0
  have hal : a≤2048 := ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (hE.trans_lt ht)).le
  obtain ⟨u,hu⟩ : 2^a∣T := pow_dvd_pow 2 hal
  have hsg := (signs hr (hrf ▸ hru.trans hdu) hrk hu hkm ht).2
  have hQle := Nat.le_of_dvd (Nat.succ_pos _) hqk
  have hres := fermat_factor_residue (t:=12) (B:=W)
    (show W∣HaslerFivePartial.layer 13 from ((hW ▸ dvd_mul_left _ _).trans (hf ▸ dvd_mul_left C B)))
  refine ⟨q,r,W,hq,hr,hqr,hqu,hru,hqk,hrk,hW,hres,hsg,?_⟩
  have hh : 2^a*q*r≤(k+1)*(T+k) := by
    simpa [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul hQle hsg
  rw [←hrf,←hf,hW]
  calc
    _ = B*(2^a*q*r)*W := by ring
    _ ≤ B*((k+1)*(T+k))*W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
    _ = _ := by ring

/-- In particular no pure power of one prime can be the complementary
factor of F12 in the internal order-8192 case. -/
theorem no_prime_power_8192 {B C k : ℕ} (hb : 1<B)
    (hf : B*C=HaslerFivePartial.layer 13) (hk : k=65535*B+1)
    (ha : k^4-1∣2^k-1) (hi : k^4-1∣2^8192-1)
    {p n : ℕ} (hp : p.Prime) : C≠p^n := by
  intro hC
  obtain ⟨a,m,hm,hkm⟩ := Nat.exists_eq_two_pow_mul_odd (n:=k) (by omega)
  obtain ⟨q,r,W,hq,hr,hne,_,_,_,_,hW,_⟩ := at_8192 hb hf hk ha hi hkm hm
  have hdq : q∣C := hW ▸ (dvd_mul_right q r).trans (dvd_mul_right _ _)
  have hdr : r∣C := hW ▸ (dvd_mul_left r q).trans (dvd_mul_right _ _)
  have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (hC ▸ hdq))
  have hrp := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow (hC ▸ hdr))
  exact hne (hqp.trans hrp.symm)

/-- Below the indicated size of B the complementary cofactor contains
at least three prime factors counted with multiplicity. The first two
are distinct and unlisted; the third is again a top-layer prime. -/
theorem third_factor_8192 {B C k a m : ℕ} (hb : 1<B)
    (hf : B*C=HaslerFivePartial.layer 13) (hk : k=65535*B+1)
    (ha : k^4-1∣2^k-1) (hi : k^4-1∣2^8192-1) (hkm : k=2^a*m) (hm : Odd m)
    (hsmall : B*(k+1)*(2^2048+k)<2^a*((2^2048)^2+1)) :
    ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧ q≠r ∧
      q∣HaslerFivePartial.remainder 13 ∧ r∣HaslerFivePartial.remainder 13 ∧
      q∣k+1 ∧ r∣k^2+1 ∧ 8193≤s ∧ q*r*s∣C := by
  obtain ⟨q,r,W,hq,hr,hne,hqr,hrr,hqk,hrk,hW,_,_,hbound⟩ :=
    at_8192 hb hf hk ha hi hkm hm
  have hw : W≠1 := by rintro rfl; rw [mul_one] at hbound; exact (not_lt_of_ge hbound) hsmall
  obtain ⟨s,hs,hsW⟩ := Nat.exists_prime_and_dvd hw
  have hsF := hsW.trans ((hW ▸ dvd_mul_left _ _).trans (hf ▸ dvd_mul_left C B))
  have hres := fermat_factor_residue (t:=12) (B:=s) hsF
  have hsle := Nat.le_of_dvd (show 0<s-1 by have := hs.one_lt; omega)
    ((Nat.modEq_iff_dvd' (show 1≤s from hs.one_lt.le)).mp hres.symm)
  exact ⟨q,r,s,hq,hr,hs,hne,hqr,hrr,hqk,hrk,by change 8192≤s-1 at hsle; omega,
    hW ▸ Nat.mul_dvd_mul_left (q*r) hsW⟩

/-- Removing a prime complement also removes the newest unlisted block
from the possible sources of any prime witness in either successor. -/
theorem earlier {t B C k q : ℕ} (ht : 13≤t) (hu : t≤16) (hB : 1<B)
    (hf : B*C=HaslerFivePartial.layer t) (hk : k=65535*B+1) (hc : C.Prime)
    (ha : k^4-1∣2^k-1) (hi : k^4-1∣2^(2^t)-1)
    (hq : q.Prime) (hqs : q∣(k+1)*(k^2+1)) (hr : q∣HaslerFermatWitnesses.surplus t) :
    q∣HaslerFermatWitnesses.surplus (t-1) := by
  have he := HaslerPartial.even_of_divisibility (by omega : 1<k) ha
  let b := (2:ℕ)^(t-2)
  have hp : 2^(t-1)=b*2 := by
    dsimp [b]; conv_lhs => rw [show t-1=t-2+1 by omega,pow_succ]
  have htop : HaslerFivePartial.layer t=(2^b)^2+1 := by
    unfold HaslerFivePartial.layer; rw [hp,pow_mul]
  have htot : (2:ℕ)^(2^t)=((2^b)^2)^2 := by
    have hadd : 2^t=(b*2)*2 := by
      conv_lhs => rw [show t=t-1+1 by omega,pow_succ]
      rw [hp]
    rw [hadd,pow_mul,pow_mul]
  have hskip := (prime_quotient (by dsimp [b]; positivity) (by decide : 0<65535) hB
    (htop ▸ hf) hk he hc (htot ▸ hi)).1
  have hsplit : HaslerFermatWitnesses.surplus t=
      HaslerFermatWitnesses.surplus (t-1)*HaslerFivePartial.remainder t := by
    unfold HaslerFermatWitnesses.surplus
    nth_rw 1 [show t-12=(t-1-12)+1 by omega]
    rw [List.range_succ,List.map_append,List.prod_append]
    simp [show 13+(t-1-12)=t by omega]
  rw [hsplit] at hr
  refine (hq.dvd_mul.mp hr).resolve_right ?_
  intro hr'
  have hdata := (HaslerFivePartial.data ht hu).1
  have hdF := hr'.trans (hdata ▸ dvd_mul_left _ _)
  rcases hq.dvd_mul.mp (hf.symm ▸ hdF) with hqb|hqc
  · have hprec : q∣k-1 := by rw [hk,Nat.add_sub_cancel]; exact hqb.trans (dvd_mul_left _ _)
    have hn := no_common (by omega : 1<k) (even_iff_two_dvd.mp he) hq
    exact (hq.dvd_mul.mp hqs).elim (hn.1 hprec) (hn.2.1 hprec)
  · exact hskip (((Nat.prime_dvd_prime_iff_eq hq hc).mp hqc) ▸ hqs)

end HaslerFermatComplementCount

#print axioms HaslerFermatComplementCount.prime_quotient
#print axioms HaslerFermatComplementCount.at_8192
#print axioms HaslerFermatComplementCount.no_prime_power_8192
#print axioms HaslerFermatComplementCount.earlier
#print axioms HaslerFermatComplementCount.third_factor_8192