import HaslerTopWitnessSize
import HaslerLayerDescent
import HaslerH1MersenneOrders

namespace HaslerTopReplacement
open private split_mersenne from HaslerLayerDescent
open private cofactor_congruence from HaslerTopWitnessSize
open private modEq_one_of_prime_divisors individual_coprime_minus_square coprime_sub_one_of_dvd composite_factorization from HaslerQuadraticGap
open private period from HaslerH1MersenneOrders
open private order_test from HaslerOrderInterface

/-- Replacing a complete composite top Fermat factor by any proper
nontrivial divisor preserves the exact predecessor order and the exact
dyadic part of the candidate. The new mixed candidate is below the old
odd part. This statement concerns the predecessor and supplies the exact
relation needed to examine the two successor tests. -/
theorem smaller {t k p A B C : ℕ} (ht : 4≤t) (hk : k=2^(t+1)*p) (ho : Odd p)
    (hgt : 1<k) (hpre : k-1∣2^(2^(t+1))-1)
    (hA : k-1=A*Nat.fermatNumber t) (hF : Nat.fermatNumber t=B*C)
    (hB : 1<B) (hC : 1<C) :
    let D := 2^(t+1)
    let K := A*B+1
    ∃ x z : ℕ, K=D*x ∧ Odd x ∧ 1<x ∧ 0<z ∧ C=2*D*z+1 ∧
      p=2*z*(K-1)+x ∧ 2*K-1≤p ∧ orderOf (2:ZMod (K-1))=D ∧ ¬∃ v : ℕ, K=2^v := by
  let D := (2:ℕ)^(t+1)
  let K := A*B+1
  let F := Nat.fermatNumber t
  have hD : 0<D := pow_pos (by decide) _
  have hFp : 0<F := (Nat.two_lt_fermatNumber t).trans' (by decide)
  have hAp : 0<A := by
    by_contra! hh
    rw [show A=0 by omega,zero_mul] at hA
    omega
  have hBK : K-1=A*B := Nat.add_sub_cancel _ 1
  have hK : 1<K := Nat.lt_succ_of_le (Nat.mul_pos hAp (by omega))
  have hFA : k-1=Nat.fermatNumber ((t+1)-1)*A := by simpa [mul_comm] using hA
  have hDA := cofactor_congruence (t:=t+1) (by omega) hk (by omega) hFA
  have hlow : A∣2^(2^t)-1 := by
    have hh : F*A ∣ F*(2^(2^t)-1) := by
      rw [mul_comm F A,mul_comm F,←hA]
      change k-1 ∣ (2^(2^t)-1)*(2^(2^t)+1)
      rwa [←split_mersenne]
    exact (mul_dvd_mul_iff_left hFp.ne').mp hh
  obtain ⟨hord,hDK⟩ := HaslerLayerDescent.attach_highest_layer hlow
    (show B∣2^(2^t)+1 from ⟨C,hF⟩) hB hDA
  change D∣K at hDK
  obtain ⟨x,hx⟩ := hDK
  have hcF : C∣F := by change C∣Nat.fermatNumber t;rw [hF];exact dvd_mul_left _ _
  have hmod : C ≡ 1 [MOD 2*D] := by
    apply modEq_one_of_prime_divisors (by omega : C≠0)
    intro q hq hqc
    obtain ⟨a,ha⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) hq (hqc.trans hcF)
    have he : (2:ℕ)^(t+2)=2*D := by change 2^(t+1+1)=2*2^(t+1);rw [pow_succ']
    rw [he] at ha
    apply (Nat.modEq_of_dvd' hq.pos _).symm
    exact ⟨a,by rw [ha,Nat.add_sub_cancel,mul_comm]⟩
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' hC.le).mp hmod.symm
  have hCZ : C=2*D*z+1 := by omega
  have hzp : 0<z := by
    by_contra! h
    rw [show z=0 by omega,mul_zero] at hCZ
    omega
  have hshape : k-1=C*(K-1) := by rw [hBK,hA,hF];ring
  have hstep : k=2*D*z*(K-1)+K := by
    have hw := Nat.sub_add_cancel hgt.le
    rw [hshape,hCZ,Nat.add_mul,one_mul] at hw
    omega
  have hpEq : p=2*z*(K-1)+x := by
    apply Nat.eq_of_mul_eq_mul_left hD
    calc
      D*p = k := hk.symm
      _ = 2*D*z*(K-1)+K := hstep
      _ = _ := by nth_rw 2 [hx];ring
  have hxOdd : Odd x := by
    obtain ⟨w,hw⟩ := ho
    rw [show 2*z*(K-1)=2*(z*(K-1)) by ring] at hpEq
    apply Nat.odd_iff.mpr
    omega
  have hxpos : 0<x := hxOdd.pos
  have hsmall : 2*K-1≤p := by
    have hh := Nat.mul_le_mul_right (K-1) (show 2≤2*z by omega)
    omega
  have hpure : ¬∃ v : ℕ, K=2^v := by
    rintro ⟨v,hv⟩
    have hm : 2^v-1=A*B := by rw [←hv,hBK]
    have he := (period hm).symm.trans hord
    have hv' : K=2^D := hv.trans (congrArg (fun u : ℕ ↦ 2^u) he)
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1<(2:ℕ)) hD.ne')) hpre
    change k-1≤2^D-1 at hle
    have hlt : K-1 < k-1 := by
      rw [hshape]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hC (by omega : 0<K-1)
    omega
  refine ⟨x,z,hx,hxOdd,?_,hzp,hCZ,hpEq,hsmall,?_,hpure⟩
  · by_contra! hh
    exact hpure ⟨t+1,by simpa only [show x=1 by omega,mul_one] using hx⟩
  · rwa [hBK]

/-- For a smaller candidate furnished by the replacement, the two
Mersenne numbers intersect exactly at the predecessor period. In the
prime-odd-part Hasler case both original successor primes are entirely
absent from the smaller Mersenne number. -/
theorem transfer_barrier {k t p K x : ℕ} (ht : 5≤t) (hp : p.Prime) (ho : p≠2)
    (hk : k=2^t*p) (hF : 2^(2^(t-1))+1∣k-1) (ha : k^4-1∣2^k-1)
    (hK : K=2^t*x) (hx : 0<x) (hxp : x<p) :
    (2^k-1).gcd (2^K-1)=2^(2^t)-1 ∧ ((k+1)*(k^2+1)).Coprime (2^K-1) := by
  have hnd := Nat.not_dvd_of_pos_of_lt hx hxp
  have hcop := hp.coprime_iff_not_dvd.mpr hnd
  have he : 2*2^(t-1)=(2:ℕ)^t := by
    rw [mul_comm,←pow_succ,Nat.sub_add_cancel (by omega : 1≤t)]
  have hb : 16≤(2:ℕ)^(t-1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4≤t-1)
  obtain ⟨hr,hq,hor,hoq⟩ := HaslerPrimeResidue.same_prime_order hb hp ho (he ▸ hk) hF ha
  rw [he] at hor hoq
  have avoid (n : ℕ) (hn : n.Prime) (hper : orderOf ((2:ZMod n)^(2^t))=p) :
      n.Coprime (2^K-1) := by
    apply hn.coprime_iff_not_dvd.mpr
    intro hd
    have hpower := orderOf_dvd_iff_pow_eq_one.mp ((order_test n K).mpr hd)
    rw [hK,pow_mul] at hpower
    exact hnd (hper ▸ orderOf_dvd_of_pow_eq_one hpower)
  exact ⟨by rw [Nat.pow_sub_one_gcd_pow_sub_one,hk,hK,Nat.gcd_mul_left,hcop.gcd_eq_one,mul_one],
    (avoid _ hr hor).mul_left (avoid _ hq hoq)⟩

/-- The exact overlap of the two new successor moduli with the old quartic
modulus comes from the removed cofactor C. In a Fermat replacement C already
divides the old predecessor Mersenne number. -/
theorem shared_divisor {k K C w : ℕ} (hK : 1<K) (he : 2∣K) (hC : 1<C)
    (hrel : k-1=C*(K-1)) (hpos : 1<k) (hns : k≠K^2)
    (hr : (k+1).Prime) (hq : (k^2+1).Prime) (hw : w∣(K+1)*(K^2+1)) :
    w∣k^4-1 ↔ w∣C := by
  have hlt : K<k := by
    have hh := Nat.mul_lt_mul_of_pos_right hC (by omega : 0<K-1)
    rw [one_mul,←hrel] at hh;omega
  have hCl : C<k+1 := by
    have hh := Nat.le_mul_of_pos_right C (by omega : 0<K-1)
    rw [←hrel] at hh;omega
  have hcross : ¬k+1∣K^2+1 := by
    intro h
    let R := ZMod (k+1)
    let : Fact (k+1).Prime := ⟨hr⟩
    have hsq := (ZMod.natCast_eq_zero_iff (K^2+1) (k+1)).mpr h
    push_cast at hsq
    have hlin : (C:R)*((K:R)-1)+2=0 := by
      have hsum : C*(K-1)+2=k+1 := by rw [←hrel];omega
      have hz := (ZMod.natCast_eq_zero_iff (C*(K-1)+2) (k+1)).mpr (hsum ▸ dvd_refl _)
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hK.le,Nat.cast_one,Nat.cast_ofNat] using hz
    have hdiff : (2:R)*((C:R)-((K:R)+1))=0 := by
      linear_combination (C:R)*hsq-((K:R)+1)*hlin
    have htwo : (2:R)≠0 := fun hz ↦ Nat.not_dvd_of_pos_of_lt (by decide : 0<2)
      (by omega : 2<k+1) ((ZMod.natCast_eq_zero_iff 2 (k+1)).mp (by simpa using hz))
    have hmod := (ZMod.natCast_eq_natCast_iff C (K+1) (k+1)).mp (by
      push_cast; exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left htwo))
    have hCK := hmod.eq_of_lt_of_lt hCl (by omega)
    apply hns
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K≠0)
    rw [hCK,hv] at hrel
    rw [hv]
    simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel] at hrel ⊢
    nlinarith only [hrel,Nat.sub_add_cancel hpos.le]
  have hR : (k+1).Coprime ((K+1)*(K^2+1)) := hr.coprime_iff_not_dvd.mpr
    (fun hh ↦ (hr.dvd_mul.mp hh).elim (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hcross)
  have hQ : (k^2+1).Coprime ((K+1)*(K^2+1)) := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hh
    rcases hq.dvd_mul.mp hh with hh|hh
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by nlinarith) hh
    · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (Nat.succ_lt_succ
        (Nat.pow_lt_pow_left hlt (by decide : (2:ℕ)≠0))) hh
  have hmc : (K-1).Coprime (K+1) := by
    rw [show K+1=(K-1)+2 by omega]
    exact Nat.coprime_self_add_right.mpr (coprime_sub_one_of_dvd hK.le Nat.prime_two he)
  have hprev := (hmc.mul_right (individual_coprime_minus_square hK he)).symm.of_dvd_left hw
  have hnew := (hR.mul_left hQ).symm.of_dvd_left hw
  rw [composite_factorization hpos.le,mul_assoc,hrel]
  constructor
  · intro hh
    exact hprev.dvd_of_dvd_mul_right (hnew.dvd_of_dvd_mul_right hh)
  · intro hh
    exact (hh.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)

/-- The smaller candidate's linear successor necessarily introduces a prime
absent from the entire original quartic modulus. The prime already fails
the common congruence of the removed top Fermat factors. -/
theorem fresh_prime {k K C t x : ℕ} (ht : 4≤t) (hK : 1<K) (hpos : 1<k)
    (hex : K=2^(t+1)*x) (hx : Odd x) (hC : 1<C) (hCt : C∣Nat.fermatNumber t)
    (hrel : k-1=C*(K-1)) (hns : k≠K^2) (hr : (k+1).Prime) (hq : (k^2+1).Prime) :
    ∃ q : ℕ, q.Prime ∧ q∣K+1 ∧ (¬q ≡ 1 [MOD 2^(t+2)]) ∧ ¬q∣k^4-1 := by
  have hnew : ∃ q : ℕ, q.Prime ∧ q∣K+1 ∧ ¬q ≡ 1 [MOD 2^(t+2)] := by
    by_contra! hall
    have hh := modEq_one_of_prime_divisors (Nat.succ_ne_zero K) hall
    have hd := (Nat.modEq_iff_dvd' (Nat.le_add_left 1 K)).mp hh.symm
    rw [Nat.add_sub_cancel,hex,pow_succ] at hd
    exact hx.not_two_dvd_nat ((mul_dvd_mul_iff_left (pow_ne_zero _ (by decide : (2:ℕ)≠0))).mp hd)
  obtain ⟨q,hqp,hqK,hmod⟩ := hnew
  have h2K : 2∣K := hex ▸ (dvd_pow_self 2 (Nat.succ_ne_zero t)).trans (dvd_mul_right _ _)
  refine ⟨q,hqp,hqK,hmod,?_⟩
  intro hh
  have hc := (shared_divisor hK h2K hC hrel hpos hns hr hq (hqK.trans (dvd_mul_right _ _))).mp hh
  obtain ⟨a,ha⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) hqp (hc.trans hCt)
  apply hmod
  apply (Nat.modEq_of_dvd' hqp.pos _).symm
  exact ⟨a,by rw [ha,Nat.add_sub_cancel,mul_comm]⟩

/-- In the prime-odd-part Hasler branch a proper split of the complete
top factor produces a smaller mixed predecessor of the very same order.
Its linear successor has a prime invisible in the original quartic modulus. -/
theorem prime_branch {t k p A B C : ℕ} (ht : 4≤t) (hp : p.Prime) (ho : p≠2)
    (hk : k=2^(t+1)*p) (hd : orderOf (2:ZMod (k-1))=2^(t+1))
    (hA : k-1=A*Nat.fermatNumber t) (hF : Nat.fermatNumber t=B*C)
    (hB : 1<B) (hC : 1<C) (ha : k^4-1∣2^k-1) :
    let K := A*B+1
    ∃ x q : ℕ, K=2^(t+1)*x ∧ Odd x ∧ 1<x ∧ 2*K-1≤p ∧
      orderOf (2:ZMod (K-1))=2^(t+1) ∧ (¬∃ v : ℕ, K=2^v) ∧
      q.Prime ∧ q∣K+1 ∧ (¬q ≡ 1 [MOD 2^(t+2)]) ∧ ¬q∣k^4-1 := by
  let K := A*B+1
  have hD : 0<(2:ℕ)^(t+1) := by positivity
  have hgt : 1<k := hk ▸ (hp.one_lt.trans_le (Nat.le_mul_of_pos_left p hD))
  have hpre := (order_test (k-1) (2^(t+1))).mp (dvd_of_eq hd)
  obtain ⟨x,_,hx,hodd,hxo,_,_,_,hbound,hper,hpow⟩ :=
    smaller ht hk (hp.odd_of_ne_two ho) hgt hpre hA hF hB hC
  change K=2^(t+1)*x at hx
  have hK : 1<K := hx ▸ hxo.trans_le (Nat.le_mul_of_pos_left x hD)
  have hdiv : Nat.fermatNumber t∣k-1 := by rw [hA];exact dvd_mul_left _ _
  have hk' : k=2*2^t*p := by simpa only [pow_succ'] using hk
  obtain ⟨hr,hq,_,_⟩ := HaslerPrimeResidue.same_prime_order
    (Nat.pow_le_pow_right (by decide : 0<2) ht) hp ho hk' hdiv ha
  have hrel : k-1=C*(K-1) := by rw [hA,hF];simp only [K,Nat.add_sub_cancel];ring
  have hns : k≠K^2 := by
    intro he
    have hpk : p∣k := hk ▸ dvd_mul_left _ _
    have hpk' := hp.dvd_of_dvd_pow (he ▸ hpk)
    change 2*K-1≤p at hbound
    exact Nat.not_dvd_of_pos_of_lt (by omega : 0<K) (by omega : K<p) hpk'
  obtain ⟨q,hqp,hqK,hmod,hnew⟩ := fresh_prime ht hK hgt hx hodd hC
    (hF ▸ dvd_mul_left _ _) hrel hns hr hq
  exact ⟨x,q,hx,hodd,hxo,hbound,hper,hpow,hqp,hqK,hmod,hnew⟩

end HaslerTopReplacement
#print axioms HaslerTopReplacement.smaller
#print axioms HaslerTopReplacement.transfer_barrier
#print axioms HaslerTopReplacement.shared_divisor
#print axioms HaslerTopReplacement.fresh_prime
#print axioms HaslerTopReplacement.prime_branch
