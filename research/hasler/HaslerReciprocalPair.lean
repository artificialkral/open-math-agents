import HaslerReciprocalAttachment
import HaslerLayerDescent

namespace HaslerReciprocalPair
open private lower from HaslerReciprocalAttachment

private theorem peel {s C z : ℕ} (hs : 0<s) (hc : s∣C*z) :
    s/s.gcd C ∣ z := by
  let g := s.gcd C
  have hdiv : s∣z*g := dvd_mul_gcd_of_dvd_mul (show s∣z*C by simpa only [mul_comm] using hc)
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hs
  have hfac : s/g*g=s := Nat.div_mul_cancel (Nat.gcd_dvd_left s C)
  exact (mul_dvd_mul_iff_right hg.ne').mp (show s/g*g∣z*g by rw [hfac]; exact hdiv)

private theorem remove_even {y x z K : ℕ} (he : z*y=K*x) (hx : Odd x)
    (hz : K.Coprime z) : ∃ w, y=K*w ∧ Odd w := by
  obtain ⟨w,hw⟩ := hz.dvd_of_dvd_mul_left (show K∣z*y from he ▸ dvd_mul_right _ _)
  have hK := (Nat.eq_zero_or_pos K)
  rcases hK with h|h
  · subst K
    simp only [zero_mul] at hw
    exact ⟨1,by simpa using hw,odd_one⟩
  have hh : z*w=x := Nat.eq_of_mul_eq_mul_left h (by rw [←he,hw]; ring)
  have hzw : Odd (z*w) := hh ▸ hx
  exact ⟨w,hw,(Nat.odd_mul.mp hzw).2⟩

/-- Both reciprocal coordinates strip off exactly the dyadic part of k
and its square. No odd prime can divide the two resulting coordinates. -/
theorem coordinates {A B C k a b m : ℕ} (ha : 0<a) (hAC : A.Coprime C)
    (hBC : B*C=2^b+1) (hk : k=A*B+1) (hmul : k=2^a*m) (hm : Odd m)
    (hs : k^2<2^b) :
    ∃ y z : ℕ, C+A=2^a*y ∧ C+A*(k+1)=(2^a)^2*z ∧ Odd y ∧ Odd z ∧ y.Coprime z := by
  let E : ℕ := 2^a
  let X : ℕ := 2^b
  have hmpos : 0<m := by obtain ⟨n,hn⟩ := hm; omega
  have hpow : 2^(2*a)≤k^2 := by
    rw [hmul,mul_pow,mul_comm 2 a,pow_mul]
    exact Nat.le_mul_of_pos_right _ (pow_pos hmpos 2)
  have hab : 2*a<b := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (hpow.trans_lt hs)
  obtain ⟨n,hn⟩ : 2*E^2∣X := by
    dsimp [E,X]
    rw [←pow_mul,←pow_succ',mul_comm a 2]
    exact pow_dvd_pow 2 (by omega)
  have hodB : Odd B := by
    have : Odd (B*C) := by
      rw [hBC]
      exact ((even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : b≠0))).add_odd odd_one)
    exact (Nat.odd_mul.mp this).1
  have heb : E.Coprime B := (Nat.coprime_two_left.mpr hodB).pow_left a
  have hl : B*(C+A)=X+k := by dsimp [X]; nlinarith only [hBC,hk]
  have hq : B*(C+A*(k+1))=X+k^2 := by
    have h : B*C=X+1 := hBC
    nlinarith only [h,hk,congrArg (·*k) hk]
  have h1 : B*(C+A)=E*(2*(E*n)+m) := by rw [hl,hn,hmul]; dsimp only [E]; ring
  have h2 : B*(C+A*(k+1))=E^2*(2*n+m^2) := by rw [hq,hn,hmul]; dsimp only [E]; ring
  obtain ⟨y,hy,hyodd⟩ := remove_even h1 ((even_two_mul _).add_odd hm) heb
  obtain ⟨z,hz,hzodd⟩ := remove_even h2 ((even_two_mul _).add_odd (hm.pow : Odd (m^2))) (heb.pow_left 2)
  refine ⟨y,z,hy,hz,hyodd,hzodd,?_⟩
  by_contra hc
  obtain ⟨p,hp,hpy,hpz⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hy' : p∣C+A := hy ▸ hpy.trans (dvd_mul_left _ _)
  have hz' : p∣C+A*(k+1) := hz ▸ hpz.trans (dvd_mul_left _ _)
  have hd : p∣A*k := (Nat.dvd_add_iff_right hy').mpr (by convert hz' using 1; ring)
  rcases hp.dvd_mul.mp hd with hpa|hpk
  · have hpc : p∣C := (Nat.dvd_add_iff_left hpa).mpr hy'
    exact hp.not_dvd_one (hAC.gcd_eq_one ▸ Nat.dvd_gcd hpa hpc)
  · have hpX : p∣X := (Nat.dvd_add_iff_left hpk).mpr (hl ▸ hy'.trans (dvd_mul_left _ _))
    have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (show p∣2^b from hpX))
    exact hyodd.not_two_dvd_nat (hp2 ▸ hpy)

private theorem lower_divides {M x f B c X : ℕ} (hm : M∣x+1) (hp : M∣X-1) (hX : 0<X)
    (hB : B*c=X+1) (hh : B*f=X+x) (hodd : Odd M) : M∣f := by
  have hc : M.Coprime B := by
    by_contra hh
    obtain ⟨p,h,hpM,hpB⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    have h1 := hpM.trans hp
    have h2 := hpB.trans (hB ▸ dvd_mul_right _ _)
    have h3 : p∣2 := (Nat.dvd_add_iff_right h1).mpr (by convert h2 using 1; omega)
    have he := (Nat.prime_dvd_prime_iff_eq h Nat.prime_two).mp h3
    exact hodd.not_two_dvd_nat (he ▸ hpM)
  apply hc.dvd_of_dvd_mul_left
  rw [hh]
  convert Nat.dvd_add hp hm using 1; omega

/-- The lower parts of both successors land in separate coprime reciprocal
coordinates; the entire upper part of the linear successor must land in
the quadratic coordinate as well. -/
theorem distribution {A B C k a b m : ℕ} (ha : 0<a) (hB : 0<B) (hAC : A.Coprime C)
    (hBC : B*C=2^b+1) (hk : k=A*B+1) (hmul : k=2^a*m) (hm : Odd m)
    (hs : k^2<2^b) (hi : k^4-1∣(2^b)^2-1) :
    let G₁ := (k+1).gcd C
    let G₂ := (k^2+1).gcd C
    ∃ y z : ℕ, C+A=2^a*y ∧ C+A*(k+1)=(2^a)^2*z ∧ Odd y ∧ Odd z ∧ y.Coprime z ∧
      (k+1)/G₁∣y ∧ G₁*((k^2+1)/G₂)∣z := by
  let E := (2:ℕ)^a
  let X := (2:ℕ)^b
  let S := (k+1)*(k^2+1)
  let G := S.gcd C
  let H := S/G
  let N := k^2+1
  let g := (k+1).gcd C
  let r := N.gcd C
  let u := (k+1)/g
  let v := N/r
  obtain ⟨y,z,hy,hz,oy,oz,cyz⟩ := coordinates ha hAC hBC hk hmul hm hs
  have hX : 0<X := by dsimp [X]; positivity
  have hH : H∣X-1 := lower hB hX hBC hk hi
  have hS : S∣C*(X-1) := by
    have hfac : G*H=S := by rw [mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left S C)
    rw [←hfac]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right S C) hH
  have hS1 : k+1∣C*(X-1) := (dvd_mul_right (k+1) N).trans hS
  have hS2 : N∣C*(X-1) := (dvd_mul_left N (k+1)).trans hS
  have hu : u∣k+1 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hv : v∣N := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have he : Even k := even_iff_two_dvd.mpr ((dvd_pow_self 2 ha.ne').trans (hmul ▸ dvd_mul_right _ _))
  have ok : Odd (k+1) := he.add_odd odd_one
  have on : Odd N := (he.pow_of_ne_zero (by decide : 2≠0)).add_odd odd_one
  have ou : Odd u := ok.of_dvd_nat hu
  have ov : Odd v := on.of_dvd_nat hv
  have og : Odd g := ok.of_dvd_nat (Nat.gcd_dvd_left _ _)
  have hl : B*(C+A)=X+k := by dsimp [X]; nlinarith only [hBC,hk]
  have hq : B*(C+A*(k+1))=X+k^2 := by
    have h : B*C=X+1 := hBC
    nlinarith only [h,hk,congrArg (·*k) hk]
  have h1 : u∣C+A := lower_divides hu (peel (by omega) hS1) hX hBC hl ou
  have h2 : v∣C+A*(k+1) := lower_divides hv (peel (by dsimp [N]; positivity) hS2) hX hBC hq ov
  have hg : g∣C+A*(k+1) := Nat.dvd_add (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ _))
  have strip {d f n : ℕ} (od : Odd d) (hh : d∣2^n*f) : d∣f :=
    ((Nat.coprime_two_right.mpr od).pow_right n).dvd_of_dvd_mul_left hh
  have huY : u∣y := strip ou (hy ▸ h1)
  rw [hz,←pow_mul] at h2 hg
  have hvZ := strip ov h2
  have hgZ := strip og hg
  have hc : g.Coprime v := by
    by_contra hh
    obtain ⟨p,hp,hpg,hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    have hpn := hpv.trans hv
    have hpk := hpg.trans (Nat.gcd_dvd_left (k+1) C)
    have hkn := (ZMod.natCast_eq_zero_iff _ _).mpr hpn
    have hka := (ZMod.natCast_eq_zero_iff _ _).mpr hpk
    change ((k^2+1:ℕ):ZMod p)=0 at hkn
    push_cast at hka hkn
    have hdiv : p∣2 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      push_cast
      linear_combination hkn-((k:ZMod p)-1)*hka)
    exact og.not_two_dvd_nat (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdiv) ▸ hpg)
  exact ⟨y,z,hy,hz,oy,oz,cyz,huY,hc.mul_dvd_of_dvd_of_dvd hgZ hvZ⟩

private theorem strict_size {A B C k b : ℕ} (hb : 0<b) (hB : 1<B)
    (hBC : B*C=2^b+1) (hk : k=A*B+1) (hi : k^4-1∣(2^b)^2-1) :
    k^2<2^b := by
  have hX : 1<(2:ℕ)^b := one_lt_pow₀ (by decide) hb.ne'
  have hp : 0<(2^b:ℕ)^2-1 := Nat.sub_pos_of_lt (one_lt_pow₀ hX (by decide : 2≠0))
  have hle := Nat.le_of_dvd hp hi
  have hkp : 1≤k^4 := Nat.one_le_pow 4 k (by omega)
  have hL : k^2≤2^b := by
    by_contra! hbad
    have hc := Nat.pow_lt_pow_left hbad (by decide : 2≠0)
    rw [show (k^2)^2=k^4 by ring] at hc
    omega
  apply lt_of_le_of_ne hL
  intro he
  have hz := congrArg (fun x : ℕ => (x:ZMod B)) hBC
  have hK := congrArg (fun x : ℕ => (x:ZMod B)) hk
  rw [←he] at hz
  push_cast at hK hz
  simp only [ZMod.natCast_self,mul_zero,zero_add] at hK
  simp only [ZMod.natCast_self,zero_mul,hK,one_pow] at hz
  have ht : B∣2 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; linear_combination -hz)
  have hBe : B=2 := (Nat.dvd_prime Nat.prime_two).mp ht |>.resolve_left (by omega)
  subst B
  have hh := dvd_pow_self 2 hb.ne'
  omega

/-- A large upper attachment forces a quadratic successor prime in its
complement. The comparison with P lets one demand a prime outside any
known coprime block P, even when the Fermat number is unfactored. -/
theorem top_witness {A B C k a t m P U : ℕ} (ha : 0<a) (hB : 1<B)
    (hf : B*C=2^(2^t)+1) (hk : k=A*B+1) (hmul : k=2^a*m) (hm : Odd m)
    (hAC : A.Coprime C) (hi : k^4-1∣(2^(2^t))^2-1)
    (hF : P*U=2^(2^t)+1) (hPU : P.Coprime U)
    (hlarge : (2^(2^t)+k^2)*P<(2^a)^2*B*(k+1).gcd C*(k^2+1)) :
    ∃ q : ℕ, q.Prime ∧ q∣C ∧ q∣k^2+1 ∧ q∣U ∧ ¬q∣P ∧
      orderOf (2:ZMod q)=2^(t+1) := by
  let X := (2:ℕ)^(2^t)
  let N := k^2+1
  let r := N.gcd C
  let g := (k+1).gcd C
  have hs := strict_size (pow_pos (by decide) t) hB hf hk hi
  obtain ⟨y,z,hy,hz,_,oz,_,_,hd⟩ := distribution ha (by omega) hAC hf hk hmul hm hs hi
  have he : B*(C+A*(k+1))=X+k^2 := by
    have hh : B*C=X+1 := hf
    nlinarith only [hh,hk,congrArg (·*k) hk]
  have hle : g*(N/r)≤z := Nat.le_of_dvd (by obtain ⟨j,hj⟩ := oz; omega) hd
  have hrN : N/r*r=N := Nat.div_mul_cancel (Nat.gcd_dvd_left N C)
  have hl : (2^a)^2*B*g*N≤(X+k^2)*r := by
    rw [←he,hz]
    calc
      _ = ((2^a)^2*B)*(g*(N/r))*r := by calc
        _ = (2^a)^2*B*g*(N/r*r) := by rw [hrN]
        _ = _ := by ring
      _ ≤ ((2^a)^2*B)*z*r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
      _ = _ := by ring
  have hnot : ¬r∣P := by
    intro h
    have hP : 0<P := by by_contra! hn; simp [show P=0 by omega] at hF
    have hh := Nat.mul_le_mul_left (X+k^2) (Nat.le_of_dvd hP h)
    exact (not_lt_of_ge (hl.trans hh)) hlarge
  have hrd : r∣P*U := hF ▸ ((Nat.gcd_dvd_right N C).trans (hf ▸ dvd_mul_left C B))
  have hn : ¬r.Coprime U := fun hc => hnot (hc.dvd_of_dvd_mul_right hrd)
  obtain ⟨q,hq,hqr,hqu⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hqc := hqr.trans (Nat.gcd_dvd_right N C)
  exact ⟨q,hq,hqc,hqr.trans (Nat.gcd_dvd_left N C),hqu,
    fun hp => hq.not_dvd_one (hPU.gcd_eq_one ▸ Nat.dvd_gcd hp hqu),
    HaslerLayerDescent.order_at_fermat_factor hq (hqc.trans (hf ▸ dvd_mul_left C B))⟩

#print axioms top_witness
#print axioms coordinates
#print axioms distribution
end HaslerReciprocalPair