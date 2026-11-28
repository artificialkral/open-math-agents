import HaslerFermatOrderLayer

namespace HaslerLocalOrderShape

/-- For fixed k in the single-omission family, every divisor d of k up
to M*v is dyadic or has an affine form a*v+b with positive bounded
coefficients. Here v=2^u. -/
private theorem small_divisor_aux {u n k d M : ℕ} (hk : 1 < k) (hn : 0 < n)
    (hc : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1))
    (hD : 2^u*2^n ∣ k) (hdk : d ∣ k) (hsmall : d ≤ M*2^u) :
    (∃ e : ℕ, d = 2^e) ∨
      ∃ a b : ℕ, 0<a ∧ a≤M ∧ 0<b ∧ b≤M ∧ b≤a ∧ d = a*2^u+b := by
  have hdpos := Nat.pos_of_dvd_of_pos hdk (by omega : 0 < k)
  by_cases hg : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ d
  · right
    obtain ⟨p,hp,hp2,hpd⟩ := hg
    obtain ⟨w,hw,_,hpo⟩ := (HaslerFermatOrderLayer.spectrum hk hn hc hD).2
      p hp hp2 (hpd.trans hdk)
    let : Fact p.Prime := ⟨hp⟩
    have hnz : (2 : ZMod p) ≠ 0 := by
      intro hz
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
    have hp1 := ZMod.orderOf_dvd_card_sub_one hnz
    rw [hpo,pow_succ] at hp1
    obtain ⟨c,hc'⟩ := (show 2^u ∣ p-1 from
      (dvd_mul_right (2^u) 2).trans ((dvd_mul_right (2^u*2) w).trans hp1))
    obtain ⟨j,hj⟩ := hpd
    have hpp : p = 2^u*c+1 := by have := hp.two_le; omega
    have hcpos : 0 < c := by
      by_contra! hz
      simp [show c=0 by omega] at hpp
      exact hp.ne_one hpp
    have hjpos : 0 < j := by
      by_contra! hz
      simp [show j=0 by omega] at hj
      omega
    have hda : d = (c*j)*2^u+j := by rw [hj,hpp]; ring
    have hu : 0 < (2:ℕ)^u := by positivity
    have hA : c*j ≤ M := Nat.le_of_mul_le_mul_right (by omega : (c*j)*2^u ≤ M*2^u) hu
    have hB : j ≤ c*j := by simpa only [one_mul] using Nat.mul_le_mul_right j (show 1 ≤ c from hcpos)
    exact ⟨c*j,j,Nat.mul_pos hcpos hjpos,hA,hjpos,hB.trans hA,hB,hda⟩
  · left
    exact ⟨d.primeFactorsList.length,
      Nat.eq_prime_pow_of_unique_prime_dvd hdpos.ne' (p := 2)
        (by intro p hp hpd; by_contra hne; exact hg ⟨p,hp,hne,hpd⟩)⟩


theorem small_divisor {u n k d M : ℕ} (hk : 1 < k) (hn : 0 < n)
    (hc : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1))
    (hD : 2^u*2^n ∣ k) (hdk : d ∣ k) (hsmall : d ≤ M*2^u) :
    (∃ e : ℕ, d = 2^e) ∨
      ∃ a b : ℕ, 0<a ∧ a≤M ∧ 0<b ∧ b≤M ∧ d = a*2^u+b := by
  rcases small_divisor_aux hk hn hc hD hdk hsmall with h | ⟨a,b,ha,haM,hb,hbM,_,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨a,b,ha,haM,hb,hbM,h⟩

/-- A dyadic local order at a successor cannot divide v. -/
theorem not_dvd_base {u n k q : ℕ} (hk : 1 < k) (hq : q.Prime)
    (hc : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1))
    (hqs : q ∣ (k+1)*(k^2+1)) : ¬ orderOf (2 : ZMod q) ∣ 2^u := by
  intro hd
  let : Fact q.Prime := ⟨hq⟩
  have hx := orderOf_dvd_iff_pow_eq_one.mp hd
  have hk' : k*(2^(2^u)+1) = 2^(2^u*2^n)+2^(2^u) := by
    have := Nat.sub_add_cancel hk.le
    have := Nat.sub_add_cancel (Nat.one_le_pow (2^u*2^n) 2 (by decide))
    nlinarith
  have h := congrArg (fun a : ℕ => (a : ZMod q)) hk'
  push_cast at h
  rw [pow_mul,hx,one_pow] at h
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by positivity : (2:ℕ)^u ≠ 0)] at hx
    exact zero_ne_one hx
  have hk1 : (k : ZMod q) = 1 := by
    apply mul_right_cancel₀ htwo
    linear_combination h
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hqs
  push_cast at hzero
  rw [hk1] at hzero
  exact (mul_ne_zero htwo htwo) (by linear_combination hzero)

/-- Every passing local order is an affine expression with a bounded
offset relative to its leading coefficient. The dyadic case has offset zero. -/
theorem coordinates {u n k q : ℕ} (hk : 1 < k) (hn : 0 < n) (hq : q.Prime)
    (hc : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1))
    (hD : 2^u*2^n ∣ k) (hqs : q ∣ (k+1)*(k^2+1)) (hdk : orderOf (2 : ZMod q) ∣ k) :
    ∃ a b : ℕ, 0<a ∧ b≤a ∧ orderOf (2 : ZMod q) = a*2^u+b := by
  let d := orderOf (2 : ZMod q)
  have hsmall : d ≤ d*2^u := Nat.le_mul_of_pos_right _ (by positivity)
  rcases small_divisor_aux hk hn hc hD hdk hsmall with ⟨e,he⟩ | ⟨a,b,ha,_,_,_,hb,h⟩
  · have hh : u < e := by
      by_contra! hh
      exact not_dvd_base hk hq hc hqs (he ▸ pow_dvd_pow 2 hh)
    exact ⟨2^(e-u),0,by positivity,Nat.zero_le _,
      by rw [he,Nat.add_zero,←pow_add,Nat.sub_add_cancel hh.le]⟩
  · exact ⟨a,b,ha,hb,h⟩

/-- A genuinely mixed passing order has a positive affine shift. -/
theorem positive_shift {u n k q : ℕ} (hk : 1 < k) (hu : 2 ≤ u) (hn : 0 < n)
    (hc : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) (hD : 2^u*2^n ∣ k)
    (hd : orderOf (2 : ZMod q) ∣ k)
    (hex : ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p ∣ orderOf (2 : ZMod q)) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ 12*b≤a ∧ orderOf (2 : ZMod q) = a*2^u+b := by
  let d := orderOf (2 : ZMod q)
  have hdpos : 0<d := Nat.pos_of_dvd_of_pos hd (by omega : 0<k)
  obtain ⟨p,hp,hp2,hpd⟩ := hex
  obtain ⟨w,hw,_,_,hdiv,hlarge⟩ :=
    HaslerFermatOrderLayer.successor_prime_gap hk hu hn hc hD hd hp hp2 hpd
  have hvc := (pow_dvd_pow (2:ℕ) (by omega : u ≤ u+2)).trans
    ((dvd_mul_right (2^(u+2)) w).trans hdiv)
  obtain ⟨c,hc'⟩ := hvc
  have hpp : p = 2^u*c+1 := by have := hp.two_le; omega
  have h12 : 12 ≤ c := by
    apply Nat.le_of_mul_le_mul_right (c := 2^u)
    · rw [Nat.mul_comm c]; omega
    · positivity
  change p ∣ d at hpd
  obtain ⟨b,hb⟩ := hpd
  have hbpos : 0<b := by by_contra! hh; simp [show b=0 by omega] at hb; omega
  exact ⟨c*b,b,Nat.mul_pos (by omega) hbpos,hbpos,Nat.mul_le_mul_right b h12,by
    change d = _; rw [hb,hpp]; ring⟩

/-- When the order has an odd prime p, write d=bp. The spectrum
forces p=1+cv with c≥12. Thus the shift b of d=av+b costs at
least twelve times its size in the coefficient a. -/
theorem separated_coordinates {u n k q : ℕ} (hk : 1 < k) (hu : 2 ≤ u) (hn : 0 < n) (hq : q.Prime)
    (hc : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) (hD : 2^u*2^n ∣ k)
    (hqs : q ∣ (k+1)*(k^2+1)) (hd : orderOf (2 : ZMod q) ∣ k) :
    ∃ a b : ℕ, 0<a ∧ 12*b≤a ∧ orderOf (2 : ZMod q) = a*2^u+b := by
  let d := orderOf (2 : ZMod q)
  have hdpos : 0<d := Nat.pos_of_dvd_of_pos hd (by omega : 0<k)
  by_cases hex : ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p ∣ d
  · obtain ⟨a,b,ha,_,hb,he⟩ := positive_shift hk hu hn hc hD hd hex
    exact ⟨a,b,ha,hb,he⟩
  · have he := Nat.eq_prime_pow_of_unique_prime_dvd hdpos.ne' (p := 2)
      (by intro p hp hpd; by_contra hne; exact hex ⟨p,hp,hne,hpd⟩)
    let e := d.primeFactorsList.length
    change d=2^e at he
    have hh : u < e := by
      by_contra! h
      apply not_dvd_base hk hq hc hqs
      change d ∣ 2^u
      exact he ▸ pow_dvd_pow 2 h
    exact ⟨2^(e-u),0,by positivity,by simp,by change d=_; rw [he,Nat.add_zero,←pow_add,Nat.sub_add_cancel hh.le]⟩

end HaslerLocalOrderShape
#print axioms HaslerLocalOrderShape.small_divisor
#print axioms HaslerLocalOrderShape.not_dvd_base

#print axioms HaslerLocalOrderShape.coordinates

#print axioms HaslerLocalOrderShape.separated_coordinates

#print axioms HaslerLocalOrderShape.positive_shift
