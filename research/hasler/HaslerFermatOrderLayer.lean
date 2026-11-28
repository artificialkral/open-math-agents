import HaslerOrderInterface
import Batteries.Tactic.OpenPrivate

namespace HaslerFermatOrderLayer

open private order_test from HaslerOrderInterface

/-- The full two-power factor in the order at a prime dividing 2^(v H)+1, for dyadic v. -/
private theorem local_layer {p u H : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hplus : p ∣ 2^(2^u*H)+1) :
    ∃ w : ℕ, w ∣ H ∧ orderOf (2 : ZMod p) = 2^(u+1)*w := by
  let : Fact p.Prime := ⟨hp⟩
  let v : ℕ := 2^u
  let d := orderOf (2 : ZMod p)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hplus
  have hm : (2 : ZMod p)^(v*H) = -1 := by
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro he
    have htwo : (2 : ZMod p) = 0 := by linear_combination -he
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp htwo))
  have hno : ¬ d ∣ v*H := fun hh => hneg (hm.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hh))
  have hd : d ∣ 2^(u+1)*H := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 2^(u+1)*H = (v*H)*2 by dsimp [v]; rw [pow_succ]; ring,pow_mul,hm]
    ring
  obtain ⟨b,w,hb,hw,hbw⟩ := dvd_mul.mp hd
  obtain ⟨e,he,heb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hb
  have heq : e = u+1 := by
    by_contra hn
    exact hno (hbw ▸ Nat.mul_dvd_mul (heb ▸ pow_dvd_pow 2 (by omega : e ≤ u)) hw)
  exact ⟨w,hw,by simpa only [heb,heq] using hbw⟩

/-- If a prime divides both k and the omitted factor x+1, it divides
the exponent gap h-1. This uses the geometric sum in x². -/
private theorem omitted_overlap {k x b p : ℕ} (hk : 1 < k) (hx : 1 < x)
    (hb : 0 < b) (hC : x^(2*b)-1 = (k-1)*(x+1))
    (hpk : p ∣ k) (hpx : p ∣ x+1) : p ∣ 2*b-1 := by
  let G := ∑ i ∈ Finset.range b, (x^2)^i
  have hfac : (x+1)*(x-1) = x^2-1 := by
    apply Nat.eq_sub_of_add_eq
    have he := Nat.sub_add_cancel hx.le; generalize x-1 = z at *; rw [← he]; ring
  have hprod : (k-1)*(x+1) = (G*(x-1))*(x+1) := by
    rw [← hC,pow_mul]
    calc
      (x^2)^b-1 = G*(x^2-1) := (geom_sum_mul_of_one_le (Nat.one_le_pow _ _ hx.le) _).symm
      _ = (G*(x-1))*(x+1) := by rw [← hfac]; ring
  have hpred := Nat.eq_of_mul_eq_mul_right (by omega : 0 < x+1) hprod
  have hxneg : (x : ZMod p) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hpx
    push_cast at hz; exact eq_neg_of_add_eq_zero_left hz
  have hgz : (G : ZMod p) = b := by simp [G,hxneg]
  have hc := congrArg (fun z : ℕ => (z : ZMod p)) hpred
  have hkz := (ZMod.natCast_eq_zero_iff _ _).mpr hpk
  push_cast [Nat.cast_sub hk.le, Nat.cast_sub hx.le] at hc
  rw [hkz,hgz,hxneg] at hc
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub (by omega : 1 ≤ 2*b)]
  push_cast; linear_combination hc

/-- Every odd prime in k has exactly the same two-part in its base-two
order, and its odd part is a nontrivial divisor of 2^n-1. -/
theorem spectrum {k u n : ℕ} (hk : 1 < k) (hn : 0 < n)
    (hC : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) (hD : 2^u*2^n ∣ k) :
    k.Coprime (2^n-1) ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ k →
      ∃ w : ℕ, 1 < w ∧ w ∣ 2^n-1 ∧ orderOf (2 : ZMod p) = 2^(u+1)*w := by
  let v : ℕ := 2^u
  let x : ℕ := 2^v
  let h : ℕ := 2^n
  have hv : 0 < v := by dsimp [v]; positivity
  have hx : 1 < x := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hv.ne'
  have hh : 1 < h := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hn.ne'
  have hx2 : 2 ∣ x := dvd_pow_self 2 hv.ne'
  have hpow : x^(h-1+1) = x^h := by rw [Nat.sub_add_cancel hh.le]
  rw [pow_succ] at hpow
  change 2^(v*h)-1 = (k-1)*(x+1) at hC
  rw [pow_mul] at hC
  change x^h-1 = (k-1)*(x+1) at hC
  have hprod : k*(x+1) = x*(x^(h-1)+1) := by
    calc
      k*(x+1) = (k-1)*(x+1)+(x+1) := by
        conv_lhs => arg 1; rw [← Nat.sub_add_cancel hk.le]
        ring
      _ = x*(x^(h-1)+1) := by
        rw [← hC,mul_add,mul_one,mul_comm x (x^_),hpow]
        have := Nat.one_le_pow h x hx.le; omega
  have hodd : ¬ 2 ∣ x^(h-1)+1 := by
    have h2 := hx2.trans (dvd_pow_self x (by omega : h-1 ≠ 0))
    intro hd; exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_iff_right h2).mpr hd)
  have hhx : u+n ≤ v := by
    have hd := hD.trans (dvd_mul_right k (x+1))
    rw [hprod,← pow_add] at hd
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2:ℕ))).mp
      (((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left (u+n)).dvd_mul_right.mp hd)
  have hlocal (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpk : p ∣ k) :
      ∃ w : ℕ, w ∣ h-1 ∧ orderOf (2 : ZMod p) = 2^(u+1)*w := by
    have hd := hpk.trans (dvd_mul_right k (x+1))
    rw [hprod] at hd
    rcases hp.dvd_mul.mp hd with hpX|hA
    · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpX))).elim
    · apply local_layer hp hp2
      simpa only [pow_mul] using hA
  have hcop : k.Coprime (h-1) := by
    by_contra hb
    obtain ⟨p,hp,hpk,hpH⟩ := Nat.Prime.not_coprime_iff_dvd.mp hb
    have hp2 : p ≠ 2 := by
      rintro rfl
      have hh2 : 2 ∣ h := dvd_pow_self 2 hn.ne'
      have hboth : 2 ∣ h-1+1 := by rwa [Nat.sub_add_cancel hh.le]
      exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_iff_right hpH).mpr hboth)
    obtain ⟨w,hw,he⟩ := hlocal p hp hp2 hpk
    have hd := (order_test p n).mpr hpH
    have hvn := Nat.le_of_dvd hn ((he ▸ dvd_mul_right _ _ : 2^(u+1) ∣ orderOf (2 : ZMod p)).trans hd)
    rw [pow_succ] at hvn
    change v*2 ≤ n at hvn
    omega
  refine ⟨hcop,?_⟩
  intro p hp hp2 hpk
  obtain ⟨w,hw,he⟩ := hlocal p hp hp2 hpk
  refine ⟨w,?_,hw,he⟩
  have hwpos := Nat.pos_of_dvd_of_pos hw (by omega : 0 < h-1)
  by_contra! hbad
  rw [show w = 1 by omega,mul_one,pow_succ] at he
  change orderOf (2 : ZMod p) = v*2 at he
  let : Fact p.Prime := ⟨hp⟩
  have hz : (2 : ZMod p)^(v*2) = 1 := orderOf_dvd_iff_pow_eq_one.mp (he ▸ dvd_refl _)
  have hxcast : (x : ZMod p) = (2 : ZMod p)^v := by dsimp [x]; push_cast; rfl
  rw [pow_mul,← hxcast] at hz
  have hxnot : (x : ZMod p) ≠ 1 := by
    intro hx1
    have hd := orderOf_dvd_of_pow_eq_one (hxcast ▸ hx1)
    have hvv : v*2 ≤ v := he ▸ Nat.le_of_dvd hv hd
    omega
  have hpx : p ∣ x+1 := by
    have hneg := (sq_eq_one_iff.mp hz).resolve_left hxnot
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast; rw [hneg]; simp
  obtain ⟨n',hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hb : h = 2*2^n' := by dsimp [h]; rw [hn',pow_succ']
  have hov : p ∣ h-1 := hb ▸ omitted_overlap hk hx (pow_pos (by decide) _) (hb ▸ hC) hpk hpx
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpk hov)

/-- None of the primes in the candidate can recur in the target Mersenne
number. Any odd one has an order sharing a nontrivial factor with 2^n-1. -/
theorem coprime_own_mersenne {k u n : ℕ} (hk : 1 < k) (hn : 0 < n)
    (hC : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) (hD : 2^u*2^n ∣ k) :
    k.Coprime (2^k-1) := by
  obtain ⟨hcop,hsp⟩ := spectrum hk hn hC hD
  by_contra hh
  obtain ⟨p,hp,hpk,hpM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h := dvd_pow_self 2 (by omega : k ≠ 0)
    have hboth : 2 ∣ 2^k-1+1 := by rwa [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
    exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_iff_right hpM).mpr hboth)
  obtain ⟨w,hw,hwH,he⟩ := hsp p hp hp2 hpk
  have hd := (order_test p k).mpr hpM
  rw [he] at hd
  have hwk := (dvd_mul_left _ _).trans hd
  have hone : w ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hwk hwH
  exact hw.ne' (Nat.dvd_one.mp hone)

/-- At either successor N (and every local divisor), any odd prime in
the order exceeds 12v, where 2^v+1 is the omitted Fermat factor. This applies to every modulus with period k. -/
theorem successor_prime_gap {k u n N p : ℕ} (hk : 1 < k) (hu : 2 ≤ u) (hn : 0 < n)
    (hC : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) (hD : 2^u*2^n ∣ k)
    (hN : orderOf (2 : ZMod N) ∣ k) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpo : p ∣ orderOf (2 : ZMod N)) :
    ∃ w : ℕ, 3 ≤ w ∧ w ∣ 2^n-1 ∧ orderOf (2 : ZMod p) = 2^(u+1)*w ∧
      2^(u+2)*w ∣ p-1 ∧ 12*2^u < p := by
  obtain ⟨w,hw,hwH,he⟩ := (spectrum hk hn hC hD).2 p hp hp2 (hpo.trans hN)
  have hthree : 3 ≤ w := by
    by_contra! hh
    have h2 : 2 ∣ 2^n-1 := (show w = 2 by omega) ▸ hwH
    have h2n := dvd_pow_self 2 hn.ne'
    have hs : 2 ∣ 2^n-1+1 := by rwa [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
    exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_iff_right h2).mpr hs)
  let : Fact p.Prime := ⟨hp⟩
  have hnz : (2 : ZMod p) ≠ 0 := by
    intro hz
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
  have hd := ZMod.orderOf_dvd_card_sub_one hnz
  rw [he] at hd
  have h8 : 8 ∣ p-1 := (pow_dvd_pow 2 (by omega : 3 ≤ u+1)).trans ((dvd_mul_right _ w).trans hd)
  have hp8 : p%8 = 1 := by have := hp.two_le; omega
  obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hp8)
  have hx0 : x ≠ 0 := fun hh => hnz (by simpa [hh] using hx)
  have hhalf : (2 : ZMod p)^(p/2) = 1 := by
    rw [hx,← pow_two,← pow_mul,show 2*(p/2) = p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have hdiv := orderOf_dvd_of_pow_eq_one hhalf
  rw [he] at hdiv
  have hbind : 2^(u+2)*w ∣ p-1 := by
    rw [show 2^(u+2)*w = 2*(2^(u+1)*w) by rw [pow_succ]; ring,
      show p-1 = 2*(p/2) by omega]
    exact Nat.mul_dvd_mul_left 2 hdiv
  have hpos := hp.two_le
  have hle := Nat.le_of_dvd (by omega : 0 < p-1) hbind
  have hbound := Nat.mul_le_mul_left (2^(u+2)) hthree
  rw [pow_add] at hbound hle
  refine ⟨w,hthree,hwH,he,hbind,?_⟩
  omega

end HaslerFermatOrderLayer
#print axioms HaslerFermatOrderLayer.spectrum

#print axioms HaslerFermatOrderLayer.coprime_own_mersenne
#print axioms HaslerFermatOrderLayer.successor_prime_gap