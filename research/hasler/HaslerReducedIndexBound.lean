import HaslerH1OddExtension

namespace HaslerReducedIndexBound
open private order_test from HaslerOrderInterface
open private root_test from HaslerH1RootDescent
open private coprime_sub_one_of_dvd from HaslerQuadraticGap

/-- Dropping a prime-power part from an upper bound on the predecessor
order leaves two bounded complementary factors of the smaller Mersenne number.
The congruences retain e+1 digits at p whenever p^e divides b. -/
theorem split {s b p a e : ℕ} (hs : 1<s) (hb : 0<b) (hp : p.Prime) (hodd : p≠2)
    (hsP : p^(e+1)∣s) (hbe : p^e∣b) (hd : orderOf (2:ZMod (s-1))∣b*p^a) :
    let G := (s-1).gcd (2^b-1)
    let P := p^(e+1)
    ∃ C : ℕ, 2^b-1=G*C ∧ 3≤C ∧ P∣G+1 ∧ P∣(2^b-1)+C ∧
      2*P≤G+1 ∧ 6*P≤2^b+2 := by
  let G := (s-1).gcd (2^b-1)
  let P := p^(e+1)
  change ∃ C : ℕ, 2^b-1=G*C ∧ 3≤C ∧ P∣G+1 ∧ P∣(2^b-1)+C ∧
    2*P≤G+1 ∧ 6*P≤2^b+2
  have hps := (dvd_pow_self p (Nat.succ_ne_zero e)).trans hsP
  obtain ⟨hrange,hsm,_⟩ := HaslerH1OddExtension.proper_gcd hs hb hp hodd hps hd
  change 1<G at hrange
  change G<2^b-1 at hsm
  obtain ⟨r,hr⟩ := hbe
  have hbr : b=r*p^e := hr.trans (mul_comm _ _)
  have hrp : r≠0 := by rintro rfl; simp at hbr; omega
  have hhigh : b*p^a ∣ r*p^(e+a+1) := by
    rw [hbr,mul_assoc,←pow_add]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow p (Nat.le_succ _))
  have hz := HaslerPartial.gcd_mersenne_mod_prime_pow (r:=r) (a:=e+a+1) (b:=e)
    (Nat.sub_pos_of_lt hs).ne' hrp hp (by omega) (coprime_sub_one_of_dvd hs.le hp hps)
    ((order_test (s-1) _).mp (hd.trans hhigh))
  rw [←hbr] at hz
  have hGP : P∣G+1 := Nat.modEq_zero_iff_dvd.mp ((hz.add_right 1).trans
    (by simpa only [Nat.sub_add_cancel hs.le] using (Nat.modEq_zero_iff_dvd.mpr hsP)))
  obtain ⟨C,hC⟩ := (show G∣2^b-1 from Nat.gcd_dvd_right ..)
  have hval : 2^b-1+1=2^b := Nat.sub_add_cancel (Nat.one_le_pow b 2 (by decide))
  have h2 : 2∣(2:ℕ)^b := dvd_pow_self 2 hb.ne'
  have hoddM : ¬2∣2^b-1 := by omega
  have hoddG : ¬2∣G := fun h ↦ hoddM (h.trans ⟨C,hC⟩)
  have hoddC : ¬2∣C := fun h ↦ hoddM (h.trans (hC ▸ dvd_mul_left _ _))
  have hCmin : 3≤C := by
    by_contra! hh
    have hc1 : C=1 := by omega
    rw [hc1,mul_one] at hC
    omega
  have htwoP : (2:ℕ).Coprime P := (hp.odd_of_ne_two hodd).coprime_two_left.pow_right _
  have hGp : 2*P≤G+1 := Nat.le_of_dvd (Nat.succ_pos _) (htwoP.mul_dvd_of_dvd_of_dvd (by omega) hGP)
  have hPsum : P∣(2^b-1)+C := by
    rw [hC,show G*C+C=(G+1)*C by ring]
    exact hGP.trans (dvd_mul_right (G+1) C)
  refine ⟨C,hC,hCmin,hGP,hPsum,hGp,?_⟩
  have hm := Nat.mul_le_mul_left G hCmin
  rw [←hC] at hm
  omega

/-- If the reduced Mersenne number contains the missing prime power, its
complement also contains it. This gives a quadratic reduced-index bound. -/
theorem square_bound {s b p a e : ℕ} (hs : 1<s) (hb : 0<b) (hp : p.Prime) (hodd : p≠2)
    (hsP : p^(e+1)∣s) (hbe : p^e∣b) (hd : orderOf (2:ZMod (s-1))∣b*p^a)
    (hM : p^(e+1)∣2^b-1) :
    (2*p^(e+1)-1)*p^(e+1) ≤ 2^b-1 := by
  obtain ⟨C,hC,hCmin,_,hpsum,hGp,_⟩ := split hs hb hp hodd hsP hbe hd
  have hPC : p^(e+1)∣C := (Nat.dvd_add_iff_right hM).mpr hpsum
  rw [hC]
  exact Nat.mul_le_mul (by omega) (Nat.le_of_dvd (by omega : 0<C) hPC)

/-- Among all orders four times a positive power of an odd prime, the
only possible prime is three; the exact part dividing fifteen is five. -/
theorem four_times_odd {s j p a : ℕ} (hs : 1<s) (ha : (s^j)^4-1∣2^(s^j)-1)
    (hp : p.Prime) (ho : p≠2) (hd : orderOf (2:ZMod (s-1))=4*p^(a+1)) :
    p=3 ∧ (s-1).gcd 15=5 := by
  have hroot := root_test hs ha
  rw [Nat.sub_add_cancel hs.le] at hroot
  have hpd := (order_test (s-1) _).mpr hroot
  rw [hd] at hpd
  have hps := hp.dvd_of_dvd_pow (((dvd_pow_self p (Nat.succ_ne_zero a)).trans
    (dvd_mul_left (p^(a+1)) 4)).trans hpd)
  obtain ⟨_,_,_,_,_,_,hh⟩ := split (b:=4) (a:=a+1) (e:=0) hs (by decide) hp ho
    (by simpa using hps) (by simp) (hd ▸ dvd_refl _)
  norm_num at hh
  have hp3 : p=3 := by have := hp.two_le; omega
  subst p
  obtain ⟨hg1,hg2,hg3⟩ := HaslerH1OddExtension.proper_gcd (b:=4) (a:=a+1) hs
    (by decide) hp ho hps (hd ▸ dvd_refl _)
  let G := (s-1).gcd 15
  change 1<G at hg1
  change G<15 at hg2
  change 3∣G+1 at hg3
  have hcert : ∀ v : Fin 16, 1<v.val → v.val<15 → v.val∣15 → 3∣v.val+1 → v.val=5 := by decide
  exact ⟨rfl,hcert ⟨G,by omega⟩ hg1 hg2 (Nat.gcd_dvd_right ..) hg3⟩

/-- On the surviving 3-branch the entire part of the predecessor in
2^12-1 is fixed, for every possible further exponent a. -/
theorem second_three_layer {s a : ℕ} (hs : 1<s) (hn : 9∣s)
    (hd : orderOf (2:ZMod (s-1))∣12*3^a) : (s-1).gcd 4095=35 := by
  obtain ⟨_,_,_,H,_,_,_⟩ := split (p:=3) (b:=12) (e:=1) hs (by decide)
    (by decide) (by decide) hn (by decide) hd
  change 9∣(s-1).gcd 4095+1 at H
  have cert : ∀ z∈Nat.divisors 4095, 9∣z+1 → z=35 := by decide +kernel
  exact cert _ (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by decide⟩) H

end HaslerReducedIndexBound
#print axioms HaslerReducedIndexBound.split
#print axioms HaslerReducedIndexBound.square_bound
#print axioms HaslerReducedIndexBound.four_times_odd
#print axioms HaslerReducedIndexBound.second_three_layer
