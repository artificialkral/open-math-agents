import HaslerReducedIndexBound

namespace HaslerH1ReducedCharacters
open private root_test from HaslerH1RootDescent
open private order_test from HaslerOrderInterface

/-- All primes of the reduced index already divide the root, hence none
of them is available in the reduced Mersenne divisor. -/
theorem support {s j b p a : ℕ} (hs : 1<s) (ha : (s^j)^4-1∣2^(s^j)-1)
    (hb : 0<b) (hp : p.Prime) (ho : p≠2) (he : 0<a)
    (hd : orderOf (2:ZMod (s-1))=b*p^a) :
    let G := (s-1).gcd (2^b-1)
    1<G ∧ G<2^b-1 ∧ G.Coprime b ∧ p∣G+1 := by
  have hroot := root_test hs ha
  rw [Nat.sub_add_cancel hs.le] at hroot
  have hperiod := (order_test (s-1) _).mpr hroot
  rw [hd] at hperiod
  have hbs := (dvd_mul_right b (p^a)).trans hperiod
  have hps := hp.dvd_of_dvd_pow (((dvd_pow_self p he.ne').trans (dvd_mul_left _ b)).trans hperiod)
  obtain ⟨h1,h2,h3⟩ := HaslerH1OddExtension.proper_gcd hs hb hp ho hps (dvd_of_eq hd)
  have hc : (s-1).Coprime s := by
    conv_rhs => rw [←Nat.sub_add_cancel hs.le]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  exact ⟨h1,h2,((hc.pow_right j).of_dvd_right hbs).of_dvd_left (Nat.gcd_dvd_left ..),h3⟩

private theorem prime_product {p n : ℕ} (S : Submonoid (ZMod p)) (hn : n≠0)
    (h : ∀ q : ℕ, q.Prime → q∣n → (q:ZMod p)∈S) : (n:ZMod p)∈S := by
  revert hn h
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q hq => exact fun _ hall ↦ hall q hq (dvd_refl _)
  | mul a b ia ib =>
    intro hab hall
    rw [Nat.cast_mul]
    exact S.mul_mem (ia (left_ne_zero_of_mul hab) fun q hq hd ↦ hall q hq (hd.trans (dvd_mul_right a b)))
      (ib (right_ne_zero_of_mul hab) fun q hq hd ↦ hall q hq (hd.trans (dvd_mul_left b a)))

/-- Every multiplicative class modulo p omitting -1 misses a predecessor
prime from the reduced layer itself. Its order divides the reduced index. -/
theorem outside {s j b p a : ℕ} (hs : 1<s) (ha : (s^j)^4-1∣2^(s^j)-1)
    (hb : 0<b) (hp : p.Prime) (ho : p≠2) (he : 0<a)
    (hd : orderOf (2:ZMod (s-1))=b*p^a) (S : Submonoid (ZMod p)) (hneg : (-1:ZMod p)∉S) :
    ∃ q : ℕ, q.Prime ∧ q∣s-1 ∧ q.Coprime b ∧ orderOf (2:ZMod q)∣b ∧ (q:ZMod p)∉S := by
  let G := (s-1).gcd (2^b-1)
  obtain ⟨h1,_,hcop,hpG⟩ := support hs ha hb hp ho he hd
  change 1<G at h1
  have hz := (ZMod.natCast_eq_zero_iff (G+1) p).mpr hpG
  push_cast at hz
  have heq : (G:ZMod p)=-1 := by linear_combination hz
  by_contra! hall
  apply hneg
  rw [←heq]
  apply prime_product S (by omega : G≠0)
  intro q hq hqG
  exact hall q hq (hqG.trans (Nat.gcd_dvd_left ..)) (hcop.of_dvd_left hqG)
    ((order_test q b).mpr (hqG.trans (Nat.gcd_dvd_right ..)))

/-- For p=3 mod 4 the reduced layer necessarily contains a quadratic
nonresidue modulo p. -/
theorem nonresidue {s j b p a : ℕ} (hs : 1<s) (ha : (s^j)^4-1∣2^(s^j)-1)
    (hb : 0<b) (hp : p.Prime) (h3 : p%4=3) (he : 0<a) (hd : orderOf (2:ZMod (s-1))=b*p^a) :
    ∃ q : ℕ, q.Prime ∧ q∣s-1 ∧ q.Coprime b ∧ orderOf (2:ZMod q)∣b ∧ ¬IsSquare (q:ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let S : Submonoid (ZMod p) :=
    { carrier := {x | IsSquare x}
      one_mem' := ⟨1,by simp⟩
      mul_mem' := fun hx hy ↦ IsSquare.mul hx hy }
  exact outside hs ha hb hp (by omega) he hd S (fun h ↦ (ZMod.exists_sq_eq_neg_one_iff.mp h) h3)

/-- Reciprocity transfers the nonsquare to the prime field of the
predecessor divisor. The sign in -p accounts for both possible residues
of q modulo four. -/
theorem reciprocal_witness {s j b p a : ℕ} (hs : 1<s) (ha : (s^j)^4-1∣2^(s^j)-1)
    (hb : 0<b) (hp : p.Prime) (h3 : p%4=3) (he : 0<a) (hd : orderOf (2:ZMod (s-1))=b*p^a) :
    ∃ q : ℕ, q.Prime ∧ q∣s-1 ∧ q.Coprime b ∧ orderOf (2:ZMod q)∣b ∧ ¬IsSquare (-(p:ZMod q)) := by
  obtain ⟨q,hq,hqs,hcb,hdq,hns⟩ := nonresidue hs ha hb hp h3 he hd
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hp2 : p≠2 := by omega
  have hq2 : q≠2 := by
    intro hh
    have hz := (order_test q b).mp hdq
    rw [hh] at hz
    have h2 : 2∣(2:ℕ)^b := dvd_pow_self 2 hb.ne'
    have hpos : 0<(2:ℕ)^b := by positivity
    omega
  have hsign := (legendreSym.eq_neg_one_iff' p).mpr hns
  have hn : legendreSym q (-(p:ℤ))=-1 := by
    rw [legendreSym.at_neg hq2]
    have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    rcases (show q%4=1 ∨ q%4=3 by omega) with h1|hq3
    · rw [ZMod.χ₄_nat_one_mod_four h1,one_mul,←legendreSym.quadratic_reciprocity_one_mod_four h1 hp2]
      exact hsign
    · simp [ZMod.χ₄_nat_three_mod_four hq3,legendreSym.quadratic_reciprocity_three_mod_four h3 hq3,hsign]
  refine ⟨q,hq,hqs,hcb,hdq,?_⟩
  simpa only [Int.cast_neg,Int.cast_natCast] using (legendreSym.eq_neg_one_iff q).mp hn

/-- In the entire family 6 p^a, the only available nontrivial divisor
of 63 coprime to 6 is seven. Its successor has no odd prime factor. -/
theorem no_six {s j p a : ℕ} (hs : 1<s) (ha : (s^j)^4-1∣2^(s^j)-1)
    (hp : p.Prime) (ho : p≠2) (he : 0<a) : orderOf (2:ZMod (s-1))≠6*p^a := by
  intro hd
  obtain ⟨h1,_,hc,hg⟩ := support hs ha (by decide) hp ho he hd
  have cert : ∀ g∈Nat.divisors 63, 1<g → g.Coprime 6 → g=7 := by decide +kernel
  have h7 := cert _ (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right (s-1) 63,by decide⟩) h1 hc
  change p∣(s-1).gcd 63+1 at hg
  rw [h7] at hg
  have h2 : p∣2 := hp.dvd_of_dvd_pow (show p∣2^3 from hg)
  exact ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)

end HaslerH1ReducedCharacters
#print axioms HaslerH1ReducedCharacters.support
#print axioms HaslerH1ReducedCharacters.outside
#print axioms HaslerH1ReducedCharacters.nonresidue
#print axioms HaslerH1ReducedCharacters.reciprocal_witness
#print axioms HaslerH1ReducedCharacters.no_six
