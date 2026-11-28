import HaslerFermatSuccessors
import HaslerFermatSuccessorLevel13

namespace HaslerFermatWitnesses
open HaslerFivePartial (layer remainder)
open HaslerFermatSuccessors (known)
open private successor_congr from HaslerFermatSuccessors
open private order_test from HaslerOrderInterface

/-- The parts of F12 through F_(t-1) left after removing the specified prime factors. -/
def surplus (t : ℕ) : ℕ := ((List.range (t-12)).map fun i => remainder (13+i)).prod

set_option exponentiation.threshold 65536 in
private theorem all_factors {t : ℕ} (h1 : 13≤t) (h2 : t≤16) :
    2^(2^t)-1=65535*(known t).prod*surplus t := by interval_cases t <;> decide +kernel

/-- Each successor needs a prime in the unfactored layers or a prime whose order
fails to divide the predecessor order. -/
theorem alternative {t B k n : ℕ} (ht : 13≤t) (ht' : t≤16)
    (hb : 1<B) (hf : B∣layer t) (hk : k=65535*B+1)
    (hn : n=k+1 ∨ n=k^2+1) {q : ℕ} (hq : q.Prime) (hqn : q∣n) (hK : ¬q∣(known t).prod) :
    q∣surplus t ∨ ¬orderOf (2:ZMod q)∣2^t := by
  by_cases hd : orderOf (2:ZMod q)∣2^t
  · left
    have hM := (order_test q (2^t)).mp hd
    rw [all_factors ht ht'] at hM
    rcases hq.dvd_mul.mp hM with h|h
    · rcases hq.dvd_mul.mp h with hA|hK'
      · have hr := (successor_congr ht ht' hf hb hk hn).1
        have hq' := (hr.dvd_iff (hA.trans (dvd_mul_right _ _))).mp hqn
        exact (hq.not_dvd_one (show q∣1 from (by decide : Nat.gcd 65535 65537=1) ▸ Nat.dvd_gcd hA hq')).elim
      · exact (hK hK').elim
    · exact h
  · exact Or.inr hd

/-- At order 8192 each successor requires an unlisted prime, with no assumption
on the prime factors or the multiplicities in the remaining cofactor of F12. -/
theorem both_8192 {B k : ℕ} (hb : 1<B) (hf : B∣layer 13) (hk : k=65535*B+1)
    (ha : k^4-1∣2^k-1) {n : ℕ} (hn : n=k+1 ∨ n=k^2+1) :
    ∃ q : ℕ, q.Prime ∧ q∣n ∧ ¬q∣(known 13).prod ∧
      (q∣remainder 13 ∨ ¬orderOf (2:ZMod q)∣8192) := by
  obtain ⟨q,hq,hd,he⟩ := HaslerFermatSuccessors.new_prime_of_check (t:=13) (by decide)
    (by decide) HaslerFermatSuccessorData.level13 hb hf hk ha hn
  exact ⟨q,hq,hd,he,by simpa [surplus,List.range_succ] using
    (alternative (t:=13) (by decide) (by decide) hb hf hk hn hq hd he)⟩

private theorem no_common {k q : ℕ} (hk : 1<k) (h2 : 2∣k) (hq : q.Prime) :
    (q∣k-1 → ¬q∣k+1) ∧ (q∣k-1 → ¬q∣k^2+1) ∧ (q∣k+1 → ¬q∣k^2+1) := by
  have d2 (hd : q∣2) : q=2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
  have bad (x : ℕ) (hx : q∣x) (hh : q∣x+2) : q=2 :=
    d2 ((Nat.dvd_add_iff_right hx).mpr hh)
  constructor
  · intro h h'
    have he := bad (k-1) h (by rwa [show k-1+2=k+1 by omega])
    subst q; omega
  · have he : k^2+1=(k-1)*(k+1)+2 := by
      have hh := Nat.sub_add_cancel hk.le
      generalize k-1=y at hh ⊢; rw [←hh]; ring
    rw [he]
    constructor
    · intro h h'
      have hz := bad _ (h.trans (dvd_mul_right _ _)) h'
      subst q; omega
    · intro h h'
      have hz := bad _ (h.trans (dvd_mul_left _ _)) h'
      subst q; omega

/-- In the internal order-8192 branch three pairwise distinct primes of the
remaining cofactor of F12 divide B, k+1 and k²+1, respectively. -/
theorem three_8192 {B k : ℕ} (hb : 1<B) (hf : B∣layer 13) (hk : k=65535*B+1)
    (ha : k^4-1∣2^k-1) (hi : k^4-1∣2^8192-1) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
      p∣B ∧ q∣k+1 ∧ r∣k^2+1 ∧ p∣remainder 13 ∧ q∣remainder 13 ∧ r∣remainder 13 := by
  have hgt : 1<k := by omega
  have he := even_iff_two_dvd.mp (HaslerPartial.even_of_divisibility hgt ha)
  obtain ⟨C,hC⟩ := hf
  obtain ⟨p,_,hp,_,hpB,_,hpu,_,_⟩ := HaslerFivePartial.unknown_split (t:=13) (by decide)
    (by decide) hb hC.symm (hk ▸ ha)
  have hQ := both_8192 hb (show B∣layer 13 from ⟨C,hC⟩) hk ha (n:=k+1) (Or.inl rfl)
  have hR := both_8192 hb (show B∣layer 13 from ⟨C,hC⟩) hk ha (n:=k^2+1) (Or.inr rfl)
  obtain ⟨q,hq,hqk,_,hqv⟩ := hQ
  obtain ⟨r,hr,hrk,_,hrv⟩ := hR
  have h4 : k^4-1=(k-1)*(k+1)*(k^2+1) := by
    apply Nat.sub_eq_of_eq_add
    have hh := Nat.sub_add_cancel hgt.le
    generalize k-1=y at hh ⊢; rw [←hh]; ring
  have hq4 : q∣k^4-1 := h4 ▸ (hqk.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)
  have hr4 : r∣k^4-1 := h4 ▸ hrk.trans (dvd_mul_left _ _)
  have hp1 : p∣k-1 := by rw [hk,Nat.add_sub_cancel]; exact hpB.trans (dvd_mul_left _ _)
  have hN := no_common hgt he hp
  exact ⟨p,q,r,hp,hq,hr,fun hh => hN.1 hp1 (hh ▸ hqk),
    fun hh => hN.2.1 hp1 (hh ▸ hrk),fun hh => (no_common hgt he hq).2.2 hqk (hh ▸ hrk),
    hpB,hqk,hrk,hpu,hqv.resolve_right (not_not_intro ((order_test q 8192).mpr (hq4.trans hi))),
    hrv.resolve_right (not_not_intro ((order_test r 8192).mpr (hr4.trans hi)))⟩

end HaslerFermatWitnesses
#print axioms HaslerFermatWitnesses.alternative
#print axioms HaslerFermatWitnesses.both_8192
#print axioms HaslerFermatWitnesses.three_8192
