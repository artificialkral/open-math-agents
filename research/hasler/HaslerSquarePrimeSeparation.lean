import HaslerSquareHalfGCD
import HaslerOrderInterface

namespace HaslerSquarePrimeSeparation
open private order_test from HaslerOrderInterface

/-- At every quartic prime of class 9 modulo 16, quadratic reciprocity forces
one odd prime occurring with odd multiplicity in s out of the local order.
A distinct odd prime of s must occur in that same order. -/
theorem separate {s q : ℕ} (hs : s%4=2) (hq : q.Prime) (hq9 : q%16=9)
    (hqs : q ∣ (s^2)^2+1) (h : (s^2)^4-1 ∣ 2^(s^2)-1) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p≠2 ∧ r≠2 ∧ p≠r ∧ p∣s ∧ r∣s ∧
      Odd (s.factorization p) ∧ ¬p∣q-1 ∧ r∣orderOf (2 : ZMod q) := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  have hs2 : 2∣s := by omega
  have hq2 : q≠2 := by omega
  have hodd : jacobiSym (s:ℤ) q = -1 := by
    rcases HaslerSquareHalfGCD.divisor_character hs2 q hqs with h|h
    · omega
    · exact h.2
  have hns : ¬IsSquare (s:ZMod q) := by
    simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hodd
  have hpns : ∃ p ∈ s.primeFactors, ¬ IsSquare ((p:ZMod q)^s.factorization p) := by
    by_contra! hh
    have hsprod := Nat.prod_primeFactors_pow_factorization (by omega : s≠0)
    have hcast := congrArg (fun n : ℕ => (n:ZMod q)) hsprod
    push_cast at hcast
    exact hns (hcast ▸ Finset.isSquare_prod _ hh)
  obtain ⟨p,hpm,hpn⟩ := hpns
  have hp := Nat.prime_of_mem_primeFactors hpm
  let : Fact p.Prime := ⟨hp⟩
  have hpnon : ¬ IsSquare (p:ZMod q) := fun hh => hpn (hh.pow _)
  have hp2 : p≠2 := by
    rintro rfl
    exact hpnon ((ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl (by omega)))
  have hpo : Odd (s.factorization p) := Nat.not_even_iff_odd.mp (fun hh => hpn (hh.isSquare_pow _))
  have hmiss : ¬ p∣q-1 := by
    intro hd
    apply hpnon
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=q) (q:=p) (by omega) hp2).mpr
    have he : (q : ZMod p)=1 := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff q 1 p).mpr (Nat.modEq_of_dvd' hq.pos hd).symm
    rw [he]
    exact IsSquare.one
  let d := orderOf (2:ZMod q)
  have hd : d ∣ s^2 := (order_test q _).mpr (hqs.trans (HaslerPartial.square_add_one_dvd_of_divisibility h))
  have hnd : ¬d∣4 := by
    intro hd4
    have h15 : q∣15 := (order_test q 4).mp hd4
    have hl := Nat.le_of_dvd (by decide : 0<15) h15
    have hqeq : q=9 := by omega
    exact (by decide : ¬9∣15) (hqeq ▸ h15)
  let t := s/2
  have ht : s=2*t := by dsimp [t]; omega
  have hto : ¬2∣t := by dsimp [t]; omega
  have hd' : d ∣ 4*t^2 := by rw [ht] at hd; simpa [mul_pow] using hd
  obtain ⟨x,y,hx,hy,hxy⟩ := dvd_mul.mp hd'
  have hy1 : y≠1 := by
    rintro rfl
    apply hnd
    simpa [hxy] using hx
  obtain ⟨r,hr,hry⟩ := Nat.exists_prime_and_dvd hy1
  have hrt := hr.dvd_of_dvd_pow ((hry.trans hy) : r∣t^2)
  have hrd : r∣d := hxy ▸ hry.trans (dvd_mul_left _ _)
  have hq0 : (2:ZMod q) ≠ 0 := by
    intro hz
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
  have hdiff : p≠r := fun heq => hmiss (heq ▸ hrd.trans (ZMod.orderOf_dvd_card_sub_one hq0))
  exact ⟨p,r,hp,hr,hp2,fun h2 => hto (h2 ▸ hrt),hdiff,Nat.dvd_of_mem_primeFactors hpm,
    ht ▸ hrt.trans (dvd_mul_left _ _),hpo,hmiss,hrd⟩

/-- Every admissible square with root of dyadic valuation one has at
least two distinct odd primes in its root. -/
theorem two_odd_primes {s : ℕ} (hs : s%4=2) (h : (s^2)^4-1 ∣ 2^(s^2)-1) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p≠2 ∧ r≠2 ∧ p≠r ∧ p∣s ∧ r∣s ∧ Odd (s.factorization p) := by
  obtain ⟨q,_,hq,_,_,hq9,_,hd,_,_,_⟩ := HaslerSquareContinuation.split_quadratic_successor hs h
  obtain ⟨p,r,hp,hr,hp2,hr2,hne,hps,hrs,hodd,_,_⟩ := separate hs hq hq9 hd h
  exact ⟨p,r,hp,hr,hp2,hr2,hne,hps,hrs,hodd⟩

/-- This unbounded square class is impossible for every odd prime and
every exponent, independently of the primality of either successor. -/
theorem exclude {p : ℕ} (hp : p.Prime) (hp2 : p≠2) (e : ℕ) :
    ¬ ((2*p^e)^2)^4-1 ∣ 2^((2*p^e)^2)-1 := by
  intro h
  have hpo := (hp.odd_of_ne_two hp2).pow (n:=e)
  obtain ⟨j,hj⟩ := hpo
  have hs : 2*p^e%4=2 := by omega
  obtain ⟨a,b,ha,hb,ha2,hb2,hab,has,hbs,_⟩ := two_odd_primes hs h
  have forced (z : ℕ) (hz : z.Prime) (hz2 : z≠2) (hd : z∣2*p^e) : z=p := by
    rcases hz.dvd_mul.mp hd with hh|hh
    · exact (hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp hh)).elim
    · exact (Nat.prime_dvd_prime_iff_eq hz hp).mp (hz.dvd_of_dvd_pow hh)
  exact hab ((forced a ha ha2 has).trans (forced b hb hb2 hbs).symm)

#print axioms separate
#print axioms two_odd_primes
#print axioms exclude
end HaslerSquarePrimeSeparation