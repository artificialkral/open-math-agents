import HaslerTerminalPrimePart
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace HaslerPrimeResidue
open private order_test from HaslerOrderInterface

/-- Over a prime field of size k²+1 the k-th roots of unity are
precisely the k-th powers of nonzero elements. -/
theorem square_field {q k : ℕ} (hq : q.Prime) (hcard : q=k^2+1) (hk : 0<k)
    {x : ZMod q} (hx : x≠0) :
    x^k=1 ↔ ∃ y : ZMod q, y^k=x := by
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic (ZMod q)ˣ)
  have hc : Nat.card (ZMod q)ˣ=k^2 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units,hcard,Nat.add_sub_cancel]
  have hprim : IsPrimitiveRoot (g:ZMod q) (k*k) := IsPrimitiveRoot.iff_orderOf.mpr
    (by rw [orderOf_units,hg,hc,pow_two])
  constructor
  · intro h
    have hd := hprim.pow_of_dvd hk.ne' (dvd_mul_right k k)
    rw [Nat.mul_div_cancel k hk] at hd
    obtain ⟨s,_,hs⟩ := hd.eq_pow_of_pow_eq_one h
    exact ⟨(g:ZMod q)^s, by simpa only [←pow_mul,Nat.mul_comm s k] using hs⟩
  · rintro ⟨y,hy⟩
    have hne : y≠0 := by
      intro hz
      exact hx (by rw [←hy,hz,zero_pow hk.ne'])
    rw [←hy,←pow_mul,←pow_two,←show q-1=k^2 by rw [hcard,Nat.add_sub_cancel]]
    exact ZMod.pow_card_sub_one_eq_one hne

/-- Both forced prime successors support the very same exact odd order
when the base is raised to the even factor of k. -/
theorem same_prime_order {b k p : ℕ} (hb : 16≤b) (hp : p.Prime) (ho : p≠2)
    (hk : k=2*b*p) (hF : 2^b+1∣k-1) (h : k^4-1∣2^k-1) :
    (k+1).Prime ∧ (k^2+1).Prime ∧
      orderOf ((2:ZMod (k+1))^(2*b))=p ∧ orderOf ((2:ZMod (k^2+1))^(2*b))=p := by
  obtain ⟨hp1,hp2⟩ := HaslerTerminalPrimePart.both_prime hb hp ho hk hF h
  have hbpos : 0<2*b := by omega
  have hk1 : 1<k := hk ▸ hp.one_lt.trans_le (Nat.le_mul_of_pos_left p hbpos)
  obtain ⟨A,hA⟩ := hF
  have ha : 0<A := by
    by_contra! hh
    rw [show A=0 by omega,mul_zero] at hA
    omega
  have hi := HaslerTerminalSuccessors.neither_internal (one_lt_pow₀ (by decide : 1<(2:ℕ)) (by omega : b≠0))
    (dvd_pow_self 2 (by omega : b≠0)) ha (show k=A*(2^b+1)+1 by rw [mul_comm,←hA];omega)
  rw [show (2^b)^2=(2:ℕ)^(2*b) by rw [←pow_mul,Nat.mul_comm b 2]] at hi
  have at_prime (n : ℕ) (hg : n∣2^k-1) (hh : ¬n∣2^(2*b)-1) :
      orderOf ((2:ZMod n)^(2*b))=p := by
    have hd := orderOf_dvd_iff_pow_eq_one.mp ((order_test n k).mpr hg)
    have ho' : orderOf ((2:ZMod n)^(2*b))∣p :=
      orderOf_dvd_of_pow_eq_one (by simpa only [←pow_mul,←hk] using hd)
    rcases (Nat.dvd_prime hp).mp ho' with h1|h2
    · exact (hh ((order_test n _).mp (orderOf_dvd_of_pow_eq_one (orderOf_eq_one_iff.mp h1)))).elim
    · exact h2
  have he : 2∣k := hk ▸ (dvd_mul_right 2 b).trans (dvd_mul_right _ p)
  have ht := (HaslerOrderInterface.admissible_iff_three_orders hk1 he).mp h
  exact ⟨hp1,hp2,at_prime _ ((order_test _ _).mp ht.2.1) hi.1,
    at_prime _ ((order_test _ _).mp ht.2.2) hi.2⟩

/-- On the maximal dyadic H2 branch with a prime odd part and a complete
top Fermat factor, the original divisibility is exactly a simultaneous
primality test and a single power-residue condition. -/
theorem maximal_h2_iff {k t p : ℕ} (ht : 5≤t) (hp : p.Prime) (ho : p≠2)
    (hk : k=2^t*p) (hd : orderOf (2:ZMod (k-1))=2^t)
    (hF : 2^(2^(t-1))+1∣k-1) :
    k^4-1∣2^k-1 ↔ (k+1).Prime ∧ (k^2+1).Prime ∧ ∃ y : ZMod (k^2+1), y^k=2 := by
  let b := 2^(t-1)
  have hb : 16≤b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4≤t-1)
  have h2b : 2*b=2^t := by rw [mul_comm,←pow_succ,Nat.sub_add_cancel (by omega : 1≤t)]
  have hk1 : 1<k := hk ▸ hp.one_lt.trans_le (Nat.le_mul_of_pos_left p (pow_pos (by decide : 0<2) _))
  have he : 2∣k := (dvd_pow_self 2 (by omega : t≠0)).trans (hk ▸ dvd_mul_right _ _)
  have hpred : orderOf (2:ZMod (k-1))∣k := hd ▸ hk ▸ dvd_mul_right _ _
  have hne {n : ℕ} (hn : 2<n) : (2:ZMod n)≠0 := fun z ↦
    (Nat.not_dvd_of_pos_of_lt (by decide : 0<(2:ℕ)) hn) ((ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using z))
  have hsq : 2<k^2+1 := by nlinarith
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := HaslerTerminalPrimePart.both_prime hb hp ho (h2b ▸ hk) hF h
    have hq := (HaslerOrderInterface.admissible_iff_three_orders hk1 he).mp h
    exact ⟨h1,h2,(square_field h2 rfl hk1.le (hne hsq)).mp (orderOf_dvd_iff_pow_eq_one.mp hq.2.2)⟩
  · rintro ⟨h1,h2,hr⟩
    let : Fact (k+1).Prime := ⟨h1⟩
    have hlin : (2:ZMod (k+1))^k=1 := by
      simpa only [Nat.add_sub_cancel] using ZMod.pow_card_sub_one_eq_one (hne (by omega : 2<k+1))
    exact (HaslerOrderInterface.admissible_iff_three_orders hk1 he).mpr
      ⟨hpred,orderOf_dvd_of_pow_eq_one hlin,orderOf_dvd_of_pow_eq_one ((square_field h2 rfl hk1.le (hne hsq)).mpr hr)⟩

end HaslerPrimeResidue
#print axioms HaslerPrimeResidue.square_field
#print axioms HaslerPrimeResidue.same_prime_order
#print axioms HaslerPrimeResidue.maximal_h2_iff
