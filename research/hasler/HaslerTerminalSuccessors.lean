import HaslerTerminalBlock
import HaslerPrimeOrderSieve
import HaslerCompleteAttachment
import HaslerFermatSuccessorSieve

namespace HaslerTerminalSuccessors
open HaslerWholeSuccessor (value)
open private order_test from HaslerOrderInterface
open private composite_factorization composite_coprime from HaslerQuadraticGap

/-- If a successor passes but does not divide the predecessor Mersenne number,
a prime of its order comes from the cofactor of the exponent. A congruence
on that cofactor makes this prime exceed any prescribed bound. -/
theorem large_odd_order {k X m n N : ℕ} (hX : 1<X) (hm : 1<m) (ho : Odd m)
    (hk : k=X*m) (he : 2∣k) (hres : m≡1 [MOD N.factorial]) (hc : n.Coprime k)
    (hpass : n∣2^k-1) (hout : ¬n∣2^X-1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q∣n ∧ Odd p ∧ N<p ∧ p<q ∧
      p∣m ∧ p∣orderOf (2:ZMod q) := by
  have hkpos : 0<k := hk ▸ Nat.mul_pos hX.le hm.le
  have hpM : 0<2^X-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1<(2:ℕ)) hX.ne_zero)
  obtain ⟨q,hq,hqn,hqout⟩ : ∃q : ℕ,q.Prime ∧ q∣n ∧ ¬q∣2^X-1 := by
    by_contra! h
    exact hout (HaslerFermatSuccessorSieve.support_saturation hkpos hc hpass (dvd_refl _)
      (by rw [Nat.div_self hpM]; exact Nat.coprime_one_right _) h)
  let d := orderOf (2:ZMod q)
  have hi : ¬d∣X := fun hh ↦ hqout ((order_test q X).mp hh)
  have hdk : d∣X*m := hk ▸ (order_test q k).mpr (hqn.trans hpass)
  obtain ⟨a,b,ha,hb,hab⟩ := dvd_mul.mp hdk
  have hb1 : b≠1 := by
    intro h
    apply hi
    simpa [hab,h] using ha
  obtain ⟨p,hp,hpb⟩ := Nat.exists_prime_and_dvd hb1
  have hpm := hpb.trans hb
  have hpd : p∣d := hab ▸ hpb.trans (dvd_mul_left b a)
  have hpodd := hp.odd_of_ne_two (fun hh ↦ ho.not_two_dvd_nat (hh ▸ hpm))
  have hbig : N<p := by
    by_contra! hle
    have hh := hres.of_dvd (Nat.dvd_factorial hp.pos hle)
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr hpm)))
  let : Fact q.Prime := ⟨hq⟩
  have hqt : ¬q∣2 := fun h ↦ hq.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hqn (h.trans he))
  have hdq : d∣q-1 := ZMod.orderOf_dvd_card_sub_one (fun h ↦
    hqt ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)))
  have hpq := Nat.le_of_dvd (by have := hq.two_le; omega : 0<q-1) (hpd.trans hdq)
  exact ⟨p,q,hp,hq,hqn,hpodd,hbig,by omega,hpm,hpd⟩

/-- Neither whole successor divides the Mersenne number of the top-layer
period when the entire last Fermat factor occurs. -/
theorem neither_internal {k A Y : ℕ} (hY : 1<Y) (he : 2∣Y) (hA : 0<A)
    (hk : k=A*(Y+1)+1) :
    ¬k+1∣Y^2-1 ∧ ¬k^2+1∣Y^2-1 := by
  have hg := (HaslerCompleteAttachment.gcds hY he hk).1
  have hlin : A+1<k+1 := by rw [hk]; nlinarith
  have hyk : Y<k := by
    have h := Nat.le_mul_of_pos_left (Y+1) hA
    omega
  constructor
  · intro h
    rw [Nat.gcd_eq_left h] at hg
    exact hlin.not_ge (hg ▸ Nat.le_of_dvd (Nat.succ_pos A) (Nat.gcd_dvd_left (A+1) (Y-1)))
  · intro h
    have hypos : 0<Y^2-1 := Nat.sub_pos_of_lt (one_lt_pow₀ hY (by decide))
    have hle := Nat.le_of_dvd hypos h
    have := Nat.pow_le_pow_left hyk.le 2
    omega

/-- At arbitrary height a nonpower can pass every prime-power or product test
of bounded prime order with the predecessor order equal to its full dyadic
part. Each successor then either fails at a prime power of large order,
or contains a prime whose order has a large odd factor in the odd part of k. -/
theorem both_successors (M N H : ℕ) (hM : 0<M) :
    ∃ I k m : ℕ, let X := 2^(2^I)
      H<I ∧ 2≤I ∧ H<k ∧ 1<m ∧ Odd m ∧ m≡1 [MOD M] ∧ m≡1 [MOD N.factorial] ∧
      k=X*m ∧ k.factorization 2=2^I ∧ orderOf (2:ZMod (k-1))=X ∧
      (¬∃ b : ℕ,k=2^b) ∧ X^4-1∣2^X-1 ∧
      (∀ v, v∣k^4-1 → (∀ q : ℕ, q.Prime → q∣v → q≤N ∨ orderOf (2:ZMod q)≤N) → v∣2^k-1) ∧
      ∀ n : ℕ, n=k+1 ∨ n=k^2+1 →
        (∃ q e : ℕ, q.Prime ∧ 0<e ∧ q^e∣n ∧ ¬q^e∣2^k-1 ∧ N<q ∧ N<orderOf (2:ZMod q)) ∨
        (n∣2^k-1 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q∣n ∧ Odd p ∧ N<p ∧ p<q ∧
          p∣m ∧ p∣orderOf (2:ZMod q)) := by
  let B := (2^N)^2
  let L := M*N.factorial*B.factorial
  have hL : 0<L := Nat.mul_pos (Nat.mul_pos hM (Nat.factorial_pos _)) (Nat.factorial_pos _)
  obtain ⟨I,l,T,k,m,hH,hI,_,hlt,_,hT,hform,hm,ho,hmod,hk,hval,hord,hn,hsol⟩ :=
    HaslerTerminalBlock.maximal L H hL
  let X := 2^(2^I)
  have hX : 1<X := one_lt_pow₀ (by decide : 1<(2:ℕ)) (pow_ne_zero I (by decide))
  have hk1 : 1<k := hk ▸ hX.trans_le (Nat.le_mul_of_pos_right _ hm.le)
  have hlarge : H<k := hH.trans_le ((I.lt_two_pow_self.trans (2^I).lt_two_pow_self).le.trans
    (hk ▸ Nat.le_mul_of_pos_right _ hm.le))
  have hXk : X∣k := hk ▸ dvd_mul_right _ _
  have he := (dvd_pow_self 2 (pow_ne_zero I (by decide : (2:ℕ)≠0))).trans hXk
  have hmN := hmod.of_dvd ((dvd_mul_left N.factorial M).trans (dvd_mul_right _ B.factorial))
  have htest (d : ℕ) (hd : d≤B) (hdk : d∣k^4-1) : d∣2^k-1 := by
    have hpos := Nat.pos_of_dvd_of_pos hdk (Nat.sub_pos_of_lt (one_lt_pow₀ hk1 (by decide : (4:ℕ)≠0)))
    have hdL : d∣L := (Nat.dvd_factorial hpos hd).trans (dvd_mul_left _ _)
    have heq : k≡X [MOD d] := by rw [hk]; simpa using (hmod.of_dvd hdL).mul_left X
    have hh := (heq.pow 4).sub_right (Nat.one_le_pow _ _ hk1.le) (Nat.one_le_pow _ _ hX.le)
    exact ((Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdk))).trans hsol).trans
      (Nat.pow_sub_one_dvd_pow_sub_one 2 hXk)
  have hc := composite_coprime hk1
  have smooth := fun v (hv : v∣k^4-1) hs ↦ HaslerPrimeOrderSieve.smooth_of_tests hk1.le he hc htest hv hs
  let a := T-1
  let Y := X^(2^a)
  have ha : a∈Finset.range T \ Finset.range l := Finset.mem_sdiff.mpr
    ⟨Finset.mem_range.mpr (by dsimp [a];omega),fun hh ↦ by have := Finset.mem_range.mp hh; dsimp [a] at *;omega⟩
  have hdY : Y+1∣k-1 := by
    rw [hform,value,Nat.add_sub_cancel]
    exact (Finset.dvd_prod_of_mem (fun j : ℕ ↦ X^(2^j)+1) ha).trans (dvd_mul_left _ _)
  obtain ⟨A,hA⟩ := hdY
  have hApos : 0<A := by
    by_contra! h
    have hz : A=0 := by omega
    rw [hz,mul_zero] at hA
    omega
  have hy : 1<Y := one_lt_pow₀ hX (pow_ne_zero a (by decide))
  have hy2 : 2∣Y := (dvd_pow_self 2 (pow_ne_zero I (by decide : (2:ℕ)≠0))).trans
    (dvd_pow_self X (pow_ne_zero a (by decide)))
  have heq : 2^X=Y^2 := by
    have hat : a+1=T := by dsimp [a];omega
    have hi : 2^I=I+(a+1) := by rw [hat,hT]
    have hxexp : X=2^I*2^a*2 := calc
      X = 2^(I+(a+1)) := congrArg (fun z : ℕ ↦ 2^z) hi
      _ = _ := by rw [pow_add,pow_succ]; ring
    calc
      2^X = 2^(2^I*2^a*2) := congrArg (fun z : ℕ ↦ 2^z) hxexp
      _ = Y^2 := by simp only [Y,X,pow_mul]
  have hni := neither_internal hy hy2 hApos (show k=A*(Y+1)+1 by rw [mul_comm,←hA];omega)
  rw [←heq] at hni
  refine ⟨I,k,m,hH,hI,hlarge,hm,ho,hmod.of_dvd ((dvd_mul_right M N.factorial).trans
    (dvd_mul_right _ B.factorial)),hmN,hk,hval,hord,hn,hsol,smooth,?_⟩
  intro n hs
  have hdiv : n∣k^4-1 := by
    rw [composite_factorization hk1.le]
    rcases hs with rfl|rfl
    · exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    · exact dvd_mul_left _ _
  by_cases hp : n∣2^k-1
  · right
    exact ⟨hp,large_odd_order hX hm ho hk he hmN (hc.of_dvd_left hdiv) hp (hs.elim
      (fun h ↦ h ▸ hni.1) (fun h ↦ h ▸ hni.2))⟩
  · left
    rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hp
    push Not at hp
    obtain ⟨q,e,hq,hqn,hbad⟩ := hp
    have hbig : ¬(q≤N ∨ orderOf (2:ZMod q)≤N) := by
      intro h
      apply hbad (smooth _ (hqn.trans hdiv) ?_)
      intro r hr hrq
      exact ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hrq)) ▸ h
    exact ⟨q,e,hq,by
      by_contra! hh
      exact hbad (by simp [show e=0 by omega]),hqn,hbad,by omega,by omega⟩

end HaslerTerminalSuccessors
#print axioms HaslerTerminalSuccessors.large_odd_order
#print axioms HaslerTerminalSuccessors.neither_internal
#print axioms HaslerTerminalSuccessors.both_successors
