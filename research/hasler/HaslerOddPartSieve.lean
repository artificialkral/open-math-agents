import HaslerFermatSubsetPeriod
import HaslerNoBoundedWitness
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.GCD.BigOperators

namespace HaslerOddPartSieve
open HaslerWholeSuccessor
open private order_test from HaslerOrderInterface
open private fermat_factor_residue from HaslerLayerDescent

/-- Compress a prefix product to its quotient after subtracting one.
Two coincident quotient residues give a nonempty consecutive block. -/
private theorem find_block (X N : ℕ) (hN : 0<N) (F : ℕ → ℕ)
    (hF : ∀ j, 0<F j) (hX : ∀ j, F j≡1 [MOD X])
    (hC : ∀ j, (X*N).Coprime (F j)) :
    ∃ i j : ℕ, i<j ∧ j≤N ∧ (∏ z∈Finset.range j \ Finset.range i,F z)≡1 [MOD X*N] := by
  let P (j : ℕ) := ∏ z∈Finset.range j,F z
  have hp (j : ℕ) : 0<P j := Finset.prod_pos (fun z _ ↦ hF z)
  have hx (j : ℕ) : X∣P j-1 := (Nat.modEq_iff_dvd' (hp j)).mp (Nat.ModEq.prod_one (fun z _ ↦ hX z)).symm
  let f (j : ℕ) := (P j-1)/X
  have hrec (j : ℕ) : X*f j+1=P j := by
    have hh := Nat.mul_div_cancel' (hx j)
    change X*((P j-1)/X)+1=P j
    rw [hh,Nat.sub_add_cancel (hp j)]
  obtain ⟨r,hr,s,hs,hrs,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=Finset.range (N+1)) (t:=Finset.range N) (f:=fun j ↦ f j%N)
    (by simp) (fun j _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hN))
  have go {i j : ℕ} (hij : i<j) (hj : j≤N) (he : f i≡f j [MOD N]) :
      ∃ i j : ℕ, i<j ∧ j≤N ∧ (∏ z∈Finset.range j \ Finset.range i,F z)≡1 [MOD X*N] := by
    refine ⟨i,j,hij,hj,?_⟩
    have hh := (he.mul_left' X).add_right 1
    rw [hrec,hrec] at hh
    have hpi : (X*N).Coprime (P i) := Nat.coprime_prod_right_iff.mpr (fun z _ ↦ hC z)
    apply Nat.ModEq.cancel_right_of_coprime hpi
    rw [one_mul, Finset.prod_sdiff (Finset.range_mono hij.le)]
    exact hh.symm
  rcases lt_or_gt_of_ne hrs with h|h
  · exact go h (by have := Finset.mem_range.mp hs; omega) he
  · exact go h (by have := Finset.mem_range.mp hr; omega) he.symm

/-- Arbitrarily high genuine Hasler solutions X coincide with nonpowers
on their exact dyadic part and on the odd part modulo any given modulus.
The exponent of the exact predecessor order also agrees modulo M. -/
theorem odd_part (M H : ℕ) (hM : 0<M) :
    ∃ I t k m : ℕ, let X := 2^(2^I)
      H<I ∧ 2≤I ∧ 1<m ∧ Odd m ∧ m≡1 [MOD M] ∧ k=X*m ∧
      I<t ∧ t≡I [MOD M] ∧ orderOf (2:ZMod (k-1))=2^t ∧
      2^t∣k ∧ X^4-1∣2^X-1 ∧ (¬ ∃ a : ℕ,k=2^a) := by
  let N := 2*M
  let b := H+N+M*(N+2)+4
  let I := 2^b
  let v := 2^I
  let X := 2^v
  let g (z : ℕ) := M*(z+2)-1
  let G (a : ℕ) := X^(2^a)+1
  have hN : 0<N := Nat.mul_pos (by decide) hM
  have hb := b.lt_two_pow_self
  change b<I at hb
  have hI : 2≤I := by dsimp [b] at hb; omega
  have hHX : H<I := by dsimp [b] at hb; omega
  have hv : 0<v := pow_pos (by decide) _
  have hX : 1<X := one_lt_pow₀ (by decide : 1<2) hv.ne'
  have hbound : I+M*(N+2)≤v := by
    have hm := Nat.pow_le_pow_right (by decide : 0<2) (by omega : b+1≤I)
    rw [pow_succ] at hm
    change I*2≤v at hm
    dsimp only [b] at hb
    omega
  have hgi (z : ℕ) : g z+1=M*(z+2) := by
    have := Nat.mul_pos hM (by omega : 0<z+2)
    exact Nat.sub_add_cancel (by omega)
  have hmono : StrictMono g := by
    intro z w h
    have H := Nat.mul_lt_mul_of_pos_left (by omega : z+2<w+2) hM
    have := hgi z
    have := hgi w
    omega
  have hG (a : ℕ) : G a ≡ 1 [MOD X] := by
    apply (Nat.modEq_of_dvd' (by dsimp [G]; omega) ?_).symm
    exact_mod_cast (show X∣X^(2^a) from dvd_pow_self X (pow_ne_zero _ (by decide)))
  have hc (z : ℕ) : (X*N).Coprime (G (g z)) := by
    by_contra hh
    obtain ⟨q,hq,hqn,hqF⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    have hrep : G (g z)=2^(2^(I+g z))+1 := by simp only [G,X,v,pow_add,pow_mul]
    rw [hrep] at hqF
    have hres := (fermat_factor_residue hqF).symm
    have hdiv := (Nat.modEq_iff_dvd' hq.pos).mp hres
    have hle := Nat.le_of_dvd (by have := hq.two_le; omega : 0<q-1) hdiv
    have hw := (I+g z+1).lt_two_pow_self
    have hlarge : N<q := by dsimp [b] at hb; omega
    rcases hq.dvd_mul.mp hqn with he|he
    · have he2 := hq.dvd_of_dvd_pow he
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp he2
      omega
    · exact (Nat.not_dvd_of_pos_of_lt hN hlarge) he
  obtain ⟨lo,hi,hlt,hle,hP⟩ := find_block X N hN (fun z ↦ G (g z))
    (fun z ↦ Nat.succ_pos _) (fun z ↦ hG _) hc
  let T := Finset.range hi \ Finset.range lo
  let S := T.image g
  let a := g (hi-1)
  have hm : hi-1∈T := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega),by simp;omega⟩
  have ha : a∈S := Finset.mem_image.mpr ⟨_,hm,rfl⟩
  have hmax (s : ℕ) (hs : s∈S) : s≤a := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hs
    have hz' := Finset.mem_range.mp (Finset.mem_sdiff.mp hz).1
    exact hmono.monotone (by omega)
  let P := ∏ j∈S, G j
  have hprod : P ≡1 [MOD X*N] := by
    dsimp only [P,S]; rw [Finset.prod_image hmono.injective.injOn]; exact hP
  have hp1 : 1<P := by
    have hf := Finset.single_le_prod (f:=G) (fun j _ ↦ Nat.succ_le_succ (Nat.zero_le _)) ha
    have hz : 0<X^(2^a) := pow_pos hX.le _
    change G a≤P at hf
    dsimp only [G] at hf
    omega
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' hp1.le).mp hprod.symm
  have hP' : P=X*N*u+1 := by omega
  have hu0 : 0<u := by
    by_contra hz
    have huzero : u=0 := by omega
    rw [huzero,mul_zero] at hP'
    omega
  let k := value S X
  let m := N*(u*(X-1))+1
  have hfac : 0<u*(X-1) := Nat.mul_pos hu0 (by omega)
  have hm1 : 1<m := by have := Nat.mul_pos hN hfac;dsimp only [m];omega
  have hmOdd : Odd m := ⟨M*(u*(X-1)),by dsimp only [m,N];ring⟩
  have hmM : m≡1 [MOD M] := by
    apply (Nat.modEq_of_dvd' hm1.le ?_).symm
    dsimp only [m,N];simp only [Nat.add_sub_cancel]
    exact (dvd_mul_left M 2).trans (dvd_mul_right _ _)
  have hk : k=X*m := by
    change (X-1)*P+1=X*m
    rw [hP']; dsimp only [m]
    have hXm := Nat.sub_add_cancel hX.le
    generalize X-1=y at hXm ⊢
    rw [←hXm];ring
  let t := I+(a+1)
  have ht : I<t := by dsimp only [t];omega
  have htv : t≤v := by
    have hmul := Nat.mul_le_mul_left M (by omega : hi-1+2≤N+2)
    have hadd : a+1=M*(hi-1+2) := hgi _
    dsimp only [t];omega
  have htM : t≡I [MOD M] := by
    change I+(g (hi-1)+1) ≡ I [MOD M]
    rw [hgi]
    simp [Nat.ModEq,Nat.add_mod]
  have hord := HaslerFermatSubsetPeriod.predecessor S hv ha hmax
  have hreal : 2*(v*2^a)=2^t := by dsimp only [v,t];rw [pow_add,pow_succ];ring
  have hd : 2^t∣k := (pow_dvd_pow 2 htv).trans (hk ▸ dvd_mul_right X m)
  have hs : X^4-1∣2^X-1 := by
    apply HaslerPartial.pow_two_divisibility_iff.mpr
    change 2^I*4∣2^v
    rw [show (2:ℕ)^I*4=2^(I+2) by rw [pow_add];rfl]
    apply pow_dvd_pow
    have hlim := Nat.mul_le_mul_left M (by omega : 2≤N+2)
    have hh := Nat.mul_le_mul_right 2 (show 1≤M from hM)
    omega
  have hnp : ¬∃j : ℕ,k=2^j := by
    rintro ⟨j,hj⟩
    obtain ⟨q,hq,hqm⟩ := Nat.exists_prime_and_dvd hm1.ne'
    have hdq : q∣2^j := hj ▸ hk ▸ hqm.trans (dvd_mul_left m X)
    have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hdq)
    exact hmOdd.not_two_dvd_nat (hq2 ▸ hqm)
  exact ⟨I,t,k,m,hHX,hI,hm1,hmOdd,hmM,hk,ht,htM,hord.trans hreal,hd,hs,hnp⟩


/-- Prescribed residue of the odd part and exact two-adic multiplicity
can be combined with every divisor test up to an arbitrary bound. -/
theorem bounded_divisors (M N H : ℕ) (hM : 0<M) :
    ∃ I t k m : ℕ, let X := 2^(2^I)
      H<I ∧ 2≤I ∧ 1<m ∧ Odd m ∧ m≡1 [MOD M] ∧ k=X*m ∧
      I<t ∧ t≡I [MOD M] ∧ orderOf (2:ZMod (k-1))=2^t ∧
      2^t∣k ∧ X^4-1∣2^X-1 ∧ (¬∃ a : ℕ,k=2^a) ∧
      H<k ∧ k.factorization 2=2^I ∧ k/X=m ∧ orderOf (2:ZMod (X-1))=2^I ∧
      ∀ d≤N, d∣k^4-1 → d∣2^k-1 := by
  let L := M*N.factorial
  obtain ⟨I,t,k,m,hH,hI,hm,hodd,hmod,hk,ht,htmod,hord,hdk,hsol,hno⟩ :=
    odd_part L H (Nat.mul_pos hM (Nat.factorial_pos _))
  let X := 2^(2^I)
  have hML : M∣L := dvd_mul_right _ _
  have hX0 : 0<X := pow_pos (by decide) _
  have hkX : X≤k := hk ▸ Nat.le_mul_of_pos_right X (by omega)
  have hlarge : H<k := hH.trans_le ((I.lt_two_pow_self.trans (2^I).lt_two_pow_self).le.trans hkX)
  have hv2 : k.factorization 2=2^I := by
    rw [hk,Nat.factorization_mul hX0.ne' (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hodd.not_two_dvd_nat,add_zero,
      Nat.factorization_pow_self Nat.prime_two]
  have hquo : k/X=m := by rw [hk,Nat.mul_div_cancel_left _ hX0]
  have hper (d : ℕ) : orderOf (2:ZMod (X-1))∣d ↔ 2^I∣d :=
    (order_test _ _).trans (Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1<2))
  have htrue : orderOf (2:ZMod (X-1))=2^I :=
    Nat.dvd_antisymm ((hper _).mpr (dvd_refl _)) ((hper _).mp (dvd_refl _))
  refine ⟨I,t,k,m,hH,hI,hm,hodd,hmod.of_dvd hML,hk,ht,htmod.of_dvd hML,hord,hdk,hsol,hno,
    hlarge,hv2,hquo,htrue,?_⟩
  intro d hd hquart
  have hX : 1<X := one_lt_pow₀ (by decide : 1<2) (pow_ne_zero _ (by decide))
  have hk1 : 1<k := by
    change k=X*m at hk
    rw [hk]
    exact hX.trans_le (Nat.le_mul_of_pos_right X (by omega))
  have hpos : 0<d := Nat.pos_of_dvd_of_pos hquart
    (by have := one_lt_pow₀ hk1 (by decide : (4:ℕ)≠0); omega)
  have hL : d∣L := (Nat.dvd_factorial hpos hd).trans (dvd_mul_left _ _)
  have heq : k≡X [MOD d] := by
    rw [hk]
    simpa using (hmod.of_dvd hL).mul_left X
  have hprev : d∣X^4-1 := by
    have hc : k^4-1 ≡ X^4-1 [MOD d] := (heq.pow 4).sub_right
      (Nat.one_le_pow _ _ hk1.le) (Nat.one_le_pow _ _ hX.le)
    exact Nat.modEq_zero_iff_dvd.mp (hc.symm.trans (Nat.modEq_zero_iff_dvd.mpr hquart))
  exact (hprev.trans hsol).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (hk ▸ dvd_mul_right X m))

#print axioms bounded_divisors

#print axioms odd_part
end HaslerOddPartSieve