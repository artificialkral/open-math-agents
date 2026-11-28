import HaslerOddPartSieve

namespace HaslerTerminalBlock
open private product_identity from HaslerFermatSubsetPeriod
open private fermat_factor_residue from HaslerLayerDescent
open HaslerWholeSuccessor (value)

/-- A late prescribed endpoint admits a nonempty terminal block of at most D
whole Fermat factors whose product is one modulo X D. -/
theorem terminal_product {X D T : ℕ} (hX : 1<X) (hD : 0<D) (hT : D≤T)
    (hc : ∀ j, (X*D).Coprime (X^(2^j)+1)) :
    ∃ l<T, T-l≤D ∧ (∏ j∈Finset.range T \ Finset.range l, (X^(2^j)+1))≡1 [MOD X*D] := by
  let P (j : ℕ) := ∏ z∈Finset.range j, (X^(2^z)+1)
  have hp (j : ℕ) : 0<P j := Finset.prod_pos (fun _ _ ↦ Nat.succ_pos _)
  have hx (j : ℕ) : P j≡1 [MOD X] := by
    apply Nat.ModEq.prod_one
    intro z _
    apply (Nat.modEq_of_dvd' (Nat.succ_pos _) ?_).symm
    change X∣(X^(2^z)+1)-1
    rw [Nat.add_sub_cancel]
    exact dvd_pow_self X (pow_ne_zero z (by decide : (2:ℕ)≠0))
  have hr (j : ℕ) : X*((P j-1)/X)+1=P j := by
    rw [Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' (hp j)).mp (hx j).symm), Nat.sub_add_cancel (hp j)]
  have hf (j : ℕ) : X^(2^j)+1=(X-1)*P j+2 := by
    have h := product_identity X hX.le j
    change (X-1)*P j=X^(2^j)-1 at h
    have := Nat.one_le_pow (2^j) X hX.le
    omega
  have shift {i j : ℕ} (hh : P i≡P j [MOD X*D]) (s : ℕ) :
      P (i+s)≡P (j+s) [MOD X*D] := by
    induction s with
    | zero => simpa using hh
    | succ s ih =>
      have he : X^(2^(i+s))+1≡X^(2^(j+s))+1 [MOD X*D] := by
        rw [hf,hf]; exact (ih.mul_left _).add_right _
      simpa only [Nat.add_succ,P,Finset.prod_range_succ] using ih.mul he
  let f (j : ℕ) := ((P j-1)/X)%D
  obtain ⟨r,hrD,s,hsD,hrs,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=Finset.range (D+1)) (t:=Finset.range D) (f:=f)
    (by simp) (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hD))
  have finish {i j : ℕ} (hij : i<j) (hj : j≤D) (heq : f i=f j) :
      ∃ l<T, T-l≤D ∧ (∏ z∈Finset.range T \ Finset.range l, (X^(2^z)+1))≡1 [MOD X*D] := by
    have hq : (P i-1)/X≡(P j-1)/X [MOD D] := heq
    have hh := (hq.mul_left' X).add_right 1
    rw [hr,hr] at hh
    let l := i+(T-j)
    have hl : l<T := by dsimp [l]; omega
    have he' := shift hh (T-j)
    rw [Nat.add_sub_of_le (hj.trans hT)] at he'
    refine ⟨l,hl,by dsimp [l];omega,?_⟩
    have hcop : (X*D).Coprime (P l) := Nat.coprime_prod_right_iff.mpr (fun z _ ↦ hc z)
    apply Nat.ModEq.cancel_right_of_coprime hcop
    rw [one_mul,Finset.prod_sdiff (Finset.range_mono hl.le)]
    exact he'.symm
  rcases lt_or_gt_of_ne hrs with h|h
  · exact finish h (by have := Finset.mem_range.mp hsD; omega) he
  · exact finish h (by have := Finset.mem_range.mp hrD; omega) he.symm

/-- Nonpowers with a single gap in their Fermat layers can have predecessor
order equal to their entire power-of-two divisor. Their odd part may be
prescribed to be one modulo any positive modulus. -/
theorem maximal (M H : ℕ) (hM : 0<M) :
    ∃ I l T k m : ℕ, let X := 2^(2^I)
      H<I ∧ 2≤I ∧ 0<l ∧ l<T ∧ T-l≤2*M ∧ I+T=2^I ∧
      k=value (Finset.range T \ Finset.range l) X ∧
      1<m ∧ Odd m ∧ m≡1 [MOD M] ∧ k=X*m ∧ k.factorization 2=2^I ∧
      orderOf (2:ZMod (k-1))=X ∧ (¬∃ a : ℕ,k=2^a) ∧ X^4-1∣2^X-1 := by
  let D := 2*M
  let b := H+D+5
  let I := 2^b
  let v := 2^I
  let X := 2^v
  let T := v-I
  have hb : b<I := b.lt_two_pow_self
  have hI : 2≤I := by dsimp [b] at hb; omega
  have hhi : H<I := by dsimp [b] at hb; omega
  have hD : 0<D := Nat.mul_pos (by decide) hM
  have hv : 2*I≤v := by
    have hh := Nat.pow_le_pow_right (by decide : 0<2) (by omega : b+1≤I)
    rw [pow_succ,mul_comm] at hh
    exact hh
  have hT : D<T := by dsimp [T]; dsimp [b] at hb; omega
  have hIT : I+T=v := by dsimp [T]; omega
  have hX : 1<X := one_lt_pow₀ (by decide : 1<(2:ℕ)) (pow_ne_zero I (by decide))
  have hc (j : ℕ) : (X*D).Coprime (X^(2^j)+1) := by
    by_contra hn
    obtain ⟨q,hq,hqXD,hqF⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have eq : X^(2^j)+1=2^(2^(I+j))+1 := by simp only [X,v,pow_add,pow_mul]
    rw [eq] at hqF
    have hdiv := (Nat.modEq_iff_dvd' hq.pos).mp (fermat_factor_residue hqF).symm
    have hle := Nat.le_of_dvd (by have := hq.two_le; omega : 0<q-1) hdiv
    have hsize := (I+j+1).lt_two_pow_self
    have hlarge : D<q := by dsimp [b] at hb; omega
    rcases hq.dvd_mul.mp hqXD with hh|hh
    · have h2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hh)
      omega
    · exact (Nat.not_dvd_of_pos_of_lt hD hlarge) hh
  obtain ⟨l,hl,hlen,hprod⟩ := terminal_product hX hD hT.le hc
  let S := Finset.range T \ Finset.range l
  let P := ∏ j∈S, (X^(2^j)+1)
  let a := T-1
  have ha : a∈S := Finset.mem_sdiff.mpr
    ⟨Finset.mem_range.mpr (by dsimp [a];omega),fun hh ↦ by have := Finset.mem_range.mp hh; dsimp [a] at *;omega⟩
  have hmax (j : ℕ) (hj : j∈S) : j≤a := by
    have := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1; dsimp [a];omega
  have hP : 1<P := by
    have hu := Finset.single_le_prod (f:=fun j : ℕ ↦ X^(2^j)+1) (fun _ _ ↦ Nat.succ_pos _) ha
    change X^(2^a)+1≤P at hu
    have := Nat.one_le_pow (2^a) X hX.le
    omega
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' hP.le).mp hprod.symm
  change P-1=X*D*u at hu
  have hprod' : P=X*D*u+1 := by omega
  have hu0 : 0<u := by
    by_contra! h
    have he : u=0 := by omega
    rw [he,mul_zero,zero_add] at hprod'
    omega
  let m := D*(u*(X-1))+1
  let k := value S X
  have hpos : 0<D*(u*(X-1)) := Nat.mul_pos hD (Nat.mul_pos hu0 (by omega))
  have hm : 1<m := by dsimp [m]; omega
  have ho : Odd m := ⟨M*(u*(X-1)),by dsimp [m,D];ring⟩
  have hmod : m≡1 [MOD M] := by
    apply (Nat.modEq_of_dvd' hm.le ?_).symm
    dsimp only [m,D]; rw [Nat.add_sub_cancel]
    exact (dvd_mul_left M 2).trans (dvd_mul_right _ _)
  have hk : k=X*m := by
    change (X-1)*P+1=X*m
    rw [hprod']; dsimp only [m]
    have hh := Nat.sub_add_cancel hX.le
    generalize X-1=w at hh ⊢
    rw [←hh];ring
  have hval : k.factorization 2=v := by
    rw [hk,Nat.factorization_mul (by omega : X≠0) hm.ne_zero,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat,add_zero,Nat.factorization_pow_self Nat.prime_two]
  have hord := HaslerFermatSubsetPeriod.predecessor S (by positivity : 0<2^I) ha hmax
  have hper : 2*(v*2^a)=X := by
    have haT : a+1=T := by dsimp [a];omega
    calc
      _ = 2^(I+(a+1)) := by dsimp [v]; rw [pow_add,pow_succ]; ring
      _ = X := by rw [haT,hIT]
  have hn : ¬∃ z : ℕ,k=2^z := by
    rintro ⟨z,hz⟩
    obtain ⟨q,hq,hqm⟩ := Nat.exists_prime_and_dvd hm.ne'
    have hqpow : q∣2^z := hz ▸ hk ▸ hqm.trans (dvd_mul_left _ _)
    exact ho.not_two_dvd_nat (((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (hq.dvd_of_dvd_pow hqpow)) ▸ hqm)
  have hsol : X^4-1∣2^X-1 := by
    apply HaslerPartial.pow_two_divisibility_iff.mpr
    change 2^I*4∣2^v
    rw [show 2^I*4=2^(I+2) by rw [pow_add];rfl]
    exact pow_dvd_pow 2 (by omega)
  exact ⟨I,l,T,k,m,hhi,hI,by omega,hl,hlen,hIT,rfl,hm,ho,hmod,hk,hval,hord.trans hper,hn,hsol⟩

end HaslerTerminalBlock
#print axioms HaslerTerminalBlock.terminal_product
#print axioms HaslerTerminalBlock.maximal
