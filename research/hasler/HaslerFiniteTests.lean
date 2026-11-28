import HaslerLayerDescent

namespace HaslerFiniteTests

private def X (i : ℕ) : ℕ := 2^(2^i)

private theorem indices (M H : ℕ) (hM : 0<M) :
    ∃ i j : ℕ, 2≤ i ∧ H< i ∧ i<j ∧ j+1≤2^i ∧ i≡j [MOD M] ∧ X i≡X j [MOD M] := by
  let b := H+M*M+3
  let f (z : ℕ) := 2^b+M*z
  obtain ⟨r,hr,s,hs,hrs,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=Finset.range (M+1)) (t:=Finset.range M) (f:=fun z => X (f z)%M)
    (by simp) (fun z _ => Finset.mem_range.mpr (Nat.mod_lt _ hM))
  have go (r s : ℕ) (hrs : r<s) (hs : s≤M) (he : X (f r)%M=X (f s)%M) :
      ∃ i j : ℕ, 2≤ i ∧ H< i ∧ i<j ∧ j+1≤2^i ∧ i≡j [MOD M] ∧ X i≡X j [MOD M] := by
    have hb := b.lt_two_pow_self
    have hbase : H+M*M+3=b := rfl
    have hmul := Nat.mul_lt_mul_of_pos_left hrs hM
    have hsM := Nat.mul_le_mul_left M hs
    have hri : b+1≤f r := by dsimp [f]; omega
    have hj : f s+1≤2^(b+1) := by rw [pow_succ]; dsimp [f]; omega
    exact ⟨f r,f s,by dsimp [f]; omega,by dsimp [f]; omega,by dsimp [f]; omega,
      hj.trans (Nat.pow_le_pow_right (by decide) hri),by simp [f,Nat.ModEq,Nat.add_mod],he⟩
  have hr' := Finset.mem_range.mp hr
  have hs' := Finset.mem_range.mp hs
  rcases lt_or_gt_of_ne hrs with h|h
  · exact go r s h (by omega) he
  · exact go s r h (by omega) he.symm

private theorem swap {i j : ℕ} (hi : 2≤ i) (hij : i<j) (hd : j+1≤2^i) :
    let k := (X i-1)*(X j+1)+1
    let v := X (i+1)
    X i<k ∧ orderOf (2:ZMod (k-1))=2^(j+1) ∧ 2^(j+1)∣k ∧
    (¬∃ a : ℕ, k=2^a) ∧ orderOf (2:ZMod (v-1))=2^(i+1) ∧ v^4-1∣2^v-1 := by
  let u := (2:ℕ)^i
  let w := (2:ℕ)^j
  let A := X i-1
  have hU : 0<u := pow_pos (by decide) _
  have hW : u<w := Nat.pow_lt_pow_right (by decide) hij
  have hX : 1<X i := one_lt_pow₀ (by decide : 1<(2:ℕ)) hU.ne'
  have hY : 1<X j := one_lt_pow₀ (by decide : 1<(2:ℕ)) (by dsimp [w] at hW; omega : 2^j≠0)
  have hA : A+1=X i := Nat.sub_add_cancel hX.le
  have hfactor : A∣2^(2^j)-1 := Nat.pow_sub_one_dvd_pow_sub_one 2 (pow_dvd_pow 2 hij.le)
  have hpow : 2^(j+1)∣A+1 := by rw [hA]; exact pow_dvd_pow 2 hd
  have hswap := HaslerLayerDescent.attach_highest_layer (t:=j) hfactor (B:=X j+1)
    (dvd_refl _) (by omega) hpow
  have h2i : i+1≤u := i.lt_two_pow_self
  have hpure := HaslerLayerDescent.attach_highest_layer (t:=i) (A:=A) (dvd_refl _)
    (B:=X i+1) (dvd_refl _) (by omega) (by rw [hA]; exact pow_dvd_pow 2 h2i)
  have hv : X (i+1)=A*(X i+1)+1 := by
    have hh : X (i+1)=(X i)^2 := by simp only [X,pow_succ 2 i,pow_mul]
    rw [hh,←hA]; ring
  let C := A*2^(w-u)+1
  have hdlt : 0<w-u := by omega
  have hodd : ¬2∣C := by
    have he := (dvd_pow_self 2 hdlt.ne').trans (dvd_mul_left (2^(w-u)) A)
    change ¬ 2∣A*2^(w-u)+1
    omega
  have hC : 1<C := by
    have hpos := Nat.mul_pos (by omega : 0<A) (pow_pos (by decide : 0<(2:ℕ)) (w-u))
    dsimp [C]; omega
  have hEq : A*(X j+1)+1=X i*C := by
    have hY' : X j=X i*2^(w-u) := by
      change 2^w=2^u*2^(w-u)
      rw [←pow_add,Nat.add_sub_of_le hW.le]
    rw [hY']; dsimp only [C]; nlinarith only [hA]
  have hg : X i<A*(X j+1)+1 := by
    rw [hEq]; simpa using Nat.mul_lt_mul_of_pos_left hC hX.le
  have hn : ¬∃ a, A*(X j+1)+1=2^a := by
    rintro ⟨a,hh⟩
    obtain ⟨q,hq,hqC⟩ := Nat.exists_prime_and_dvd hC.ne'
    have hqa : q∣2^a := by rw [←hh,hEq]; exact hqC.trans (dvd_mul_left C (X i))
    have hq2 := hq.dvd_of_dvd_pow hqa
    exact hodd (((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2) ▸ hqC)
  have hsol : (X (i+1))^4-1∣2^(X (i+1))-1 := by
    apply HaslerPartial.pow_two_divisibility_iff.mpr
    rw [show (2:ℕ)^(i+1)*4=2^(i+1+2) by rw [pow_add 2 (i+1) 2]; rfl]
    apply pow_dvd_pow
    rw [pow_succ 2 i]
    change i+1+2≤u*2
    omega
  refine ⟨hg,by simpa [A] using hswap.1,hswap.2,hn,?_,hsol⟩
  rw [hv,Nat.add_sub_cancel]; exact hpure.1

/-- For every finite modulus there are arbitrarily large nonpowers satisfying the
exact dyadic predecessor condition whose k and order index are congruent to those
of a genuine Hasler solution. The attachment replaces just one Fermat number. -/
theorem indistinguishable (M H : ℕ) (hM : 0<M) :
    ∃ i j k : ℕ, 2≤ i ∧ i<j ∧ H<k ∧ k=(2^(2^i)-1)*(2^(2^j)+1)+1 ∧
      orderOf (2:ZMod (k-1))=2^(j+1) ∧ 2^(j+1)∣k ∧ (¬∃ a : ℕ, k=2^a) ∧
      k≡2^(2^(i+1)) [MOD M] ∧ j+1≡ i+1 [MOD M] ∧
      orderOf (2:ZMod (2^(2^(i+1))-1))=2^(i+1) ∧
      (2^(2^(i+1)))^4-1∣2^(2^(2^(i+1)))-1 := by
  obtain ⟨i,j,hi,hH,hij,hd,he,hX⟩ := indices M H hM
  obtain ⟨hlt,ho,hk,hn,hv,hsol⟩ := swap hi hij hd
  have hxi : i<X i := (i.lt_two_pow_self).trans ((2^i).lt_two_pow_self)
  have hA := Nat.sub_add_cancel (Nat.one_le_pow (2^i) 2 (by decide))
  change X i-1+1=X i at hA
  have hf : (X i-1)*(X i+1)+1=2^(2^(i+1)) := by
    rw [pow_succ 2 i,pow_mul]
    change _=X i^2
    generalize X i-1=z at hA ⊢; rw [←hA]; ring
  exact ⟨i,j,_,hi,hij,hH.trans (hxi.trans hlt),rfl,ho,hk,hn,
    hf ▸ ((hX.symm.add_right 1).mul_left (X i-1)).add_right 1,he.symm.add_right 1,hv,hsol⟩

open private order_test from HaslerOrderInterface

/-- For every prescribed Mersenne modulus, arbitrarily large nonpowers pass both
the exact dyadic predecessor condition and the complete Hasler test on the part
of k^4-1 supported by that modulus. -/
theorem fixed_modulus (L H : ℕ) (hL : 0<L) :
    ∃ k t : ℕ, H<k ∧ 1<k ∧ orderOf (2:ZMod (k-1))=2^t ∧ 2^t∣k ∧
      (¬∃ a : ℕ, k=2^a) ∧ (k^4-1).gcd (2^L-1)∣2^(k.gcd L)-1 := by
  let W := (2:ℕ)^L-1
  have hW : 0<W := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1<(2:ℕ)) hL.ne')
  obtain ⟨i,j,k,_,_,hH,_,ho,hk,hn,hm,_,_,hsol⟩ := indistinguishable (W*L) (H+1) (Nat.mul_pos hW hL)
  let v := (2:ℕ)^(2^(i+1))
  change k≡v [MOD W*L] at hm
  change v^4-1∣2^v-1 at hsol
  let g := (k^4-1).gcd W
  have hgW : g∣W := Nat.gcd_dvd_right _ _
  have hgk : g∣k^4-1 := Nat.gcd_dvd_left _ _
  have hper : (2:ZMod W)^L=1 := orderOf_dvd_iff_pow_eq_one.mp ((order_test W L).mpr (dvd_refl _))
  have hpow : (2:ℕ)^k≡2^v [MOD W] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact pow_eq_pow_of_modEq (hm.of_dvd (dvd_mul_left L W)) hper
  have hvpos : 0<v := pow_pos (by decide) _
  have h4 : k^4-1≡v^4-1 [MOD W] := ((hm.of_dvd (dvd_mul_right W L)).pow 4).sub
    (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ hvpos) Nat.ModEq.rfl
  have hvd := ((h4.dvd_iff hgW).mp hgk).trans hsol
  have h2 := (hpow.sub (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide))
    Nat.ModEq.rfl).dvd_iff hgW
  have h1 := (order_test g k).mpr (h2.mpr hvd)
  have h2L := (order_test g L).mpr hgW
  exact ⟨k,j+1,by omega,by omega,ho,hk,hn,(order_test g (k.gcd L)).mp (Nat.dvd_gcd h1 h2L)⟩

end HaslerFiniteTests
#print axioms HaslerFiniteTests.indistinguishable
#print axioms HaslerFiniteTests.fixed_modulus
