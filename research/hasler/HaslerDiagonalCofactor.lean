import HaslerTowerCongruence
import HaslerTerminalOddFactor

namespace HaslerDiagonalCofactor
open HaslerWholeSuccessor (value)
open private interval_identity from HaslerTerminalOddFactor
open private fermat_factor_residue from HaslerLayerDescent

/-- The complement X+1 gives a specific nonpower with full dyadic
predecessor order. Its odd part is one modulo any prescribed modulus at
arbitrarily large indices, even with a prescribed lower bound on v₂(I+1). -/
theorem construction (M H A : ℕ) (hM : 0 < M) :
    ∃ I k m : ℕ, let X := 2^(2^I)
      H < I ∧ 4 ≤ I ∧ 2^A ∣ I+1 ∧ 1 < m ∧ Odd m ∧ m ≡ 1 [MOD M] ∧
      k=X*m ∧ k.factorization 2=2^I ∧ orderOf (2 : ZMod (k-1))=X ∧
      (¬∃ z : ℕ, k=2^z) ∧ X^4-1 ∣ 2^X-1 ∧ (k-1)*(X+1)=2^X-1 := by
  let L := 2*M
  have hL : 1 < L := by dsimp [L]; omega
  obtain ⟨I,hhi,hI,hAI,hpow⟩ := HaslerTowerCongruence.diagonal_powers L (H+L) A hL
  let s := 2^I
  let X := 2^s
  let T := s-I
  let S := Finset.range T \ Finset.range 1
  let a := T-1
  let P := ∏ j∈S, (X^(2^j)+1)
  let k := value S X
  have his : I < s := I.lt_two_pow_self
  have hTx : I+T=s := by dsimp [T]; omega
  have hI2 : I+2 ≤ s := by
    have hl := (I-1).lt_two_pow_self
    have hh : 2^(I-1)*2=s := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ I)]
    omega
  have ha : a ∈ S := Finset.mem_sdiff.mpr
    ⟨Finset.mem_range.mpr (by dsimp [a,T];omega),
      fun h ↦ by have := Finset.mem_range.mp h; dsimp [a,T] at *;omega⟩
  have hmax : ∀ j∈S,j ≤ a := fun j hj ↦ by
    have := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
    dsimp [a];omega
  have hX : 1 < X := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (pow_ne_zero I (by decide))
  have hP : 0 < P := Finset.prod_pos (fun _ _ ↦ Nat.succ_pos _)
  have hbasepos : 0 < X^(2^a) := pow_pos hX.le _
  have hP1 : 1 < P := lt_of_lt_of_le (by omega : 1 < X^(2^a)+1)
    (Nat.le_of_dvd hP (Finset.dvd_prod_of_mem (fun j : ℕ ↦ X^(2^j)+1) ha))
  have hkval : k=(X-1)*P+1 := rfl
  have hks : X < k := by
    have hlt := Nat.mul_lt_mul_of_pos_left hP1 (by omega : 0 < X-1)
    rw [mul_one] at hlt
    omega
  have hfull : s*2^T=X := by change 2^I*2^T=2^s; rw [←pow_add,hTx]
  have htelescope := interval_identity (X:=X) hX.le (by omega : 1 ≤ T)
  change (X^(2^1)-1)*P=X^(2^T)-1 at htelescope
  have hmx : X^(2^T)=2^X := by change (2^s)^(2^T)=2^X; rw [←pow_mul,hfull]
  rw [hmx] at htelescope
  have hfactor : (X-1)*(X+1)=X^(2^1)-1 := by
    rw [show (2:ℕ)^1=2 by decide]
    apply Nat.eq_sub_of_add_eq
    have hh := Nat.sub_add_cancel hX.le
    generalize X-1=v at hh ⊢
    rw [←hh];ring
  have hC : (k-1)*(X+1)=2^X-1 := by
    rw [hkval,Nat.add_sub_cancel,mul_right_comm,hfactor,htelescope]
  have hPmod : P ≡ 1 [MOD X] := by
    apply Nat.ModEq.prod_one
    intro j _
    apply (Nat.modEq_of_dvd' (Nat.succ_pos _) ?_).symm
    change X ∣ (X^(2^j)+1)-1
    rw [Nat.add_sub_cancel]
    exact dvd_pow_self X (pow_ne_zero j (by decide))
  have hXk : X ∣ k := by
    have h := (hPmod.mul_left (X-1)).add_right 1
    rw [mul_one,Nat.sub_add_cancel hX.le,←hkval] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl X)))
  obtain ⟨m,hk⟩ := hXk
  have hm : 1 < m := by
    by_contra! h
    have hh := Nat.mul_le_mul_left X h
    rw [mul_one,←hk] at hh
    omega
  have hcancel : L.Coprime (X+1) := by
    by_contra hn
    obtain ⟨q,hq,hqL,hqX⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hqbig := (Nat.modEq_iff_dvd' hq.pos).mp (fermat_factor_residue hqX).symm
    have hle := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q-1) hqbig
    have hsmall := Nat.le_of_dvd hL.le hqL
    have hg := (I+1).lt_two_pow_self
    omega
  have hXp : s ≤ X := s.lt_two_pow_self.le
  have hsplit : 2^X=X*2^(X-s) := by change 2^X=2^s*2^(X-s); rw [←pow_add,Nat.add_sub_of_le hXp]
  have heq : (X+1)*m=2^(X-s)+1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < X from hX.le)
    have hh := Nat.sub_add_cancel ((hX.trans hks).le : 1 ≤ k)
    have hh' := Nat.sub_add_cancel (Nat.one_le_pow X 2 (by decide))
    rw [←hC,hsplit] at hh'
    generalize k-1=v at hh hh'
    rw [hk] at hh
    nlinarith only [hh',congrArg (fun z : ℕ ↦ z*(X+1)) hh]
  have hcon : m ≡ 1 [MOD L] := by
    apply Nat.ModEq.cancel_left_of_coprime hcancel
    rw [mul_one,heq]
    exact hpow.add_right 1
  have ho : Odd m := (Nat.odd_iff.mpr (hcon.of_dvd (dvd_mul_right 2 M)))
  have hval : k.factorization 2=s := by
    rw [hk,Nat.factorization_mul hX.ne_zero hm.ne_zero,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat,add_zero,Nat.factorization_pow_self Nat.prime_two]
  have hord := HaslerFermatSubsetPeriod.predecessor S (by positivity : 0 < 2^I) ha hmax
  have hper : 2*(s*2^a)=X := by
    have haT : a+1=T := by dsimp [a];omega
    calc
      _ = 2^(I+(a+1)) := by dsimp [s];rw [pow_add,pow_succ];ring
      _ = X := by rw [haT,hTx]
  have hnp : ¬∃ z : ℕ, k=2^z := by
    rintro ⟨z,hz⟩
    rw [hz,Nat.factorization_pow_self Nat.prime_two] at hval
    exact hks.ne (by rw [hz,hval])
  have hsol : X^4-1 ∣ 2^X-1 := by
    apply HaslerPartial.pow_two_divisibility_iff.mpr
    change 2^I*4 ∣ 2^s
    rw [show 2^I*4=2^(I+2) by rw [pow_add];rfl]
    exact pow_dvd_pow 2 hI2
  exact ⟨I,k,m,by omega,hI,hAI,hm,ho,hcon.of_dvd (dvd_mul_left M 2),hk,hval,hord.trans hper,hnp,hsol,hC⟩

end HaslerDiagonalCofactor
#print axioms HaslerDiagonalCofactor.construction
