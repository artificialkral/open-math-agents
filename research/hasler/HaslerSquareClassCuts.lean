import HaslerFourSquareClasses
import HaslerPellGap

namespace HaslerSquareClassCuts
open private partner from HaslerFourSquareClasses

private theorem unique_level {a b m n : ℕ} (hm : Odd m) (hn : Odd n)
    (he : 2^a*m=2^b*n) : a=b := by
  have obstruction {i j u v : ℕ} (hu : Odd u) (hlt : i<j) (h : 2^i*u=2^j*v) : False := by
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hlt
    have hfac : 2^j=2^i*(2*2^c) := by rw [hc,pow_add,pow_succ]; ring
    rw [hfac,Nat.mul_assoc] at h
    have hh := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) h
    exact hu.not_two_dvd_nat ⟨2^c*v,by rw [hh]; ring⟩
  rcases lt_trichotomy a b with h|h|h
  · exact (obstruction hm h he).elim
  · exact h
  · exact (obstruction hn h he.symm).elim

/-- Every cut by an even-exponent Mersenne number is covered.
Square equivalence to either residual product determines the cut
exponent exactly and enforces a lower bound on the odd part of k. -/
theorem cuts {k a m b T U : ℕ} (ha : 0<a) (hb : 0<b) (hm : 1<m) (ho : Odd m)
    (hk : k=2^a*m) (hT : 0<T) (hU : 0<U)
    (hcut : (k^4-1)*T=(2^(2*b)-1)*U) :
    (IsSquare (U*T) → b=2*a ∧ 2*(2^a)^2<m) ∧
    (IsSquare (U*((k^2+1)*T)) → b=a ∧ 4*(2^a)^2≤m+3) ∧
    (IsSquare ((k^2+1)*((2^b)^2+1)) → b=a ∧ 4*(2^a)^2+3≤m) := by
  let X := (2:ℕ)^a
  have hX : 1<X := one_lt_pow₀ (by decide) ha.ne'
  have hk1 : 1<k := by rw [hk]; exact one_lt_mul_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) hm
  have hke : Even k := even_iff_two_dvd.mpr (hk ▸ (dvd_pow_self 2 ha.ne').trans (dvd_mul_right _ m))
  have hsq : k^2=2^(2*a)*m^2 := by rw [hk,mul_pow,←pow_mul,mul_comm a 2]
  have hAB : (k^2-1)*(k^2+1)=k^4-1 := by
    symm; apply Nat.sub_eq_of_eq_add
    have h := Nat.sub_add_cancel (Nat.one_le_pow 2 k hk1.le)
    generalize k^2-1=w at h ⊢; rw [show k^4=(k^2)^2 by ring,←h]; ring
  have hB : 0<k^2+1 := Nat.succ_pos _
  have hcut' : (k^4-1)*T=U*(2^(2*b)-1) := hcut.trans (mul_comm _ _)
  have hcut'' : (k^2-1)*((k^2+1)*T)=U*(2^(2*b)-1) := by rw [←mul_assoc,hAB,hcut']
  have hne : k≠X := by
    have hlt := Nat.mul_lt_mul_of_pos_left hm (by omega : 0<X)
    change k=X*m at hk; omega
  refine ⟨?_,?_,?_⟩
  · intro hs
    have hh := partner hT hU hcut' hs
    rw [show k^4=(k^2)^2 by ring] at hh
    obtain ⟨⟨w,hw,he⟩,hg⟩ := HaslerDyadicSquareClass.even_gap (one_lt_pow₀ hk1 (by decide)) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hke).trans (dvd_pow_self k (by decide : 2≠0)))) hb hh
    have hb' := unique_level hw (ho.pow (n:=2)) (he.symm.trans hsq)
    refine ⟨hb',?_⟩
    have hpow : 2^b=X^2 := by rw [hb',mul_comm 2 a,pow_mul]
    rw [hpow] at hg
    change k=X*m at hk
    have hlarge : X^2<k^2 := Nat.pow_lt_pow_left (by rw [hk]; simpa using Nat.mul_lt_mul_of_pos_left hm (by omega : 0<X)) (by decide)
    have hstep := hg.resolve_left (ne_of_gt hlarge)
    have hsize : 4*(X^2)^2≤m^2+3 := by
      apply Nat.le_of_mul_le_mul_left (c:=X^2) _ (pow_pos (by omega) _)
      rw [hk,mul_pow] at hstep
      nlinarith only [hstep]
    change 2*X^2<m
    by_contra! hn
    have hodd : m≠2*X^2 := fun hh => ho.not_two_dvd_nat ⟨X^2,hh⟩
    have hm' : m+1≤2*X^2 := by omega
    have := Nat.pow_le_pow_left hm' 2
    nlinarith only [this,hsize,hm]
  · intro hs
    have hh := partner (Nat.mul_pos hB hT) hU hcut'' hs
    obtain ⟨⟨w,hw,he⟩,hg⟩ := HaslerDyadicSquareClass.even_gap hk1 hke hb hh
    have hb' := unique_level hw ho (he.symm.trans hk)
    refine ⟨hb',?_⟩
    rw [hb'] at hg
    have hh' := hg.resolve_left hne
    change 4*X^3≤k+3*X at hh'
    change k=X*m at hk
    change 4*X^2≤m+3
    apply Nat.le_of_mul_le_mul_left (c:=X) _ (by omega)
    rw [hk] at hh'
    nlinarith only [hh']
  · intro hs
    obtain ⟨w,hw,he⟩ := HaslerNegativePell.orientation (by omega : 0<k) hs
    have hb' := unique_level hw ho (he.symm.trans hk)
    refine ⟨hb',?_⟩
    have h := HaslerPellGap.plus (by omega : 0<k) hs
    rw [hb'] at h
    exact Nat.le_of_mul_le_mul_left (hk ▸ h.resolve_left hne) (by positivity)

/-- Both cubic endpoints really occur if only the one square-class
test is retained. These witnesses do not assert Hasler divisibility. -/
theorem sharp {X : ℕ} (hX : 1<X) :
    IsSquare (((4*X^3-3*X)^2-1)*(X^2-1)) ∧
      IsSquare (((4*X^3+3*X)^2+1)*(X^2+1)) := by
  have hp : 1≤X^2 := Nat.one_le_pow _ _ hX.le
  have hh : 3*X < 4*X^3 := by
    have hl := Nat.mul_le_mul_left X hp
    nlinarith only [hl,hX]
  have hw : 1≤(4*X^3-3*X)^2 := Nat.one_le_pow _ _ (by omega)
  have hu : 1≤4*X^2 := by omega
  constructor
  · refine ⟨(4*X^2-1)*(X^2-1),?_⟩
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub hp,Nat.cast_sub hh.le,Nat.cast_sub hw,Nat.cast_sub hu]
    ring
  · exact ⟨(4*X^2+1)*(X^2+1),by ring⟩

end HaslerSquareClassCuts
#print axioms HaslerSquareClassCuts.cuts
#print axioms HaslerSquareClassCuts.sharp