import HaslerInternalTop
import HaslerMergedLadder

namespace HaslerInternalFrontier

open private top_order from HaslerInternalTop
open private modEq_one_of_prime_divisors from HaslerQuadraticGap

/-- If a proposed collection of successors fits in the lower half-period,
the portion of k-1 in the top layer divides a small linear function of
the unused lower quotient. The residue of this new quotient yields the bound. -/
private theorem lower_bound {k D M N w : ℕ} (hM : 0<M) (hN : 0<N)
    (hw : 0<w) (hFodd : ¬2 ∣ M+2) (hD : D ∣ M+1)
    (hDcap : ∀ A : ℕ, A ∣ M+2 → A ≡ 1 [MOD D])
    (hN1 : N ≡ 1 [MOD D]) (hN2 : N ≡ 2*w [MOD k-1])
    (hprod : (k-1)*N ∣ M*(M+2)) (hlow : N ∣ M) :
    (D+1-w)*(k-1)*N^2 ≤ M*(w*M+N) := by
  obtain ⟨y,hy⟩ := hlow
  have hypos : 0<y := by
    by_contra! hh
    exact hM.ne' (by simpa [show y=0 by omega] using hy)
  have hka : k-1 ∣ y*(M+2) := by
    apply (Nat.mul_dvd_mul_iff_left hN).mp
    convert hprod using 1
    · ring
    · rw [hy]; ring
  obtain ⟨g,A,hg,hA,hga⟩ := dvd_mul.mp hka
  have hgle := Nat.le_of_dvd hypos hg
  have hAk : A ∣ k-1 := hga ▸ dvd_mul_left _ _
  have hAc : A.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => hFodd (h.trans hA))).symm
  have hred : M+2 ≡ 2*(w*y+1) [MOD A] := by
    calc
      M+2 = N*y+2 := by rw [hy]
      _ ≡ (2*w)*y+2 [MOD A] := ((hN2.of_dvd hAk).mul_right y).add_right 2
      _ = _ := by ring
  have hdiv : A ∣ w*y+1 := hAc.dvd_mul_left.mp (Nat.modEq_zero_iff_dvd.mp
    (hred.symm.trans (Nat.modEq_zero_iff_dvd.mpr hA)))
  obtain ⟨b,hb⟩ := hdiv
  have hbpos : 0<b := by by_contra! hh; simp [show b=0 by omega] at hb
  have hym : M ≡ y [MOD D] := by simpa [hy] using hN1.mul_right y
  have hsy := ((hym.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hD)).mul_left w
  have hbb : w*y+1 ≡ b [MOD D] := by simpa only [hb,one_mul] using (hDcap A hA).mul_right b
  have hadd : b+(w-1) ≡ 0 [MOD D] := by
    calc
      _ ≡ w*y+1+(w-1) [MOD D] := hbb.symm.add_right _
      _ = w*(y+1) := by rw [mul_add,mul_one]; omega
      _ ≡ 0 [MOD D] := by simpa using hsy
  have hle := Nat.le_of_dvd (by omega : 0<b+(w-1)) (Nat.modEq_zero_iff_dvd.mp hadd)
  have hab := Nat.mul_le_mul_left A (by omega : D+1-w ≤ b)
  rw [← hb] at hab
  have hkg : (D+1-w)*(k-1) ≤ y*(w*y+1) := by
    rw [hga]
    calc
      _ = g*(A*(D+1-w)) := by ring
      _ ≤ _ := Nat.mul_le_mul hgle hab
  calc
    _ ≤ (y*(w*y+1))*N^2 := Nat.mul_le_mul_right _ hkg
    _ = _ := by rw [hy]; ring

private def half (t : ℕ) := (2:ℕ)^(2^(t+1))-1

private theorem upper {k t N w : ℕ} (hN : 0<N) (hw : 0<w)
    (hN1 : N ≡ 1 [MOD 2^(t+2)]) (hN2 : N ≡ 2*w [MOD k-1])
    (hprod : (k-1)*N ∣ 2^(2^(t+2))-1) :
    (2^(t+2)+1-w)*(k-1)*N^2 ≤ half t*(w*half t+N) ∨
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ orderOf (2:ZMod q)=2^(t+2) := by
  let M := half t
  let Y := (2:ℕ)^(2^t)
  have hX : 0<Y := by dsimp [Y]; positivity
  have hsub := Nat.sub_add_cancel (Nat.one_le_pow (2^(t+1)) 2 (by decide))
  have heq : M+1=Y^2 := by
    change 2^(2^(t+1))-1+1=_
    rw [hsub,pow_succ 2 t,pow_mul]
  have hF : M+2=Y^2+1 := by omega
  have he : 2^(2^(t+2))-1=M*(M+2) := by
    rw [show t+2=t+1+1 by omega,pow_succ 2 (t+1),pow_mul,←hsub]
    change (M+1)^2-1=M*(M+2)
    apply Nat.sub_eq_of_eq_add
    ring
  rw [he] at hprod
  by_cases hlow : N ∣ M
  · left
    have hD : 2^(t+2) ∣ M+1 := by
      rw [heq]
      change 2^(t+2) ∣ (2^(2^t))^2
      rw [←pow_mul,←pow_succ]
      exact pow_dvd_pow _ (Nat.lt_two_pow_self (n:=t+1))
    have hodd : ¬2 ∣ M+2 := by
      have h2 := (dvd_pow_self 2 (pow_ne_zero t (by decide : (2:ℕ)≠0))).trans
        (dvd_pow_self Y (by decide : 2≠0))
      rw [hF]; omega
    have hcap (A : ℕ) (hA : A ∣ M+2) : A ≡ 1 [MOD 2^(t+2)] := by
      have hApos := Nat.pos_of_dvd_of_pos hA (by omega : 0<M+2)
      apply modEq_one_of_prime_divisors hApos.ne'
      intro p hp hpA
      have hd := top_order hp (hF ▸ hpA.trans hA)
      let : Fact p.Prime := ⟨hp⟩
      have htwo : (2:ZMod p)≠0 := by
        intro hz
        have hh := pow_orderOf_eq_one (2:ZMod p)
        rw [hd,hz,zero_pow (by positivity : (2:ℕ)^(t+2)≠0)] at hh
        exact zero_ne_one hh
      exact (Nat.modEq_of_dvd' hp.pos (hd ▸ ZMod.orderOf_dvd_card_sub_one htwo)).symm
    have hMpos : 0<M := by
      have hy : 1<Y := one_lt_pow₀ (by decide) (pow_ne_zero _ (by decide : (2:ℕ)≠0))
      nlinarith only [heq,hy]
    exact lower_bound hMpos hN hw hodd hD hcap hN1 hN2 hprod hlow
  · right
    have hfull := (dvd_mul_left N (k-1)).trans hprod
    have hnc : ¬ N.Coprime (M+2) := fun hc => hlow (hc.dvd_mul_right.mp hfull)
    obtain ⟨q,hq,hqN,hqF⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    exact ⟨q,hq,hqN,top_order hq (hF ▸ hqF)⟩

/-- In the internal branch either the quadratic successor reaches the very
top Fermat layer or it obeys a fifth-degree size obstruction. -/
theorem quadratic {k t : ℕ} (hk : 1<k) (hD : 2^(t+2) ∣ k)
    (h : k^4-1 ∣ 2^(2^(t+2))-1) :
    let D := (2:ℕ)^(t+2)
    let M := (2:ℕ)^(2^(t+1))-1
    D*(k-1)*(k^2+1)^2 ≤ M*(M+(k^2+1)) ∨
    ∃ q : ℕ, q.Prime ∧ q ∣ k^2+1 ∧ orderOf (2:ZMod q)=D := by
  have hc : k^4-1=(k-1)*((k+1)*(k^2+1)) := by
    have hsub := Nat.sub_add_cancel hk.le
    apply Nat.sub_eq_of_eq_add
    generalize k-1=b at *
    rw [←hsub]; ring
  have hdz := Nat.modEq_zero_iff_dvd.mpr hD
  have hdm : k^2+1 ≡ 1 [MOD 2^(t+2)] := by simpa using (hdz.pow 2).add_right 1
  have hkm : k^2+1 ≡ 2*1 [MOD k-1] := by
    have hh := (Nat.modEq_of_dvd' hk.le (dvd_refl (k-1))).symm
    simpa using (hh.pow 2).add_right 1
  have hf : (k-1)*(k^2+1) ∣ 2^(2^(t+2))-1 :=
    (Nat.mul_dvd_mul_left (k-1) (dvd_mul_left _ _)).trans (hc ▸ h)
  simpa [half] using upper (show 0<k^2+1 by positivity) (show 0<1 by decide) hdm hkm hf

/-- If neither successor supplies a prime of maximal order, the product
of both successors satisfies the stronger seventh-degree obstruction. -/
theorem combined {k t : ℕ} (hk : 1<k) (hD : 2^(t+2) ∣ k)
    (h : k^4-1 ∣ 2^(2^(t+2))-1) :
    let D := (2:ℕ)^(t+2)
    let M := (2:ℕ)^(2^(t+1))-1
    let N := (k+1)*(k^2+1)
    (D-1)*(k-1)*N^2 ≤ M*(2*M+N) ∨
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ orderOf (2:ZMod q)=D := by
  have hc : k^4-1=(k-1)*((k+1)*(k^2+1)) := by
    have hsub := Nat.sub_add_cancel hk.le
    apply Nat.sub_eq_of_eq_add
    generalize k-1=b at *
    rw [←hsub]; ring
  have hdz := Nat.modEq_zero_iff_dvd.mpr hD
  have hd1 : k+1 ≡ 1 [MOD 2^(t+2)] := by simpa using hdz.add_right 1
  have hd2 : k^2+1 ≡ 1 [MOD 2^(t+2)] := by simpa using (hdz.pow 2).add_right 1
  have hh := (Nat.modEq_of_dvd' hk.le (dvd_refl (k-1))).symm
  have hs1 : k+1 ≡ 2 [MOD k-1] := by simpa using hh.add_right 1
  have hs2 : k^2+1 ≡ 2 [MOD k-1] := by simpa using (hh.pow 2).add_right 1
  have hdN : (k+1)*(k^2+1) ≡ 1 [MOD 2^(t+2)] := by simpa using hd1.mul hd2
  have := upper (by positivity : 0<(k+1)*(k^2+1)) (by decide : 0<2) hdN (hs1.mul hs2) (hc ▸ h)
  simpa [half] using this

/-- In the lower-period branch the normalized quadratic quotient obeys
an exact divisibility, including its full inherited dyadic factor. -/
theorem quadratic_quotient {k M y : ℕ} (hk : 1<k) (h2 : 2 ∣ k)
    (hprod : k^4-1 ∣ M*(M+2)) (hM : M=(k^2+1)*y) :
    (k^2).gcd (M+1)*(k^2-1) ∣ y*(y+1) := by
  let s := k^2
  have hs : 1<s := one_lt_pow₀ hk (by decide)
  have hs1 := Nat.sub_add_cancel hs.le
  have he : k^4-1=(s-1)*(s+1) := by
    rw [show k^4=s^2 by dsimp [s]; ring]
    apply Nat.sub_eq_of_eq_add
    generalize s-1=b at hs1 ⊢
    rw [←hs1]; ring
  have hdiv : s-1 ∣ y*(M+2) := by
    apply (Nat.mul_dvd_mul_iff_left (show 0<s+1 by omega)).mp
    rw [mul_comm (s+1) (s-1),←he,←Nat.mul_assoc]
    change k^4-1 ∣ (k^2+1)*y*(M+2)
    rwa [←hM]
  have hsm := (Nat.modEq_of_dvd' hs.le (dvd_refl (s-1))).symm
  have hred : y*(M+2) ≡ 2*(y*(y+1)) [MOD s-1] := by
    calc
      _ = y*((s+1)*y+2) := by rw [hM]
      _ ≡ y*((1+1)*y+2) [MOD s-1] :=
        ((((hsm.add_right 1).mul_right y).add_right 2).mul_left y)
      _ = _ := by ring
  have h2s : 2 ∣ s := h2.trans (dvd_pow_self k (by decide : 2 ≠ 0))
  have hcop : (s-1).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro hd
    exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_iff_right hd).mpr (hs1 ▸ h2s)))).symm
  have hV := hcop.dvd_mul_left.mp (Nat.modEq_zero_iff_dvd.mp
    (hred.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)))
  let T := s.gcd (M+1)
  have hTs : T ∣ s := Nat.gcd_dvd_left ..
  have hTM : T ∣ M+1 := Nat.gcd_dvd_right ..
  have hym : M ≡ y [MOD T] := by
    change M=(s+1)*y at hM
    simpa only [hM,zero_add,one_mul] using ((Nat.modEq_zero_iff_dvd.mpr hTs).add_right 1).mul_right y
  have hTy := Nat.modEq_zero_iff_dvd.mp ((hym.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hTM))
  have hc : T.Coprime (s-1) := by
    by_contra hn
    obtain ⟨q,hq,hqT,hqV⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hqV).mpr (show q ∣ s-1+1 by rw [hs1]; exact hqT.trans hTs))
  exact hc.mul_dvd_of_dvd_of_dvd (hTy.trans (dvd_mul_left _ _)) hV

/-- A quadratic successor either contributes a prime of full order or
satisfies this degree-six bound. The multiplier is the full common
two-power in k² and the power of two preceding the highest Fermat layer. -/
theorem quadratic_sharp {k t : ℕ} (hk : 1<k) (hD : 2^(t+2) ∣ k)
    (h : k^4-1 ∣ 2^(2^(t+2))-1) :
    let D := (2:ℕ)^(t+2)
    let M := (2:ℕ)^(2^(t+1))-1
    (k^2).gcd (M+1)*(k^2-1)*(k^2+1)^2 ≤ M*(M+(k^2+1)) ∨
    ∃ q : ℕ, q.Prime ∧ q ∣ k^2+1 ∧ orderOf (2:ZMod q)=D := by
  let M := half t
  let Y := (2:ℕ)^(2^t)
  have hsub := Nat.sub_add_cancel (Nat.one_le_pow (2^(t+1)) 2 (by decide))
  have hF : M+2=Y^2+1 := by
    have hY : M+1=Y^2 := by
      change 2^(2^(t+1))-1+1=_
      rw [hsub,pow_succ 2 t,pow_mul]
    omega
  have he : 2^(2^(t+2))-1=M*(M+2) := by
    rw [show t+2=t+1+1 by omega,pow_succ 2 (t+1),pow_mul,←hsub]
    change (M+1)^2-1=M*(M+2)
    apply Nat.sub_eq_of_eq_add
    ring
  rw [he] at h
  have hN : k^2+1 ∣ k^4-1 := by
    have hs := Nat.sub_add_cancel (Nat.one_le_pow 2 k hk.le)
    refine ⟨k^2-1,?_⟩
    rw [show k^4=(k^2)^2 by ring]
    apply Nat.sub_eq_of_eq_add
    generalize k^2-1=b at hs ⊢
    rw [←hs]; ring
  by_cases hl : k^2+1 ∣ M
  · left
    obtain ⟨y,hy⟩ := hl
    have h2 := (dvd_pow_self 2 (by omega : t+2 ≠ 0)).trans hD
    have hd := quadratic_quotient hk h2 h hy
    have hmp : 0<M := by
      dsimp [M,half]
      have hp := one_lt_pow₀ (by decide : 1<(2:ℕ)) (pow_ne_zero (t+1) (by decide : (2:ℕ)≠0))
      omega
    have hbase := Nat.le_of_dvd (by by_contra! hz; simp_all : 0<y*(y+1)) hd
    change (k^2).gcd (M+1)*(k^2-1)*(k^2+1)^2 ≤ M*(M+(k^2+1))
    exact (Nat.mul_le_mul_right ((k^2+1)^2) hbase).trans_eq (by rw [hy]; ring)
  · right
    have hnc : ¬(k^2+1).Coprime (M+2) := fun hc => hl (hc.dvd_mul_right.mp (hN.trans h))
    obtain ⟨q,hq,hqN,hqF⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    exact ⟨q,hq,hqN,top_order hq (hF ▸ hqF)⟩

#print axioms quadratic_quotient
#print axioms quadratic_sharp
#print axioms quadratic
#print axioms combined
end HaslerInternalFrontier