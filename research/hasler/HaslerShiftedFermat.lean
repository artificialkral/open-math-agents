import HaslerAurifeuillean
import HaslerAurifeuilleIndex

namespace HaslerShiftedFermat

/-- An obstruction for every complement 2^v+1 in this family, even
when v differs from the logarithm t of the predecessor period. The
factorization u+1 = e(2h+1) uniquely specifies its dyadic part e. -/
theorem excluded {k t v u e j h : ℕ} (hk : 1 < k) (ht : 0 < t)
    (he : e=2^j) (he4 : 4 ≤ e) (hu : u+1=e*(2*h+1)) (htdiv : 2*e ∣ t)
    (hv : v=2^u) (hC : 2^(2^t)-1 = (k-1)*(2^v+1)) :
    ¬orderOf (2 : ZMod (k^2+1)) ∣ k := by
  have hj : 2 ≤ j := by by_contra! hh; interval_cases j <;> omega
  have hed : 4 ∣ e := he ▸ pow_dvd_pow 2 hj
  have hu4d := hed.trans (hu ▸ dvd_mul_right e (2*h+1))
  have hu4 : u%4=3 := by omega
  obtain ⟨E,b,L,_,hb4,hbpos,_,hL,hEv,hvL,hper,i,m,hEi,hm,hEm⟩ :=
    HaslerAurifeuilleIndex.select_parameters (by omega : 3 ≤ u) hu4
  have hval (l n : ℕ) (ho : Odd n) : (2^l*n).factorization 2 = l := by
    rw [Nat.factorization_mul (by positivity) ho.pos.ne',Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat,Nat.add_zero]
  have hij : i=j := by
    calc
      i = (u+1).factorization 2 := by rw [hEm,hEi,hval i m hm]
      _ = j := by rw [hu,he,hval j (2*h+1) ⟨h,rfl⟩]
  have hEe : E=e := hEi.trans (hij ▸ he.symm)
  rw [hEe] at hper hEv
  have htv := Nat.le_of_dvd ht htdiv
  have h2D : 2*e ∣ (2:ℕ)^t := by
    rw [he,←pow_succ']
    have hjt := Nat.lt_two_pow_self (n := j)
    exact pow_dvd_pow _ (by omega)
  have hl2 : (2:ℕ).Coprime L := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hD := hper t htdiv
  have hA := hv ▸ hper (2^u) hEv
  have hDD := hper (2^t) h2D
  have hLpre : L ∣ k-1 := by
    have hLfull := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp hDD.symm
    rw [hC] at hLfull
    have htwo : 2^v+1 ≡ 2 [MOD L] := hA.add_right 1
    have hprod := (htwo.mul_left (k-1)).symm.trans (Nat.modEq_zero_iff_dvd.mpr hLfull)
    exact hl2.symm.dvd_mul_right.mp (Nat.modEq_zero_iff_dvd.mp hprod)
  have hkc : k.Coprime L := ((Nat.modEq_of_dvd' hk.le hLpre).symm.gcd_eq).trans (Nat.gcd_one_left L)
  have hD4 : 4 ∣ (2:ℕ)^t := pow_dvd_pow _ (by omega : 2 ≤ t)
  have hDL : 2^t+2*b ≡ 0 [MOD L] :=
    (hD.add_right (2*b)).trans (Nat.modEq_zero_iff_dvd.mpr (by rw [add_comm,←hL]))
  exact HaslerAurifeuillean.obstruction_at_period hk hbpos hb4 hL (hv ▸ hvL)
    ((Nat.modEq_and_modEq_iff_modEq_mul (hl2.pow_left 2)).mp
      ⟨Nat.modEq_zero_iff_dvd.mpr (dvd_add hD4 (hb4.trans (dvd_mul_left _ _))),hDL⟩) hkc hC

end HaslerShiftedFermat
#print axioms HaslerShiftedFermat.excluded
