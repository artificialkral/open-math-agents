import HaslerOrderInterface

namespace HaslerAurifeuilleIndex

/-- Extract the index data and a reusable period for the Fermat divisor. -/
theorem select_parameters {u : ℕ} (hu : 3 ≤ u) (hu4 : u%4=3) :
    ∃ e b L : ℕ, 4 ≤ e ∧ 4 ∣ b ∧ 0 < b ∧ 2*b=2^e ∧ L=2*b+1 ∧
      2*e ∣ 2^u ∧ 2^u ≡ b [MOD 4*L] ∧
      (∀ n : ℕ, 2*e ∣ n → (2:ℕ)^n ≡ 1 [MOD L]) ∧
      (∃ j m : ℕ, e=2^j ∧ Odd m ∧ u+1=e*m) := by
  obtain ⟨j,m,hm,hjm⟩ := Nat.exists_eq_two_pow_mul_odd (n := (u+1)/4) (by omega)
  obtain ⟨v,hv⟩ := hm
  let e := 2^(j+2)
  let b := 2^(e-1)
  let L := 2^e+1
  have he : e = 4*2^j := by dsimp [e]; rw [pow_add]; ring
  have hepos : 0 < 2^j := by positivity
  have he4 : 4 ≤ e := by omega
  have heu : u+1 = e*m := by rw [he,mul_assoc,← hjm]; omega
  have hem : e ≤ u+1 := heu ▸ Nat.le_mul_of_pos_right e (by omega)
  have hstep : j+3 ≤ u := by have := j.lt_two_pow_self; omega
  have hb4 : 4 ∣ b := pow_dvd_pow 2 (by omega : 2 ≤ e-1)
  have h2b : 2*b = 2^e := by
    dsimp [b]; rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ e)]
  have hL : L=2*b+1 := by dsimp [L]; rw [h2b]
  have hdt : 2*e ∣ 2^u := by
    rw [show 2*e = 2^(j+3) by change 2*2^(j+2)=2^((j+2)+1); exact (pow_succ' 2 (j+2)).symm]
    exact pow_dvd_pow 2 hstep
  have hperiod : (2:ℕ)^(2*e) ≡ 1 [MOD L] := by
    apply (Nat.modEq_of_dvd' (Nat.one_le_pow _ _ (by decide)) ?_).symm
    rw [mul_comm 2 e,pow_mul]
    change 2^e+1 ∣ (2^e)^2-1
    refine ⟨2^e-1,Nat.sub_eq_of_eq_add ?_⟩
    have hpos : 1 ≤ (2:ℕ)^e := Nat.one_le_pow _ _ (by decide)
    generalize (2:ℕ)^e = x at *
    obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]; ring
  have hperiod' {n : ℕ} (hn : 2*e ∣ n) : (2:ℕ)^n ≡ 1 [MOD L] := by
    obtain ⟨c,rfl⟩ := hn; rw [pow_mul]; simpa only [one_pow] using hperiod.pow c
  have htL : 2^u ≡ b [MOD L] := by
    have hu' : u=(2*e)*v+(e-1) := by
      rw [hv,mul_add,mul_one] at heu
      have hmul : e*(2*v)=(2*e)*v := by ring
      omega
    rw [hu',pow_add]
    simpa only [one_mul] using (hperiod' (dvd_mul_right (2*e) v)).mul_right b
  have hc : (4:ℕ).Coprime L :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2∣L)).pow_left 2
  have ht4 : 4∣2^u := pow_dvd_pow 2 (by omega : 2 ≤ u)
  refine ⟨e,b,L,he4,hb4,by dsimp [b]; positivity,h2b,hL,hdt,
    (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨?_,htL⟩,fun _ hn => hperiod' hn,
    j+2,m,rfl,⟨v,hv⟩,heu⟩
  exact (Nat.modEq_zero_iff_dvd.mpr ht4).trans (Nat.modEq_zero_iff_dvd.mpr hb4).symm

/-- The two modular index conditions and the Mersenne divisibility. -/
theorem select_index {u t D k : ℕ} (hu : 3 ≤ u) (hu4 : u%4=3)
    (ht : t=2^u) (hD : D=2^t) (hk : D ∣ k) :
    ∃ b L : ℕ, 4 ∣ b ∧ 0 < b ∧ L=2*b+1 ∧
      t ≡ b [MOD 4*L] ∧ D+2*b ≡ 0 [MOD 4*L] ∧ L ∣ 2^k-1 := by
  obtain ⟨e,b,L,_,hb4,hb,_,hL,hdt,htL,hper,_⟩ := select_parameters hu hu4
  rw [← ht] at hdt htL
  have htk : t ∣ D := by
    rw [hD]; conv_lhs => rw [ht]
    exact pow_dvd_pow 2 (ht ▸ u.lt_two_pow_self.le)
  have hDL : D+2*b ≡ 0 [MOD L] := by
    have h1 : D ≡ 1 [MOD L] := hD ▸ hper t hdt
    exact (h1.add_right (2*b)).trans (Nat.modEq_zero_iff_dvd.mpr
      (by rw [add_comm,← hL] : L ∣ 1+2*b))
  have hc : (4:ℕ).Coprime L :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2∣L)).pow_left 2
  have ht4 : 4∣t := ht ▸ pow_dvd_pow 2 (by omega : 2 ≤ u)
  refine ⟨b,L,hb4,hb,hL,
    htL,
    (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨?_,hDL⟩,?_⟩
  · exact Nat.modEq_zero_iff_dvd.mpr (dvd_add (ht4.trans htk) (hb4.trans (dvd_mul_left _ _)))
  · exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp (hper k (hdt.trans (htk.trans hk))).symm

end HaslerAurifeuilleIndex
#print axioms HaslerAurifeuilleIndex.select_parameters
#print axioms HaslerAurifeuilleIndex.select_index
