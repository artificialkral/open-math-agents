import HaslerPrimeOrderSieve

namespace HaslerTowerCongruence

/-- Powers of two modulo M eventually have a period strictly smaller than M.
The odd part supplies the period and the dyadic part supplies the threshold. -/
theorem smaller_period {M : ℕ} (hM : 1 < M) :
    ∃ d B : ℕ, 0 < d ∧ d < M ∧
      ∀ a b : ℕ, B ≤ a → B ≤ b → a ≡ b [MOD d] → 2^a ≡ 2^b [MOD M] := by
  obtain ⟨s,m,hm,hfac⟩ := Nat.exists_eq_two_pow_mul_odd hM.ne_zero
  have hc := Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat
  have hd : m.totient < M := by
    rcases eq_or_lt_of_le (show 1 ≤ m from hm.pos) with h|h
    · simpa [←h] using hM
    · exact (Nat.totient_lt m h).trans_le (hfac ▸ Nat.le_mul_of_pos_left m (pow_pos (by decide) _))
  refine ⟨m.totient,s,Nat.totient_pos.mpr hm.pos,hd,?_⟩
  intro a b ha hb he
  rw [hfac,←Nat.modEq_and_modEq_iff_modEq_mul (hc.pow_left s)]
  refine ⟨(Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 ha)).trans
    (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hb)).symm,?_⟩
  have hpow : (2:ZMod m)^m.totient=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hc)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using pow_eq_pow_of_modEq he hpow

/-- Fixed points of the exponential congruence at arbitrarily large indices,
with any prescribed additive shift. -/
theorem fixed_offset (c M H : ℕ) (hM : 0 < M) :
    ∃ i : ℕ, H < i ∧ 2^i ≡ i+c [MOD M] := by
  induction M using Nat.strong_induction_on generalizing H with
  | ind M ih =>
    rcases eq_or_lt_of_le (show 1 ≤ M from hM) with h|h
    · subst M
      exact ⟨H+1,by omega,by simp only [Nat.ModEq,Nat.mod_one]⟩
    obtain ⟨d,B,hd,hlt,hstep⟩ := smaller_period h
    obtain ⟨i,hi,hfix⟩ := ih d hlt (H+B+c+3) hd
    let j := 2^i-c
    have hpow : 2*i ≤ 2^i := by
      have h1 := (i-1).lt_two_pow_self
      have hi' : i-1+1=i := Nat.sub_add_cancel (by omega)
      have h2 : 2^i=2^(i-1)*2 := by conv_lhs => rw [←hi']; rw [pow_succ]
      omega
    have hij : i ≤ j := by dsimp [j];omega
    have heq : j+c=2^i := Nat.sub_add_cancel (by omega)
    have hcon : j ≡ i [MOD d] := Nat.ModEq.add_right_cancel' c (heq ▸ hfix)
    exact ⟨j,by omega,heq ▸ hstep j i (by omega) (by omega) hcon⟩

/-- At arbitrarily large indices s=2^i, the two exponents 2^s-s and s
give the same power of two modulo a prescribed modulus. -/
theorem diagonal_powers (M H A : ℕ) (hM : 1 < M) :
    ∃ i : ℕ, H < i ∧ 4 ≤ i ∧ 2^A ∣ i+1 ∧
      2^(2^(2^i)-2^i) ≡ 2^(2^i) [MOD M] := by
  obtain ⟨d,B,hd,_,hstep⟩ := smaller_period hM
  have periods (D : ℕ) (hD : 0 < D) :
      ∃ f C : ℕ, 0 < f ∧ ∀ a b : ℕ, C ≤ a → C ≤ b → a ≡ b [MOD f] → 2^a ≡ 2^b [MOD D] := by
    rcases eq_or_lt_of_le (show 1 ≤ D from hD) with h|h
    · exact ⟨1,0,by decide,fun _ _ _ _ _ ↦ by simp only [←h,Nat.ModEq,Nat.mod_one]⟩
    obtain ⟨f,C,hf,_,hh⟩ := smaller_period h
    exact ⟨f,C,hf,hh⟩
  obtain ⟨f,C,hf,hstep'⟩ := periods d hd
  obtain ⟨i,hi,hfix⟩ := fixed_offset 1 (f*2^A) (H+B+C+A+4) (Nat.mul_pos hf (by positivity))
  have hfcon := hfix.of_dvd (dvd_mul_right f (2^A))
  have hdivA := (hfix.of_dvd (dvd_mul_left (2^A) f)).symm.trans (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (show A ≤ i by omega)))
  let s := 2^i
  have his : i < s := i.lt_two_pow_self
  have hss : 2*s ≤ 2^s := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i+1 ≤ s)
    rw [pow_succ] at hh
    simpa [s,mul_comm] using hh
  have he := hstep' s (i+1) (by omega) (by omega) hfcon
  change 2^s ≡ 2^(i+1) [MOD d] at he
  rw [pow_succ] at he
  have hds : 2^s-s ≡ s [MOD d] := by
    apply Nat.ModEq.add_right_cancel' s
    rw [Nat.sub_add_cancel (by omega : s ≤ 2^s),←two_mul]
    simpa [s,mul_comm] using he
  exact ⟨i,by omega,by omega,Nat.modEq_zero_iff_dvd.mp hdivA,hstep _ _ (by omega : B ≤ 2^s-s) (by omega : B ≤ s) hds⟩

end HaslerTowerCongruence
#print axioms HaslerTowerCongruence.smaller_period
#print axioms HaslerTowerCongruence.fixed_offset
#print axioms HaslerTowerCongruence.diagonal_powers
