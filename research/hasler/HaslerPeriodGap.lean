import HaslerJointPeriod

namespace HaslerPeriodGap

open private split_square order_test from HaslerOrderInterface

private theorem common_dvd {k P : ℕ} (hk : 1 < k) (h2 : 2 ∣ k)
    (h₁ : orderOf (2 : ZMod (k-1)) ∣ P) (h₂ : orderOf (2 : ZMod (k+1)) ∣ P)
    (h₃ : orderOf (2 : ZMod (k^2+1)) ∣ P) : k^4-1 ∣ 2^P-1 := by
  rw [show k^4 = (k^2)^2 by ring,
    split_square (Nat.one_le_pow 2 k hk.le) (h2.trans (dvd_pow_self k (by decide : 2 ≠ 0))),
    split_square hk.le h2]
  exact ⟨⟨(order_test _ _).mp h₁,(order_test _ _).mp h₂⟩,(order_test _ _).mp h₃⟩

private theorem odd_fourth {m : ℕ} (ho : Odd m) : m^4 ≡ 1 [MOD 16] := by
  have h := (Nat.mod_modEq m 16).pow 4
  have hs := Nat.odd_iff.mp ho
  have hr := Nat.mod_mod_of_dvd m (by decide : 2 ∣ 16)
  have hb := Nat.mod_lt m (by decide : 0 < 16)
  apply h.symm.trans
  generalize m%16 = x at hr hb ⊢
  interval_cases x <;> first | decide | omega

/-- The Euclidean quotient in the joint-period gap has two forced residues.
This yields a uniform factor of 15 at any common period divisible by four. -/
theorem quotient {k a m P : ℕ} (ha : 0 < a) (hm : 1 < m) (ho : Odd m)
    (he : k = 2^a*m) (hP : 0 < P) (hfour : 4 ∣ P)
    (h₁ : orderOf (2 : ZMod (k-1)) ∣ P) (h₂ : orderOf (2 : ZMod (k+1)) ∣ P)
    (h₃ : orderOf (2 : ZMod (k^2+1)) ∣ P) :
    let r := P%(4*a)
    let b := P/(4*a)
    ∃ Q : ℕ, (m^4)^b = (k^4-1)*Q+2^r ∧ 15 ≤ Q ∧
      Q+1 ≡ 2^r [MOD 16] ∧ Q ≡ 2^r [MOD m^4] := by
  let r := P%(4*a)
  let b := P/(4*a)
  let n := k^4-1
  have hk : 1 < k := he ▸ one_lt_mul_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) hm
  have htwo : 2 ∣ k := he ▸ (dvd_pow_self 2 ha.ne').trans (dvd_mul_right _ _)
  have hk4 : 1 < k^4 := one_lt_pow₀ hk (by decide)
  have hN := common_dvd hk htwo h₁ h₂ h₃
  have hgap := HaslerJointPeriod.bound ha hm ho he hP h₁ h₂ h₃
  change n + 2^r ≤ (m^4)^b at hgap
  have hb : b ≠ 0 := by intro h; rw [h,pow_zero] at hgap; dsimp [n] at hgap; have := Nat.one_le_pow r 2 (by decide); omega
  have hsplit : (4*a)*b+r=P := Nat.div_add_mod _ _
  have hid : 2^P*(m^4)^b = (k^4)^b*2^r := by
    conv_lhs => lhs; rw [← hsplit,pow_add,pow_mul]
    rw [he,mul_pow,← pow_mul 2 a 4,mul_comm a 4,mul_pow]; ring
  have hx : 2^P ≡ 1 [MOD n] := (Nat.modEq_of_dvd' (Nat.one_le_pow P 2 (by decide)) hN).symm
  have hy : k^4 ≡ 1 [MOD n] := (Nat.modEq_of_dvd' hk4.le (dvd_refl n)).symm
  have hc := hx.mul_right ((m^4)^b)
  rw [hid,one_mul] at hc
  have hc' := (hy.pow b).mul_right (2^r)
  rw [one_pow,one_mul] at hc'
  have hdiv := (Nat.modEq_iff_dvd' (show 2^r ≤ (m^4)^b by omega)).mp (hc'.symm.trans hc)
  obtain ⟨Q,hQ⟩ := hdiv
  have hEq : (m^4)^b = n*Q+2^r := by omega
  have hpos : 0 < Q := by by_contra! hz; rw [show Q=0 by omega,mul_zero] at hEq; dsimp [n] at hgap; omega
  have hsum : (m^4)^b + Q = k^4*Q+2^r := by
    have hf : n+1=k^4 := Nat.sub_add_cancel hk4.le
    calc _ = (n+1)*Q+2^r := by rw [hEq]; ring
         _ = _ := by rw [hf]
  have hkm16 : (16:ℕ) ∣ k^4*Q := (pow_dvd_pow_of_dvd htwo 4).trans (dvd_mul_right _ _)
  have h16p : (m^4)^b ≡ 1 [MOD 16] := by simpa using (odd_fourth ho).pow b
  have h16 : Q+1 ≡ 2^r [MOD 16] := by
    calc
      Q+1 ≡ (m^4)^b+Q [MOD 16] := by simpa only [add_comm Q 1] using h16p.symm.add_right Q
      _ = _ := hsum
      _ ≡ 2^r [MOD 16] := by simpa using (Nat.modEq_zero_iff_dvd.mpr hkm16).add_right (2^r)
  have hmk : m ∣ k := he ▸ dvd_mul_left _ _
  have hkm : m^4 ∣ k^4*Q := (pow_dvd_pow_of_dvd hmk 4).trans (dvd_mul_right _ _)
  have hres : Q ≡ 2^r [MOD m^4] := by
    calc Q ≡ (m^4)^b+Q [MOD m^4] := by
           simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self (m^4) hb)).symm.add_right Q
         _ = _ := hsum
         _ ≡ 2^r [MOD m^4] := by simpa using (Nat.modEq_zero_iff_dvd.mpr hkm).add_right (2^r)
  refine ⟨Q,hEq,?_,h16,hres⟩
  have hr4 : 4 ∣ r := (Nat.dvd_add_iff_right ((dvd_mul_right 4 a).trans (dvd_mul_right _ b))).mpr (hsplit ▸ hfour)
  by_cases hr : r=0
  · rw [hr,pow_zero] at h16
    change (Q+1)%16=1 at h16; omega
  · have hzero := h16.trans (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega : 4 ≤ r) : 16 ∣ 2^r))
    have := Nat.modEq_zero_iff_dvd.mp hzero
    omega

/-- If a p-deleted exponent still contains the predecessor order but
violates the sharpened gap, an actual successor prime carries a p-power
strictly beyond the p-part of that exponent. -/
theorem deleted_prime_witness {k a m P p v : ℕ} (ha : 0 < a) (hm : 1 < m)
    (ho : Odd m) (he : k = 2^a*m) (hp : p.Prime) (hdel : k = P*p^v)
    (hfour : 4 ∣ P) (h₁ : orderOf (2 : ZMod (k-1)) ∣ P)
    (h₂ : orderOf (2 : ZMod (k+1)) ∣ k) (h₃ : orderOf (2 : ZMod (k^2+1)) ∣ k)
    (hfail : (m^4)^(P/(4*a)) < (k^4-1)*15+2^(P%(4*a))) :
    ∃ q : ℕ, q.Prime ∧ (q ∣ k+1 ∨ q ∣ k^2+1) ∧
      p^(P.factorization p+1) ∣ orderOf (2 : ZMod q) ∧ ¬orderOf (2 : ZMod q) ∣ P := by
  have hk : 1 < k := he ▸ one_lt_mul_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) hm
  have hP : P ≠ 0 := by intro hh; simp [hh] at hdel; omega
  have hmiss : ¬ (orderOf (2 : ZMod (k+1)) ∣ P ∧ orderOf (2 : ZMod (k^2+1)) ∣ P) := by
    rintro ⟨hlin,hsq⟩
    obtain ⟨Q,hEq,hlo,_⟩ := quotient ha hm ho he (Nat.pos_of_ne_zero hP) hfour h₁ hlin hsq
    have hmul := Nat.mul_le_mul_left (k^4-1) hlo
    omega
  obtain ⟨n,hn,hnk,hbad⟩ : ∃ n : ℕ, (n = k+1 ∨ n = k^2+1) ∧
      orderOf (2 : ZMod n) ∣ k ∧ ¬ orderOf (2 : ZMod n) ∣ P := by
    by_cases hlin : orderOf (2 : ZMod (k+1)) ∣ P
    · exact ⟨_,Or.inr rfl,h₃,fun hsq => hmiss ⟨hlin,hsq⟩⟩
    · exact ⟨_,Or.inl rfl,h₂,hlin⟩
  let d := orderOf (2 : ZMod n)
  have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hnk (by omega)).ne'
  have hhigh : p^(P.factorization p+1) ∣ d := by
    apply (hp.pow_dvd_iff_le_factorization hd0).mpr
    by_contra! hle
    apply hbad
    apply (Nat.factorization_prime_le_iff_dvd hd0 hP).mp
    intro l hl
    by_cases hlp : l = p
    · subst l; omega
    · have hnk' : d ∣ P*p^v := hdel ▸ hnk
      have h := (Nat.factorization_le_iff_dvd hd0 (Nat.mul_ne_zero hP (pow_ne_zero _ hp.ne_zero))).mpr hnk' l
      have hnop : ¬l ∣ p^v := fun H => hlp ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow H))
      simpa only [Nat.factorization_mul hP (pow_ne_zero _ hp.ne_zero),Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnop,add_zero] using h
  have hcop : n.Coprime k := by
    by_contra hh
    obtain ⟨l,hl,hln,hlk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    rcases hn with rfl|rfl
    · exact hl.not_dvd_one ((Nat.dvd_add_iff_right hlk).mpr hln)
    · exact hl.not_dvd_one ((Nat.dvd_add_iff_right (hlk.trans (dvd_pow_self k (by decide : 2 ≠ 0)))).mpr hln)
  obtain ⟨q,hq,hqn,hord⟩ := HaslerPartial.prime_order_witness (by omega : 0 < k)
    hcop ((order_test _ _).mp hnk) hp (Nat.succ_pos _) hhigh
  refine ⟨q,hq,hn.elim (fun h => Or.inl (h ▸ hqn)) (fun h => Or.inr (h ▸ hqn)),hord,?_⟩
  intro hh
  have := (hp.pow_dvd_iff_le_factorization hP).mp (hord.trans hh)
  omega

end HaslerPeriodGap
#print axioms HaslerPeriodGap.quotient

#print axioms HaslerPeriodGap.deleted_prime_witness
