import HaslerEisensteinCube

open NumberField IsCyclotomicExtension HaslerEisensteinCube

namespace HaslerPositiveNorm

local instance : IsCyclotomicExtension {3} ℚ K := by
  let : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension (n := 3) (K := ℚ)

/-- Arithmetic of the norm of w + η. Every prime in its norm supports a
primitive third root, and the norm divides the positive cubic successor. -/
theorem arithmetic {w : ℕ} (hw : 1 < w) (_hw2 : Even w) (hw3 : w % 3 = 1) :
    0 < w ^ 2 - w + 1 ∧
    (∀ q : ℕ, q.Prime → q ∣ w ^ 2 - w + 1 → q ≠ 2 ∧ 3 ∣ q - 1) ∧
    ((w : 𝓞 K) + eta) ∣ ((w ^ 2 - w + 1 : ℕ) : 𝓞 K) ∧
    w ^ 2 - w + 1 ∣ w ^ 3 + 1 := by
  have hle : w ≤ w ^ 2 := by nlinarith
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro q hq hd
    let : Fact q.Prime := ⟨hq⟩
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast [Nat.cast_sub hle] at hzero
    let x := -(w : ZMod q)
    have hx : x ^ 2 + x + 1 = 0 := by dsimp [x]; linear_combination hzero
    have hc : x ^ 3 = 1 := by linear_combination (x - 1) * hx
    have h1 : x ≠ 1 := by
      intro h
      rw [h] at hx
      have h3 : (3 : ZMod q) = 0 := by convert hx using 1; ring
      have hq3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h3)
      have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
      subst q
      have hw1 : (w : ZMod 3) = 1 := by
        rw [← ZMod.natCast_mod w 3, hw3]; rfl
      change -(w : ZMod 3) = 1 at h
      rw [hw1] at h
      have hz : ((2 : ℕ) : ZMod 3) = 0 := by push_cast; linear_combination -h
      have := (ZMod.natCast_eq_zero_iff 2 3).mp hz
      omega
    have hx0 : x ≠ 0 := by intro ha; simp [ha] at hc
    have ho : orderOf x = 3 := (orderOf_eq_prime_iff (x := x)).mpr ⟨hc, h1⟩
    have hd3 := ZMod.orderOf_dvd_card_sub_one hx0
    rw [ho] at hd3
    exact ⟨by rintro rfl; norm_num at hd3, hd3⟩
  · refine ⟨(w : 𝓞 K) + eta ^ 2, ?_⟩
    push_cast [Nat.cast_sub hle]
    have H := Rat.Three.eta_sq_add_eta_add_one (zeta_spec 3 ℚ K)
    have G := (zeta_spec 3 ℚ K).toInteger_cube_eq_one
    change eta ^ 2 + eta + 1 = 0 at H
    change eta ^ 3 = 1 at G
    linear_combination -(w : 𝓞 K) * H - G
  · refine ⟨w + 1, ?_⟩
    have h := Nat.sub_add_cancel hle
    generalize w ^ 2 - w = v at h ⊢
    nlinarith [congrArg (fun z : ℕ => z * w) h]

#print axioms arithmetic

end HaslerPositiveNorm