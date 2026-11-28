import HaslerOrderInterface
import Batteries.Tactic.OpenPrivate

namespace HaslerQuadraticIndependence

open private order_test from HaslerOrderInterface

/-- A certificate with a fixed number of base-16 digits avoids expanding 2^k. -/
private def residue (N : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%N
  | l+1, e => ((residue N l (e/16))^16 * 2^(e%16))%N

private theorem residue_eq (N l e : ℕ) (he : e < 16^l) : residue N l e = 2^e%N := by
  induction l generalizing e with
  | zero => have he0 : e = 0 := by simpa using he
            simp [he0,residue]
  | succ l ih =>
    have hel : e/16 < 16^l := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [pow_succ] using he)
    rw [residue,ih _ hel]
    have h := ((Nat.mod_modEq ((2:ℕ)^(e/16)) N).pow 16).mul_right ((2:ℕ)^(e%16))
    rw [← pow_mul,← pow_add,show e/16*16+e%16=e by omega] at h
    exact h

private theorem period {N e l : ℕ} (hl : e < 16^l) :
    orderOf (2 : ZMod N) ∣ e ↔ residue N l e = 1 % N := by
  rw [residue_eq _ _ _ hl, order_test]
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).symm.trans
    (show 1 ≡ 2^e [MOD N] ↔ 2^e ≡ 1 [MOD N] from Nat.ModEq.comm)

private theorem certified {k : ℕ} (H : k < 16^24)
    (h1 : residue (k-1) 24 4096 = 1%(k-1)) (h2 : residue (k-1) 24 2048 ≠ 1%(k-1))
    (h3 : residue (k+1) 24 k = 1%(k+1)) (h4 : 557 ∣ k^2+1) (h5 : residue 557 24 k = 40) :
    orderOf (2 : ZMod (k-1)) = 2^12 ∧ orderOf (2 : ZMod (k+1)) ∣ k ∧
    2^k ≡ 40 [MOD 557] ∧ ¬ orderOf (2 : ZMod (k^2+1)) ∣ k := by
  have hd : orderOf (2 : ZMod (k-1)) ∣ 2^12 := (period (l := 24) (by decide)).mpr h1
  have hnh : ¬ orderOf (2 : ZMod (k-1)) ∣ 2^11 := fun hh => h2 ((period (l := 24) (by decide)).mp hh)
  obtain ⟨e,he,heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have h12 : e = 12 := by
    by_contra! hbad
    exact hnh (heq ▸ pow_dvd_pow 2 (by omega))
  have hw : 2^k ≡ 40 [MOD 557] := (residue_eq 557 24 k H).symm.trans h5
  refine ⟨heq.trans (h12 ▸ rfl),(period H).mpr h3,hw,?_⟩
  intro h
  have hbig : k^2+1 ∣ 2^k-1 := (order_test (k^2+1) k).mp h
  have hqord := (order_test 557 k).mpr (h4.trans hbig)
  have hloc := (period H).mp hqord
  exact (by decide : (40:ℕ) ≠ 1) (h5.symm.trans hloc)

set_option maxRecDepth 100000 in
/-- A candidate in the remaining dyadic range passes the full linear
successor test. Only the quadratic successor detects the obstruction. -/
theorem quadratic_needed :
    let k : ℕ := 13291274474193244200733659136
    k = 2^12*3244940057176085009944741 ∧ 2^12 ∣ k ∧ 557 ∣ k^2+1 ∧
    orderOf (2 : ZMod (k-1)) = 2^12 ∧ orderOf (2 : ZMod (k+1)) ∣ k ∧
    2^k ≡ 40 [MOD 557] ∧ ¬ orderOf (2 : ZMod (k^2+1)) ∣ k := by
  intro k
  refine ⟨rfl,?_,?_,certified (k := k) ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> dsimp only [k] <;> decide

end HaslerQuadraticIndependence
#print axioms HaslerQuadraticIndependence.quadratic_needed
