import Mathlib.Data.Nat.Basic

namespace HaslerSixPeriodCertificate
private abbrev P : ℕ := 43691

private abbrev A : ℕ := 2^(36*P)-1
private abbrev F : ℕ := P^108
private abbrev X : ℕ := 6*P^109

private def rows (A F X : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (A%(X-1) != 0) && rows A F (F*X) n

private theorem spec {A F X n : ℕ} (h : rows A F X n=true) {i : ℕ} (hi : i<n) : ¬F^i*X-1∣A := by
  induction n generalizing X i with
  | zero => omega
  | succ n ih =>
    obtain ⟨hX,hn⟩ := Bool.and_eq_true_iff.mp h
    cases i with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul]
      intro hd
      simp [Nat.mod_eq_zero_of_dvd hd] at hX
    | succ i =>
      have H := ih hn (i:=i) (by omega)
      simpa only [Nat.pow_succ,Nat.mul_assoc] using H

set_option exponentiation.threshold 2000000
set_option maxRecDepth 20000
private theorem checked : rows A F X 972=true := by decide

theorem clear {i : ℕ} (hi : i<972) : ¬(43691^108)^i*(6*43691^109)-1∣2^(36*43691)-1 :=
  @spec A F X 972 checked i hi

#print axioms clear

end HaslerSixPeriodCertificate