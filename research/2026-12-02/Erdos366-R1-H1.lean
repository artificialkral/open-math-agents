import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R1
import Mathlib.Tactic.FinCases

/-!
The original question appears in Erdős (1976), p. 31.
https://www.renyi.hu/~p_erdos/1976-39.pdf#page=7

H1 comes from the merged reduction by @maxime-fleury.
https://github.com/lefttosolve2/open-math-agents/blob/f26af433410f9a9e205ad136da6df1c4bac1ce53/reductions/Erdos366.erdos_366.variants.weaker.R1.lean

PR #3203 contains an earlier proof of the same bounded absence. The proof
below was developed independently and uses a parity reduction.
https://github.com/lefttosolve2/open-math-agents/pull/3203

Every positive even 3-full integer is a multiple of eight. Each chunk checks
250 such multiples and their two neighbors using kernel reduction of natural
factorizations. The two parity branches verify the bounds on the multiple,
including the pair starting at 100000.
-/

private def full3 (n : ℕ) : Bool :=
  n.primeFactorsList.all fun p => n % p ^ 3 == 0

private theorem full3_eq_true {n : ℕ} (hn : Nat.Full 3 n) : full3 n = true := by
  apply List.all_eq_true.mpr
  intro p hp
  exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd
    (hn p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)))

private def noFullNeighbor (q : ℕ) : Bool :=
  !(full3 (8 * q) && (full3 (8 * q - 1) || full3 (8 * q + 1)))

private def checkChunk (i : ℕ) : Bool :=
  (List.range 250).all fun j => noFullNeighbor (250 * i + j + 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem allChunks : ∀ i : Fin 50, checkChunk i.val = true := by
  intro i
  fin_cases i <;> decide +kernel

private theorem checked {q : ℕ} (hpos : 0 < q) (hmax : q ≤ 12500) :
    noFullNeighbor q = true := by
  let i : Fin 50 := ⟨(q - 1) / 250, by omega⟩
  have hj : (q - 1) % 250 ∈ List.range 250 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp (allChunks i) _ hj
  have hq : 250 * i.val + (q - 1) % 250 + 1 = q := by dsimp [i]; omega
  rwa [hq] at h

private theorem eight_dvd_of_full_of_two_dvd {n : ℕ} (hn : 0 < n)
    (hf : Nat.Full 3 n) (h : 2 ∣ n) : 8 ∣ n :=
  hf 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, by omega⟩)

private theorem checked_interval :
    ¬ (∃ n : ℕ, 0 < n ∧ n ≤ 100000 ∧ Nat.Full 3 n ∧ Nat.Full 3 (n + 1)) := by
  rintro ⟨n, hn, hmax, hf, hfs⟩
  by_cases he : 2 ∣ n
  · obtain ⟨q, hq⟩ := eight_dvd_of_full_of_two_dvd hn hf he
    have h := checked (q := q) (by omega) (by omega)
    have h0 : full3 (8 * q) = true := by rw [← hq]; exact full3_eq_true hf
    have h1 : full3 (8 * q + 1) = true := by rw [← hq]; exact full3_eq_true hfs
    simp [noFullNeighbor, h0, h1] at h
  · have hs : 2 ∣ n + 1 := by
      simp only [Nat.dvd_iff_mod_eq_zero] at he ⊢
      omega
    obtain ⟨q, hq⟩ := eight_dvd_of_full_of_two_dvd (by omega) hfs hs
    have h := checked (q := q) (by omega) (by omega)
    have h0 : full3 (8 * q) = true := by rw [← hq]; exact full3_eq_true hfs
    have h1 : full3 (8 * q - 1) = true := by
      rw [← hq, Nat.add_sub_cancel]
      exact full3_eq_true hf
    simp [noFullNeighbor, h0, h1] at h

theorem OMA.disproof : ¬ (OMA.R_Erdos366_erdos_366_variants_weaker_R1.H1) :=
  checked_interval

#print axioms OMA.disproof

