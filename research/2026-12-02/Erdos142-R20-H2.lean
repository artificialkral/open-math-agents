import OMAReductions.R_Erdos142_erdos_142_variants_lower_R20

/-!
Refutation of `Erdos142.erdos_142.variants.lower.R20.H2`, using `k = 4` and `N = 3`.
The definitions of `r` and `H2` come from the pinned Formal Conjectures module and the
merged Left to Solve reduction, respectively.
-/

open Erdos142

private theorem apFree_of_card_lt {s : Finset ℕ} {k : ℕ} (hs : s.card < k) :
    (s : Set ℕ).IsAPOfLengthFree (k : ℕ∞) := by
  intro t ht hap
  have hcard := Set.encard_mono ht
  rw [Set.encard_coe_eq_coe_finsetCard, ← ENat.card_coe_set_eq, hap.card] at hcard
  exact (not_le_of_gt (by exact_mod_cast hs) hcard).elim

private theorem intervalThreeCard : (Finset.Icc (1 : ℕ) 3).card = 3 := by
  decide

private theorem intervalThreeAP : ((Finset.Icc (1 : ℕ) 3 : Finset ℕ) : Set ℕ).IsAPOfLength 3 := by
  refine ⟨1, 1, ?_, ?_⟩
  · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, intervalThreeCard]
    rfl
  · ext x
    simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_ofPred_eq, nsmul_eq_mul, mul_one, Nat.cast_id]
    constructor
    · rintro ⟨hlo, hhi⟩
      refine ⟨x - 1, ?_, by omega⟩
      exact_mod_cast (show x - 1 < 3 by omega)
    · rintro ⟨n, hn, rfl⟩
      have hn' : n < 3 := by exact_mod_cast hn
      omega

private theorem rFourAtThree : r 4 3 = 3 := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply IsGreatest.csSup_eq
  refine ⟨⟨Finset.Icc 1 3, fun _ h => h, apFree_of_card_lt ?_, intervalThreeCard⟩, ?_⟩
  · rw [intervalThreeCard]
    decide
  · rintro m ⟨s, hs, _, rfl⟩
    exact (Finset.card_le_card hs).trans_eq intervalThreeCard

private theorem rThreeAtThree : r 3 3 = 2 := by
  have hcard : (Finset.Icc (1 : ℕ) 2).card = 2 := by decide
  unfold r Set.IsAPOfLengthFree.maxCard
  apply IsGreatest.csSup_eq
  refine ⟨⟨Finset.Icc 1 2, ?_, apFree_of_card_lt ?_, hcard⟩, ?_⟩
  · intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  · rw [hcard]
    decide
  · rintro m ⟨s, hs, hfree, rfl⟩
    by_contra! h
    have heq : s = Finset.Icc 1 3 := Finset.eq_of_subset_of_card_le hs (by
      rw [intervalThreeCard]
      omega)
    rw [heq] at hfree
    exact intervalThreeAP.not_isAPOfLengthFree (by decide) hfree

theorem OMA.disproof : ¬ (OMA.R_Erdos142_erdos_142_variants_lower_R20.H2) := by
  intro h
  have hbound := h 4 (by decide : 4 ≤ 4) 3
  rw [rFourAtThree, rThreeAtThree] at hbound
  omega

#print axioms OMA.disproof
