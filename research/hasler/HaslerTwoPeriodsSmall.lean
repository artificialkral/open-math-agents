import HaslerTwoPeriods

namespace HaslerTwoPeriods
open HaslerLayerSupport Mathlib.Tactic.Primality
open private subproducts mem_subproducts from HaslerSixCofactor
open private order_test from HaslerOrderInterface

private def smallFactors : ℕ → List ℕ
  | 1 => []
  | 2 => [3]
  | 3 => [7]
  | 4 => [3,5]
  | 5 => [31]
  | 6 => [3,3,7]
  | 7 => [127]
  | 8 => [3,5,17]
  | 9 => [7,73]
  | 10 => [3,11,31]
  | _ => []

private def otherFactors : ℕ → List ℕ
  | 3 => [3,5]
  | 7 => [3,5,17]
  | 5 => [3,3,7]
  | 31 => [3,5,17,257,65537]
  | 127 => [3,5,17,257,641,65537,274177,6700417,67280421310721]
  | 17 => [3,3,3,7,19,73]
  | 73 => [3,223,1777,25781083,616318177]
  | 11 => [3,3,5,7,13]
  | _ => []

private def rows : List (ℕ × ℕ) := [(2,3),(3,7),(4,5),(5,31),(7,127),(8,17),(9,73),(10,11)]

private theorem small_block {d A : ℕ} (hd : 0<d) (hl : d≤10) (ha : 1<A)
    (hdiv : A∣2^d-1) (hprim : ∀j : ℕ,0<j → j<d → A.Coprime (2^j-1)) :
    (d,A) ∈ rows := by
  let t : Fin 11 := ⟨d,by omega⟩
  have hf : ∀ z : Fin 11, 0<z.val → (smallFactors z.val).prod=2^z.val-1 := by decide
  have hs : ∀ z : Fin 11, ∀ q∈smallFactors z.val, Nat.Prime q := by decide
  have H : ∀ z : Fin 11, ∀ a∈subproducts (smallFactors z.val), 1<a →
      (∀ j : Fin 10,0<j.val → j.val<z.val → a.Coprime (2^j.val-1)) → (z.val,a)∈rows := by decide
  apply H t A (mem_subproducts _ (hs t) (by rw [hf t hd]; exact hdiv)) ha
  intro j hj hjd
  exact hprim j.val hj hjd

private def primes : List ℕ := [3,5,7,13,17,19,73,223,257,641,1777,65537,274177,6700417,25781083,616318177,67280421310721]
private theorem prime_list {q : ℕ} (h : q∈primes) : Nat.Prime q := by
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact HaslerPartial.prime_67280421310721 | exact HaslerPartial.prime_6700417 | norm_num

private theorem factors_complete {d A : ℕ} (h : (d,A)∈rows) :
    (otherFactors A).prod=2^(A+1)-1 ∧ ∀q∈otherFactors A, Nat.Prime q := by
  have H : ∀ z∈rows, (otherFactors z.2).prod=2^(z.2+1)-1 ∧ ∀ q∈otherFactors z.2, q∈primes := by decide
  exact ⟨(H _ h).1,fun q hq ↦ prime_list ((H _ h).2 q hq)⟩

private theorem passed {k m : ℕ} (hm : 1<m) (hh : m∣2^k-1) :
    powMod 2 k m=1 := by
  rw [powMod_def]
  have hc := (Nat.modEq_of_dvd' (Nat.one_le_pow k 2 (by decide)) hh).symm
  exact Eq.trans hc (Nat.mod_eq_of_lt hm)

private def successorTests (k : ℕ) : Bool :=
  powMod 2 k (k+1)==1 && powMod 2 k (k^2+1)==1

private theorem survivors : ∀ z∈rows, ∀ B∈subproducts (otherFactors z.2),
    z.1∣B+1 → 4∣z.2*B+1 → successorTests (z.2*B+1)=true → z.2*B+1=16 := by
  decide +kernel

/-- Two local predecessor orders, one of which is at most ten, force the
first Hasler solution. The larger order and the number of prime divisors
in either exact-order block are unrestricted. -/
theorem classify_small_order {k d : ℕ} (hk : 1<k) (hadm : k^4-1∣2^k-1)
    (hr : (periods (k-1)).card≤2) (hd : d∈periods (k-1)) (hsmall : d≤10) : k=16 := by
  have hsucc : k-1+1=k := by omega
  obtain ⟨A,B,e,hA,_,hAB,hAd,hBe,hdB,heA,_,_,hprim⟩ :=
    crossed (by omega : 0<k-1)
      (by rw [hsucc]; exact HaslerPartial.sub_one_dvd_of_divisibility hadm) hr hd
  have hdpos := Nat.pos_of_dvd_of_pos hdB (Nat.succ_pos B)
  have hrow := small_block hdpos hsmall hA hAd hprim
  have hf := factors_complete hrow
  have hB : B∣(otherFactors A).prod := hf.1 ▸ hBe.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 heA)
  have heq : k=A*B+1 := by omega
  have hh4 := HaslerPartial.four_dvd_of_divisibility hk hadm
  have hh := (HaslerOrderInterface.admissible_iff_three_orders hk ((by decide : 2∣4).trans hh4)).mp hadm
  have ht : successorTests k=true := by
    simp only [successorTests, Bool.and_eq_true,beq_iff_eq]
    exact ⟨passed (by omega) ((order_test _ _).mp hh.2.1),
      passed (by have hpos : 0<k^2 := pow_pos (by omega) 2; omega) ((order_test _ _).mp hh.2.2)⟩
  rw [heq] at hh4 ht ⊢
  exact survivors _ hrow B (mem_subproducts _ hf.2 hB) hdB hh4 ht

#print axioms classify_small_order
end HaslerTwoPeriods