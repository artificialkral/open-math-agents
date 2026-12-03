import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

open scoped BigOperators

namespace MOTotalDegree

/-- The root has no incoming edge; each other vertex has one. -/
def capacity {n : ℕ} (v : Fin (n + 1)) : ℕ := if v = 0 then 2 else 1

def children {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) (v : Fin (n + 1)) : ℕ :=
  ∑ i : Fin (n + 1), if i ≠ 0 ∧ p i = v then 1 else 0

/-- Rooted trees with increasing labels and maximum ordinary degree two, in parent-map form. -/
def valid {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) : Prop :=
  p 0 = 0 ∧ (∀ i ≠ 0, p i < i) ∧ ∀ v, children p v ≤ capacity v

private def available {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) (v : Fin (n + 1)) : Prop :=
  children p v < capacity v

private theorem root_has_child {k : ℕ} {p : Fin (k + 2) → Fin (k + 2)} (h : valid p) :
    1 ≤ children p 0 := by
  let j : Fin (k + 2) := ⟨1, by omega⟩
  have hj : j ≠ 0 := by intro e; have he := congrArg Fin.val e; simp [j] at he
  have hpj : p j = 0 := by
    have hlt := h.2.1 j hj
    change (p j).val < 1 at hlt
    exact Fin.ext (by change (p j).val = 0; omega)
  rw [children, Finset.sum_boole, Nat.cast_id]
  exact Finset.card_pos.mpr ⟨j, by simp [hj, hpj]⟩

private theorem sum_children {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) :
    ∑ v, children p v = n := by
  unfold children
  rw [Finset.sum_comm]
  have h (i : Fin (n + 1)) :
      (∑ v : Fin (n + 1), if i ≠ 0 ∧ p i = v then 1 else 0) = if i ≠ 0 then 1 else 0 := by
    by_cases hi : i = 0 <;> simp [hi]
  simp_rw [h]
  rw [Fin.sum_univ_succ]
  simp

private theorem sum_capacity (n : ℕ) : ∑ v : Fin (n + 1), capacity v = n + 2 := by
  rw [Fin.sum_univ_succ]
  simp [capacity, Nat.add_comm]

/-- Every valid tree with at least two vertices has exactly two possible attachment vertices. -/
private theorem available_card {k : ℕ} (p : Fin (k + 2) → Fin (k + 2)) (h : valid p) :
    Nat.card {v // available p v} = 2 := by
  classical
  have hused (v : Fin (k + 2)) : children p v + (if available p v then 1 else 0) = capacity v := by
    have hv := h.2.2 v
    have hr := root_has_child h
    by_cases hv0 : v = 0
    · subst v
      simp only [available, capacity, if_true] at *
      split <;> omega
    · simp only [available, capacity, hv0, if_false] at *
      split <;> omega
  have hsum : (∑ v, children p v) + (∑ v, if available p v then 1 else 0) =
      ∑ v : Fin (k + 2), capacity v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hused v
  rw [sum_children, sum_capacity] at hsum
  have hcard : (∑ v, if available p v then 1 else 0) = Nat.card {v // available p v} := by
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

private theorem castSucc_ne_zero_iff {n : ℕ} (v : Fin (n + 1)) :
    v.castSucc ≠ 0 ↔ v ≠ 0 := by
  change v.castSucc ≠ (0 : Fin (n + 1)).castSucc ↔ v ≠ 0
  simp

private theorem last_ne_zero (n : ℕ) : Fin.last (n + 1) ≠ 0 := by
  intro h
  have he := congrArg Fin.val h
  simp at he

private theorem capacity_castSucc {n : ℕ} (v : Fin (n + 1)) :
    capacity v.castSucc = capacity v := by
  unfold capacity
  change (if v.castSucc = (0 : Fin (n + 1)).castSucc then 2 else 1) = _
  simp

private def extend {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) (q : Fin (n + 1)) :
    Fin (n + 2) → Fin (n + 2) :=
  Fin.lastCases q.castSucc (fun v => (p v).castSucc)

@[simp] private theorem extend_castSucc {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (q v : Fin (n + 1)) : extend p q v.castSucc = (p v).castSucc := by simp [extend]

@[simp] private theorem extend_last {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) (q : Fin (n + 1)) :
    extend p q (Fin.last (n + 1)) = q.castSucc := by simp [extend]

private theorem extend_children_castSucc {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (q v : Fin (n + 1)) : children (extend p q) v.castSucc = children p v + if q = v then 1 else 0 := by
  unfold children
  rw [Fin.sum_univ_castSucc]
  simp [last_ne_zero n]

private theorem extend_children_last {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) (q : Fin (n + 1)) :
    children (extend p q) (Fin.last (n + 1)) = 0 := by
  unfold children
  rw [Fin.sum_univ_castSucc]
  simp [Fin.ne_of_lt (Fin.castSucc_lt_last _)]

private theorem extend_valid_iff {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) (q : Fin (n + 1)) :
    valid (extend p q) ↔ valid p ∧ available p q := by
  constructor
  · intro h
    have hb (v : Fin (n + 1)) := h.2.2 v.castSucc
    simp only [capacity_castSucc, extend_children_castSucc] at hb
    refine ⟨⟨?_, ?_, fun v => ?_⟩, ?_⟩
    · have h0 := h.1
      change extend p q (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 1)).castSucc at h0
      simpa only [extend_castSucc, Fin.castSucc_inj] using h0
    · intro v hv
      have hlt := h.2.1 v.castSucc ((castSucc_ne_zero_iff v).2 hv)
      simpa only [extend_castSucc, Fin.castSucc_lt_castSucc_iff] using hlt
    · have hcount := hb v
      split at hcount <;> omega
    · have hcount := hb q
      simpa [available] using hcount
  · rintro ⟨⟨h0, hlt, hbound⟩, havail⟩
    refine ⟨?_, ?_, ?_⟩
    · change extend p q (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 1)).castSucc
      exact (extend_castSucc p q 0).trans (congrArg Fin.castSucc h0)
    · intro v
      refine Fin.lastCases ?_ (fun w => ?_) v
      · simp
      · simpa only [castSucc_ne_zero_iff, extend_castSucc, Fin.castSucc_lt_castSucc_iff] using hlt w
    · intro v
      refine Fin.lastCases ?_ (fun w => ?_) v
      · rw [extend_children_last]
        exact Nat.zero_le _
      · rw [extend_children_castSucc, capacity_castSucc]
        by_cases h : q = w
        · subst w
          simpa [available] using havail
        · simpa only [if_neg h, add_zero] using hbound w

private def previous {n : ℕ} (p : Fin (n + 2) → Fin (n + 2)) (h : valid p) :
    Fin (n + 1) → Fin (n + 1) := fun i => ⟨(p i.castSucc).val, by
  by_cases hi : i = 0
  · subst i
    change (p 0).val < n + 1
    simp [h.1]
  · have hlt := h.2.1 i.castSucc ((castSucc_ne_zero_iff i).2 hi)
    change (p i.castSucc).val < i.val at hlt
    exact hlt.trans i.isLt⟩

private def lastParent {n : ℕ} (p : Fin (n + 2) → Fin (n + 2)) (h : valid p) : Fin (n + 1) :=
  ⟨(p (Fin.last (n + 1))).val, h.2.1 _ (last_ne_zero n)⟩

private theorem extend_previous {n : ℕ} (p : Fin (n + 2) → Fin (n + 2)) (h : valid p) :
    extend (previous p h) (lastParent p h) = p := by
  funext v
  refine Fin.lastCases ?_ (fun i => ?_) v
  · rw [extend_last]
    exact Fin.ext rfl
  · rw [extend_castSucc]
    exact Fin.ext rfl

abbrev Trees (k : ℕ) := {p : Fin (k + 2) → Fin (k + 2) // valid p}

private def attach {k : ℕ} (x : Σ p : Trees k, {v // available p.val v}) : Trees (k + 1) :=
  ⟨extend x.1.val x.2.val, (extend_valid_iff _ _).2 ⟨x.1.property, x.2.property⟩⟩

private theorem attach_bijective (k : ℕ) : Function.Bijective (@attach k) := by
  constructor
  · rintro ⟨p, q⟩ ⟨r, s⟩ h
    have he : extend p.val q.val = extend r.val s.val := congrArg Subtype.val h
    have ep : p = r := Subtype.ext <| funext fun v => by
      simpa using congrFun he v.castSucc
    subst r
    have eq : q = s := Subtype.ext <| by
      simpa using congrFun he (Fin.last (k + 2))
    subst s
    rfl
  · intro p
    have he := extend_previous p.val p.property
    have hv : valid (extend (previous p.val p.property) (lastParent p.val p.property)) := by
      rw [he]
      exact p.property
    have h := (extend_valid_iff _ _).1 hv
    exact ⟨⟨⟨_, h.1⟩, ⟨_, h.2⟩⟩, Subtype.ext he⟩

private theorem card_step (k : ℕ) : Nat.card (Trees (k + 1)) = Nat.card (Trees k) * 2 := by
  classical
  calc
    Nat.card (Trees (k + 1)) = Nat.card (Σ p : Trees k, {v // available p.val v}) :=
      (Nat.card_eq_of_bijective _ (attach_bijective k)).symm
    _ = ∑ p : Trees k, Nat.card {v // available p.val v} := Nat.card_sigma
    _ = Nat.card (Trees k) * 2 := by
      have h (p : Trees k) : Nat.card {v // available p.val v} = 2 := available_card p.val p.property
      simp_rw [h]
      simp [Nat.card_eq_fintype_card, Nat.mul_comm]

private theorem card_base : Nat.card (Trees 0) = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  let p : Fin 2 → Fin 2 := fun _ => 0
  have hp : valid p := by
    unfold valid children capacity p
    decide
  refine ⟨⟨p, hp⟩, fun q => Subtype.ext (funext fun i => ?_)⟩
  fin_cases i
  · exact q.property.1
  · have h := q.property.2.1 (1 : Fin 2) (by decide)
    apply Fin.ext
    change (q.val 1).val < 1 at h
    change (q.val 1).val = 0
    omega

/-- With `k + 2` labels, the ordinary degree bound gives `2 ^ k` increasing outward trees. -/
theorem card_totalDegree (k : ℕ) : Nat.card (Trees k) = 2 ^ k := by
  induction k with
  | zero => simpa using card_base
  | succ k ih => rw [card_step, ih, pow_succ]

/-- The single-vertex rooted tree is the remaining positive size. -/
theorem card_totalDegree_one : Nat.card {p : Fin 1 → Fin 1 // valid p} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨fun _ => 0, ?_⟩, fun q => Subtype.ext (Subsingleton.elim _ _)⟩
  unfold valid children capacity
  decide

end MOTotalDegree

#print axioms MOTotalDegree.card_totalDegree
#print axioms MOTotalDegree.card_totalDegree_one
