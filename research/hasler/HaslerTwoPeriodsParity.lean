import HaslerTwoPeriods

namespace HaslerTwoPeriods
open HaslerLayerSupport
open private second from HaslerTwoPeriods
open private order_test from HaslerOrderInterface

private theorem product_residues {r n : ℕ} (hr : r=3 ∨ r=5) (hn : n≠0)
    (h : ∀ q : ℕ, q.Prime → q∣n → q%8=1 ∨ q%8=r) : n%8=1 ∨ n%8=r := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => exact Or.inl rfl
  | prime q hq => exact h q hq (dvd_refl _)
  | mul a b iha ihb =>
    have ha := iha (left_ne_zero_of_mul hn) (fun q hq hqa ↦ h q hq (hqa.trans (dvd_mul_right _ _)))
    have hb := ihb (right_ne_zero_of_mul hn) (fun q hq hqb ↦ h q hq (hqb.trans (dvd_mul_left _ _)))
    rw [Nat.mul_mod]
    rcases hr with rfl|rfl <;> rcases ha with h|h <;> rcases hb with h'|h' <;> simp [h,h']

private theorem prime_classes {n : ℕ} (hn : n%8=7) :
    (∃ q∈n.primeFactors, q%8=7) ∨
      ((∃ q∈n.primeFactors, q%8=3) ∧ ∃ q∈n.primeFactors, q%8=5) := by
  by_cases h7 : ∃ q∈n.primeFactors, q%8=7
  · exact Or.inl h7
  right
  have aux {r s : ℕ} (hrs : (r=3 ∧ s=5) ∨ (r=5 ∧ s=3)) : ∃ q∈n.primeFactors, q%8=r := by
    by_contra hx
    have hn0 : n≠0 := by omega
    have hs : s=3 ∨ s=5 := by rcases hrs with hh|hh <;> omega
    have hn' := product_residues hs hn0 (fun q hq hqn ↦ by
      have hmem := Nat.mem_primeFactors.mpr ⟨hq,hqn,hn0⟩
      have hn7 : q%8≠7 := fun h ↦ h7 ⟨q,hmem,h⟩
      have hnr : q%8≠r := fun h ↦ hx ⟨q,hmem,h⟩
      have hn2 : q≠2 := by rintro rfl; omega
      have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two hq).mpr hn2
      rcases hrs with hh|hh <;> omega)
    omega
  exact ⟨aux (Or.inl ⟨rfl,rfl⟩),aux (Or.inr ⟨rfl,rfl⟩)⟩

private theorem prime_orders {q : ℕ} (hq : q.Prime) (hq2 : q≠2) :
    (q%8=7 → Odd (orderOf (2:ZMod q))) ∧
    (q%8=3 → orderOf (2:ZMod q)%4=2) ∧
    (q%8=5 → orderOf (2:ZMod q)%8=4) := by
  let : Fact q.Prime := ⟨hq⟩
  let d := orderOf (2:ZMod q)
  have hqg : 2<q := lt_of_le_of_ne hq.two_le (Ne.symm hq2)
  have hne : (2:ZMod q)≠0 := by
    have : ¬q∣2 := Nat.not_dvd_of_pos_of_lt (by decide) hqg
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 q).mp this)
  have hhalf : d∣q/2 ↔ q%8=1 ∨ q%8=7 :=
    (orderOf_dvd_iff_pow_eq_one.trans (ZMod.euler_criterion q hne).symm).trans (ZMod.exists_sq_eq_two_iff hq2)
  obtain ⟨c,hc⟩ := ZMod.orderOf_dvd_card_sub_one hne
  change q-1=d*c at hc
  have odd_cofactor (hh : ¬d∣q/2) : c%2=1 := by
    by_contra ht
    have hc' : c=2*(c/2) := by omega
    apply hh
    refine ⟨c/2,?_⟩
    have hrewrite : d*c = 2*(d*(c/2)) := calc
      d*c = d*(2*(c/2)) := congrArg (d*·) hc'
      _ = _ := by ring
    omega
  constructor
  · intro h7
    obtain ⟨j,hj⟩ := hhalf.mpr (Or.inr h7)
    change Odd d
    rw [Nat.odd_iff]
    have hm := congrArg (·%2) hj
    rw [Nat.mul_mod] at hm
    by_contra hd
    have : d%2=0 := by omega
    rw [this,zero_mul] at hm
    omega
  constructor
  · intro h3
    have ho := odd_cofactor (fun h ↦ (by rcases hhalf.mp h with h|h <;> omega))
    have hmul : (d%4*(c%4))%4=2 := by rw [←Nat.mul_mod,←hc]; omega
    change d%4=2
    have hc4 : c%4=1 ∨ c%4=3 := by omega
    rcases hc4 with hh|hh <;> rw [hh] at hmul <;> omega
  · intro h5
    have ho := odd_cofactor (fun h ↦ (by rcases hhalf.mp h with h|h <;> omega))
    have hmul : (d%8*(c%8))%8=4 := by rw [←Nat.mul_mod,←hc]; omega
    change d%8=4
    have hc8 : c%8=1 ∨ c%8=3 ∨ c%8=5 ∨ c%8=7 := by omega
    rcases hc8 with hh|hh|hh|hh <;> rw [hh] at hmul <;> omega

/-- For every integer n congruent to seven modulo eight, either one
prime divisor supplies an odd local period or two prime divisors supply
periods of exactly two-adic valuations one and two. -/
theorem spectrum {n : ℕ} (hn : n%8=7) :
    (∃ e∈periods n, Odd e) ∨
      ((∃ e∈periods n, e%4=2) ∧ ∃ f∈periods n, f%8=4) := by
  have mem {q : ℕ} (hm : q∈n.primeFactors) : orderOf (2:ZMod q)∈periods n :=
    Finset.mem_image.mpr ⟨q,hm,rfl⟩
  rcases prime_classes hn with ⟨q,hq,h7⟩|⟨⟨q,hq,h3⟩,r,hr,h5⟩
  · exact Or.inl ⟨_,mem hq,(prime_orders (Nat.prime_of_mem_primeFactors hq) (by omega)).1 h7⟩
  · exact Or.inr ⟨⟨_,mem hq,(prime_orders (Nat.prime_of_mem_primeFactors hq) (by omega)).2.1 h3⟩,
      ⟨_,mem hr,(prime_orders (Nat.prime_of_mem_primeFactors hr) (by omega)).2.2 h5⟩⟩

/-- At rank at most two, an order divisible by eight forces a distinct
odd local order, even when only the predecessor test has been used. -/
theorem odd_companion {n d : ℕ} (hp : n∣2^(n+1)-1)
    (hr : (periods n).card≤2) (hd : d∈periods n) (h8 : 8∣d) :
    ∃ e∈periods n, Odd e := by
  classical
  obtain ⟨q,hq,hdq⟩ := Finset.mem_image.mp hd
  have hn8 := h8.trans (hdq ▸ (order_test q (n+1)).mpr ((Nat.dvd_of_mem_primeFactors hq).trans hp))
  rcases spectrum (by omega : n%8=7) with h|⟨⟨a,ha,ha0⟩,b,hb,hb0⟩
  · exact h
  · obtain ⟨e,_,ht⟩ := second hd hr
    rcases ht a ha with hh|hh <;> rcases ht b hb with hh'|hh' <;> omega

#print axioms spectrum
#print axioms odd_companion
end HaslerTwoPeriods