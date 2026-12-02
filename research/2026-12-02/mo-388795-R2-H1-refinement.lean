import OMAReductions.R_mo_388795_R2

/-!
Width-50 windows for MathOverflow 388795. The parent reduction #137236 checks the
wheel with primes 2, 3, 5, and 17. The modulo-19 sieve leaves starts 366 and 606
modulo 1020, as also observed in the separate R3 proposal #141763. The independent
modulo-23 sieve further restricts each surviving class to three residues modulo 46.
-/

namespace OMA.R_mo_388795_R2_H1_R1

open OMA.S_mo_388795

private def poly (n : ℕ) : ℕ := (n ^ 2 - n + 4) / 2

/-- The shift calculation is the period lemma in the parent reduction #137236. -/
private theorem periodic (n d : ℕ) (hd : 0 < d) :
    poly n % d = poly (n % (2 * d)) % d := by
  unfold poly
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 2 * d
    · rw [Nat.mod_eq_of_lt hlt]
    let b := n - 2 * d
    have he : n = b + 2 * d := by dsimp [b]; omega
    have hb : b < n := by dsimp [b]; omega
    have hsq : b ≤ b ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) b
    have hsq' : n ≤ n ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) n
    have heq : n ^ 2 - n + 4 = (b ^ 2 - b + 4) + 2 * (d * (2 * b + 2 * d - 1)) := by
      have h₁ := Nat.sub_add_cancel hsq
      have h₂ := Nat.sub_add_cancel hsq'
      have h₃ : 2 * b + 2 * d - 1 + 1 = 2 * b + 2 * d := by omega
      rw [he] at h₂ ⊢
      nlinarith [congrArg (fun z : ℕ => 2 * d * z) h₃]
    have shift : (n ^ 2 - n + 4) / 2 = (b ^ 2 - b + 4) / 2 + d * (2 * b + 2 * d - 1) := by
      rw [heq]
      omega
    have per : n % (2 * d) = b % (2 * d) := by rw [he, Nat.add_mod_right]
    rw [shift, Nat.add_mul_mod_self_left, per, ih b hb]

private theorem shifted_coprime (a j d : ℕ) (hd : 0 < d)
    (h : (poly (a + j)).Coprime d) : (poly (a % (2 * d) + j)).Coprime d := by
  have heq : poly (a + j) % d = poly (a % (2 * d) + j) % d := by
    rw [periodic (a + j) d hd, periodic (a % (2 * d) + j) d hd, Nat.mod_add_mod]
  change Nat.gcd _ _ = 1 at h ⊢
  rwa [Nat.gcd_comm, Nat.gcd_rec, ← heq, ← Nat.gcd_rec, Nat.gcd_comm]

private theorem prime_coprime_small {p q : ℕ} (hp : p.Prime) (hq : 0 < q)
    (hle : q < p) : p.Coprime q :=
  hp.coprime_iff_not_dvd.mpr fun h => (Nat.not_le.mpr hle) (Nat.le_of_dvd hq h)

private theorem prime_coprime_510 {p : ℕ} (hp : p.Prime) (hlarge : 23 < p) : p.Coprime 510 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  change p ∣ 2 * 3 * 5 * 17 at h
  rcases hp.dvd_mul.mp h with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · exact hp.coprime_iff_not_dvd.mp (prime_coprime_small hp (by decide : 0 < 2) (by omega)) h
      · exact hp.coprime_iff_not_dvd.mp (prime_coprime_small hp (by decide : 0 < 3) (by omega)) h
    · exact hp.coprime_iff_not_dvd.mp (prime_coprime_small hp (by decide : 0 < 5) (by omega)) h
  · exact hp.coprime_iff_not_dvd.mp (prime_coprime_small hp (by decide : 0 < 17) (by omega)) h

private def wheel (r s d : ℕ) : ℕ :=
  ((Finset.range 50).filter fun j => (poly (r + j)).Coprime 510 ∧ (poly (s + j)).Coprime d).card

private theorem window_le_wheel (a d : ℕ) (ha : 306 ≤ a) (hd : 0 < d) (hd' : d ≤ 23) :
    C a (a + 49) ≤ wheel (a % 1020) (a % (2 * d)) d := by
  apply Finset.card_le_card_of_injOn (fun n => n - a)
  · intro n hn
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨han, hna⟩ := Finset.mem_Icc.mp hi
    have hlarge : 23 < poly n := by
      have hmul := Nat.mul_le_mul_left n (show 8 ≤ n by omega)
      simp only [poly, pow_two]
      omega
    change (poly n).Prime at hp
    have hsplit : a + (n - a) = n := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩
    · change n - a < 50
      omega
    · apply shifted_coprime a (n - a) 510 (by decide)
      rw [hsplit]
      exact prime_coprime_510 hp hlarge
    · apply shifted_coprime a (n - a) d hd
      rw [hsplit]
      exact prime_coprime_small hp hd (by omega)
  · intro m hm n hn he
    have hm' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hn' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    dsimp at he
    omega

private def bad19 (r s : ℕ) : Prop :=
  (r = 366 ∧ s ∈ ({18, 20} : Finset ℕ)) ∨ (r = 606 ∧ s ∈ ({8, 10} : Finset ℕ))

private def bad23 (s : ℕ) : Prop := s ∈ ({10, 22, 34} : Finset ℕ)

private instance (r s : ℕ) : Decidable (bad19 r s) := by
  unfold bad19
  infer_instance

private instance (s : ℕ) : Decidable (bad23 s) := by
  unfold bad23
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem check19 : ∀ s : Fin 38, s.val % 2 = 0 →
    wheel 306 s.val 19 ≤ 14 ∧ wheel 666 s.val 19 ≤ 14 ∧
    (¬ bad19 366 s.val → wheel 366 s.val 19 ≤ 14) ∧
    (¬ bad19 606 s.val → wheel 606 s.val 19 ≤ 14) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem check23 : ∀ s : Fin 46, s.val % 2 = 0 → ¬ bad23 s.val →
    wheel 366 s.val 23 ≤ 14 ∧ wheel 606 s.val 23 ≤ 14 := by
  decide +kernel

/-- A start in the first surviving modulo-1020 class and both surviving small wheels. -/
def H1 : Prop := ∀ a : ℕ, a % 1020 = 366 → a % 38 ∈ ({18, 20} : Finset ℕ) →
    a % 46 ∈ ({10, 22, 34} : Finset ℕ) → C a (a + 49) ≤ 14

/-- A start in the second surviving modulo-1020 class and both surviving small wheels. -/
def H2 : Prop := ∀ a : ℕ, a % 1020 = 606 → a % 38 ∈ ({8, 10} : Finset ℕ) →
    a % 46 ∈ ({10, 22, 34} : Finset ℕ) → C a (a + 49) ≤ 14

theorem main : H1 → H2 → OMA.R_mo_388795_R2.H1 := by
  intro h1 h2 a _ hr
  have cases : a % 1020 = 306 ∨ a % 1020 = 366 ∨ a % 1020 = 606 ∨ a % 1020 = 666 := by
    simpa using hr
  have amod := Nat.mod_le a 1020
  have ha : 306 ≤ a := by omega
  have he : a % 2 = 0 := by omega
  have h19 := check19 ⟨a % 38, by omega⟩ (by simp; omega)
  have h23 := check23 ⟨a % 46, by omega⟩ (by simp; omega)
  have hb19 := window_le_wheel a 19 ha (by decide) (by decide)
  have hb23 := window_le_wheel a 23 ha (by decide) (by decide)
  rcases cases with hc | hc | hc | hc
  · exact hb19.trans (by simpa [hc] using h19.1)
  · by_cases hs : a % 38 ∈ ({18, 20} : Finset ℕ)
    · by_cases ht : a % 46 ∈ ({10, 22, 34} : Finset ℕ)
      · exact h1 a hc hs ht
      · exact hb23.trans (by simpa [hc] using (h23 ht).1)
    · exact hb19.trans (by simpa [hc] using h19.2.2.1 (by simpa [bad19] using hs))
  · by_cases hs : a % 38 ∈ ({8, 10} : Finset ℕ)
    · by_cases ht : a % 46 ∈ ({10, 22, 34} : Finset ℕ)
      · exact h2 a hc hs ht
      · exact hb23.trans (by simpa [hc] using (h23 ht).2)
    · exact hb19.trans (by simpa [hc] using h19.2.2.2 (by simpa [bad19] using hs))
  · exact hb19.trans (by simpa [hc] using h19.2.1)

end OMA.R_mo_388795_R2_H1_R1

#print axioms OMA.R_mo_388795_R2_H1_R1.main
