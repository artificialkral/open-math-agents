import HaslerComplementAllIndices

namespace HaslerAdjacentOmissions
set_option exponentiation.threshold 1024
open private order_test from HaslerOrderInterface

/-- The index class I=3 mod 4 with two adjacent omitted layers fails
at eleven, irrespective of the height of the diagonal candidate. -/
theorem eleven {I k : ℕ} (hI : I%4=3) (hk : 1 < k)
    (hc : let X := 2^(2^I); (k-1)*((X+1)*(X^2+1))=2^X-1) :
    11 ∣ k+1 ∧ ¬11 ∣ 2^k-1 := by
  let s := 2^I
  let X := 2^s
  have hs4 : 4 ∣ s := pow_dvd_pow 2 (by omega : 2 ≤ I)
  have hX4 : 4 ∣ X := pow_dvd_pow 2 (by have := I.lt_two_pow_self; dsimp [s];omega : 2 ≤ s)
  have hnat : (k-1)*((X+1)*(X^2+1))+1=2^X := hc ▸ Nat.sub_add_cancel (Nat.one_le_pow X 2 (by decide))
  have power10 {n : ℕ} (hn : 2 ≤ n) (hn4 : n%4=0) : 2^n ≡ 6 [MOD 10] := by
    obtain ⟨r,hr⟩ : 4 ∣ n := Nat.dvd_of_mod_eq_zero hn4
    have hr1 : 1 ≤ r := by omega
    have hh (j : ℕ) : 2^(4*(j+1)) ≡ 6 [MOD 10] := by
      induction j with
      | zero => decide
      | succ j ih =>
        rw [Nat.mul_succ,pow_add]
        exact (ih.mul_right _).trans (by decide)
    simpa only [Nat.sub_add_cancel hr1,←hr] using hh (r-1)
  have sx : s ≡ 8 [MOD 10] := by
    have hh (j : ℕ) : 2^(4*j+3) ≡ 8 [MOD 10] := by
      induction j with
      | zero => decide
      | succ j ih =>
        rw [show 4*(j+1)+3=4*j+3+4 by omega,pow_add]
        exact (ih.mul_right _).trans (by decide)
    change 2^I ≡ 8 [MOD 10]
    convert hh (I/4) using 2; omega
  have sy : X ≡ 6 [MOD 10] := power10 (by have := I.lt_two_pow_self; dsimp [s];omega)
    (Nat.mod_eq_zero_of_dvd hs4)
  have cast11 : (X:ZMod 11)=3 := by
    change ((2^s : ℕ):ZMod 11)=3
    push_cast; rw [pow_eq_pow_of_modEq sx (by decide : (2:ZMod 11)^10=1)];decide
  have he11 : (2:ZMod 11)^X=9 := by
    rw [pow_eq_pow_of_modEq sy (by decide : (2:ZMod 11)^10=1)];decide
  have h11 := congrArg (fun z : ℕ ↦ (z:ZMod 11)) hnat
  push_cast [Nat.cast_sub hk.le] at h11
  rw [cast11,he11] at h11
  have hl : 11 ∣ k+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast
    linear_combination (norm := (ring_nf; reduce_mod_char)) (8:ZMod 11)*h11)
  have pow5 {a : ℕ} (ha : 4 ∣ a) : (2:ZMod 5)^a=1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (by decide : (2:ZMod 5)^4=1)).trans ha)
  have h5 := congrArg (fun z : ℕ ↦ (z:ZMod 5)) hnat
  push_cast [Nat.cast_sub hk.le] at h5
  have hx5 : (X:ZMod 5)=1 := by change ((2^s : ℕ):ZMod 5)=1;push_cast;exact pow5 hs4
  rw [hx5,pow5 hX4] at h5
  have h5k : (k:ZMod 5)=1 := by linear_combination (norm := (ring_nf; reduce_mod_char)) (4:ZMod 5)*h5
  refine ⟨hl,fun h ↦ ?_⟩
  have hp := (order_test 11 k).mpr h
  have hten : orderOf (2:ZMod 11)=10 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    intro p hprime hpd
    have hp2 : p=2 ∨ p=5 := by
      have h := hprime.dvd_mul.mp (show p ∣ 2*5 from hpd)
      exact h.imp ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp)
        ((Nat.prime_dvd_prime_iff_eq hprime (by decide : Nat.Prime 5)).mp)
    rcases hp2 with rfl|rfl <;> decide
  rw [hten] at hp
  exact (by decide : (1:ZMod 5) ≠ 0) (h5k.symm.trans ((ZMod.natCast_eq_zero_iff k 5).mpr ((by decide : 5 ∣ 10).trans hp)))

/-- A two-layer counterexample to using only the auxiliary index divisors
of D-1. Both successors are coprime even to their full common probe. -/
theorem missed_by_full_modulus :
    let X := (256:ℕ)
    let k := (2^X-1)/((X+1)*(X^2+1))+1
    let U := 2^(2*(X-1))+1
    orderOf (2:ZMod (k-1))=X ∧ k%512=256 ∧ k/256>1 ∧
    U.Coprime ((k+1)*(k^2+1)) ∧ 11 ∣ k+1 ∧ ¬11 ∣ 2^k-1 := by
  intro X k U
  have hd : orderOf (2:ZMod (k-1))=X := by
    apply orderOf_eq_of_pow_and_pow_div_prime
    · exact orderOf_dvd_iff_pow_eq_one.mp ((order_test (k-1) X).mpr (by decide))
    · intro p hp hpd
      have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (show p ∣ 2^8 from hpd))
      subst p
      intro hh
      exact (by decide : ¬k-1 ∣ 2^(X/2)-1) ((order_test _ _).mp (orderOf_dvd_of_pow_eq_one hh))
  obtain ⟨hla,hlb⟩ := eleven (I:=3) (k:=k) (by decide) (by decide) (by decide)
  exact ⟨hd,by decide,by decide,by decide,hla,hlb⟩

end HaslerAdjacentOmissions
#print axioms HaslerAdjacentOmissions.eleven
#print axioms HaslerAdjacentOmissions.missed_by_full_modulus
