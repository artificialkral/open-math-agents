import HaslerOcticSupplement
import Mathlib.Tactic.Primality.Lucas

namespace HaslerSixteenthCharacter
open Mathlib.Tactic.Primality (powMod powMod_def prime_of_lucasCheck)

private theorem p10698403 : Nat.Prime 10698403 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(11,1),(13,1),(37,1),(337,1)])
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

private theorem first_prime : Nat.Prime 2547617753 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(29,2),(277,1),(1367,1)])
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

private theorem second_prime : Nat.Prime 42793613 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(10698403,1)])
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact Nat.prime_two
    · exact p10698403
  · decide +kernel

private theorem prime_pair {p n a b : ℕ} (hp : p.Prime)
    (h : Mathlib.Tactic.Primality.lucasCheck n 3 [(2,a),(p,b)]=true) : n.Prime := by
  apply prime_of_lucasCheck _ h
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  exact hq.elim (fun he ↦ he ▸ Nat.prime_two) (fun he ↦ he ▸ hp)

private theorem residue {n e v : ℕ} (hv : v<n) (h : powMod 2 e n=v) :
    (2:ℕ)^e ≡ v [MOD n] := by
  change 2^e%n = v%n
  rw [Nat.mod_eq_of_lt hv,←powMod_def,h]

/-- Even with the same exact dyadic factor, the complete top Fermat divisor,
prime odd part, and both successors prime, the sixteenth-power character
of two at the quadratic successor can have either sign. -/
theorem opposite_signs :
    ∃ p r : ℕ, let k := 32*p; let l := 32*r
      p.Prime ∧ r.Prime ∧ Odd p ∧ Odd r ∧ 65537∣k-1 ∧ 65537∣l-1 ∧
      (k+1).Prime ∧ (k^2+1).Prime ∧ (l+1).Prime ∧ (l^2+1).Prime ∧
      2^(k^2/16) ≡ 1 [MOD k^2+1] ∧ 2^(l^2/16) ≡ l^2 [MOD l^2+1] := by
  refine ⟨2547617753,42793613,first_prime,second_prime,by decide,by decide,
    by decide,by decide,?_,?_,?_,?_,?_,?_⟩
  · exact prime_pair (a:=5) (b:=1) first_prime (by decide +kernel)
  · exact prime_pair (a:=10) (b:=2) first_prime (by decide +kernel)
  · exact prime_pair (a:=5) (b:=1) second_prime (by decide +kernel)
  · exact prime_pair (a:=10) (b:=2) second_prime (by decide +kernel)
  · exact residue (by decide) (by decide +kernel)
  · exact residue (by decide) (by decide +kernel)

end HaslerSixteenthCharacter
#print axioms HaslerSixteenthCharacter.opposite_signs
