import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime

namespace HaslerF11Small

theorem p319489 : Nat.Prime 319489 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=23) (factorization:=[(2,13),(3,1),(13,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

theorem p974849 : Nat.Prime 974849 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,13),(7,1),(17,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem p67003 : Nat.Prime 67003 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(13,1),(859,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem p10781 : Nat.Prime 10781 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,2),(5,1),(7,2),(11,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem p21563 : Nat.Prime 21563 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(10781,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact by norm_num
    · exact p10781
  · decide +kernel

private theorem p136752547 : Nat.Prime 136752547 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,1),(151,1),(21563,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact p21563
  · decide +kernel

theorem p167988556341760475137 : Nat.Prime 167988556341760475137 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,14),(3,1),(373,1),(67003,1),(136752547,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact p67003
    · exact p136752547
  · decide +kernel

private theorem p50527 : Nat.Prime 50527 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(7,1),(401,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem p2021081 : Nat.Prime 2021081 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(50527,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact p50527
  · decide +kernel

private theorem p3781909 : Nat.Prime 3781909 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,2),(13,1),(8081,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem p91722533083549 : Nat.Prime 91722533083549 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,2),(3,1),(2021081,1),(3781909,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact p2021081
    · exact p3781909
  · decide +kernel

theorem p3560841906445833920513 : Nat.Prime 3560841906445833920513 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,13),(7,1),(677,1),(91722533083549,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact p91722533083549
  · decide +kernel

end HaslerF11Small
