import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime

namespace HaslerFermatNine
open Mathlib.Tactic.Primality

private theorem prime_68659 : Nat.Prime 68659 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(11443,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_173897 : Nat.Prime 173897 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(21737,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_204707 : Nat.Prime 204707 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(19,1),(5387,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_212923 : Nat.Prime 212923 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,3),(3943,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_594163 : Nat.Prime 594163 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,3),(11003,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_1746751 : Nat.Prime 1746751 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,3),(17,1),(137,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

theorem prime_2424833 : Nat.Prime 2424833 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,16),(37,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_2865899 : Nat.Prime 2865899 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(204707,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_204707
  · decide +kernel

private theorem prime_8094811 : Nat.Prime 8094811 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(47,1),(5741,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_9446329 : Nat.Prime 9446329 := by
  apply prime_of_lucasCheck (a:=17) (factorization:=[(2,3),(3,3),(101,1),(433,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_37785317 : Nat.Prime 37785317 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(9446329,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact by norm_num
    · exact prime_9446329
  · decide +kernel

private theorem prime_40644377 : Nat.Prime 40644377 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(71,1),(163,1),(439,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_45177623 : Nat.Prime 45177623 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,1),(47,1),(68659,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_68659
  · decide +kernel

private theorem prime_82488781 : Nat.Prime 82488781 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,5),(5,1),(11,1),(1543,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_1084262953 : Nat.Prime 1084262953 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(45177623,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_45177623
  · decide +kernel

private theorem prime_12088361983 : Nat.Prime 12088361983 := by
  apply prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(19,1),(37,1),(2865899,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_2865899
  · decide +kernel

private theorem prime_41856465617 : Nat.Prime 41856465617 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(7,3),(487,1),(15661,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_72174509311 : Nat.Prime 72174509311 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(11299,1),(212923,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_212923
  · decide +kernel

private theorem prime_7871739519977 : Nat.Prime 7871739519977 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(26041,1),(37785317,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_37785317
  · decide +kernel

private theorem prime_17338437577121 : Nat.Prime 17338437577121 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(5,1),(11,1),(1217,1),(8094811,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_8094811
  · decide +kernel

private theorem prime_47967509597083 : Nat.Prime 47967509597083 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(191,1),(41856465617,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_41856465617
  · decide +kernel

private theorem prime_1143290228161321 : Nat.Prime 1143290228161321 := by
  apply prime_of_lucasCheck (a:=26) (factorization:=[(2,3),(3,2),(5,1),(29,1),(101,1),(1084262953,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_1084262953
  · decide +kernel

private theorem prime_53531740710344629 : Nat.Prime 53531740710344629 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(31,1),(47967509597083,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_47967509597083
  · decide +kernel

private theorem prime_514601075709020317 : Nat.Prime 514601075709020317 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(594163,1),(72174509311,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_594163
    · exact prime_72174509311
  · decide +kernel

private theorem prime_1392542208042011209 : Nat.Prime 1392542208042011209 := by
  apply prime_of_lucasCheck (a:=11) (factorization:=[(2,3),(3,5),(7,1),(13,1),(7871739519977,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_7871739519977
  · decide +kernel

private theorem prime_43226490359557706629 : Nat.Prime 43226490359557706629 := by
  apply prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(7,1),(514601075709020317,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_514601075709020317
  · decide +kernel

private theorem prime_3088888502468305782559 : Nat.Prime 3088888502468305782559 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(59,1),(163,1),(53531740710344629,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_53531740710344629
  · decide +kernel

theorem prime_7455602825647884208337395736200454918783366342657 : Nat.Prime 7455602825647884208337395736200454918783366342657 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,11),(19,1),(47,1),(82488781,1),(1143290228161321,1),(43226490359557706629,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_82488781
    · exact prime_1143290228161321
    · exact prime_43226490359557706629
  · decide +kernel

private theorem prime_16975143302271505426897585653131126520182328037821729720833840187223 : Nat.Prime 16975143302271505426897585653131126520182328037821729720833840187223 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,3),(13,1),(1531,1),(173897,1),(1746751,1),(12088361983,1),(1392542208042011209,1),(3088888502468305782559,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_173897
    · exact prime_1746751
    · exact prime_12088361983
    · exact prime_1392542208042011209
    · exact prime_3088888502468305782559
  · decide +kernel

theorem prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 : Nat.Prime 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,11),(1129,1),(26813,1),(40644377,1),(17338437577121,1),(16975143302271505426897585653131126520182328037821729720833840187223,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_40644377
    · exact prime_17338437577121
    · exact prime_16975143302271505426897585653131126520182328037821729720833840187223
  · decide +kernel

end HaslerFermatNine
#print axioms HaslerFermatNine.prime_2424833
#print axioms HaslerFermatNine.prime_7455602825647884208337395736200454918783366342657
#print axioms HaslerFermatNine.prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
