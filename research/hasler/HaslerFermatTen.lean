import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime

namespace HaslerFermatTen
open Mathlib.Tactic.Primality

private theorem prime_30467 : Nat.Prime 30467 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(15233,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_30661 : Nat.Prime 30661 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5,1),(7,1),(73,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_32531 : Nat.Prime 32531 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(3253,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_33647 : Nat.Prime 33647 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(16823,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_48563 : Nat.Prime 48563 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(24281,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_49499 : Nat.Prime 49499 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(24749,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_55109 : Nat.Prime 55109 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(23,1),(599,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_65063 : Nat.Prime 65063 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(32531,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact by norm_num
    · exact prime_32531
  · decide +kernel

private theorem prime_73387 : Nat.Prime 73387 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,5),(151,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_94561 : Nat.Prime 94561 := by
  apply prime_of_lucasCheck (a:=14) (factorization:=[(2,5),(3,1),(5,1),(197,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_97127 : Nat.Prime 97127 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(48563,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact by norm_num
    · exact prime_48563
  · decide +kernel

private theorem prime_98999 : Nat.Prime 98999 := by
  apply prime_of_lucasCheck (a:=19) (factorization:=[(2,1),(49499,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact by norm_num
    · exact prime_49499
  · decide +kernel

private theorem prime_133691 : Nat.Prime 133691 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(29,1),(461,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_172969 : Nat.Prime 172969 := by
  apply prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(7207,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_182803 : Nat.Prime 182803 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(30467,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_30467
  · decide +kernel

private theorem prime_433639 : Nat.Prime 433639 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(24091,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_567367 : Nat.Prime 567367 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(94561,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_94561
  · decide +kernel

private theorem prime_714851 : Nat.Prime 714851 := by
  apply prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(5,2),(17,1),(29,2)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_896299 : Nat.Prime 896299 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(13,1),(11491,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_923851 : Nat.Prime 923851 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(5,2),(2053,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_937789 : Nat.Prime 937789 := by
  apply prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(17,1),(4597,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_1566451 : Nat.Prime 1566451 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(5,2),(59,2)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_1670477 : Nat.Prime 1670477 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(37,1),(11287,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_5543107 : Nat.Prime 5543107 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(923851,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_923851
  · decide +kernel

private theorem prime_7715261 : Nat.Prime 7715261 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(7,1),(55109,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_55109
  · decide +kernel

private theorem prime_29144639 : Nat.Prime 29144639 := by
  apply prime_of_lucasCheck (a:=19) (factorization:=[(2,1),(109,1),(133691,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_133691
  · decide +kernel

theorem prime_45592577 : Nat.Prime 45592577 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,12),(11131,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_58289279 : Nat.Prime 58289279 := by
  apply prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(29144639,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact by norm_num
    · exact prime_29144639
  · decide +kernel

private theorem prime_113394107 : Nat.Prime 113394107 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(59,1),(107,1),(1283,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_247576297 : Nat.Prime 247576297 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(11,1),(937789,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_937789
  · decide +kernel

private theorem prime_440762327 : Nat.Prime 440762327 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(2269,1),(97127,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_97127
  · decide +kernel

private theorem prime_760347109 : Nat.Prime 760347109 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,3),(827,1),(8513,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_1419127849 : Nat.Prime 1419127849 := by
  apply prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,2),(97,1),(317,1),(641,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_2606220457 : Nat.Prime 2606220457 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(7,1),(1237,1),(12541,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_2644573963 : Nat.Prime 2644573963 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(440762327,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_440762327
  · decide +kernel

theorem prime_6487031809 : Nat.Prime 6487031809 := by
  apply prime_of_lucasCheck (a:=7) (factorization:=[(2,14),(3,2),(29,1),(37,1),(41,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_7626424609 : Nat.Prime 7626424609 := by
  apply prime_of_lucasCheck (a:=7) (factorization:=[(2,5),(3,2),(11,1),(37,1),(65063,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_65063
  · decide +kernel

private theorem prime_16429769149 : Nat.Prime 16429769149 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(13,1),(19,1),(5543107,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_5543107
  · decide +kernel

private theorem prime_20182599193 : Nat.Prime 20182599193 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(7,1),(1637,1),(73387,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_73387
  · decide +kernel

private theorem prime_39612207521 : Nat.Prime 39612207521 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(5,1),(247576297,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_247576297
  · decide +kernel

private theorem prime_87812296841 : Nat.Prime 87812296841 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(37,1),(83,1),(714851,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_714851
  · decide +kernel

private theorem prime_7644570022961 : Nat.Prime 7644570022961 := by
  apply prime_of_lucasCheck (a:=12) (factorization:=[(2,4),(5,1),(13,1),(59,1),(139,1),(896299,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_896299
  · decide +kernel

private theorem prime_20994469986131 : Nat.Prime 20994469986131 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(53,1),(39612207521,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_39612207521
  · decide +kernel

private theorem prime_57662565234361 : Nat.Prime 57662565234361 := by
  apply prime_of_lucasCheck (a:=14) (factorization:=[(2,3),(3,1),(5,1),(19,1),(701,1),(4261,1),(8467,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · decide +kernel

private theorem prime_730567303036321 : Nat.Prime 730567303036321 := by
  apply prime_of_lucasCheck (a:=17) (factorization:=[(2,5),(3,1),(5,1),(31,1),(137,1),(10651,1),(33647,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_33647
  · decide +kernel

private theorem prime_5661052561487399 : Nat.Prime 5661052561487399 := by
  apply prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(31,1),(1566451,1),(58289279,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_1566451
    · exact prime_58289279
  · decide +kernel

private theorem prime_267469547623308941 : Nat.Prime 267469547623308941 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(7,2),(13,1),(20994469986131,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_20994469986131
  · decide +kernel

private theorem prime_16797752261121603367 : Nat.Prime 16797752261121603367 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,3),(7,1),(883,1),(2939,1),(98999,1),(172969,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_98999
    · exact prime_172969
  · decide +kernel

private theorem prime_1926479779699993203941 : Nat.Prime 1926479779699993203941 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(1670477,1),(57662565234361,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_1670477
    · exact prime_57662565234361
  · decide +kernel

private theorem prime_18840862799165386003967 : Nat.Prime 18840862799165386003967 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3187,1),(12641,1),(30661,1),(7626424609,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_30661
    · exact prime_7626424609
  · decide +kernel

private theorem prime_61079941560567467588443 : Nat.Prime 61079941560567467588443 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(7,1),(211,1),(2606220457,1),(2644573963,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_2606220457
    · exact prime_2644573963
  · decide +kernel

private theorem prime_255900734834578468272217 : Nat.Prime 255900734834578468272217 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,2),(1553,1),(113394107,1),(20182599193,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_113394107
    · exact prime_20182599193
  · decide +kernel

private theorem prime_1863139489794563759054173 : Nat.Prime 1863139489794563759054173 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,3),(13,1),(79,1),(16797752261121603367,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_16797752261121603367
  · decide +kernel

private theorem prime_256472179311495542956445939 : Nat.Prime 256472179311495542956445939 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(1021,1),(16429769149,1),(7644570022961,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_16429769149
    · exact prime_7644570022961
  · decide +kernel

private theorem prime_5186980339588065505206817633 : Nat.Prime 5186980339588065505206817633 := by
  apply prime_of_lucasCheck (a:=10) (factorization:=[(2,5),(3,1),(29,1),(1863139489794563759054173,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_1863139489794563759054173
  · decide +kernel

private theorem prime_119712037827286598938432440936829 : Nat.Prime 119712037827286598938432440936829 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(9127,1),(567367,1),(1926479779699993203941,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_567367
    · exact prime_1926479779699993203941
  · decide +kernel

private theorem prime_211898520832851652018708913943317 : Nat.Prime 211898520832851652018708913943317 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(1459,1),(5186980339588065505206817633,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_5186980339588065505206817633
  · decide +kernel

private theorem prime_304910397901531269264567700073759 : Nat.Prime 304910397901531269264567700073759 := by
  apply prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(13,1),(182803,1),(87812296841,1),(730567303036321,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_182803
    · exact prime_87812296841
    · exact prime_730567303036321
  · decide +kernel

private theorem prime_88760571989907265022120275813485569 : Nat.Prime 88760571989907265022120275813485569 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,10),(1419127849,1),(61079941560567467588443,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact prime_1419127849
    · exact prime_61079941560567467588443
  · decide +kernel

theorem prime_4659775785220018543264560743076778192897 : Nat.Prime 4659775785220018543264560743076778192897 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,12),(3,1),(5639,1),(8231,1),(433639,1),(18840862799165386003967,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_433639
    · exact prime_18840862799165386003967
  · decide +kernel

private theorem prime_9409853205696664168149671432955079744397 : Nat.Prime 9409853205696664168149671432955079744397 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7715261,1),(304910397901531269264567700073759,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact by norm_num
    · exact prime_7715261
    · exact prime_304910397901531269264567700073759
  · decide +kernel

private theorem prime_3035625952640765962086368602839492329385321995258480540549 : Nat.Prime 3035625952640765962086368602839492329385321995258480540549 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,2),(13,1),(2371,1),(5661052561487399,1),(88760571989907265022120275813485569,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_5661052561487399
    · exact prime_88760571989907265022120275813485569
  · decide +kernel

private theorem prime_21014737139156086365509400019795978246705779843330697799891230652189207470396514322958290676782759071 : Nat.Prime 21014737139156086365509400019795978246705779843330697799891230652189207470396514322958290676782759071 := by
  apply prime_of_lucasCheck (a:=53) (factorization:=[(2,1),(5,1),(267469547623308941,1),(255900734834578468272217,1),(256472179311495542956445939,1),(119712037827286598938432440936829,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_267469547623308941
    · exact prime_255900734834578468272217
    · exact prime_256472179311495542956445939
    · exact prime_119712037827286598938432440936829
  · decide +kernel

theorem prime_130439874405488189727484768796509903946608530841611892186895295776832416251471863574140227977573104895898783928842923844831149032913798729088601617946094119449010595906710130531906171018354491609619193912488538116080712299672322806217820753127014424577 : Nat.Prime 130439874405488189727484768796509903946608530841611892186895295776832416251471863574140227977573104895898783928842923844831149032913798729088601617946094119449010595906710130531906171018354491609619193912488538116080712299672322806217820753127014424577 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,13),(3,1),(13,1),(23,1),(29,1),(6329,1),(760347109,1),(211898520832851652018708913943317,1),(9409853205696664168149671432955079744397,1),(3035625952640765962086368602839492329385321995258480540549,1),(21014737139156086365509400019795978246705779843330697799891230652189207470396514322958290676782759071,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_760347109
    · exact prime_211898520832851652018708913943317
    · exact prime_9409853205696664168149671432955079744397
    · exact prime_3035625952640765962086368602839492329385321995258480540549
    · exact prime_21014737139156086365509400019795978246705779843330697799891230652189207470396514322958290676782759071
  · decide +kernel

end HaslerFermatTen
#print axioms HaslerFermatTen.prime_45592577
#print axioms HaslerFermatTen.prime_6487031809
#print axioms HaslerFermatTen.prime_4659775785220018543264560743076778192897
#print axioms HaslerFermatTen.prime_130439874405488189727484768796509903946608530841611892186895295776832416251471863574140227977573104895898783928842923844831149032913798729088601617946094119449010595906710130531906171018354491609619193912488538116080712299672322806217820753127014424577
