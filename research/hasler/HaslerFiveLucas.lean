import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime

namespace HaslerFiveLucas
open Mathlib.Tactic.Primality

private theorem prime_13903 : Nat.Prime 13903 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,1),(331,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_14431 : Nat.Prime 14431 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(13,1),(37,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_18451 : Nat.Prime 18451 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(5,2),(41,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_50153 : Nat.Prime 50153 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(6269,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_55921 : Nat.Prime 55921 := by
  apply prime_of_lucasCheck (a:=21) (factorization:=[(2,4),(3,1),(5,1),(233,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_89413 : Nat.Prime 89413 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(7451,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

theorem prime_114689 : Nat.Prime 114689 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,14),(7,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_166081 : Nat.Prime 166081 := by
  apply prime_of_lucasCheck (a:=19) (factorization:=[(2,6),(3,1),(5,1),(173,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_184511 : Nat.Prime 184511 := by
  apply prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(5,1),(18451,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime_18451
  · decide +kernel

private theorem prime_188107 : Nat.Prime 188107 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(107,1),(293,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_211153 : Nat.Prime 211153 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,1),(53,1),(83,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_269281 : Nat.Prime 269281 := by
  apply prime_of_lucasCheck (a:=7) (factorization:=[(2,5),(3,2),(5,1),(11,1),(17,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_357653 : Nat.Prime 357653 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(89413,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · norm_num
    · exact prime_89413
  · decide +kernel

private theorem prime_369023 : Nat.Prime 369023 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(184511,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · norm_num
    · exact prime_184511
  · decide +kernel

private theorem prime_518411 : Nat.Prime 518411 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(47,1),(1103,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_553309 : Nat.Prime 553309 := by
  apply prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(7,2),(941,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_752107 : Nat.Prime 752107 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(103,1),(1217,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_879919 : Nat.Prime 879919 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(13,1),(29,1),(389,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_1001017 : Nat.Prime 1001017 := by
  apply prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,2),(13903,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime_13903
  · decide +kernel

private theorem prime_1230263 : Nat.Prime 1230263 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(11,1),(55921,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime_55921
  · decide +kernel

private theorem prime_1331471 : Nat.Prime 1331471 := by
  apply prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(7,1),(23,1),(827,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_1435009 : Nat.Prime 1435009 := by
  apply prime_of_lucasCheck (a:=17) (factorization:=[(2,7),(3,1),(37,1),(101,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_1706227 : Nat.Prime 1706227 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(199,1),(1429,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_5613799 : Nat.Prime 5613799 := by
  apply prime_of_lucasCheck (a:=15) (factorization:=[(2,1),(3,1),(179,1),(5227,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_9959563 : Nat.Prime 9959563 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(553309,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime_553309
  · decide +kernel

private theorem prime_25830163 : Nat.Prime 25830163 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(1435009,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime_1435009
  · decide +kernel

theorem prime_26017793 : Nat.Prime 26017793 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,16),(397,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_29521841 : Nat.Prime 29521841 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(5,1),(369023,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime_369023
  · decide +kernel

private theorem prime_51309697 : Nat.Prime 51309697 := by
  apply prime_of_lucasCheck (a:=7) (factorization:=[(2,7),(3,1),(41,1),(3259,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

theorem prime_63766529 : Nat.Prime 63766529 := by
  apply prime_of_lucasCheck (a:=13) (factorization:=[(2,16),(7,1),(139,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_239121529 : Nat.Prime 239121529 := by
  apply prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(37,1),(269281,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_269281
  · decide +kernel

private theorem prime_525050549 : Nat.Prime 525050549 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(11,1),(2687,1),(4441,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

theorem prime_1214251009 : Nat.Prime 1214251009 := by
  apply prime_of_lucasCheck (a:=7) (factorization:=[(2,21),(3,1),(193,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime_2937316727 : Nat.Prime 2937316727 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(2833,1),(518411,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime_518411
  · decide +kernel

private theorem prime_4687400219 : Nat.Prime 4687400219 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(6553,1),(357653,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime_357653
  · decide +kernel

private theorem prime_11924947963 : Nat.Prime 11924947963 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(3989,1),(166081,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_166081
  · decide +kernel

private theorem prime_149211834097 : Nat.Prime 149211834097 := by
  apply prime_of_lucasCheck (a:=15) (factorization:=[(2,4),(3,1),(13,1),(239121529,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_239121529
  · decide +kernel

theorem prime_190274191361 : Nat.Prime 190274191361 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,14),(5,1),(11,1),(211153,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_211153
  · decide +kernel

private theorem prime_1069660739759 : Nat.Prime 1069660739759 := by
  apply prime_of_lucasCheck (a:=17) (factorization:=[(2,1),(13,1),(73,1),(563,1),(1001017,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1001017
  · decide +kernel

theorem prime_2710954639361 : Nat.Prime 2710954639361 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,16),(5,1),(11,1),(752107,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_752107
  · decide +kernel

private theorem prime_11878566851267 : Nat.Prime 11878566851267 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(19,1),(563,1),(631,1),(879919,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_879919
  · decide +kernel

private theorem prime_19912076130313 : Nat.Prime 19912076130313 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,2),(59,1),(4687400219,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4687400219
  · decide +kernel

private theorem prime_643620696810643 : Nat.Prime 643620696810643 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(127,1),(50153,1),(5613799,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_50153
    · exact prime_5613799
  · decide +kernel

private theorem prime_716834740691269 : Nat.Prime 716834740691269 := by
  apply prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,2),(19912076130313,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime_19912076130313
  · decide +kernel

theorem prime_1256132134125569 : Nat.Prime 1256132134125569 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,14),(7,2),(53,1),(29521841,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_29521841
  · decide +kernel

theorem prime_2327042503868417 : Nat.Prime 2327042503868417 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,17),(14431,1),(1230263,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · norm_num
    · exact prime_14431
    · exact prime_1230263
  · decide +kernel

private theorem prime_761145015334071629 : Nat.Prime 761145015334071629 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13,1),(1439,1),(3463,1),(2937316727,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2937316727
  · decide +kernel

theorem prime_2663848877152141313 : Nat.Prime 2663848877152141313 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,17),(19,1),(1069660739759,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime_1069660739759
  · decide +kernel

theorem prime_3603109844542291969 : Nat.Prime 3603109844542291969 := by
  apply prime_of_lucasCheck (a:=11) (factorization:=[(2,19),(3,1),(4363,1),(525050549,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_525050549
  · decide +kernel

private theorem prime_8717008205877092841673 : Nat.Prime 8717008205877092841673 := by
  apply prime_of_lucasCheck (a:=10) (factorization:=[(2,3),(3,2),(188107,1),(643620696810643,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime_188107
    · exact prime_643620696810643
  · decide +kernel

theorem prime_319546020820551643220672513 : Nat.Prime 319546020820551643220672513 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,19),(51309697,1),(11878566851267,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · norm_num
    · exact prime_51309697
    · exact prime_11878566851267
  · decide +kernel

private theorem prime_28246612675007822109321610217 : Nat.Prime 28246612675007822109321610217 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(41,1),(4651,1),(25830163,1),(716834740691269,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_25830163
    · exact prime_716834740691269
  · decide +kernel

theorem prime_168768817029516972383024127016961 : Nat.Prime 168768817029516972383024127016961 := by
  apply prime_of_lucasCheck (a:=21) (factorization:=[(2,17),(5,1),(7,1),(53,1),(97,1),(181,1),(199,1),(1331471,1),(149211834097,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1331471
    · exact prime_149211834097
  · decide +kernel

private theorem prime_17353230210429594579133099699123162989482444520899 : Nat.Prime 17353230210429594579133099699123162989482444520899 := by
  apply prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(31,1),(487,1),(1706227,1),(11924947963,1),(28246612675007822109321610217,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1706227
    · exact prime_11924947963
    · exact prime_28246612675007822109321610217
  · decide +kernel

theorem prime_116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 := by
  apply prime_of_lucasCheck (a:=5) (factorization:=[(2,16),(3,3),(9959563,1),(761145015334071629,1),(8717008205877092841673,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime_9959563
    · exact prime_761145015334071629
    · exact prime_8717008205877092841673
  · decide +kernel

theorem prime_568630647535356955169033410940867804839360742060818433 : Nat.Prime 568630647535356955169033410940867804839360742060818433 := by
  apply prime_of_lucasCheck (a:=3) (factorization:=[(2,15),(17353230210429594579133099699123162989482444520899,1)])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · norm_num
    · exact prime_17353230210429594579133099699123162989482444520899
  · decide +kernel

end HaslerFiveLucas
#print axioms HaslerFiveLucas.prime_114689
#print axioms HaslerFiveLucas.prime_26017793
#print axioms HaslerFiveLucas.prime_63766529
#print axioms HaslerFiveLucas.prime_190274191361
#print axioms HaslerFiveLucas.prime_1256132134125569
#print axioms HaslerFiveLucas.prime_568630647535356955169033410940867804839360742060818433
#print axioms HaslerFiveLucas.prime_2710954639361
#print axioms HaslerFiveLucas.prime_2663848877152141313
#print axioms HaslerFiveLucas.prime_3603109844542291969
#print axioms HaslerFiveLucas.prime_319546020820551643220672513
#print axioms HaslerFiveLucas.prime_116928085873074369829035993834596371340386703423373313
#print axioms HaslerFiveLucas.prime_1214251009
#print axioms HaslerFiveLucas.prime_2327042503868417
#print axioms HaslerFiveLucas.prime_168768817029516972383024127016961