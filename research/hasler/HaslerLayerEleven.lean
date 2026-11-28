import HaslerLayerCheck

namespace HaslerLayerEleven
open private subproducts from HaslerSixCofactor
open private children occurs low nine ten small_primes nine_primes ten_primes rejected rejected_false from HaslerLayerCheck

set_option exponentiation.threshold 4096

private def parents : List ℕ :=
  ((subproducts (low++nine)).map (255*·)).filter fun A => (A+1)%2048==0

private def tops : List ℕ := (subproducts ten).filter (1<·)

private def passes (b : ℕ) : Bool :=
  parents.all fun A => let k:=A*b+1; k==2^2048 || rejected k

private theorem block_0 : passes (tops[0]!) = true := by decide +kernel
private theorem block_1 : passes (tops[1]!) = true := by decide +kernel
private theorem block_2 : passes (tops[2]!) = true := by decide +kernel
private theorem block_3 : passes (tops[3]!) = true := by decide +kernel
private theorem block_4 : passes (tops[4]!) = true := by decide +kernel
private theorem block_5 : passes (tops[5]!) = true := by decide +kernel
private theorem block_6 : passes (tops[6]!) = true := by decide +kernel
private theorem block_7 : passes (tops[7]!) = true := by decide +kernel
private theorem block_8 : passes (tops[8]!) = true := by decide +kernel
private theorem block_9 : passes (tops[9]!) = true := by decide +kernel
private theorem block_10 : passes (tops[10]!) = true := by decide +kernel
private theorem block_11 : passes (tops[11]!) = true := by decide +kernel
private theorem block_12 : passes (tops[12]!) = true := by decide +kernel
private theorem block_13 : passes (tops[13]!) = true := by decide +kernel
private theorem block_14 : passes (tops[14]!) = true := by decide +kernel

private theorem covers {b : ℕ} (hb : b∈tops) : passes b=true := by
  obtain ⟨i,hi,hv⟩ := List.getElem_of_mem hb
  have hn : tops.length=15 := by decide
  have ht : i<15 := by omega
  have hf : ∀ j : Fin 15, passes (tops[j.val]!)=true := by
    intro j
    fin_cases j
    · exact block_0
    · exact block_1
    · exact block_2
    · exact block_3
    · exact block_4
    · exact block_5
    · exact block_6
    · exact block_7
    · exact block_8
    · exact block_9
    · exact block_10
    · exact block_11
    · exact block_12
    · exact block_13
    · exact block_14
  have hh : passes (tops[i]!)=true := hf ⟨i,ht⟩
  rwa [getElem!_pos tops i hi,hv] at hh

/-- At exact predecessor order 2048 the only admissible value is 2^2048. -/
theorem at_2048 {k : ℕ} (hk : 1<k) (hd : orderOf (2:ZMod (k-1))=2048)
    (hdk : 2048∣k) (h : k^4-1∣2^k-1) : k=2^2048 := by
  have hpr : ∀ q∈low++nine, Nat.Prime q := by
    intro q hq
    exact (List.mem_append.mp hq).elim (small_primes q) (nine_primes q)
  have hm := occurs (t:=10) (by decide) hk hd hdk (low++nine) ten hpr ten_primes (by decide) (by decide)
  obtain ⟨A,ha,hAk⟩ := List.mem_flatMap.mp hm
  obtain ⟨B,hB,he⟩ := List.mem_map.mp hAk
  have hx := List.all_eq_true.mp (covers hB) A ha
  change ((A*B+1==2^2048) || rejected (A*B+1))=true at hx
  rw [he, rejected_false hk ((by decide : 2∣2048).trans hdk) h] at hx
  simpa using hx

end HaslerLayerEleven
#print axioms HaslerLayerEleven.at_2048