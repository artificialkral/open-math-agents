import HaslerOrder4096Row00
import HaslerOrder4096Row01
import HaslerOrder4096Row02
import HaslerOrder4096Row03
import HaslerOrder4096Row04
import HaslerOrder4096Row05
import HaslerOrder4096Row06
import HaslerOrder4096Row07
import HaslerOrder4096Row08
import HaslerOrder4096Row09
import HaslerOrder4096Row10
import HaslerOrder4096Row11
import HaslerOrder4096Row12
import HaslerOrder4096Row13
import HaslerOrder4096Row14
import HaslerOrder4096Row15
import HaslerOrder4096Row16
import HaslerOrder4096Row17
import HaslerOrder4096Row18
import HaslerOrder4096Row19
import HaslerOrder4096Row20
import HaslerOrder4096Row21
import HaslerOrder4096Row22
import HaslerOrder4096Row23
import HaslerOrder4096Row24
import HaslerOrder4096Row25
import HaslerOrder4096Row26
import HaslerOrder4096Row27
import HaslerOrder4096Row28
import HaslerOrder4096Row29
import HaslerOrder4096Row30
import HaslerRemainingH2
import HaslerH1MersenneOrders

namespace HaslerOrder4096
open HaslerTopCofactorTest
open private order_test from HaslerOrderInterface
open private period from HaslerH1MersenneOrders

set_option exponentiation.threshold 65536

/-- Sizes of the two lists in the complete certificate. -/
theorem table_size : parents.length=7168 ∧ tops.length=31 ∧ parents.length*tops.length=222208 := by
  decide +kernel

/-- The predecessor order 4096 forces the pure solution even with no
bound on the number or sizes of prime divisors of the predecessor. -/
theorem at_4096 {k : ℕ} (hk : 1<k) (hd : orderOf (2:ZMod (k-1))=4096)
    (h : k^4-1∣2^k-1) : k=2^4096 := by
  have hdk : 4096∣k := hd ▸ (order_test (k-1) k).mpr (HaslerPartial.sub_one_dvd_of_divisibility h)
  obtain ⟨A,ha,b,hb,hk'⟩ := components hk hd hdk
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hb
  have hn : tops.length=31 := by decide +kernel
  have hcases : ∀ j : Fin 31, ∃ w, check (A*tops[j.val]!+1) w=true := by
    intro j
    fin_cases j
    · exact case00 ha
    · exact case01 ha
    · exact case02 ha
    · exact case03 ha
    · exact case04 ha
    · exact case05 ha
    · exact case06 ha
    · exact case07 ha
    · exact case08 ha
    · exact case09 ha
    · exact case10 ha
    · exact case11 ha
    · exact case12 ha
    · exact case13 ha
    · exact case14 ha
    · exact case15 ha
    · exact case16 ha
    · exact case17 ha
    · exact case18 ha
    · exact case19 ha
    · exact case20 ha
    · exact case21 ha
    · exact case22 ha
    · exact case23 ha
    · exact case24 ha
    · exact case25 ha
    · exact case26 ha
    · exact case27 ha
    · exact case28 ha
    · exact case29 ha
    · exact case30 ha
  have hh := hcases ⟨i,by omega⟩
  change ∃ w, check (A*tops[i]!+1) w=true at hh
  rw [getElem!_pos tops i hi,he,hk'] at hh
  obtain ⟨w,hw⟩ := hh
  exact sound hk ((by decide : 2∣4096).trans hdk) h hw

/-- The sole candidate at this exact period actually satisfies both tests. -/
theorem exact_4096 {k : ℕ} (hk : 1<k) :
    (orderOf (2:ZMod (k-1))=4096 ∧ k^4-1∣2^k-1) ↔ k=2^4096 := by
  constructor
  · rintro ⟨hd,h⟩
    exact at_4096 hk hd h
  · rintro rfl
    refine ⟨period rfl,HaslerPartial.pow_two_divisibility_iff.mpr ?_⟩
    change 2^14∣(2:ℕ)^4096
    exact pow_dvd_pow 2 (by decide : 14≤4096)

/-- Any mixed counterexample in H2 has dyadic predecessor order at least 8192. -/
theorem thirteen_le {k t : ℕ} (hk : 1<k) (hd : orderOf (2:ZMod (k-1))=2^t)
    (h : k^4-1∣2^k-1) (hm : ¬ ∃ a : ℕ, k=2^a) : 13≤t := by
  have hdk : 2^t∣k := hd ▸ (order_test (k-1) k).mpr (HaslerPartial.sub_one_dvd_of_divisibility h)
  have ht : 5≤t := by
    by_contra! hh
    exact hm (HaslerPartial.power_two_of_small_period hk h
      (HaslerPartial.predecessor_dvd_mersenne_of_dyadic_order hd (by omega : t≤4)))
  have he := even_iff_two_dvd.mp (HaslerPartial.even_of_divisibility hk h)
  have ho := (HaslerOrderInterface.admissible_iff_three_orders hk he).mp h
  obtain ⟨_,_,_,_,_,_,ht10,_⟩ := HaslerRemainingH2.remaining ht hk hd hdk ho.2.1 ho.2.2 hm
  by_contra! hh
  interval_cases t
  · exact hm ⟨1024,HaslerLayerCheck.at_1024 hk hd hdk h⟩
  · exact hm ⟨2048,HaslerLayerEleven.at_2048 hk hd hdk h⟩
  · exact hm ⟨4096,at_4096 hk hd h⟩

end HaslerOrder4096
#print axioms HaslerOrder4096.table_size
#print axioms HaslerOrder4096.at_4096
#print axioms HaslerOrder4096.exact_4096
#print axioms HaslerOrder4096.thirteen_le
