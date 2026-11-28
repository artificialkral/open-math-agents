import HaslerTwelfthCore
import HaslerFivePartial

set_option exponentiation.threshold 4096

namespace HaslerFiveLayers
open HaslerLayerSupport
open private order_test from HaslerOrderInterface

private theorem short_powers {j : ℕ} (hj : 2≤j) (hh : j≤5) :
    2^(2^j)=16 ∨ 2^(2^j)=256 ∨ 2^(2^j)=65536 ∨ 2^(2^j)=4294967296 := by
  interval_cases j <;> decide

/-- Complete classification with at most five local orders, apart from
proper attachments to the single core 65535 at four specific Fermat indices. -/
theorem remaining {k t : ℕ} (hk : 1<k) (hd : orderOf (2:ZMod (k-1))=2^t)
    (hc : (periods (k-1)).card≤5) (h : k^4-1∣2^k-1) :
    k=16 ∨ k=256 ∨ k=65536 ∨ k=4294967296 ∨
    (13≤t ∧ t≤16 ∧ ∃ B : ℕ, 1<B ∧ B∣2^(2^(t-1))+1 ∧ k=65535*B+1) := by
  have hdk : 2^t∣k := hd ▸ (order_test (k-1) k).mpr (HaslerPartial.sub_one_dvd_of_divisibility h)
  have he := even_iff_two_dvd.mp (HaslerPartial.even_of_divisibility hk h)
  by_cases hp : ∃ a : ℕ, k=2^a
  · obtain ⟨a,rfl⟩ := hp
    obtain ⟨j,hj,rfl⟩ := HaslerPartial.classification_of_power_two h
    rw [HaslerFourLayers.count] at hc
    exact (short_powers hj hc).imp_right (fun h1 => h1.imp_right (fun h2 => h2.imp_right Or.inl))
  have ht : 5≤t := by
    by_contra! hh
    exact hp (HaslerPartial.power_two_of_small_period hk h
      (HaslerPartial.predecessor_dvd_mersenne_of_dyadic_order hd (by omega : t≤4)))
  have ho := (HaslerOrderInterface.admissible_iff_three_orders hk he).mp h
  obtain ⟨_,_,_,_,_,_,ht10,_⟩ := HaslerRemainingH2.remaining ht hk hd hdk ho.2.1 ho.2.2 hp
  have ht12 : 12≤t := by
    by_contra! hh
    interval_cases t
    · exact hp ⟨1024,HaslerLayerCheck.at_1024 hk hd hdk h⟩
    · exact hp ⟨2048,HaslerLayerEleven.at_2048 hk hd hdk h⟩
  obtain ⟨B,hB,hf,hcases⟩ := five_layers hk ht10 hd hdk hc
  have hnt : t ≠ 12 := by
    rintro rfl
    rcases hcases with ⟨ha,_⟩|⟨ha,_⟩
    · exact no_twelfth (Or.inl rfl) hB hf (by omega : k=65535*B+1) hk he h
    · exact no_twelfth (Or.inr rfl) hB hf (by omega : k=17156507434233855*B+1) hk he h
  rcases hcases with ⟨ha,ht16⟩|⟨_,htlow⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,ht16,B,hB,hf,by omega⟩)))
  · exact False.elim (hnt (Nat.le_antisymm htlow ht12))

/-- A counterexample with at most five local orders factors a remaining
Fermat cofactor nontrivially between the two sides of its top layer. -/
theorem counterexample_splits {k t : ℕ} (hk : 1<k) (hd : orderOf (2:ZMod (k-1))=2^t)
    (hc : (periods (k-1)).card≤5) (h : k^4-1∣2^k-1) (hn : ¬∃ a : ℕ, k=2^a) :
    13≤t ∧ t≤16 ∧ ∃ B C p q : ℕ, k=65535*B+1 ∧ B*C=HaslerFivePartial.layer t ∧
      p.Prime ∧ q.Prime ∧ p∣B ∧ q∣C ∧ p∣HaslerFivePartial.remainder t ∧
      q∣HaslerFivePartial.remainder t ∧ ¬p∣(HaslerFivePartial.published t).prod ∧
      ¬q∣(HaslerFivePartial.published t).prod ∧ (p≠q ∨ p^2∣2^(p-1)-1) := by
  rcases remaining hk hd hc h with h1|h2|h3|h4|⟨ht,ht',B,hB,hF,hkB⟩
  · exact (hn ⟨4,h1⟩).elim
  · exact (hn ⟨8,h2⟩).elim
  · exact (hn ⟨16,h3⟩).elim
  · exact (hn ⟨32,h4⟩).elim
  obtain ⟨C,hC⟩ := hF
  obtain ⟨p,q,hh⟩ := HaslerFivePartial.unknown_split ht ht' hB hC.symm (hkB ▸ h)
  exact ⟨ht,ht',B,C,p,q,hkB,hC.symm,hh⟩

end HaslerFiveLayers
#print axioms HaslerFiveLayers.counterexample_splits
#print axioms HaslerFiveLayers.remaining