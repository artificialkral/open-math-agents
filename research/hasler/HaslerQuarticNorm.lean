import HaslerNoncubeWitness
import HaslerInternalSubgroup

namespace HaslerQuarticNorm
open private order_test from HaslerOrderInterface
open HaslerBinaryCubic HaslerEisensteinResidues

/-- If an obstructed primitive norm divides an admissible quartic,
some prime in that norm transfers the entire 3-part of q-1 into k. -/
theorem local_prime {a b k : ℕ} (hab : a.Coprime b) (hc : residue a b ∈ obstructed)
    (hd : N a b∣k^4-1) (h : k^4-1∣2^k-1) :
    ∃ q : ℕ, q.Prime ∧ q∣N a b ∧ 3∣q-1 ∧ (¬∃ x : ZMod q,x^3=2) ∧
      ∀ s : ℕ, 3^s∣q-1 → 3^s∣k := by
  obtain ⟨q,hq,hn,hcube,horder⟩ := HaslerNoncubeWitness.twelve_classes hab hc
  have h6 := (coprime_six_iff _ _).mpr (class_certificate.1 hc)
  have h3 := (HaslerEisensteinResidues.prime_split hab h6 hq hn).2
  exact ⟨q,hq,hn,h3,hcube,fun s hs => (horder s hs).trans ((order_test _ _).mpr (hn.trans (hd.trans h)))⟩

/-- The norm need not lie in one neighbor: divisibility of the
product of all three is already impossible in H2. -/
theorem h2 {k t : ℕ} (hk : 1<k) (h4 : 4∣k)
    (hd : orderOf (2:ZMod (k-1))=2^t) (hdk : 2^t∣k)
    (hp : orderOf (2:ZMod (k+1))∣k) (hs : orderOf (2:ZMod (k^2+1))∣k)
    {a b : ℕ} (hab : a.Coprime b) (hc : residue a b ∈ obstructed) :
    ¬N a b∣k^4-1 := by
  intro hdiv
  have hN := (HaslerOrderInterface.admissible_iff_three_orders hk ((by decide : 2∣4).trans h4)).mpr
    ⟨hd ▸ hdk,hp,hs⟩
  obtain ⟨q,_,_,h3,_,hforce⟩ := local_prime hab hc hdiv hN
  have h3k : 3∣k := hforce 1 (by simpa only [pow_one] using h3)
  have hpred := HaslerInternalSubgroup.predecessor_three hk h4 hd
  omega

end HaslerQuarticNorm
#print axioms HaslerQuarticNorm.local_prime
#print axioms HaslerQuarticNorm.h2