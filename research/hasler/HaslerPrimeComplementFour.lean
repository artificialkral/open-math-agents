import HaslerPrimeComplementStructure
import HaslerFourResidualLayers

namespace HaslerFourResidualLayers
open HaslerFivePartial (layer remainder)
open HaslerFermatWitnesses (surplus)

/-- A prime complementary factor in an internal, previously unclassified five-order
case forces two different new primes in its top layer and two different new primes
in strictly earlier remaining Fermat factors. -/
theorem prime_complement {t B C k : ℕ} (ht : 13≤t) (hu : t≤16) (hB : 1<B)
    (hf : B*C=layer t) (hk : k=65535*B+1) (hc : C.Prime)
    (ha : k^4-1∣2^k-1) (hi : k^4-1∣2^(2^t)-1) :
    14≤t ∧ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      ({p,C,q,r}:Finset ℕ).card=4 ∧ p∣B ∧ q∣k+1 ∧ r∣k^2+1 ∧
      p*C∣remainder t ∧ q*r∣surplus (t-1) :=
  HaslerPrimeComplementStructure.four_from ht hu hB hf hk hc ha hi
    (three ht hu hB (hf ▸ dvd_mul_right _ _) hk ha hi)

/-- Consequences stated directly for a nonpower satisfying the original quartic
test, with at most five distinct local orders on its predecessor. -/
theorem five_order_consequences {k t : ℕ} (hk : 1<k) (hd : orderOf (2:ZMod (k-1))=2^t)
    (hc : (HaslerLayerSupport.periods (k-1)).card≤5) (ha : k^4-1∣2^k-1)
    (hn : ¬∃ a : ℕ, k=2^a) :
    13≤t ∧ t≤16 ∧
    (∀ n : ℕ, n=k+1 ∨ n=k^2+1 → ∃ q : ℕ, q.Prime ∧ q∣n ∧ ¬q∣(HaslerFermatSuccessors.known t).prod ∧
      (q∣surplus t ∨ ¬orderOf (2:ZMod q)∣2^t)) ∧
    (k^4-1∣2^(2^t)-1 → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
      p∣k-1 ∧ q∣k+1 ∧ r∣k^2+1 ∧ p*q*r∣surplus t) := by
  rcases HaslerFiveLayers.remaining hk hd hc ha with h|h|h|h|⟨ht,hu,B,hB,hF,he⟩
  · exact (hn ⟨4,h⟩).elim
  · exact (hn ⟨8,h⟩).elim
  · exact (hn ⟨16,h⟩).elim
  · exact (hn ⟨32,h⟩).elim
  refine ⟨ht,hu,fun _ h => successor ht hu hB hF he ha h,?_⟩
  intro hi
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr,hpb,hqk,hrk,_,huv⟩ := three ht hu hB hF he ha hi
  refine ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr,?_,hqk,hrk,huv⟩
  rw [he,Nat.add_sub_cancel]; exact hpb.trans (dvd_mul_left _ _)

end HaslerFourResidualLayers
#print axioms HaslerFourResidualLayers.prime_complement
#print axioms HaslerFourResidualLayers.five_order_consequences
