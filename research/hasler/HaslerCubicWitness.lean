import HaslerEisensteinJacobi
import HaslerEisensteinTransfer
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID

open NumberField
namespace HaslerCubicWitness
open private order_test from HaslerOrderInterface
attribute [local instance] IsCyclotomicExtension.Rat.three_pid

/-- A divisor in the Eisenstein integers that has incompatible residues
at 2 and 3 forces a prime of the rational integer with a factor of
three in the multiplicative order of two. -/
theorem witness {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {N : ℕ} (hN : 0<N) (hs : ∀ q : ℕ, q.Prime → q∣N → q≠2 ∧ 3∣q-1)
    {α : 𝓞 K} (hα : α∣(N:𝓞 K))
    (hbad : ∀ (u : (𝓞 K)ˣ) (β : 𝓞 K), α=(u:𝓞 K)*β →
      (2:𝓞 K)∣β-1 → (∃ n : ℤ,(3:𝓞 K)∣β-(n:𝓞 K)) → False) :
    ∃ q : ℕ, q.Prime ∧ q∣N ∧ 3∣orderOf (2:ZMod q) := by
  by_contra h
  have split (q : ℕ) (hp : q.Prime) (hd : q∣N) :
      ∃ J L : 𝓞 K, (q:𝓞 K)=J*L ∧ Irreducible J ∧ Irreducible L ∧
        (2:𝓞 K)∣J-1 ∧ (2:𝓞 K)∣L-1 ∧ (3:𝓞 K)∣J+1 ∧ (3:𝓞 K)∣L+1 := by
    have hn : ¬3∣orderOf (2:ZMod q) := fun hh => h ⟨q,hp,hd,hh⟩
    have hc := hs q hp hd
    have ht := (order_test q (orderOf (2:ZMod q))).mp (dvd_refl _)
    obtain ⟨J,L,he,hJ,hL,hj2,hl2,hj3,hl3⟩ :=
      HaslerEisensteinJacobi.normalized_of_period (K:=K) hp hc.1 hn hc.2 ht
    exact (show ∃ J L : 𝓞 K, (q:𝓞 K)=J*L ∧ Irreducible J ∧ Irreducible L ∧
      (2:𝓞 K)∣J-1 ∧ (2:𝓞 K)∣L-1 ∧ (3:𝓞 K)∣J+1 ∧ (3:𝓞 K)∣L+1 from
      ⟨J,L,he,hJ.irreducible,hL.irreducible,hj2,hl2,hj3,hl3⟩)
  obtain ⟨u,β,hu,hβ,n,_,hn⟩ := HaslerEisensteinTransfer.transfer hN split hα
  exact hbad u β hu hβ ⟨n,hn⟩

/-- This single prime rules out a period coprime to three for any
multiple of the norm. -/
theorem obstructs {q N n : ℕ} (hqn : q∣N) (ho : 3∣orderOf (2:ZMod q))
    (hn : ¬3∣n) : ¬N∣2^n-1 :=
  fun hh => hn (ho.trans ((order_test q n).mpr (hqn.trans hh)))

end HaslerCubicWitness
#print axioms HaslerCubicWitness.witness
#print axioms HaslerCubicWitness.obstructs