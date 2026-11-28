import HaslerOrderInterface
import Batteries.Tactic.OpenPrivate

namespace HaslerLocalWitness
open private order_test from HaslerOrderInterface

/-- A failing proposed period fails at a prime of the modulus whenever an
accepted exponent is coprime to the modulus. This also covers E=0 and N=1. -/
theorem failure {N k E : ℕ} (hc : N.Coprime k) (hk : N ∣ 2^k-1)
    (hE : ¬ N ∣ 2^E-1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ orderOf (2:ZMod q) ∣ k ∧ ¬ orderOf (2:ZMod q) ∣ E := by
  have hpos : 0<k := by
    by_contra! hz
    have h0 : k=0 := by omega
    have h1 : N=1 := by simpa [h0] using hc
    exact hE (by rw [h1]; exact one_dvd _)
  let D := orderOf (2:ZMod N)
  have hnot : ¬D ∣ E := fun h => hE ((order_test N E).mp h)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd E D] at hnot
  push Not at hnot
  obtain ⟨p,e,hp,hd,he⟩ := hnot
  have hepos : 0<e := by
    by_contra! hz
    exact he (by simp [show e=0 by omega])
  obtain ⟨q,hq,hqN,hql⟩ := HaslerPartial.prime_order_witness hpos hc hk hp hepos hd
  exact ⟨q,hq,hqN,(order_test q k).mpr (hqN.trans hk),fun h => he (hql.trans h)⟩

/-- A positive dyadic exponent of the exact order is attained in full at
a prime of the modulus. No accepted Hasler exponent is needed. -/
theorem dyadic_exact {N e : ℕ} (he : 0<e) (hD : orderOf (2:ZMod N)=2^e) :
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ orderOf (2:ZMod q)=2^e := by
  have hpass : N ∣ 2^(2^e)-1 := (order_test N _).mp (hD ▸ dvd_refl _)
  have hodd : ¬ 2 ∣ N := by
    intro h2
    have hz := (order_test 2 _).mpr (h2.trans hpass)
    have h := orderOf_dvd_iff_pow_eq_one.mp hz
    rw [show (2:ZMod 2)=0 by decide,zero_pow (pow_ne_zero _ (by decide : (2:ℕ)≠0))] at h
    exact zero_ne_one h
  have hc : N.Coprime (2^e) := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm.pow_right e
  obtain ⟨q,hq,hqN,hd⟩ := HaslerPartial.prime_order_witness
    (pow_pos (by decide) _) hc hpass Nat.prime_two he (hD ▸ dvd_refl _)
  exact ⟨q,hq,hqN,Nat.dvd_antisymm ((order_test q _).mpr (hqN.trans hpass)) hd⟩

#print axioms failure
#print axioms dyadic_exact
end HaslerLocalWitness