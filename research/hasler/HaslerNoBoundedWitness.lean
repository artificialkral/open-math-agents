import HaslerFiniteTests

namespace HaslerFiniteTests
open private order_test from HaslerOrderInterface

/-- No fixed bound on the tested divisors of k^4-1 can prove H2, even when combined
with the exact dyadic predecessor order. This includes composite moduli and prime powers. -/
theorem bounded_divisors (N H : ℕ) :
    ∃ k t : ℕ, H<k ∧ 1<k ∧ orderOf (2:ZMod (k-1))=2^t ∧ 2^t∣k ∧
      (¬∃ a : ℕ, k=2^a) ∧ ∀ n≤N, n∣k^4-1 → n∣2^k-1 := by
  let L := N.factorial
  obtain ⟨k,t,hH,hgt,ho,hdk,hn,hg⟩ := fixed_modulus L (H+2) (Nat.factorial_pos _)
  have ht : t≠0 := by
    rintro rfl
    have hd := (order_test (k-1) 1).mp (show orderOf (2:ZMod (k-1))∣1 by rw [ho,pow_zero])
    have h1 := Nat.dvd_one.mp (show k-1∣1 from hd)
    omega
  have he := (dvd_pow_self 2 ht).trans hdk
  have h4 := (dvd_pow_self k (by decide : 4≠0))
  have hs4 : 0<k^4-1 := Nat.sub_pos_of_lt (one_lt_pow₀ hgt (by decide))
  refine ⟨k,t,by omega,hgt,ho,hdk,hn,?_⟩
  intro n hnN hd
  have hp := Nat.pos_of_dvd_of_pos hd hs4
  have hc : Nat.Coprime 2 n := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    have h1 := h.trans hd
    have h2 := he.trans h4
    omega
  have hphi := Nat.ModEq.pow_totient hc
  have hb := (Nat.modEq_iff_dvd' (Nat.one_le_pow n.totient 2 (by decide))).mp hphi.symm
  have hfac : n.totient∣L := Nat.dvd_factorial (Nat.totient_pos.mpr hp) ((Nat.totient_le n).trans hnN)
  have hW := hb.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hfac)
  exact ((Nat.dvd_gcd hd hW).trans hg).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.gcd_dvd_left k L))

end HaslerFiniteTests
#print axioms HaslerFiniteTests.bounded_divisors
