import HaslerOrderCases
import HaslerCofactor65537
import HaslerMergedLadder

namespace HaslerH2OrbitExclusion

/-- A test at any level, even above the actual dyadic order. Exponents
are reduced modulo 2^s before computing the gcd. -/
theorem necessary_level {k m a t s : ℕ} (hk : 1 < k) (he : k = m*2^a)
    (hm : 0 < m) (hs : 2 ≤ s) (ha : s+2 ≤ a)
    (hd : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k) :
    2^(s+2) ∣ (m*2^(a%2^s)-1).gcd (2^(2^s)-1)+1 := by
  let d := (2:ℕ)^s
  let N := 2^d-1
  have hper : (2:ℕ)^d ≡ 1 [MOD N] :=
    (Nat.modEq_of_dvd' (Nat.one_le_pow d 2 (by decide)) (dvd_refl N)).symm
  have hred : 2^a ≡ 2^(a%d) [MOD N] := by
    calc
      2^a = (2^d)^(a/d)*2^(a%d) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      _ ≡ _ [MOD N] := by simpa only [one_pow,one_mul] using (hper.pow (a/d)).mul_right (2^(a%d))
  have hkred : k ≡ m*2^(a%d) [MOD N] := he ▸ hred.mul_left m
  have hg := (hkred.sub hk.le (Nat.mul_pos hm (pow_pos (by decide) _))
    (Nat.ModEq.rfl : 1 ≡ 1 [MOD N])).gcd_eq
  have hdiv : 2^(s+2) ∣ k := he ▸ (pow_dvd_pow 2 ha).trans (dvd_mul_left _ _)
  change 2^(s+2) ∣ (m*2^(a%d)-1).gcd N+1
  rw [← hg]
  by_cases hst : s < t
  · exact HaslerPartial.h2_strong_ladder hk hs hst hd hdk hdiv
  · have hn : k-1 ∣ N := HaslerPartial.predecessor_dvd_mersenne_of_dyadic_order hd (by omega : t ≤ s)
    rw [Nat.gcd_eq_left hn,Nat.sub_add_cancel hk.le]
    exact hdiv

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 65536

private def passes15 (j : ℕ) : Bool :=
  (((65537*2^(16*j+15)-1).gcd (2^32768-1)+1)%131072 == 0)

private theorem certificate15 : (List.range 2048).any passes15 = false := by decide

private theorem transfer {m b i N : ℕ} (hm : 0 < m) (hb : 0 < b)
    (h : m ≡ b [MOD N]) :
    (m*2^i-1).gcd N = (b*2^i-1).gcd N :=
  ((h.mul_right (2^i)).sub (Nat.mul_pos hm (pow_pos (by decide) _))
    (Nat.mul_pos hb (pow_pos (by decide) _)) (Nat.ModEq.rfl : 1 ≡ 1 [MOD N])).gcd_eq

open private gcd_certificate from HaslerCofactor65537 in
/-- An entire progression of cofactors is impossible, uniformly in the
size of the period. Neither successor order occurs in the hypotheses. -/
theorem forbidden_progression {k m a t : ℕ} (hk : 1 < k) (he : k = m*2^a)
    (hm : 0 < m) (hclass : m ≡ 65537 [MOD 2^32768-1]) (ha : 17 ≤ a)
    (hd : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k) : False := by
  have hdiv : 2^256-1 ∣ (2:ℕ)^32768-1 := by
    rw [show (2:ℕ)^32768 = (2^256)^128 by rw [← pow_mul]]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  have h8 := necessary_level hk he hm (by decide : 2 ≤ 8) (by omega) hd hdk
  change 1024 ∣ (m*2^(a%256)-1).gcd (2^256-1)+1 at h8
  rw [transfer hm (by decide : 0 < 65537) (hclass.of_dvd hdiv)] at h8
  have hrem := Nat.mod_eq_zero_of_dvd ((by decide : 512 ∣ 1024).trans h8)
  have h16 := gcd_certificate ⟨a%256,Nat.mod_lt _ (by decide)⟩ (by
    change ((65537*2^(a%256)-1).gcd (2^256-1))%512 = 511
    omega)
  change a%256%16 = 15 at h16
  rw [Nat.mod_mod_of_dvd a (by decide : 16 ∣ 256)] at h16
  have hf := necessary_level hk he hm (by decide : 2 ≤ 15) ha hd hdk
  change 131072 ∣ (m*2^(a%32768)-1).gcd (2^32768-1)+1 at hf
  rw [transfer hm (by decide : 0 < 65537) hclass] at hf
  let j := a%32768/16
  have h16' := (Nat.mod_mod_of_dvd a (by decide : 16 ∣ 32768)).trans h16
  have hrepr : a%32768 = 16*j+15 := by dsimp [j]; omega
  have hj : j ∈ List.range 2048 := List.mem_range.mpr (by dsimp [j]; omega)
  rw [hrepr] at hf
  have hpass : passes15 j = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hf)
  have htrue := List.any_eq_true.mpr ⟨j,hj,hpass⟩
  rw [certificate15] at htrue
  contradiction

/-- Exclude the entire first odd cofactor above the earlier 65536 cutoff. -/
theorem no_H2_65537 {k a t : ℕ} (hk : 1 < k) (he : k = 65537*2^a) (ht : 5 ≤ t)
    (hd : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k)
    (hp : orderOf (2 : ZMod (k+1)) ∣ k) (hs : orderOf (2 : ZMod (k^2+1)) ∣ k) : False := by
  by_cases h9 : t ≤ 9
  · obtain ⟨u,hu⟩ := HaslerOrderCases.reduction_H2_through_nine hk ht h9 hd hdk hs
    have hv : 65537 ∣ 2^u := hu ▸ he ▸ dvd_mul_right _ _
    exact (by decide : ¬65537 ∣ 2) ((by norm_num : Nat.Prime 65537).dvd_of_dvd_pow hv)
  have hr := HaslerCofactor65537.H2_boundary hk he (by omega) hd hdk hp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have ha : 17 ≤ a := by omega
  exact forbidden_progression hk he (by decide) Nat.ModEq.rfl ha hd hdk

end HaslerH2OrbitExclusion

#print axioms HaslerH2OrbitExclusion.necessary_level
#print axioms HaslerH2OrbitExclusion.forbidden_progression
#print axioms HaslerH2OrbitExclusion.no_H2_65537
