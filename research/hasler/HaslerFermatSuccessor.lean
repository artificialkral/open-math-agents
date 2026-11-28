import HaslerMinimalComplement

namespace HaslerFermatSuccessor

open private transport local41 obstruct from HaslerMinimalComplement

private theorem candidate_residue {q k D X x a r : ℕ} (hk : 1 < k) (hq : 0 < q)
    (hc : 2^D-1 = (k-1)*(X+1)) (hx : X ≡ x [MOD q]) (ha : 2^D ≡ a [MOD q])
    (hcert : ∀ i : Fin q, (x+1)*i.val ≡ a+x [MOD q] → i.val = r) :
    k % q = r := by
  have hprod : (X+1)*k = 2^D+X := by
    have hs : k-1+1 = k := Nat.sub_add_cancel hk.le
    have ht : 2^D-1+1 = 2^D := Nat.sub_add_cancel (Nat.one_le_pow D 2 (by decide))
    nlinarith
  apply hcert ⟨k%q, Nat.mod_lt _ hq⟩
  exact (((hx.add_right 1).symm.mul (Nat.mod_modEq k q))).trans
    (hprod ▸ ha.add hx)

/-- A freely varying Mersenne exponent and omitted Fermat layer.
In the first two valuation classes 13 or 41 always obstructs the quadratic test. -/
theorem low_index {k t u : ℕ} (hk : 1 < k) (ht : 0 < t) (hu : 3 ≤ u)
    (hc : 2^(2^t)-1 = (k-1)*(2^(2^u)+1))
    (hind : (u%2 = 0 ∧ 2 ∣ t) ∨ (u%4 = 1 ∧ 4 ∣ t)) :
    ¬ orderOf (2 : ZMod (k^2+1)) ∣ k := by
  intro hs
  let v := (2:ℕ)^u
  let D := (2:ℕ)^t
  have hv : 8 ≤ v := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hu
  have hv4 : v ≡ 0 [MOD 4] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega : 2 ≤ u))
  rcases hind with ⟨hu2,ht2⟩ | ⟨hu4,ht4⟩
  · have ht' : 2 ≤ t := Nat.le_of_dvd ht ht2
    have hD : 4 ≤ D := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ht'
    have hD2 : D ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 2 ht.ne')
    have hv2 : v ≡ 0 [MOD 2] := hv4.of_dvd (by decide)
    have hX3 : (2:ℕ)^v ≡ 1 [MOD 3] := transport (Nat.zero_le v) hv2 (by decide) (by decide)
    have hA3 : 2^D ≡ 1 [MOD 3] := transport (Nat.zero_le D) hD2 (by decide) (by decide)
    have hr3 := candidate_residue hk (by decide : 0 < 3) hc hX3 hA3 (r := 1) (by decide)
    have hv12 : v ≡ 4 [MOD 12] := transport (b := 2) (l := 2) (by omega) hu2 (by decide) (by decide)
    have hD12 : D ≡ 4 [MOD 12] := transport ht' (l := 2)
      ((Nat.modEq_zero_iff_dvd.mpr ht2).trans (by decide)) (by decide) (by decide)
    have hX : (2:ℕ)^v ≡ 3 [MOD 13] := transport (by omega) hv12 (by decide) (by decide)
    have hA : 2^D ≡ 3 [MOD 13] := transport hD hD12 (by decide) (by decide)
    have hr := candidate_residue hk (by decide : 0 < 13) hc hX hA (r := 8) (by decide)
    have hm : k ≡ 8 [MOD 13] := hr
    have hq : 13 ∣ k^2+1 := Nat.modEq_zero_iff_dvd.mp (((hm.pow 2).add_right 1).trans (by decide))
    have ho : orderOf (2 : ZMod 13) = 12 := (orderOf_eq_iff (by decide : 0 < 12)).mpr
      ⟨by decide, by intro i hi hz; interval_cases i <;> decide⟩
    exact obstruct hs hq (ho ▸ (by decide : 3 ∣ 12)) (by omega)
  · have ht' : 4 ≤ t := Nat.le_of_dvd ht ht4
    have hD : 16 ≤ D := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ht'
    have hD4 : D ≡ 0 [MOD 4] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega : 2 ≤ t))
    have hX5 : (2:ℕ)^v ≡ 1 [MOD 5] := transport (Nat.zero_le v) hv4 (by decide) (by decide)
    have hA5 : 2^D ≡ 1 [MOD 5] := transport (Nat.zero_le D) hD4 (by decide) (by decide)
    have hr5 := candidate_residue hk (by decide : 0 < 5) hc hX5 hA5 (r := 1) (by decide)
    have hu5 : 5 ≤ u := by omega
    have hv20 : v ≡ 12 [MOD 20] := transport hu5 (l := 4) hu4 (by decide) (by decide)
    have hv12 : 12 ≤ v := (by decide : 12 ≤ 2^5).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hu5)
    have hD20 : D ≡ 16 [MOD 20] := transport ht' (l := 4)
      ((Nat.modEq_zero_iff_dvd.mpr ht4).trans (by decide)) (by decide) (by decide)
    have hX : (2:ℕ)^v ≡ 37 [MOD 41] := transport hv12 hv20 (by decide) (by decide)
    have hA : 2^D ≡ 18 [MOD 41] := transport hD hD20 (by decide) (by decide)
    have hr := candidate_residue hk (by decide : 0 < 41) hc hX hA (r := 9) (by decide)
    have hm : k ≡ 9 [MOD 41] := hr
    have hq : 41 ∣ k^2+1 := Nat.modEq_zero_iff_dvd.mp (((hm.pow 2).add_right 1).trans (by decide))
    exact obstruct hs hq local41 (by omega)

end HaslerFermatSuccessor
#print axioms HaslerFermatSuccessor.low_index
