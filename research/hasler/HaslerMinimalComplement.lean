import HaslerFermatBoundary
import HaslerMergedLadder

namespace HaslerMinimalComplement

open private order_test from HaslerOrderInterface

/-- A residue of a power beyond the first point of its cycle. This also
handles even moduli, where the base two is not a unit. -/
private theorem transport {n q l b r : ℕ} (hb : b ≤ n) (hn : n ≡ b [MOD l])
    (hcycle : (2:ℕ)^(b+l) ≡ 2^b [MOD q]) (hr : (2:ℕ)^b ≡ r [MOD q]) :
    (2:ℕ)^n ≡ r [MOD q] := by
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' hb).mp hn.symm
  have hi (v : ℕ) : (2:ℕ)^(b+l*v) ≡ 2^b [MOD q] := by
    induction v with
    | zero => simpa only [Nat.mul_zero, Nat.add_zero] using (Nat.ModEq.refl (2^b) : 2^b ≡ 2^b [MOD q])
    | succ v ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc,pow_add]
      exact (ih.mul_right (2^l)).trans (pow_add (2:ℕ) b l ▸ hcycle)
  rw [show n = b+l*v by omega]
  exact (hi v).trans hr

private theorem coordinate {q k D d a r : ℕ} (hk : 1 < k) (hq : 0 < q)
    (hc : 2^D-1 = (k-1)*(D+1)) (hd : D ≡ d [MOD q]) (ha : 2^D ≡ a [MOD q])
    (hcert : ∀ i : Fin q, (d+1)*i.val ≡ a+d [MOD q] → i.val = r) :
    k % q = r := by
  have hprod : (D+1)*k = 2^D+D := by
    have hs : k-1+1 = k := Nat.sub_add_cancel hk.le
    have ht : 2^D-1+1 = 2^D := Nat.sub_add_cancel (Nat.one_le_pow D 2 (by decide))
    nlinarith
  apply hcert ⟨k%q, Nat.mod_lt _ hq⟩
  exact (((hd.add_right 1).symm.mul (Nat.mod_modEq k q))).trans
    (hprod ▸ ha.add hd)

private theorem obstruct {k N q p : ℕ} (hN : orderOf (2 : ZMod N) ∣ k)
    (hq : q ∣ N) (hp : p ∣ orderOf (2 : ZMod q)) (hn : ¬ p ∣ k) : False :=
  hn (hp.trans ((order_test _ _).mpr (hq.trans ((order_test _ _).mp hN))))

private theorem local7 : 3 ∣ orderOf (2 : ZMod 7) := by
  have h : orderOf (2 : ZMod 7) = 3 := (orderOf_eq_iff (by decide : 0 < 3)).mpr
    ⟨by decide, by intro i hi hz; interval_cases i <;> decide⟩
  rw [h]
private theorem local41 : 5 ∣ orderOf (2 : ZMod 41) := by
  have h : orderOf (2 : ZMod 41) = 20 := (orderOf_eq_iff (by decide : 0 < 20)).mpr
    ⟨by decide, by intro i hi hz; interval_cases i <;> decide⟩
  rw [h]; decide
private theorem local103 : 3 ∣ orderOf (2 : ZMod 103) := by
  have h : orderOf (2 : ZMod 103) = 51 := (orderOf_eq_iff (by decide : 0 < 51)).mpr
    ⟨by decide, by intro i hi hz; interval_cases i <;> decide⟩
  rw [h]; decide

/-- For the least possible nontrivial complement, seven of the eight
residues of the tower index u fail one of the two actual successor tests. -/
theorem surviving_index {k u : ℕ} (hk : 1 < k) (hu : 3 ≤ u)
    (hc : 2^(2^(2^u))-1 = (k-1)*(2^(2^u)+1))
    (h15 : 15 ∣ k-1) (hp : orderOf (2 : ZMod (k+1)) ∣ k)
    (hs : orderOf (2 : ZMod (k^2+1)) ∣ k) : u%8 = 7 := by
  let t := (2:ℕ)^u
  let D := (2:ℕ)^t
  have ht8 : 8 ≤ t := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hu
  have ht8d : t ≡ 0 [MOD 8] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hu)
  have ht4d : t ≡ 4 [MOD 4] := (ht8d.of_dvd (by decide : 4 ∣ 8)).trans (by decide)
  have ht2d : t ≡ 0 [MOD 2] := ht8d.of_dvd (by decide)
  have hn3 : ¬ 3 ∣ k := by omega
  have hn5 : ¬ 5 ∣ k := by omega
  by_cases h2 : u%2 = 0
  · have ht : t ≡ 1 [MOD 3] := transport (b := 0) (l := 2) (by omega) h2 (by decide) (by decide)
    have hd : D ≡ 2 [MOD 7] := transport (l := 3) (by omega) ht (by decide) (by decide)
    have hd3 : D ≡ 1 [MOD 3] := transport (l := 2) (by omega) ht2d (by decide) (by decide)
    have ha : 2^D ≡ 2 [MOD 7] := transport (l := 3) (Nat.one_le_pow _ _ (by decide)) hd3 (by decide) (by decide)
    have hr := coordinate hk (by decide : 0 < 7) hc hd ha (r := 6) (by decide)
    exact False.elim (obstruct hp (show 7 ∣ k+1 by omega) local7 hn3)
  by_cases h4 : u%4 = 1
  · have hu5 : u ≡ 5 [MOD 4] := h4
    have ht : t ≡ 12 [MOD 20] := transport (by omega) hu5 (by decide) (by decide)
    have ht16 : 12 ≤ t := by
      have hh : 5 ≤ u := by omega
      exact (by decide : 12 ≤ 2^5).trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hh)
    have hd : D ≡ 37 [MOD 41] := transport ht16 ht (by decide) (by decide)
    have hd20 : D ≡ 16 [MOD 20] := transport (by omega) ht4d (by decide) (by decide)
    have h16 : 16 ≤ D := (by decide : 16 ≤ 2^8).trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ht8)
    have ha : 2^D ≡ 18 [MOD 41] := transport h16 hd20 (by decide) (by decide)
    have hr := coordinate hk (by decide : 0 < 41) hc hd ha (r := 9) (by decide)
    have hmod : k ≡ 9 [MOD 41] := hr
    have hq : 41 ∣ k^2+1 := Nat.modEq_zero_iff_dvd.mp (((hmod.pow 2).add_right 1).trans (by decide))
    exact False.elim (obstruct hs hq local41 hn5)
  by_contra h8
  have hu3 : u ≡ 3 [MOD 8] := show u%8 = 3 by omega
  have ht : t ≡ 8 [MOD 51] := transport hu hu3 (by decide) (by decide)
  have hd : D ≡ 50 [MOD 103] := transport ht8 ht (by decide) (by decide)
  have hd51 : D ≡ 1 [MOD 51] := transport (l := 8) (by omega) ht8d (by decide) (by decide)
  have ha : 2^D ≡ 2 [MOD 103] := transport (Nat.one_le_pow _ _ (by decide)) hd51 (by decide) (by decide)
  have hr := coordinate hk (by decide : 0 < 103) hc hd ha (r := 102) (by decide)
  exact obstruct hp (show 103 ∣ k+1 by omega) local103 hn3

/-- Direct consequence at the H2 interface; includes the order prime
which the quadratic successor must contribute for every surviving index. -/
theorem boundary_index {k t : ℕ} (hk : 1 < k) (ht : 5 ≤ t)
    (hd : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k)
    (hc : 2^(2^t)-1 = (k-1)*(2^t+1))
    (hp : orderOf (2 : ZMod (k+1)) ∣ k) (hs : orderOf (2 : ZMod (k^2+1)) ∣ k) :
    ∃ u p w : ℕ, t = 2^u ∧ u%8 = 7 ∧ p.Prime ∧ p ∣ orderOf (2 : ZMod (k^2+1)) ∧
      3 ≤ w ∧ w ∣ 2^(t-u)-1 ∧ orderOf (2 : ZMod p) = 2*t*w ∧ 4*t*w ∣ p-1 ∧ 12*t < p := by
  obtain ⟨u,p,w,he,hp',_,hl,hw,hw',hord,hdiv,hb⟩ :=
    HaslerFermatBoundary.smallest_complement hk ht hc hdk hs
  have hu : 3 ≤ u := by
    by_contra! hn
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : u ≤ 2)
    omega
  have h15 := (by decide : 15 ∣ 255).trans (HaslerPartial.h2_predecessor_dvd_255 hk ht hd hdk)
  exact ⟨u,p,w,he,surviving_index hk hu (he ▸ hc) h15 hp hs,hp',hl,hw,hw',hord,hdiv,hb⟩

private theorem coprime_residue {k u : ℕ} (hk : 1 < k) (hu : 3 ≤ u)
    (hc : 2^(2^(2^u))-1 = (k-1)*(2^(2^u)+1)) : 15 ∣ k-1 := by
  let t := (2:ℕ)^u
  let D := (2:ℕ)^t
  have ht : 8 ≤ t := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hu
  have ht4 : t ≡ 0 [MOD 4] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega : 2 ≤ u))
  have hD4 : D ≡ 0 [MOD 4] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega : 2 ≤ t))
  have hd : D ≡ 1 [MOD 15] := transport (by omega) ht4 (by decide) (by decide)
  have ha : 2^D ≡ 1 [MOD 15] := transport (Nat.zero_le D) hD4 (by decide) (by decide)
  have hr := coordinate hk (by decide : 0 < 15) hc hd ha (r := 1) (by decide)
  omega

/-- In two tower classes the quadratic successor itself has the
obstruction 13 or 41, regardless of the orders at the other two moduli. -/
theorem quadratic_surviving_index {k u : ℕ} (hk : 1 < k) (hu : 3 ≤ u)
    (hc : 2^(2^(2^u))-1 = (k-1)*(2^(2^u)+1))
    (hs : orderOf (2 : ZMod (k^2+1)) ∣ k) : u%4 = 3 := by
  let t := (2:ℕ)^u
  let D := (2:ℕ)^t
  have ht8 : 8 ≤ t := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hu
  have ht8d : t ≡ 0 [MOD 8] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hu)
  have ht4d : t ≡ 4 [MOD 4] := (ht8d.of_dvd (by decide : 4 ∣ 8)).trans (by decide)
  have h15 := coprime_residue hk hu hc
  have hn3 : ¬ 3 ∣ k := by omega
  have hn5 : ¬ 5 ∣ k := by omega
  by_cases h2 : u%2 = 0
  · have hu2 : u ≡ 2 [MOD 2] := h2
    have ht : t ≡ 4 [MOD 12] := transport (by omega) hu2 (by decide) (by decide)
    have hd : D ≡ 3 [MOD 13] := transport (by omega) ht (by decide) (by decide)
    have ht2 : t ≡ 2 [MOD 2] := (ht8d.of_dvd (by decide : 2 ∣ 8)).trans (by decide)
    have hd12 : D ≡ 4 [MOD 12] := transport (by omega) ht2 (by decide) (by decide)
    have h16 : 16 ≤ D := (by decide : 16 ≤ 2^8).trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ht8)
    have ha : 2^D ≡ 3 [MOD 13] := transport (by omega) hd12 (by decide) (by decide)
    have hr := coordinate hk (by decide : 0 < 13) hc hd ha (r := 8) (by decide)
    have hmod : k ≡ 8 [MOD 13] := hr
    have hq : 13 ∣ k^2+1 := Nat.modEq_zero_iff_dvd.mp (((hmod.pow 2).add_right 1).trans (by decide))
    have ho : orderOf (2 : ZMod 13) = 12 := (orderOf_eq_iff (by decide : 0 < 12)).mpr
      ⟨by decide, by intro i hi hz; interval_cases i <;> decide⟩
    exact False.elim (obstruct hs hq (ho ▸ (by decide : 3 ∣ 12)) hn3)
  by_contra hn
  have hu5 : u ≡ 5 [MOD 4] := show u%4 = 1 by omega
  have ht : t ≡ 12 [MOD 20] := transport (by omega) hu5 (by decide) (by decide)
  have ht16 : 12 ≤ t := by
    have hh : 5 ≤ u := by omega
    exact (by decide : 12 ≤ 2^5).trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hh)
  have hd : D ≡ 37 [MOD 41] := transport ht16 ht (by decide) (by decide)
  have hd20 : D ≡ 16 [MOD 20] := transport (by omega) ht4d (by decide) (by decide)
  have h16 : 16 ≤ D := (by decide : 16 ≤ 2^8).trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ht8)
  have ha : 2^D ≡ 18 [MOD 41] := transport h16 hd20 (by decide) (by decide)
  have hr := coordinate hk (by decide : 0 < 41) hc hd ha (r := 9) (by decide)
  have hmod : k ≡ 9 [MOD 41] := hr
  have hq : 41 ∣ k^2+1 := Nat.modEq_zero_iff_dvd.mp (((hmod.pow 2).add_right 1).trans (by decide))
  exact obstruct hs hq local41 hn5

end HaslerMinimalComplement
#print axioms HaslerMinimalComplement.surviving_index
#print axioms HaslerMinimalComplement.boundary_index

#print axioms HaslerMinimalComplement.quadratic_surviving_index
