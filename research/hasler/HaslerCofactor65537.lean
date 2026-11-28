import HaslerOrderInterface

namespace HaslerCofactor65537

private abbrev modulus : ℕ := 294525

private theorem forbidden {q p m a k : ℕ} (hp : p.Prime) (hpm : ¬p ∣ m)
    (hp2 : ¬p ∣ 2) (ho : p ∣ orderOf (2 : ZMod q)) (he : k = m*2^a)
    (h : k^4-1 ∣ 2^k-1) : ¬ q ∣ k^4-1 := by
  intro hh
  have hr := (Nat.modEq_iff_dvd' (Nat.one_le_pow k 2 (by decide))).mpr (hh.trans h)
  have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr
  have hd : orderOf (2 : ZMod q) ∣ k :=
    orderOf_dvd_of_pow_eq_one (by simpa only [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using hz.symm)
  rcases hp.dvd_mul.mp (he ▸ ho.trans hd) with hm | h2
  · exact hpm hm
  · exact hp2 (hp.dvd_of_dvd_pow h2)

private def x (i : ℕ) := 65537*2^i

private theorem certificate : ∀ i : Fin 120, 255 ∣ x i-1 →
    ¬7 ∣ (x i)^4-1 → ¬9 ∣ (x i)^4-1 → ¬11 ∣ (x i)^4-1 → ¬25 ∣ (x i)^4-1 →
    i.val ∈ ([23,47,119] : List ℕ) := by decide

/-- The quadratic and linear successor obstructions combined with the
dyadic predecessor force only three exponent classes modulo 120.
This also applies to other cofactors in the same progression. -/
theorem boundary_exponent {k m a t : ℕ} (hk : 1 < k) (he : k = m*2^a)
    (hm : m ≡ 65537 [MOD modulus]) (h32 : 32 ∣ k)
    (hd : orderOf (2 : ZMod (k-1)) = 2^t) (h : k^4-1 ∣ 2^k-1) :
    a%120 ∈ ([23,47,119] : List ℕ) := by
  have h255 := HaslerPartial.two_fifty_five_dvd_predecessor_of_dyadic_order hk h h32 hd
  have h3 : ¬3 ∣ m := fun hh => (by decide : ¬3 ∣ 65537) ((hm.dvd_iff (by decide)).mp hh)
  have h5 : ¬5 ∣ m := fun hh => (by decide : ¬5 ∣ 65537) ((hm.dvd_iff (by decide)).mp hh)
  have h7 : orderOf (2 : ZMod 7) = 3 := (orderOf_eq_iff (by decide)).mpr
    ⟨by decide, by intro i hi hp; interval_cases i <;> decide⟩
  have h11 : orderOf (2 : ZMod 11) = 10 := (orderOf_eq_iff (by decide)).mpr
    ⟨by decide, by intro i hi hp; interval_cases i <;> decide⟩
  have hn7 := forbidden (q := 7) Nat.prime_three h3 (by decide) (by rw [h7]) he h
  have hn11 := forbidden (q := 11) (by decide : (5:ℕ).Prime) h5 (by decide)
    (by rw [h11]; decide) he h
  obtain ⟨hn9,hn25,_⟩ := HaslerPartial.hasler_small_square_exclusions hk h
  let i : Fin 120 := ⟨a%120,Nat.mod_lt _ (by decide)⟩
  have hp : (2 : ZMod modulus)^a = 2^i.val :=
    pow_eq_pow_of_modEq (Nat.mod_modEq a 120).symm (by decide)
  have hx : k ≡ x i [MOD modulus] := by
    rw [he]
    apply hm.mul
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hp
  have hxp : 1 ≤ x i := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have hlin := hx.sub hk.le hxp (Nat.ModEq.rfl : 1 ≡ 1 [MOD modulus])
  have hfour := (hx.pow 4).sub (Nat.one_le_pow 4 _ hk.le) (Nat.one_le_pow 4 _ hxp)
    (Nat.ModEq.rfl : 1 ≡ 1 [MOD modulus])
  exact certificate i ((hlin.dvd_iff (by decide)).mp h255)
    (fun z => hn7 ((hfour.dvd_iff (by decide)).mpr z))
    (fun z => hn9 ((hfour.dvd_iff (by decide)).mpr z))
    (fun z => hn11 ((hfour.dvd_iff (by decide)).mpr z))
    (fun z => hn25 ((hfour.dvd_iff (by decide)).mpr z))

end HaslerCofactor65537

namespace HaslerCofactor65537

private theorem gcd_certificate : ∀ i : Fin 256,
    ((65537*2^i.val-1).gcd (2^256-1))%512 = 511 → i.val%16 = 15 := by
  have checks : (List.range 256).all (fun j =>
      ((65537*2^j-1).gcd (2^256-1))%512 != 511 || j%16 == 15) = true := by decide
  intro i hi
  have hr := List.all_eq_true.mp checks i.val (List.mem_range.mpr i.isLt)
  simpa only [hi, bne_self_eq_false, Bool.false_or, beq_iff_eq] using hr

/-- At the boundary cofactor itself the predecessor gcd supplies another
bit of the exponent. The hypotheses are precisely the remaining H2 tests. -/
theorem H2_boundary {k a t : ℕ} (hk : 1 < k) (he : k = 65537*2^a) (ht : 10 ≤ t)
    (hd : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k)
    (hp : orderOf (2 : ZMod (k+1)) ∣ k) (hs : orderOf (2 : ZMod (k^2+1)) ∣ k) :
    a%240 ∈ ([47,143,239] : List ℕ) := by
  have h512 : 512 ∣ k := (pow_dvd_pow 2 (by omega : 9 ≤ t)).trans hdk
  have h := (HaslerOrderInterface.admissible_iff_three_orders hk
    ((by decide : 2 ∣ 512).trans h512)).mpr ⟨hd ▸ hdk,hp,hs⟩
  have h120 := boundary_exponent hk he Nat.ModEq.rfl ((by decide : 32 ∣ 512).trans h512) hd h
  let N : ℕ := 2^256-1
  have hper : (2:ℕ)^256 ≡ 1 [MOD N] :=
    (Nat.modEq_of_dvd' (Nat.one_le_pow 256 2 (by decide)) (dvd_refl N)).symm
  let i : Fin 256 := ⟨a%256, Nat.mod_lt _ (by decide)⟩
  have hr : 2^a ≡ 2^i.val [MOD N] := by
    have hex : a = 256*(a/256)+i.val := (Nat.div_add_mod a 256).symm
    calc
      2^a = (2^256)^(a/256)*2^i.val := by
        rw [← pow_mul, ← pow_add, ← hex]
      _ ≡ _ [MOD N] := by simpa only [one_pow,one_mul] using
        (hper.pow (a/256)).mul_right (2^i.val)
  have hkr : k ≡ 65537*2^i.val [MOD N] := he ▸ hr.mul_left 65537
  have hg := (hkr.sub hk.le (Nat.mul_pos (by decide) (pow_pos (by decide) _))
    (Nat.ModEq.rfl : 1 ≡ 1 [MOD N])).gcd_eq
  have hc := HaslerPartial.predecessor_dyadic_gcd_congruence hk h hd 8
  change ((k-1).gcd N)%512 = (k-1)%512 at hc
  rw [hg] at hc
  have hz := Nat.mod_eq_zero_of_dvd h512
  have h16 := gcd_certificate i (hc.trans (by omega))
  change a%256%16 = 15 at h16
  rw [Nat.mod_mod_of_dvd a (by decide : 16 ∣ 256)] at h16
  have crt : ∀ j : Fin 240, j.val%16 = 15 →
      j.val%120 ∈ ([23,47,119] : List ℕ) → j.val ∈ ([47,143,239] : List ℕ) := by decide
  exact crt ⟨a%240,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd a (by decide : 16 ∣ 240)).trans h16)
    (by simpa only [Nat.mod_mod_of_dvd a (by decide : 120 ∣ 240)] using h120)

end HaslerCofactor65537

#print axioms HaslerCofactor65537.boundary_exponent
#print axioms HaslerCofactor65537.H2_boundary
