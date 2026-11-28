import HaslerNeighborOrderWitness
import Batteries.Tactic.OpenPrivate

namespace HaslerFermatSelection29
open private order_test from HaslerOrderInterface

/-- Six consecutive Fermat factors, starting from an arbitrary base. -/
def block (y : ℕ) : ℕ :=
  (y+1)*(y^2+1)*(y^4+1)*(y^8+1)*(y^16+1)*(y^32+1)

private def level (x m : ℕ) : ℕ := x^(2^(6*(m+1)))

/-- Each bit independently determines whether a block of six consecutive
layers is retained after the fixed factors at positions one and two. -/
def predecessor (x : ℕ) (keep : ℕ→Bool) : ℕ→ℕ
  | 0 => (x-1)*(x^2+1)*(x^4+1)
  | m+1 => predecessor x keep m * (if keep m then block (level x m) else 1)

private theorem level_succ (x m : ℕ) : level x (m+1)=(level x m)^64 := by
  unfold level
  rw [←pow_mul,show 6*(m+1+1)=6*(m+1)+6 by omega,pow_add]
  rfl

private theorem telescope {y : ℕ} (hy : 1≤y) : (y-1)*block y=y^64-1 := by
  have h : (y-1)*block y+1=y^64 := by
    have h1 : y=(y-1)+1 := by omega
    generalize y-1=z at *
    rw [h1]
    unfold block
    ring
  omega

private theorem divides_level {x : ℕ} (hx : 1≤x) (keep : ℕ→Bool) (m : ℕ) :
    predecessor x keep m ∣ level x m-1 := by
  induction m with
  | zero =>
    change (x-1)*(x^2+1)*(x^4+1) ∣ x^64-1
    rw [←telescope hx]
    refine ⟨(x+1)*(x^8+1)*(x^16+1)*(x^32+1),?_⟩
    unfold block
    ring
  | succ m ih =>
    rw [level_succ,←telescope (y:=level x m) (Nat.one_le_pow _ _ hx)]
    cases h : keep m <;> simp only [predecessor,h,Bool.false_eq_true,ite_false,ite_true,mul_one]
    · exact ih.trans (dvd_mul_right ..)
    · exact Nat.mul_dvd_mul ih (dvd_refl _)

private theorem mod_block {x y M : ℕ} (h : x ≡ y [MOD M]) :
    block x ≡ block y [MOD M] := by
  exact (((((h.add_right 1).mul ((h.pow 2).add_right 1)).mul ((h.pow 4).add_right 1)).mul
    ((h.pow 8).add_right 1)).mul ((h.pow 16).add_right 1)).mul ((h.pow 32).add_right 1)

private theorem stable {M z x : ℕ} (hz : z^64 ≡ z [MOD M]) (hx : x ≡ z [MOD M]) (m : ℕ) :
    level x m ≡ z [MOD M] := by
  induction m with
  | zero => exact (hx.pow 64).trans hz
  | succ m ih => rw [level_succ]; exact (ih.pow 64).trans hz

private theorem x_residue (j : ℕ) : (2:ℕ)^(2^(6*j+3)) ≡ 53 [MOD 203] := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 6*(j+1)+3=(6*j+3)+6 by omega,pow_add,pow_mul]
    exact (ih.pow 64).trans (by decide)

private theorem residues {x : ℕ} (hx : 1≤x) (h : x ≡ 53 [MOD 203])
    (keep : ℕ→Bool) (m : ℕ) :
    predecessor x keep m ≡ 45 [MOD 203] ∧ predecessor x keep m + 1 ≡ 0 [MOD x] := by
  have hs : x-1 ≡ 52 [MOD 203] := h.sub hx (by decide) (Nat.ModEq.refl 1)
  induction m with
  | zero =>
    constructor
    · exact ((hs.mul ((h.pow 2).add_right 1)).mul ((h.pow 4).add_right 1)).trans (by decide)
    · apply (ZMod.natCast_eq_natCast_iff ..).mp
      simp [predecessor,Nat.cast_sub hx]
  | succ m ih =>
    have h203 : block (level x m) ≡ 1 [MOD 203] :=
      (mod_block (stable (by decide) h m)).trans (by decide)
    have hx0 : x ≡ 0 [MOD x] := by simp [Nat.ModEq]
    have hb : block (level x m) ≡ 1 [MOD x] :=
      (mod_block (stable (by simp [Nat.ModEq]) hx0 m)).trans (by simp [block,Nat.ModEq])
    cases hh : keep m <;> simp only [predecessor,hh,Bool.false_eq_true,ite_false,ite_true,mul_one]
    · exact ih
    · refine ⟨by simpa using ih.1.mul h203,?_⟩
      apply Nat.ModEq.trans _ ih.2
      simpa using ((Nat.ModEq.refl (predecessor x keep m)).mul hb).add_right 1

private theorem exponent_room (m h : ℕ) : let u := 6*(m+h)+9; u+6*(m+1)≤2^u := by
  dsimp
  have bound {u : ℕ} (hu : 4≤u) : 2*u≤2^u := by
    induction u, hu using Nat.le_induction with
    | base => decide
    | succ u hu ih => rw [pow_succ]; omega
  have := bound (show 4≤6*(m+h)+9 by omega)
  omega

/-- Arbitrarily chosen blocks give genuine dyadic predecessor candidates.
The order of 16 at 29 transfers from k−1 to two and contradicts 7∤k. -/
theorem family (keep : ℕ→Bool) (m h : ℕ) :
    let u := 6*(m+h)+9
    let x := (2:ℕ)^(2^u)
    let k := predecessor x keep m+1
    x∣k ∧ (∃ t, orderOf (2:ZMod (k-1))=2^t ∧ 2^t∣k) ∧
      29∣k^2+1 ∧ ¬7∣k ∧ 7∣orderOf (2:ZMod 29) ∧ ¬orderOf (2:ZMod (k^2+1))∣k := by
  let u := 6*(m+h)+9
  let x := (2:ℕ)^(2^u)
  let k := predecessor x keep m+1
  change x∣k ∧ _ ∧ _
  have hx : 1≤x := Nat.one_le_pow _ _ (by decide)
  have hres : x ≡ 53 [MOD 203] := by
    change 2^(2^(6*(m+h)+9)) ≡ 53 [MOD 203]
    rw [show 6*(m+h)+9=6*(m+h+1)+3 by omega]
    exact x_residue _
  obtain ⟨H203,HK⟩ := residues hx hres keep m
  have hxk : x∣k := Nat.modEq_zero_iff_dvd.mp HK
  have hd : orderOf (2:ZMod (k-1))∣2^(u+6*(m+1)) := by
    apply (order_test _ _).mpr
    have hl := divides_level hx keep m
    change predecessor x keep m ∣ (2^(2^u))^(2^(6*(m+1)))-1 at hl
    simpa only [k,Nat.add_sub_cancel,←pow_mul,←pow_add] using hl
  obtain ⟨t,ht,Ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hk203 : k ≡ 46 [MOD 203] := H203.add_right 1
  have hk29 := hk203.of_dvd (by decide : 29∣203)
  have hqn : 29∣k^2+1 := Nat.modEq_zero_iff_dvd.mp (((hk29.pow 2).add_right 1).trans (by decide))
  have h7 : ¬7∣k := by
    intro hz
    have hh := (Nat.modEq_zero_iff_dvd.mpr hz).symm.trans (hk203.of_dvd (by decide : 7∣203))
    exact (by decide : ¬0 ≡ 46 [MOD 7]) hh
  have hKm : ((k-1:ℕ):ZMod 29)=16 := by
    have hh := (ZMod.natCast_eq_natCast_iff _ _ 29).mpr (H203.of_dvd (by decide : 29∣203))
    simpa only [k,Nat.add_sub_cancel] using hh.trans (by decide)
  have h16 : orderOf (16:ZMod 29)=7 := by
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    apply orderOf_eq_prime <;> decide
  have ho : 7∣orderOf (2:ZMod 29) := by
    have tr := (HaslerNeighborOrderWitness.adjacent (k:=k) (n:=29) (e:=1)
      (by dsimp [k]; omega) hqn (by decide : Nat.Prime 7) (by decide)).1.mp
    simp only [pow_one,hKm,h16] at tr
    exact tr (dvd_refl _)
  refine ⟨hxk,⟨t,Ht, (pow_dvd_pow 2 (ht.trans (exponent_room m h))).trans hxk⟩,hqn,h7,ho,?_⟩
  intro hpass
  exact h7 (ho.trans ((order_test _ _).mpr (hqn.trans ((order_test _ _).mp hpass))))


private theorem not_power {k t : ℕ} (hd : orderOf (2:ZMod (k-1))=2^t)
    (hqn : 29∣k^2+1) (ho : 7∣orderOf (2:ZMod 29)) : ¬∃ a : ℕ,k=2^a := by
  rintro ⟨a,ha⟩
  have hh := (ZMod.natCast_eq_zero_iff _ 29).mpr hqn
  push_cast at hh
  have hk4 : (k:ZMod 29)^4=1 := by
    calc (k:ZMod 29)^4=((k:ZMod 29)^2)^2 := by ring
         _=1 := by rw [show (k:ZMod 29)^2=-1 by linear_combination hh]; ring
  rw [ha,Nat.cast_pow,Nat.cast_ofNat,←pow_mul] at hk4
  have hh7 := ho.trans (orderOf_dvd_of_pow_eq_one hk4)
  have h7 : Nat.Prime 7 := by decide
  have h7a : 7∣a := (h7.dvd_mul.mp hh7).resolve_right (by decide)
  have h127 : 127∣k-1 := by
    rw [ha]
    exact (Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1<(2:ℕ))).mpr h7a
  have h7T := (order_test 127 (2^t)).mpr (h127.trans ((order_test _ _).mp (hd ▸ dvd_refl _)))
  have hor : orderOf (2:ZMod 127)=7 := by
    let : Fact (Nat.Prime 7) := ⟨h7⟩
    apply orderOf_eq_prime <;> decide
  rw [hor] at h7T
  exact (by decide : ¬7∣2) (h7.dvd_of_dvd_pow h7T)

/-- For every selection and every prescribed lower bound, a nonpower of two
in that selection passes the predecessor test and fails the quadratic one. -/
theorem arbitrarily_large (keep : ℕ→Bool) (m L : ℕ) :
    ∃ k, L<k ∧ (¬∃ a : ℕ,k=2^a) ∧ (∃ t, orderOf (2:ZMod (k-1))=2^t ∧ 2^t∣k) ∧
      29∣k^2+1 ∧ ¬7∣k ∧ ¬orderOf (2:ZMod (k^2+1))∣k := by
  let u := 6*(m+L)+9
  let x := (2:ℕ)^(2^u)
  let k := predecessor x keep m+1
  obtain ⟨hxk,⟨t,ht,htk⟩,hq,h7,hord,hbad⟩ := family keep m L
  have hku : x≤k := Nat.le_of_dvd (Nat.zero_lt_succ _) hxk
  have hlu : L≤u := by dsimp [u]; omega
  have hlx : L<x := (hlu.trans (Nat.lt_two_pow_self.le)).trans_lt Nat.lt_two_pow_self
  exact ⟨k,hlx.trans_le hku,not_power ht hq hord,⟨t,ht,htk⟩,hq,h7,hbad⟩

end HaslerFermatSelection29

#print axioms HaslerFermatSelection29.family
#print axioms HaslerFermatSelection29.arbitrarily_large
