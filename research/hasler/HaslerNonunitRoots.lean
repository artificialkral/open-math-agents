import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace HaslerNonunitRoots
open Polynomial

private theorem obstruction_of_mod_two (F P : ℤ[X]) {m n : ℕ}
    (hF : F.natDegree ≤ m) (hP : P.natDegree ≤ n)
    (hdeg : m ≠ 0 ∨ n ≠ 0) (hT : (Int.castRingHom (ZMod 2)) (F.resultant P m n) = 1) :
    ∃ B : ℕ, Odd B ∧ 0 < B ∧ ∀ (d : ℕ) (x : ZMod d),
      aeval x F=0 → aeval x P=0 → d ∣ B := by
  let T := F.resultant P m n
  change (T : ZMod 2) = 1 at hT
  have hne : T ≠ 0 := by
    intro hz
    simp [hz] at hT
  have hodd : Odd T.natAbs := by
    rw [← Nat.not_even_iff_odd, Int.natAbs_even]
    intro hd
    have hi : (2 : ℤ) ∣ T := even_iff_two_dvd.mp hd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd T 2).mpr hi
    exact zero_ne_one (hz.symm.trans hT)
  refine ⟨T.natAbs,hodd,Int.natAbs_pos.mpr hne,?_⟩
  intro d x hFx hp
  obtain ⟨U,V,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant F P hF hP hdeg
  have hev := congrArg (aeval x : ℤ[X] →ₐ[ℤ] ZMod d) he
  simp only [map_add,map_mul,hFx,hp,zero_mul,zero_add,aeval_C] at hev
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd T d).mp hev.symm
  simpa using Int.natAbs_dvd_natAbs.mpr hd

/-- If an integral monic polynomial vanishes at a residue whose power becomes one after
multiplication by a positive power of two, the entire modulus divides a fixed odd integer. -/
theorem nonunit_roots_odd (P : ℤ[X]) (hP : P.Monic) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    ∃ B : ℕ, Odd B ∧ 0 < B ∧ ∀ (d : ℕ) (x : ZMod d),
      (2 : ZMod d)^b*x^a=1 → aeval x P=0 → d ∣ B := by
  let F : ℤ[X] := 1 - C ((2 : ℤ)^b) * X^a
  let T : ℤ := P.resultant F P.natDegree a
  let φ := Int.castRingHom (ZMod 2)
  have hF : F.natDegree ≤ a := by
    dsimp [F]
    compute_degree
  have hFmap : F.map φ = 1 := by
    have hzero : (2 : ZMod 2) = 0 := by decide
    have hc : φ ((2 : ℤ)^b) = 0 := by
      rw [map_pow]
      change (2 : ZMod 2)^b = 0
      rw [hzero,zero_pow hb.ne']
    simp only [F, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_C, hc, C_0, zero_mul, sub_zero]
  have hT : φ T = 1 := by
    change φ (P.resultant F P.natDegree a) = 1
    rw [←resultant_map_map, hFmap, resultant_one_right, coeff_map, coeff_natDegree, hP.leadingCoeff]
    simp
  obtain ⟨B,hodd,hpos,hB⟩ := obstruction_of_mod_two P F le_rfl hF (Or.inr ha.ne') hT
  refine ⟨B,hodd,hpos,?_⟩
  intro d x hx hp
  apply hB d x hp
  simp only [F,map_sub,map_one,map_mul,aeval_C,map_pow,aeval_X]
  rw [map_ofNat,hx,sub_self]

theorem nonunit_roots (P : ℤ[X]) (hP : P.Monic) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ B : ℕ, 0 < B ∧ ∀ (d : ℕ) (x : ZMod d),
      (2 : ZMod d)^b*x^a=1 → aeval x P=0 → d ∣ B := by
  obtain ⟨B,_,hpos,hB⟩ := nonunit_roots_odd P hP ha hb
  exact ⟨B,hpos,hB⟩

/-- The mirror equation has an odd obstruction when the constant coefficient is odd. -/
theorem power_roots_odd (P : ℤ[X]) (hP : Odd (P.coeff 0)) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    ∃ B : ℕ, Odd B ∧ 0 < B ∧ ∀ (d : ℕ) (x : ZMod d),
      x^a=(2 : ZMod d)^b → aeval x P=0 → d ∣ B := by
  let F : ℤ[X] := X^a - C ((2 : ℤ)^b)
  let φ := Int.castRingHom (ZMod 2)
  have hzero : (2 : ZMod 2) = 0 := by decide
  have hc : φ ((2 : ℤ)^b) = 0 := by
    rw [map_pow]
    change (2 : ZMod 2)^b = 0
    rw [hzero,zero_pow hb.ne']
  have hFmap : F.map φ = X^a := by
    simp only [F,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_C,hc,C_0,sub_zero]
  have hconst : φ (P.coeff 0) = 1 := by
    obtain ⟨z,hz⟩ := hP
    rw [hz, map_add, map_mul, map_ofNat,map_one,hzero,zero_mul,zero_add]
  have hT : φ (F.resultant P a P.natDegree) = 1 := by
    rw [← resultant_map_map, hFmap, resultant_X_pow_left _ _ _ natDegree_map_le,
      coeff_map,hconst,one_pow]
  have hF : F.natDegree ≤ a := by
    dsimp [F]
    compute_degree
  obtain ⟨B,hodd,hpos,hB⟩ := obstruction_of_mod_two F P hF le_rfl (Or.inl ha.ne') hT
  refine ⟨B,hodd,hpos,?_⟩
  intro d x hx hp
  apply hB d x _ hp
  simp only [F,map_sub,map_pow,aeval_X,aeval_C]
  rw [map_ofNat, hx, sub_self]

#print axioms power_roots_odd
#print axioms nonunit_roots_odd
#print axioms nonunit_roots
end HaslerNonunitRoots