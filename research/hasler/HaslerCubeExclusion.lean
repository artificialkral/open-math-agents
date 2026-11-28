import HaslerCubicWitness
import HaslerPositiveNorm
import HaslerEisensteinMirror
import HaslerBinaryCubic
import HaslerInternalSubgroup

open NumberField HaslerEisensteinCube
namespace HaslerCubeExclusion
open private order_test from HaslerOrderInterface
local instance : IsCyclotomicExtension {3} ℚ K := by
  let : NeZero ((3:ℕ):ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension (n:=3) (K:=ℚ)

/-- A prime causing a cubic order obstruction in a primitive sum of cubes. -/
theorem binary {a b : ℕ} (hab : a.Coprime b) (ha : a%6=4) (hb : b%6=1) :
    ∃ q : ℕ, q.Prime ∧ q∣HaslerBinaryCubic.N a b ∧ q∣a^3+b^3 ∧ 3∣orderOf (2:ZMod q) := by
  have H (q : ℕ) (hq : q.Prime) (hd : q∣HaslerBinaryCubic.N a b) : q≠2 ∧ 3∣q-1 := by
    have h := HaslerBinaryCubic.residue ha hb
    exact ⟨by rintro rfl; omega, HaslerBinaryCubic.prime_split hab ha hb hq hd⟩
  obtain ⟨q,hp,hd,h3⟩ := HaslerCubicWitness.witness (K:=K) (HaslerBinaryCubic.positive ha hb) H
    (HaslerBinaryCubic.eisenstein_dvd a b) (HaslerBinaryCubic.no_normalized ha hb)
  exact ⟨q,hp,hd,hd.trans (HaslerBinaryCubic.dvd_cube_sum a b),h3⟩

/-- Under the predecessor condition of H2 the forbidden prime for a
perfect cube always lies in the linear successor. -/
theorem successor {w : ℕ} (hw : 1<w) (hw2 : Even w) (hw3 : w%3=1) :
    ∃ q : ℕ, q.Prime ∧ q∣w^2-w+1 ∧ q∣w^3+1 ∧ 3∣orderOf (2:ZMod q) := by
  obtain ⟨hpos,hs,hA,hplus⟩ := HaslerPositiveNorm.arithmetic hw hw2 hw3
  obtain ⟨q,hp,hd,h3⟩ := HaslerCubicWitness.witness (K:=K) hpos hs hA
    (HaslerEisensteinCube.no_normalized_factorization w hw2 hw3)
  exact ⟨q,hp,hd,hd.trans hplus,h3⟩

theorem predecessor {w : ℕ} (hw : 1<w) (hw2 : Even w) (hw3 : w%3=2) :
    ∃ q : ℕ, q.Prime ∧ q∣w^2+w+1 ∧ q∣w^3-1 ∧ 3∣orderOf (2:ZMod q) := by
  obtain ⟨q,hp,hd,h3⟩ := HaslerCubicWitness.witness (K:=K) (N:=w^2+w+1) (by positivity)
    (fun _ hq hh => HaslerEisensteinMirror.rational_primes hw3 hq hh)
    (HaslerEisensteinMirror.alpha_dvd_norm w)
    (HaslerEisensteinMirror.no_normalized_factorization w hw2 hw3)
  exact ⟨q,hp,hd,hd.trans (HaslerEisensteinMirror.norm_dvd_pred (by omega)),h3⟩

private theorem succ_dvd {x : ℕ} (hx : 1<x) : x+1∣x^4-1 := by
  refine ⟨(x-1)*(x^2+1),Nat.sub_eq_of_eq_add ?_⟩
  have h := Nat.sub_add_cancel hx.le
  generalize x-1=y at h ⊢; rw [←h]; ring

/-- For all even bases coprime to three, every perfect cube fails Hasler's test. -/
theorem even_cube {w : ℕ} (hw : 1<w) (hw2 : Even w) (hw3 : ¬3∣w) :
    ¬(w^3)^4-1∣2^(w^3)-1 := by
  have hn : ¬3∣w^3 := fun h => hw3 (Nat.prime_three.dvd_of_dvd_pow h)
  have hd := Nat.mod_lt w (by decide : 0<3)
  rcases (show w%3=1 ∨ w%3=2 by omega) with h|h
  · obtain ⟨q,_,_,hq,ho⟩ := successor hw hw2 h
    exact HaslerCubicWitness.obstructs (hq.trans (succ_dvd (one_lt_pow₀ hw (by decide)))) ho hn
  · obtain ⟨q,_,_,hq,ho⟩ := predecessor hw hw2 h
    exact HaslerCubicWitness.obstructs (hq.trans (Nat.sub_one_dvd_pow_sub_one _ 4)) ho hn

/-- H2 excludes every cube already at the first two order tests. -/
theorem h2 {k t : ℕ} (hk : 1<k) (h4 : 4∣k)
    (hd : orderOf (2:ZMod (k-1))=2^t) (hplus : orderOf (2:ZMod (k+1))∣k) :
    ¬∃ w : ℕ, k=w^3 := by
  rintro ⟨w,rfl⟩
  have hw : 1<w := by
    by_contra! hu
    interval_cases w <;> simp at hk
  have he : Even w := even_iff_two_dvd.mpr
    (Nat.prime_two.dvd_of_dvd_pow ((by decide : 2∣4).trans h4))
  have h3 := HaslerInternalSubgroup.predecessor_three hk h4 hd
  have h1 : w^3%3=1 := by omega
  rw [Nat.pow_mod w 3 3] at h1
  have hr := Nat.mod_lt w (by decide : 0<3)
  have hw3 : w%3=1 := by
    generalize w%3=z at h1 hr ⊢
    interval_cases z <;> first | rfl | norm_num at h1
  obtain ⟨q,_,_,hq,ho⟩ := successor hw he hw3
  exact (HaslerCubicWitness.obstructs hq ho (fun hh => by omega)) ((order_test _ _).mp hplus)

/-- A Hasler-admissible cube, should one exist, has base divisible by three. -/
theorem necessary {w : ℕ} (hw : 1<w) (h : (w^3)^4-1∣2^(w^3)-1) : 3∣w := by
  by_contra hn
  have he := HaslerPartial.even_of_divisibility (one_lt_pow₀ hw (by decide : (3:ℕ)≠0)) h
  exact even_cube hw (even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow (by simpa [even_iff_two_dvd] using he))) hn h

end HaslerCubeExclusion
#print axioms HaslerCubeExclusion.binary
#print axioms HaslerCubeExclusion.successor
#print axioms HaslerCubeExclusion.predecessor
#print axioms HaslerCubeExclusion.even_cube
#print axioms HaslerCubeExclusion.h2
#print axioms HaslerCubeExclusion.necessary