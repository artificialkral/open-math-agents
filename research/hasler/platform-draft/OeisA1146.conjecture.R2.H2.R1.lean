import OMAReductions.R_OeisA1146_conjecture_R2
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic

/-!
# Reduction of the dyadic predecessor-order case of Hasler's conjecture

Credit: @artificialkral.

The predecessor has exactly one factor of three, so k is 4 or 7 modulo
nine and cannot be a cube. The quartic k⁴ − 1 avoids every norm
w² − w + 1 for even w > 1 congruent to one modulo three. Cubic Jacobi
sums in the Eisenstein integers prove this even when the factors of a norm
are distributed across different factors of the quartic.
Both steps retain the smaller predecessor obtained by removing the entire
highest Fermat layer. Its order divides both its own exponent and half
the old predecessor order. For the remaining k, split the two successors according to whether
they both divide the Mersenne complement of the predecessor.
-/

namespace OMA.R_OeisA1146_conjecture_R2_H2_R1

private theorem order_test (n k : ℕ) :
    orderOf (2 : ZMod n) ∣ k ↔ n ∣ 2^k-1 := by
  rw [orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' (Nat.one_le_pow k 2 (by decide)),
    ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  exact eq_comm

private theorem modEq_one_of_prime_divisors {m n : ℕ} (hn : n ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q ≡ 1 [MOD m]) : n ≡ 1 [MOD m] := by
  revert hn h
  induction n using Nat.recOnMul with
  | zero => simp
  | one => intros; exact Nat.ModEq.rfl
  | prime q hq => exact fun _ h => h q hq (dvd_refl q)
  | mul a b iha ihb =>
      intro hab h
      have ha := iha (left_ne_zero_of_mul hab) fun q hq hd =>
        h q hq (dvd_trans hd (dvd_mul_right a b))
      have hb := ihb (right_ne_zero_of_mul hab) fun q hq hd =>
        h q hq (dvd_trans hd (dvd_mul_left b a))
      simpa using ha.mul hb

/-- If the predecessor order is dyadic and 4 divides k, the predecessor
itself detects exponents of odd sign through a factor of three. -/
theorem predecessor_three {k t : ℕ} (hk : 1<k) (h4 : 4∣k)
    (hd : orderOf (2 : ZMod (k-1))=2^t) : 3∣k-1 := by
  by_contra h3
  have hM := (order_test _ _).mp (hd ▸ dvd_refl _ : orderOf (2 : ZMod (k-1))∣2^t)
  have hres : k-1 ≡ 1 [MOD 4] := by
    apply modEq_one_of_prime_divisors (by omega)
    intro q hq hqk
    let : Fact q.Prime := ⟨hq⟩
    have ho := (order_test q _).mpr (hqk.trans hM)
    obtain ⟨s,hs,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ho
    have h2 : 2 ≤ s := by
      by_contra! hsmall
      have hq3 := (order_test q 2).mp (he ▸ (pow_dvd_pow 2 (by omega : s ≤ 1)) : orderOf (2 : ZMod q)∣2)
      exact h3 (((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3) ▸ hqk)
    have hpos : (2 : ZMod q)≠0 := by
      intro hz
      have hp := orderOf_dvd_iff_pow_eq_one.mp ho
      rw [hz,zero_pow (pow_ne_zero _ (by decide : (2:ℕ)≠0))] at hp
      exact zero_ne_one hp
    have hq4 := (pow_dvd_pow 2 h2).trans (he ▸ ZMod.orderOf_dvd_card_sub_one hpos : 2^s∣q-1)
    exact (Nat.modEq_of_dvd' hq.one_le hq4).symm
  change (k-1)%4=1%4 at hres
  omega

namespace HaslerCubicJacobi
open Finset

/-- Over characteristic two an involution cancels every summand except
the midpoint. This applies to characters of every order. -/
theorem midpoint {F R : Type*} [Field F] [Fintype F] [CommRing R] (hR : (2:R)=0)
    (h2 : (2:F)≠0) (χ : MulChar F R) :
    jacobiSum χ χ = χ ((2:F)⁻¹)^2 := by
  classical
  let c := (2:F)⁻¹
  let f (x:F) := χ x * χ (1-x)
  have hcc : c+c=1 := by dsimp [c]; rw [←two_mul,mul_inv_cancel₀ h2]
  have hc : 1-c=c := by linear_combination -hcc
  have flip (x:F) : f (1-x)=f x := by simp [f,mul_comm]
  have hzero : ∑ x ∈ (univ.erase c), f x=0 := by
    apply sum_involution (fun x _ => 1-x)
    · intro x _
      rw [flip,←two_mul,hR,zero_mul]
    · intro x hx _ he
      apply (mem_erase.mp hx).1
      have hh : (2:F)*x=2*c := by linear_combination -he-hcc
      exact mul_left_cancel₀ h2 hh
    · intro x _; exact sub_sub_cancel 1 x
    · intro x hx
      refine mem_erase.mpr ⟨?_,mem_univ (1-x)⟩
      intro he
      exact (mem_erase.mp hx).1 (by linear_combination -he-hcc)
  have hsum := sum_erase_add (s:=univ) f (mem_univ c)
  rw [hzero,zero_add] at hsum
  exact hsum.symm.trans (by simp only [f,hc,pow_two]; rfl)

/-- A period coprime to three forces the cubic Jacobi sum to equal one
in characteristic two. -/
theorem forced_of_period {k q : ℕ} {R : Type*} [CommRing R] (hR : (2:R)=0)
    [Fact q.Prime] (ho : q≠2) (h3 : ¬3∣k)
    (hqk : q∣2^k-1)
    (χ : MulChar (ZMod q) R) (hc : χ^3=1) : jacobiSum χ χ=1 := by
  have hq : q.Prime := Fact.out
  have htwo : (2:ZMod q)≠0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact ho ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hpow := orderOf_dvd_iff_pow_eq_one.mp ((order_test q k).mpr hqk)
  have hχk : (χ 2)^k=1 := by rw [←map_pow,hpow,map_one]
  have hχ3 : (χ 2)^3=1 := by
    rw [←χ.pow_apply' (by decide : 3≠0),hc,MulChar.one_apply (isUnit_iff_ne_zero.mpr htwo)]
  have H := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hχ3) (orderOf_dvd_of_pow_eq_one hχk)
  have hcop : (3:ℕ).Coprime k := Nat.prime_three.coprime_iff_not_dvd.mpr h3
  rw [hcop.gcd_eq_one,Nat.dvd_one] at H
  have hv : χ 2=1 := orderOf_eq_one_iff.mp H
  have hv' : χ ((2:ZMod q)⁻¹)=1 := by
    have h := congrArg χ (inv_mul_cancel₀ htwo)
    rw [map_mul,hv,mul_one,map_one] at h
    exact h
  rw [midpoint hR htwo,hv',one_pow]


/-- Integral form of the midpoint obstruction and the primary
congruence for a cubic Jacobi sum. -/
theorem integral_of_period {k q : ℕ} {R : Type*} [CommRing R] [IsDomain R] [Fact q.Prime]
    (ho : q≠2) (h3 : ¬3∣k) (hdiv : 3∣q-1) (hqk : q∣2^k-1)
    (χ : MulChar (ZMod q) R) (hc : χ^3=1) {μ : R} (hμ : IsPrimitiveRoot μ 3) :
    (2:R) ∣ jacobiSum χ χ-1 ∧ (3:R) ∣ jacobiSum χ χ+1 := by
  let I : Ideal R := Ideal.span {(2:R)}
  let φ := Ideal.Quotient.mk I
  have hzero : (2:R ⧸ I)=0 := by
    change φ (2:R)=0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hc' : (χ.ringHomComp φ)^3=1 := by rw [χ.ringHomComp_pow,hc,MulChar.ringHomComp_one]
  have ha := forced_of_period hzero ho h3 hqk (χ.ringHomComp φ) hc'
  rw [jacobiSum_ringHomComp] at ha
  have hmem : (jacobiSum χ χ-1)∈I := Ideal.Quotient.eq_zero_iff_mem.mp (by
    change φ (jacobiSum χ χ-1)=0
    rw [map_sub,ha,map_one,sub_self])
  refine ⟨Ideal.mem_span_singleton.mp hmem,?_⟩
  obtain ⟨w,_,hw⟩ := exists_jacobiSum_eq_neg_one_add (by decide : 2<3) hc hc
    (by simpa only [ZMod.card] using hdiv) hμ
  have hroot := hμ.geom_sum_eq_zero (by decide : 1<3)
  simp [Finset.sum_range_succ] at hroot
  refine ⟨-w*μ,?_⟩
  rw [hw]
  linear_combination w*hroot


/-- A prime with residue one modulo three and a period coprime
to three must factor into two normalized Jacobi sums in any characteristic-zero
domain containing a primitive cube root of unity. -/
theorem factors_of_period {k q : ℕ} {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Fact q.Prime]
    (ho : q≠2) (h3 : ¬3∣k) (hdiv : 3∣q-1) (hqk : q∣2^k-1)
    {μ : R} (hμ : IsPrimitiveRoot μ 3) :
    ∃ χ : MulChar (ZMod q) R, orderOf χ=3 ∧
      jacobiSum χ χ * jacobiSum χ⁻¹ χ⁻¹ = (q:R) ∧
      ((2:R)∣jacobiSum χ χ-1 ∧ (3:R)∣jacobiSum χ χ+1) ∧
      ((2:R)∣jacobiSum χ⁻¹ χ⁻¹-1 ∧ (3:R)∣jacobiSum χ⁻¹ χ⁻¹+1) := by
  obtain ⟨χ,hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod q) (by simpa only [ZMod.card] using hdiv) hμ
  have hc : χ^3=1 := hχ ▸ pow_orderOf_eq_one χ
  have hci : (χ⁻¹)^3=1 := by rw [inv_pow,hc,inv_one]
  refine ⟨χ,hχ,?_,integral_of_period ho h3 hdiv hqk χ hc hμ,integral_of_period ho h3 hdiv hqk χ⁻¹ hci hμ⟩
  let φ := algebraMap R (FractionRing R)
  have hinj : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  let ψ := χ.ringHomComp φ
  have hχ1 : χ≠1 := by intro h; rw [h,orderOf_one] at hχ; omega
  have hψ : ψ≠1 := (MulChar.ringHomComp_ne_one_iff hinj).mpr hχ1
  have hχ2 : χ*χ≠1 := by
    intro he
    have ht := orderOf_dvd_of_pow_eq_one (show χ^2=1 by simpa [pow_two] using he)
    rw [hχ] at ht; omega
  have hψ2 : ψ*ψ≠1 := by
    change χ.ringHomComp φ * χ.ringHomComp φ ≠ 1
    rw [←MulChar.ringHomComp_mul]
    exact (MulChar.ringHomComp_ne_one_iff hinj).mpr hχ2
  have hchar : ringChar (FractionRing R) ≠ ringChar (ZMod q) := by
    rw [ringChar.eq_zero,ringChar.eq (ZMod q) q]
    exact (Fact.out : q.Prime).ne_zero.symm
  have he := jacobiSum_mul_jacobiSum_inv hchar hψ hψ hψ2
  apply hinj
  rw [map_mul,map_natCast,←jacobiSum_ringHomComp,←jacobiSum_ringHomComp]
  simpa only [ψ,MulChar.ringHomComp_inv,ZMod.card] using he


end HaslerCubicJacobi

namespace HaslerEisensteinPrime
open NumberField

private theorem two_factors {p a b : ℕ} (hp : p.Prime) (h : a*b=p^2)
    (ha : a≠1) (hb : b≠1) : a=p ∧ b=p := by
  have hd : a∣p^2 := h ▸ dvd_mul_right _ _
  obtain ⟨e,he,hae⟩ := (Nat.dvd_prime_pow hp).mp hd
  interval_cases e
  · simp_all
  · rw [pow_one] at hae
    refine ⟨hae,?_⟩
    rw [hae,pow_two] at h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  · rw [hae] at h
    have H : p^2*b=p^2*1 := by simpa using h
    exact (hb (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) H)).elim

/-- In a quadratic number field, two nonunit integral factors of a rational
prime both have absolute ideal norm equal to that prime and hence are prime elements. -/
theorem quadratic_factors {K : Type*} [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K=2) {q : ℕ} (hq : q.Prime) {J L : 𝓞 K}
    (hprod : J*L=(q:𝓞 K)) (hJ : ¬ IsUnit J) (hL : ¬ IsUnit L) :
    (Ideal.span {J}).absNorm=q ∧ (Ideal.span {L}).absNorm=q ∧ Prime J ∧ Prime L := by
  have h : (Ideal.span {J}).absNorm * (Ideal.span {L}).absNorm=q^2 := by
    rw [←map_mul,Ideal.span_singleton_mul_span_singleton,hprod,Ideal.absNorm_span_natCast,
      RingOfIntegers.rank,hdegree]
  have nonunit (v : 𝓞 K) (hv : ¬IsUnit v) : (Ideal.span {v}).absNorm≠1 :=
    fun H => hv (Ideal.span_singleton_eq_top.mp (Ideal.absNorm_eq_one_iff.mp H))
  obtain ⟨hv,hw⟩ := two_factors hq h (nonunit J hJ) (nonunit L hL)
  have hir : Irreducible q := Nat.irreducible_iff_prime.mpr (Nat.prime_iff.mp hq)
  have hn : J*L≠0 := hprod ▸ Nat.cast_ne_zero.mpr hq.ne_zero
  exact ⟨hv,hw,Ideal.prime_of_irreducible_absNorm_span (left_ne_zero_of_mul hn) (hv ▸ hir),
    Ideal.prime_of_irreducible_absNorm_span (right_ne_zero_of_mul hn) (hw ▸ hir)⟩

/-- Prime transfer for the two Jacobi factors in the Eisenstein integers. -/
theorem factors {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {q : ℕ} (hq : q.Prime) {J L : 𝓞 K} (hp : J*L=(q:𝓞 K))
    (hJ : ¬ IsUnit J) (hL : ¬ IsUnit L) : Prime J ∧ Prime L := by
  have H : Module.finrank ℚ K=2 := by
    rw [IsCyclotomicExtension.Rat.finrank 3 K,Nat.totient_prime Nat.prime_three]
  exact (quadratic_factors H hq hp hJ hL).2.2

end HaslerEisensteinPrime

open NumberField
namespace HaslerEisensteinJacobi

private theorem real_unit {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3) {x : 𝓞 K} (hu : IsUnit x) (hc : (3:𝓞 K)∣x+1) :
    x=1 ∨ x= -1 := by
  obtain ⟨u,rfl⟩ := hu
  have hlambda : (hζ.toInteger-1)^2 ∣ (3:𝓞 K) := by
    refine ⟨-hζ.toInteger^2,?_⟩
    have hroot := hζ.toInteger_isPrimitiveRoot.geom_sum_eq_zero (by decide : 1<3)
    simp [Finset.sum_range_succ] at hroot
    have hc3 := hζ.toInteger_cube_eq_one
    linear_combination (hζ.toInteger-2)*hc3+hroot
  have hh := IsCyclotomicExtension.Rat.Three.eq_one_or_neg_one_of_unit_of_congruent hζ u
    ⟨-1,by simpa using hlambda.trans hc⟩
  rcases hh with h|h <;> simp [h]

private theorem star_sum {q : ℕ} [Fact q.Prime] (χ : MulChar (ZMod q) ℂ) :
    star (jacobiSum χ χ) = jacobiSum χ⁻¹ χ⁻¹ := by
  simp [jacobiSum,star_mul,MulChar.star_apply',mul_comm]

/-- Each odd split rational prime with a period coprime to three admits two prime
Eisenstein factors with prescribed residues at both 2 and 3. -/
theorem normalized_of_period {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {k q : ℕ} (hp : q.Prime) (ho : q≠2) (h3 : ¬3∣k) (hdiv : 3∣q-1)
    (hqk : q∣2^k-1) :
    ∃ J L : 𝓞 K, (q:𝓞 K)=J*L ∧ Prime J ∧ Prime L ∧
      (2:𝓞 K)∣J-1 ∧ (2:𝓞 K)∣L-1 ∧ (3:𝓞 K)∣J+1 ∧ (3:𝓞 K)∣L+1 := by
  let : Fact q.Prime := ⟨hp⟩
  let hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  obtain ⟨χ,_,hprod,hJ,hL⟩ := HaslerCubicJacobi.factors_of_period ho h3 hdiv hqk hζ.toInteger_isPrimitiveRoot
  let J := jacobiSum χ χ
  let L := jacobiSum χ⁻¹ χ⁻¹
  obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  let φ := σ.comp (algebraMap (𝓞 K) K)
  have hconj : star (φ J)=φ L := by
    dsimp only [J,L]
    rw [←jacobiSum_ringHomComp,star_sum,←jacobiSum_ringHomComp,MulChar.ringHomComp_inv]
  have hprod' : φ J * φ L=(q:ℂ) := by simpa only [map_mul,map_natCast,J,L] using congrArg φ hprod
  have hne : (q:ℂ)≠1 := by exact_mod_cast hp.ne_one
  have obstruction (a b : 𝓞 K) (hc : (3:𝓞 K)∣a+1) (hs : star (φ a)=φ b)
      (hm : φ a * φ b=(q:ℂ)) : ¬ IsUnit a := by
    intro hu
    rcases real_unit hζ hu hc with h|h <;> rw [h] at hs hm <;>
      simp only [map_one,map_neg,star_one,star_neg] at hs hm <;> rw [←hs] at hm <;>
      exact hne (by simpa using hm.symm)
  have hnJ := obstruction J L hJ.2 hconj hprod'
  have hnL := obstruction L J hL.2 (by rw [←hconj,star_star]) ((mul_comm (φ L) (φ J)).trans hprod')
  obtain ⟨hj,hl⟩ := HaslerEisensteinPrime.factors hp hprod hnJ hnL
  exact ⟨J,L,hprod.symm,hj,hl,hJ.1,hL.1,hJ.2,hL.2⟩

end HaslerEisensteinJacobi

namespace HaslerEisensteinTransfer

variable {R : Type*} [CommRing R]

/-- If each rational prime factor of a positive natural number splits into
two irreducibles with prescribed residues, every divisor of the number in
the ring inherits the product residues up to a single unit. -/
theorem transfer [DecompositionMonoid R] {N : ℕ} (hN : 0 < N)
    (hsplit : ∀ q : ℕ, q.Prime → q ∣ N → ∃ J L : R,
      (q : R) = J*L ∧ Irreducible J ∧ Irreducible L ∧
      (2:R) ∣ J-1 ∧ (2:R) ∣ L-1 ∧ (3:R) ∣ J+1 ∧ (3:R) ∣ L+1)
    {α : R} (hα : α ∣ (N:R)) :
    ∃ (u : Rˣ) (β : R), α=(u:R)*β ∧ (2:R) ∣ β-1 ∧
      ∃ n : ℤ, (n=1 ∨ n= -1) ∧ (3:R) ∣ β-(n:R) := by
  let P (x : R) : Prop :=
    ∃ (u : Rˣ) (β : R), x = (u : R) * β ∧ (2 : R) ∣ β - 1 ∧
      ∃ n : ℤ, (n = 1 ∨ n = -1) ∧ (3 : R) ∣ β - (n : R)

  have of_unit {x : R} (h : IsUnit x) : P x := by
    obtain ⟨u,rfl⟩ := h
    exact ⟨u,1,by simp,by simp,1,Or.inl rfl,by simp⟩

  have mul_congr {a x y r s : R} (hx : a ∣ x-r) (hy : a ∣ y-s) :
      a ∣ x*y-r*s := by
    convert dvd_add (dvd_mul_of_dvd_left hx y) (dvd_mul_of_dvd_right hy r) using 1
    ring

  have closed_mul {x y : R} (hx : P x) (hy : P y) :
      P (x*y) := by
    obtain ⟨u,A,rfl,hA,n,hn,hnA⟩ := hx
    obtain ⟨v,B,rfl,hB,m,hm,hmB⟩ := hy
    refine ⟨u*v,A*B,by simp only [Units.val_mul]; ring,?_,n*m,?_,?_⟩
    · simpa using mul_congr hA hB
    · rcases hn with rfl|rfl <;> rcases hm with rfl|rfl <;> simp
    · simpa only [Int.cast_mul] using mul_congr hnA hmB

  have divisor_of_factor {J x : R} (hirr : Irreducible J)
      (h2 : (2:R) ∣ J-1) (h3 : (3:R) ∣ J+1) (hx : x ∣ J) : P x := by
    obtain h | ⟨u,hu⟩ := hirr.dvd_iff.mp hx
    · exact of_unit h
    · exact ⟨u,J,hu.symm.trans (mul_comm _ _),h2,-1,Or.inr rfl,by simpa using h3⟩
  change P α
  have aux (m : ℕ) (hm : m ∣ N) {x : R} (hx : x ∣ (m : R)) : P x := by
    induction m using Nat.recOnMul generalizing x with
    | zero => exact (hN.ne' (by simpa using hm)).elim
    | one => exact of_unit (isUnit_of_dvd_one (by simpa using hx))
    | prime q hq =>
      obtain ⟨J,L,hqJL,hJ,hL,hJ2,hL2,hJ3,hL3⟩ := hsplit q hq hm
      obtain ⟨a,b,ha,hb,rfl⟩ := dvd_mul.mp (hqJL ▸ hx)
      exact closed_mul (divisor_of_factor hJ hJ2 hJ3 ha) (divisor_of_factor hL hL2 hL3 hb)
    | mul a b ihA ihB =>
      rw [Nat.cast_mul] at hx
      obtain ⟨c,d,hc,hd,rfl⟩ := dvd_mul.mp hx
      exact closed_mul (ihA ((dvd_mul_right a b).trans hm) hc) (ihB ((dvd_mul_left b a).trans hm) hd)
  exact aux N dvd_rfl hα

end HaslerEisensteinTransfer

open NumberField IsCyclotomicExtension

namespace HaslerEisensteinCube

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
variable {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

private theorem residue_eq_zero {R : Type*} [CommRing R] (p x : R) :
    Ideal.Quotient.mk (Ideal.span {p}) x = 0 ↔ p ∣ x := by
  exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

private theorem residue_eq {R : Type*} [CommRing R] (p x y : R) :
    Ideal.Quotient.mk (Ideal.span {p}) x = Ideal.Quotient.mk (Ideal.span {p}) y ↔ p ∣ x - y := by
  rw [← residue_eq_zero, map_sub, sub_eq_zero]

omit [IsCyclotomicExtension {3} ℚ K] in
private theorem two_not_dvd_one : ¬ (2 : 𝓞 K) ∣ 1 := by
  intro h
  have h' := (isUnit_of_dvd_one h).map (Algebra.norm ℤ)
  have he : Module.finrank ℤ (𝓞 K) ≠ 0 := by
    rw [RingOfIntegers.rank]
    exact Module.finrank_pos.ne'
  have hu : IsUnit ((2 : ℤ) ^ Module.finrank ℤ (𝓞 K)) := by
    have hN : Algebra.norm ℤ (2 : 𝓞 K) = (2 : ℤ) ^ Module.finrank ℤ (𝓞 K) :=
      Algebra.norm_natCast ℤ 2
    rwa [hN] at h'
  have := (isUnit_pow_iff he).mp hu
  norm_num [Int.isUnit_iff] at this

/-- The primary congruence modulo 3 and the residue 1 modulo 2 cannot
simultaneously normalize an associate of w + ζ in the indicated class of w. -/
theorem no_normalized_factorization_int
    (w : ℤ) (hw2 : (2 : ℤ) ∣ w) (hw3 : (3 : ℤ) ∣ w - 1)
    (u : (𝓞 K)ˣ) (β : 𝓞 K)
    (hα : (w : 𝓞 K) + hζ.toInteger = (u : 𝓞 K) * β)
    (hβ2 : (2 : 𝓞 K) ∣ β - 1)
    (hβ3 : ∃ n : ℤ, (3 : 𝓞 K) ∣ β - n) : False := by
  let e : (𝓞 K)ˣ := (hζ.toInteger_isPrimitiveRoot.isUnit (by decide)).unit
  have he : (e : 𝓞 K) = hζ.toInteger := rfl
  have heq : hζ.toInteger ^ 2 + hζ.toInteger + 1 = 0 :=
    Rat.Three.eta_sq_add_eta_add_one hζ
  let f := Ideal.Quotient.mk (Ideal.span {(3 : 𝓞 K)})
  have hf : f 3 = 0 := (residue_eq_zero _ _).2 dvd_rfl
  obtain ⟨v3, hv3⟩ := hw3
  have hw' : (w : 𝓞 K) = 3 * (v3 : 𝓞 K) + 1 := by exact_mod_cast (show w = 3 * v3 + 1 by omega)
  have hwf : f w = 1 := by rw [hw', map_add, map_mul, hf, zero_mul, map_one, zero_add]
  obtain ⟨n, hn⟩ := hβ3
  have hn' := (residue_eq _ _ _).2 hn
  change f β = f (n : 𝓞 K) at hn'
  have hprod := congrArg f hα
  rw [map_add, map_mul, hwf, hn'] at hprod
  have hpoly := congrArg f heq
  simp only [map_add, map_pow, map_zero, map_one] at hpoly
  let Z := f ((e * u : (𝓞 K)ˣ) : 𝓞 K)
  let N := f (n : 𝓞 K)
  have hzn : Z * N = -1 := by
    dsimp only [Z, N, Units.val_mul]
    rw [map_mul, he]
    linear_combination hpoly - f hζ.toInteger * hprod
  have hn3 : (3 : ℤ) ∣ n ^ 3 - n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simp only [Int.cast_sub, Int.cast_pow, ZMod.pow_card, sub_self]
  obtain ⟨c, hc⟩ := hn3
  have hc' : (n : 𝓞 K) ^ 3 - (n : 𝓞 K) = 3 * (c : 𝓞 K) := by exact_mod_cast hc
  have hcube : N ^ 3 = N := by
    have h := congrArg f hc'
    rw [map_sub, map_pow, map_mul, hf, zero_mul, sub_eq_zero] at h
    exact h
  have hNsq : N ^ 2 = 1 := by linear_combination (N ^ 2 - 1) * hzn - Z * hcube
  have hZ : Z = -N := by linear_combination N * hzn - Z * hNsq
  have h3dvd : (3 : 𝓞 K) ∣ ((e * u : (𝓞 K)ˣ) : 𝓞 K) - ((-n : ℤ) : 𝓞 K) := by
    apply (residue_eq _ _ _).1
    simpa only [Int.cast_neg, map_neg] using hZ
  have hlam : (hζ.toInteger - 1) ^ 2 ∣ (3 : 𝓞 K) := by
    refine ⟨-hζ.toInteger ^ 2, ?_⟩
    have he3 : hζ.toInteger ^ 3 = 1 := hζ.toInteger_cube_eq_one
    linear_combination hζ.toInteger ^ 2 * heq - 3 * he3
  have hunit := Rat.Three.eq_one_or_neg_one_of_unit_of_congruent
    hζ (e * u) ⟨-n, hlam.trans h3dvd⟩
  let g := Ideal.Quotient.mk (Ideal.span {(2 : 𝓞 K)})
  have hg : g 2 = 0 := (residue_eq_zero _ _).2 dvd_rfl
  obtain ⟨v, hv⟩ := hw2
  have hwg : g w = 0 := by
    have hwv : (w : 𝓞 K) = 2 * (v : 𝓞 K) := by exact_mod_cast hv
    rw [hwv, map_mul, hg, zero_mul]
  have hbg : g β = 1 := by
    simpa only [map_one] using (residue_eq _ _ _).2 hβ2
  have hgu := congrArg g hα
  rw [map_add, map_mul, hwg, hbg, zero_add, mul_one] at hgu
  have hgu2 : g (((e * u : (𝓞 K)ˣ)) : 𝓞 K) = g hζ.toInteger ^ 2 := by
    rw [Units.val_mul, map_mul, he, ← hgu, pow_two]
  have hg2 : (2 : 𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)}) = 0 := by
    calc (2 : 𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)}) = g (1 + 1) := by rw [map_add, map_one]; norm_num
         _ = 0 := by simpa only [one_add_one_eq_two] using hg
  have hgq := congrArg g heq
  simp only [map_add, map_pow, map_one, map_zero] at hgq
  have hsq : g hζ.toInteger ^ 2 = 1 := by
    rcases hunit with h | h
    · rw [← hgu2, h, Units.val_one, map_one]
    · rw [← hgu2, h, Units.val_neg, Units.val_one, map_neg, map_one]
      linear_combination -hg2
  have hzero : g hζ.toInteger = 0 := by linear_combination hgq - hsq - hg2
  have hone : g 1 = 0 := by rw [map_one, ← hsq, hzero, zero_pow (by decide)]
  exact two_not_dvd_one ((residue_eq_zero _ _).1 hone)

theorem no_normalized_factorization
    (w : ℕ) (hw2 : Even w) (hw3 : w % 3 = 1)
    (u : (𝓞 K)ˣ) (β : 𝓞 K)
    (hα : (w : 𝓞 K) + hζ.toInteger = (u : 𝓞 K) * β)
    (hβ2 : (2 : 𝓞 K) ∣ β - 1)
    (hβ3 : ∃ n : ℤ, (3 : 𝓞 K) ∣ β - n) : False := by
  apply no_normalized_factorization_int hζ (w : ℤ) _ _ u β _ hβ2 hβ3
  · obtain ⟨t, ht⟩ := hw2
    exact ⟨t, by exact_mod_cast (show w = 2 * t by omega)⟩
  · exact ⟨(w / 3 : ℕ), by omega⟩
  · exact_mod_cast hα


end HaslerEisensteinCube

open NumberField IsCyclotomicExtension HaslerEisensteinCube

namespace HaslerPositiveNorm

variable {K : Type*} [Field K]
variable {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

/-- Arithmetic of the norm of w + η. Every prime in its norm supports a
primitive third root. -/
theorem arithmetic {w : ℕ} (hw : 1 < w) (_hw2 : Even w) (hw3 : w % 3 = 1) :
    0 < w ^ 2 - w + 1 ∧
    (∀ q : ℕ, q.Prime → q ∣ w ^ 2 - w + 1 → q ≠ 2 ∧ 3 ∣ q - 1) ∧
    ((w : 𝓞 K) + hζ.toInteger) ∣ ((w ^ 2 - w + 1 : ℕ) : 𝓞 K) := by
  have hle : w ≤ w ^ 2 := by nlinarith
  refine ⟨by omega, ?_, ?_⟩
  · intro q hq hd
    let : Fact q.Prime := ⟨hq⟩
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast [Nat.cast_sub hle] at hzero
    let x := -(w : ZMod q)
    have hx : x ^ 2 + x + 1 = 0 := by dsimp [x]; linear_combination hzero
    have hc : x ^ 3 = 1 := by linear_combination (x - 1) * hx
    have h1 : x ≠ 1 := by
      intro h
      rw [h] at hx
      have h3 : (3 : ZMod q) = 0 := by convert hx using 1; ring
      have hq3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h3)
      have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
      subst q
      have hw1 : (w : ZMod 3) = 1 := by
        rw [← ZMod.natCast_mod w 3, hw3]; rfl
      change -(w : ZMod 3) = 1 at h
      rw [hw1] at h
      have hz : ((2 : ℕ) : ZMod 3) = 0 := by push_cast; linear_combination -h
      have := (ZMod.natCast_eq_zero_iff 2 3).mp hz
      omega
    have hx0 : x ≠ 0 := by intro ha; simp [ha] at hc
    have ho : orderOf x = 3 := (orderOf_eq_prime_iff (x := x)).mpr ⟨hc, h1⟩
    have hd3 := ZMod.orderOf_dvd_card_sub_one hx0
    rw [ho] at hd3
    exact ⟨by rintro rfl; norm_num at hd3, hd3⟩
  · refine ⟨(w : 𝓞 K) + hζ.toInteger ^ 2, ?_⟩
    push_cast [Nat.cast_sub hle]
    have H := Rat.Three.eta_sq_add_eta_add_one hζ
    have G := hζ.toInteger_cube_eq_one
    change hζ.toInteger ^ 2 + hζ.toInteger + 1 = 0 at H
    change hζ.toInteger ^ 3 = 1 at G
    linear_combination -(w : 𝓞 K) * H - G

end HaslerPositiveNorm

/-- The dyadic order forces k into the two noncubic residues above 1 modulo 3. -/
private theorem noncubic_residue {k t : ℕ} (hk : 1 < k) (h4 : 4 ∣ k)
    (hd : orderOf (2 : ZMod (k-1)) = 2^t) :
    (k % 9 = 4 ∨ k % 9 = 7) ∧ ¬ ∃ w : ℕ, k = w^3 := by
  have h3 := predecessor_three hk h4 hd
  have h9 : ¬ 9 ∣ k-1 := by
    intro h
    have hm := (order_test _ _).mp (hd ▸ dvd_refl _ : orderOf (2 : ZMod (k-1)) ∣ 2^t)
    have ho : orderOf (2 : ZMod 9) = 6 := (orderOf_eq_iff (by decide : 0 < 6)).mpr
      ⟨by decide, by intro j hj hh; interval_cases j <;> decide⟩
    have h6 := (order_test 9 (2^t)).mpr (h.trans hm)
    rw [ho] at h6
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow ((by decide : 3 ∣ 6).trans h6))
  have hr : k % 9 = 4 ∨ k % 9 = 7 := by omega
  refine ⟨hr, ?_⟩
  rintro ⟨w,rfl⟩
  have hsmall := Nat.mod_lt w (by decide : 0 < 9)
  rw [Nat.pow_mod w 3 9] at hr
  generalize w % 9 = r at hr hsmall
  interval_cases r <;> norm_num at hr

/-- Every Eisenstein norm in this family requires a period divisible by three,
and therefore cannot divide the quartic in the dyadic branch. -/
private theorem no_norm {k : ℕ} (hn : ¬ 3 ∣ k) (hm : k^4 - 1 ∣ 2^k - 1)
    (w : ℕ) (he : Even w) (hw3 : w % 3 = 1) (hw : 1 < w) :
    ¬ (w^2 - w + 1) ∣ k^4-1 := by
  intro hdiv
  let K := CyclotomicField 3 ℚ
  let : IsCyclotomicExtension {3} ℚ K := by
    let : NeZero ((3:ℕ):ℚ) := ⟨by norm_num⟩
    exact CyclotomicField.isCyclotomicExtension (n:=3) (K:=ℚ)
  let : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  let hζ := zeta_spec 3 ℚ K
  obtain ⟨hN,hs,hα⟩ := HaslerPositiveNorm.arithmetic hζ hw he hw3
  have split (q : ℕ) (hp : q.Prime) (hq : q ∣ w^2-w+1) :
      ∃ J L : 𝓞 K, (q:𝓞 K)=J*L ∧ Irreducible J ∧ Irreducible L ∧
        (2:𝓞 K)∣J-1 ∧ (2:𝓞 K)∣L-1 ∧ (3:𝓞 K)∣J+1 ∧ (3:𝓞 K)∣L+1 := by
    obtain ⟨h2,hq3⟩ := hs q hp hq
    obtain ⟨J,L,h,j,l,hj,hl,hj3,hl3⟩ := HaslerEisensteinJacobi.normalized_of_period
      (K:=K) hp h2 hn hq3 (hq.trans (hdiv.trans hm))
    exact ⟨J,L,h,j.irreducible,l.irreducible,hj,hl,hj3,hl3⟩
  obtain ⟨u,β,hu,hβ,n,_,hnβ⟩ := HaslerEisensteinTransfer.transfer hN split hα
  exact HaslerEisensteinCube.no_normalized_factorization hζ w he hw3 u β hu hβ ⟨n,hnβ⟩

open OMA.R_OeisA1146_conjecture_R2 (pow_two_eq_one_of_dvd)

/-- Given two coprime consecutive factors n-1 and n+1 for even n. -/
theorem neighbor_coprime {n : ℕ} (hn : 1 ≤ n) (h2 : 2 ∣ n) :
    (n-1).Coprime (n+1) := by
  by_contra h
  obtain ⟨q,hq,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  rw [show n+1 = n-1+2 by omega] at hb
  have hh := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((Nat.dvd_add_iff_right ha).mpr hb)
  subst q
  omega

theorem order_dvd_mersenne {n e : ℕ} (h : orderOf (2 : ZMod n) ∣ e) : n ∣ 2^e-1 := by
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow e 2 (by decide))).mp
  apply (ZMod.natCast_eq_natCast_iff 1 (2^e) n).mp
  simpa only [Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using (orderOf_dvd_iff_pow_eq_one.mp h).symm

/-- Inside a factor of the longer Mersenne number coprime to u, every
prime power belongs entirely to the first factor or to the geometric sum. -/
theorem unitary_split {A B C d u : ℕ} (hC : 2^d-1 = A*C)
    (hAB : A*B ∣ 2^(d*u)-1) (hA : A ≠ 0) (hBu : B.Coprime u) :
    ∃ g f : ℕ, B = g*f ∧ g ∣ C ∧ f ∣ ∑ i ∈ Finset.range u, (2^d)^i ∧
      g.Coprime f ∧ ∀ q : ℕ, q.Prime → q ∣ f → ¬ orderOf (2 : ZMod q) ∣ d := by
  let S : ℕ := ∑ i ∈ Finset.range u, (2^d)^i
  have hprod : 2^(d*u)-1 = A*(C*S) := by
    rw [pow_mul, ← geom_sum_mul_of_one_le (Nat.one_le_pow d 2 (by decide)) u,hC]
    dsimp [S]; ring
  rw [hprod,mul_dvd_mul_iff_left hA] at hAB
  obtain ⟨g,f,hg,hf,hB⟩ := dvd_mul.mp hAB
  have hlocal (q : ℕ) (hq : q.Prime) (hqf : q ∣ f) (ho : orderOf (2 : ZMod q) ∣ d) : False := by
    have hz := orderOf_dvd_iff_pow_eq_one.mp ho
    have hzero := (ZMod.natCast_eq_zero_iff S q).mpr (hqf.trans hf)
    have hqu : q ∣ u := (ZMod.natCast_eq_zero_iff u q).mp (by simpa [S,hz] using hzero)
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hB ▸ hqf.trans (dvd_mul_left _ _),hqu⟩ hBu
  refine ⟨g,f,hB,hg,hf,?_,hlocal⟩
  by_contra h
  obtain ⟨q,hq,hqg,hqf⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  apply hlocal q hq hqf
  apply orderOf_dvd_of_pow_eq_one
  apply pow_two_eq_one_of_dvd
  rw [hC]
  exact (hqg.trans hg).trans (dvd_mul_left _ _)

private theorem split_mersenne (t : ℕ) :
    2^(2^(t+1))-1 = (2^(2^t)-1)*(2^(2^t)+1) := by
  rw [pow_succ 2 t,pow_mul,pow_two]
  have hp := Nat.one_le_pow (2^t) 2 (by decide)
  generalize (2:ℕ)^(2^t) = x at *
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  exact Nat.sub_eq_of_eq_add (by ring)

theorem order_at_fermat_factor {t q : ℕ} (hq : q.Prime) (hd : q ∣ 2^(2^t)+1) :
    orderOf (2 : ZMod q) = 2^(t+1) := by
  have he := dvd_pow_self 2 (pow_ne_zero t (by decide : (2:ℕ)≠0))
  have hn : q ≠ 2 := by rintro rfl; omega
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (2<q) := ⟨by have := hq.two_le; omega⟩
  have h : (2 : ZMod q) ^ (2^t) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  apply orderOf_eq_prime_pow
  · rw [h]; exact ZMod.neg_one_ne_one
  · rw [pow_succ,pow_mul,h]; ring

private theorem fermat_factor_residue {t B : ℕ} (hB : B ∣ 2^(2^t)+1) :
    B ≡ 1 [MOD 2^(t+1)] := by
  apply modEq_one_of_prime_divisors (by rintro rfl; simp at hB)
  intro q hq hd
  have : Fact q.Prime := ⟨hq⟩
  have he := order_at_fermat_factor hq (hd.trans hB)
  have hn : (2:ZMod q) ≠ 0 := by
    intro hz
    rw [hz,orderOf_zero] at he
    have hq' := pow_pos (by decide : (0:ℕ)<2) (t+1)
    omega
  exact (Nat.modEq_of_dvd' hq.pos (he ▸ ZMod.orderOf_dvd_card_sub_one hn)).symm

/-- Every node of positive dyadic order has a strictly smaller predecessor
node. Its predecessor modulus is the canonical gcd with the lower Mersenne number. -/
theorem remove_highest_layer {k t : ℕ} (hk : 1<k)
    (hd : orderOf (2:ZMod (k-1))=2^(t+1)) (hdk : 2^(t+1) ∣ k) :
    let A := (k-1).gcd (2^(2^t)-1)
    ∃ B : ℕ, k-1=A*B ∧ 1<B ∧ B ∣ 2^(2^t)+1 ∧
      2^(t+1) ∣ A+1 ∧ A+1<k ∧ orderOf (2:ZMod A) ∣ 2^t ∧
      orderOf (2:ZMod A) ∣ A+1 ∧ A.Coprime B := by
  dsimp only
  let A := (k-1).gcd (2^(2^t)-1)
  have hg : A ∣ k-1 := Nat.gcd_dvd_left .. 
  have ha : A ∣ 2^(2^t)-1 := Nat.gcd_dvd_right ..
  have hao := (order_test A (2^t)).mpr ha
  obtain ⟨B,hab⟩ := hg
  have hA0 : A≠0 := by intro hh; rw [hh,zero_mul] at hab; omega
  have hdall := (order_test (k-1) (2^(t+1))).mp (hd ▸ dvd_refl _)
  rw [split_mersenne,mul_comm] at hdall
  have hdiv : k-1 ∣ (2^(2^t)+1)*A := dvd_mul_gcd_of_dvd_mul hdall
  rw [hab,mul_comm _ A,mul_dvd_mul_iff_left hA0] at hdiv
  have hBgt : 1<B := by
    by_contra! hh
    interval_cases B
    · simp at hab; omega
    · simp at hab
      have hbad : 2^(t+1) ∣ 2^t := hd ▸ hab ▸ hao
      exact (by have h := Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:ℕ)) |>.mp hbad; omega)
  have hbmod := fermat_factor_residue hdiv
  have hmod : k ≡ A+1 [MOD 2^(t+1)] := by
    have h := (hbmod.mul_left A).add_right 1
    simpa only [←hab,Nat.mul_one,Nat.sub_add_cancel hk.le] using h
  have hnode := Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdk))
  refine ⟨B,hab,hBgt,hdiv,hnode,by change A+1<k; have hh : A*1<A*B := Nat.mul_lt_mul_of_pos_left hBgt (by omega); omega,hao,
    hao.trans ((pow_dvd_pow 2 (by omega : t≤t+1)).trans hnode),?_⟩
  by_contra hh
  obtain ⟨q,hq,hqa,hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  have hdq := order_at_fermat_factor hq (hqb.trans hdiv)
  have hs := (order_test q (2^t)).mpr (hqa.trans ha)
  rw [hdq] at hs
  exact (by have h := Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:ℕ)) |>.mp hs; omega)

/-- Both successors are absorbed by the complement of the predecessor. -/
def H1 : Prop := ∀ k t C : ℕ, 1 < k → 5 ≤ t →
  (let A := (k-1).gcd (2^(2^(t-1))-1)
    ∃ B : ℕ, k-1=A*B ∧ 1<B ∧ B ∣ 2^(2^(t-1))+1 ∧ 2^t ∣ A+1 ∧ A+1<k ∧
      orderOf (2:ZMod A) ∣ 2^(t-1) ∧ orderOf (2:ZMod A) ∣ A+1 ∧ A.Coprime B) →
  (k % 9 = 4 ∨ k % 9 = 7) → (¬ ∃ w : ℕ, k = w^3) →
  (∀ w : ℕ, Even w → w % 3 = 1 → 1 < w → ¬ (w^2-w+1) ∣ k^4-1) →
  orderOf (2 : ZMod (k-1)) = 2^t → 2^t ∣ k →
  2^(2^t)-1 = (k-1)*C → (k+1)*(k^2+1) ∣ C → ∃ a : ℕ, k = 2^a

/-- A nontrivial part of the successors is supported on new local orders. -/
def H2 : Prop := ∀ k t C u g f : ℕ, 1 < k → 5 ≤ t →
  (let A := (k-1).gcd (2^(2^(t-1))-1)
    ∃ B : ℕ, k-1=A*B ∧ 1<B ∧ B ∣ 2^(2^(t-1))+1 ∧ 2^t ∣ A+1 ∧ A+1<k ∧
      orderOf (2:ZMod A) ∣ 2^(t-1) ∧ orderOf (2:ZMod A) ∣ A+1 ∧ A.Coprime B) →
  (k % 9 = 4 ∨ k % 9 = 7) → (¬ ∃ w : ℕ, k = w^3) →
  (∀ w : ℕ, Even w → w % 3 = 1 → 1 < w → ¬ (w^2-w+1) ∣ k^4-1) →
  orderOf (2 : ZMod (k-1)) = 2^t → k = 2^t*u → 2^(2^t)-1 = (k-1)*C →
  (k+1)*(k^2+1) = g*f → g ∣ C → 1 < f → g.Coprime f →
  (∀ q : ℕ, q.Prime → q ∣ f → ¬orderOf (2 : ZMod q) ∣ 2^t) →
  f ∣ ∑ i ∈ Finset.range u, (2^(2^t))^i → ∃ a : ℕ, k = 2^a

theorem main : H1 → H2 → OMA.R_OeisA1146_conjecture_R2.H2 := by
  intro h1 h2 k t ht hk hd hdk hp hs
  have hparent : (let A := (k-1).gcd (2^(2^(t-1))-1)
    ∃ B : ℕ, k-1=A*B ∧ 1<B ∧ B ∣ 2^(2^(t-1))+1 ∧ 2^t ∣ A+1 ∧ A+1<k ∧
      orderOf (2:ZMod A) ∣ 2^(t-1) ∧ orderOf (2:ZMod A) ∣ A+1 ∧ A.Coprime B) := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
    exact remove_highest_layer hk hd hdk
  obtain ⟨hres,hnc⟩ := noncubic_residue hk
    ((show (2:ℕ)^2 ∣ 2^t from pow_dvd_pow _ (by omega)).trans hdk) hd
  have htwo : 2 ∣ k := (show (2:ℕ)^1 ∣ 2^t from pow_dvd_pow 2 (by omega)).trans hdk
  have hperiod : orderOf (2 : ZMod (k-1)) ∣ 2^t := by rw [hd]
  obtain ⟨C,hC⟩ := order_dvd_mersenne hperiod
  let B := (k+1)*(k^2+1)
  have hfac : (k-1)*(k+1) = k^2-1 := by
    symm; apply Nat.sub_eq_of_eq_add
    obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]; ring
  have hAB : (k-1)*B ∣ 2^k-1 := by
    dsimp [B]; rw [← mul_assoc]
    have hc := neighbor_coprime (Nat.one_le_pow 2 k hk.le) (htwo.trans (dvd_pow_self k (by decide : 2 ≠ 0)))
    rw [← hfac] at hc
    exact hc.mul_dvd_of_dvd_of_dvd ((neighbor_coprime hk.le htwo).mul_dvd_of_dvd_of_dvd
      (order_dvd_mersenne (hd ▸ hdk)) (order_dvd_mersenne hp)) (order_dvd_mersenne hs)
  have hquartic : (k-1)*B = k^4-1 := by
    dsimp [B]
    rw [← mul_assoc, hfac]
    symm
    apply Nat.sub_eq_of_eq_add
    have h := Nat.sub_add_cancel (Nat.one_le_pow 2 k hk.le)
    rw [show k^4 = (k^2)^2 by ring]
    generalize k^2-1 = z at h ⊢
    rw [← h]
    ring
  have hnorm := no_norm (by omega : ¬ 3 ∣ k) (hquartic ▸ hAB)
  by_cases hb : B ∣ C
  · exact h1 k t C hk ht hparent hres hnc hnorm hd hdk hC hb
  obtain ⟨u,hu⟩ := hdk
  have hBu : B.Coprime u := by
    by_contra hn
    obtain ⟨q,hq,hqB,hqu⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hqk : q ∣ k := hu ▸ hqu.trans (dvd_mul_left _ _)
    rcases hq.dvd_mul.mp hqB with hh | hh
    · exact hq.not_dvd_one ((Nat.dvd_add_iff_right hqk).mpr hh)
    · exact hq.not_dvd_one ((Nat.dvd_add_iff_right (hqk.trans (dvd_pow_self k (by decide : 2 ≠ 0)))).mpr hh)
  obtain ⟨g,f,hB,hg,hf,hcop,hl⟩ := unitary_split hC (hu ▸ hAB) (by omega) hBu
  have hbig : 1 < f := by
    by_contra! hh
    interval_cases f <;> simp_all [B]
  exact h2 k t C u g f hk ht hparent hres hnc hnorm hd hu hC hB hg hbig hcop hl hf

end OMA.R_OeisA1146_conjecture_R2_H2_R1
