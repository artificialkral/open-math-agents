import HaslerOrderInterface
import Mathlib.NumberTheory.JacobiSum.Basic
import Batteries.Tactic.OpenPrivate
import Mathlib.NumberTheory.MulChar.Lemmas

namespace HaslerCubicJacobi
open Finset
open private order_test from HaslerOrderInterface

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

theorem forced {k q : ℕ} {R : Type*} [CommRing R] (hR : (2:R)=0)
    [Fact q.Prime] (ho : q≠2) (h3 : ¬3∣k)
    (hqk : q∣k^4-1) (hk : k^4-1∣2^k-1)
    (χ : MulChar (ZMod q) R) (hc : χ^3=1) : jacobiSum χ χ=1 :=
  forced_of_period hR ho h3 (hqk.trans hk) χ hc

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

theorem integral {k q : ℕ} {R : Type*} [CommRing R] [IsDomain R] [Fact q.Prime]
    (ho : q≠2) (h3 : ¬3∣k) (hdiv : 3∣q-1) (hqk : q∣k^4-1) (hk : k^4-1∣2^k-1)
    (χ : MulChar (ZMod q) R) (hc : χ^3=1) {μ : R} (hμ : IsPrimitiveRoot μ 3) :
    (2:R) ∣ jacobiSum χ χ-1 ∧ (3:R) ∣ jacobiSum χ χ+1 :=
  integral_of_period ho h3 hdiv (hqk.trans hk) χ hc hμ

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

theorem factors {k q : ℕ} {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Fact q.Prime]
    (ho : q≠2) (h3 : ¬3∣k) (hdiv : 3∣q-1) (hqk : q∣k^4-1) (hk : k^4-1∣2^k-1)
    {μ : R} (hμ : IsPrimitiveRoot μ 3) :
    ∃ χ : MulChar (ZMod q) R, orderOf χ=3 ∧
      jacobiSum χ χ * jacobiSum χ⁻¹ χ⁻¹ = (q:R) ∧
      ((2:R)∣jacobiSum χ χ-1 ∧ (3:R)∣jacobiSum χ χ+1) ∧
      ((2:R)∣jacobiSum χ⁻¹ χ⁻¹-1 ∧ (3:R)∣jacobiSum χ⁻¹ χ⁻¹+1) :=
  factors_of_period ho h3 hdiv (hqk.trans hk) hμ

end HaslerCubicJacobi
#print axioms HaslerCubicJacobi.midpoint
#print axioms HaslerCubicJacobi.forced
#print axioms HaslerCubicJacobi.integral
#print axioms HaslerCubicJacobi.factors