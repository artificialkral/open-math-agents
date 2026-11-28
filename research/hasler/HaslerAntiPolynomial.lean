import HaslerResultantHeight
import Batteries.Tactic.OpenPrivate

namespace HaslerAntiPolynomial
open Polynomial
open private norm_product from HaslerResultantHeight

/-- A common residue root with X^m+1 is bounded by the resultant. The
complex hypotheses only range over the m roots of the latter polynomial. -/
theorem at_antiroots (P : ℤ[X]) {B m d : ℕ} (hm : 0<m)
    (hn : ∀ z : ℂ, z^m = -1 → aeval z P ≠ 0)
    (hb : ∀ z : ℂ, z^m = -1 → ‖aeval z P‖ ≤ (2:ℝ)^B)
    (x : ZMod d) (hper : x^m = -1) (hx : aeval x P=0) : d ≤ 2^(B*m) := by
  classical
  let F : ℤ[X] := X^m+1
  let T := F.resultant P
  let φ := algebraMap ℤ ℂ
  let s := (F.map φ).roots
  let f (z:ℂ) := (P.map φ).eval z
  have hfm : F.Monic := by simpa [F] using monic_X_pow_add_C (1:ℤ) hm.ne'
  have hfdeg : F.natDegree=m := by simp [F]
  have hpoint (z:ℂ) (hz:z∈s) : z^m = -1 := by
    have hr := (mem_roots (hfm.map φ).ne_zero).mp hz
    apply eq_neg_of_add_eq_zero_left
    simpa [IsRoot,F,φ] using hr
  have hprod : φ T=(s.map f).prod := by
    have ht := resultant_eq_prod_eval (F.map φ) (P.map φ) P.natDegree natDegree_map_le
      (IsAlgClosed.splits _)
    rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ),
      resultant_map_map,(hfm.map φ).leadingCoeff,one_pow,one_mul] at ht
    exact ht
  have hT : T≠0 := by
    intro he
    have hz : (s.map f).prod=0 := by rw [←hprod,he,map_zero]
    obtain ⟨z,hz,hf⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    apply hn z (hpoint z hz)
    simpa only [f,φ,eval_map,aeval_def] using hf
  have hnorm := norm_product s f B (fun z hz => by
    simpa only [f,φ,eval_map,aeval_def] using hb z (hpoint z hz))
  have hc : s.card=m := (splits_iff_card_roots.mp (IsAlgClosed.splits _)).trans
    ((natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ) _).trans hfdeg)
  rw [←hprod,hc,Nat.mul_comm] at hnorm
  change ‖(T:ℂ)‖ ≤ _ at hnorm
  rw [Complex.norm_intCast] at hnorm
  have hi : |T| ≤ ((2^(B*m) : ℕ):ℤ) := by exact_mod_cast hnorm
  have hbound : T.natAbs ≤ 2^(B*m) := by
    exact_mod_cast (show (T.natAbs:ℤ)≤_ from (Int.natCast_natAbs T) ▸ hi)
  have hF : aeval x F=0 := by simp [F,hper]
  obtain ⟨U,V,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant F P le_rfl le_rfl (Or.inl (hfdeg ▸ hm.ne'))
  have hev := congrArg (aeval x : ℤ[X] →ₐ[ℤ] ZMod d) he
  simp only [map_add,map_mul,hF,hx,zero_mul,zero_add,aeval_C] at hev
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd T d).mp hev.symm
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hT) (by simpa using Int.natAbs_dvd_natAbs.mpr hd)).trans hbound

/-- A uniform circle bound for arbitrary antiperiodic evaluations. -/
theorem unit_circle (P : ℤ[X]) {B m d : ℕ} (hm : 0<m)
    (hn : ∀ z : ℂ, ‖z‖=1 → aeval z P ≠ 0)
    (hb : ∀ z : ℂ, ‖z‖=1 → ‖aeval z P‖ ≤ (2:ℝ)^B)
    (x : ZMod d) (hper : x^m = -1) (hx : aeval x P=0) : d ≤ 2^(B*m) := by
  have hunit (z : ℂ) (hz : z^m = -1) : ‖z‖ = 1 := by
    have h : z^(m*2)=1 := by rw [pow_mul,hz]; norm_num
    exact Complex.norm_eq_one_of_pow_eq_one h (by positivity)
  exact at_antiroots P hm (fun z ha => hn z (hunit z ha)) (fun z ha => hb z (hunit z ha)) x hper hx

/-- Integral divisibility form, including polynomials with negative values. -/
theorem integer_evaluation (P : ℤ[X]) {B m d x : ℕ} (hm : 0<m)
    (hn : ∀ z : ℂ, ‖z‖=1 → aeval z P ≠ 0)
    (hb : ∀ z : ℂ, ‖z‖=1 → ‖aeval z P‖ ≤ (2:ℝ)^B)
    (hper : d ∣ x^m+1) (hx : (d:ℤ) ∣ P.eval (x:ℤ)) : d ≤ 2^(B*m) := by
  apply unit_circle P hm hn hb (x:ZMod d)
  · have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hper
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  · have he := aeval_algebraMap_apply_eq_algebraMap_eval (A:=ZMod d) (x:ℤ) P
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx
    simpa using he.trans hz

#print axioms integer_evaluation
#print axioms at_antiroots
#print axioms unit_circle
end HaslerAntiPolynomial