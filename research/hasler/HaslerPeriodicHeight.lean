import HaslerResultantHeight
import Batteries.Tactic.OpenPrivate

namespace HaslerPeriodicHeight
open Polynomial
open private norm_product from HaslerResultantHeight

/-- An effective bound including all prime powers of a periodic modulus. -/
theorem bound (P : ℤ[X]) {B m d : ℕ} (hm : 0<m)
    (hn : ∀ z : ℂ, ‖z‖=1 → aeval z P ≠ 0)
    (hb : ∀ z : ℂ, ‖z‖=1 → ‖aeval z P‖ ≤ (2:ℝ)^B)
    (x : ZMod d) (hper : x^m=1) (hx : aeval x P=0) : d ≤ 2^(B*m) := by
  classical
  let F : ℤ[X] := X^m-1
  let T := F.resultant P
  let φ := algebraMap ℤ ℂ
  let s := (F.map φ).roots
  let f (z:ℂ) := (P.map φ).eval z
  have hfm : F.Monic := monic_X_pow_sub_one hm.ne'
  have hfdeg : F.natDegree=m := by simpa [F] using (natDegree_X_pow_sub_C (n:=m) (1:ℤ))
  have hpoint (z:ℂ) (hz:z∈s) : ‖z‖=1 := by
    have hr := (mem_roots (hfm.map φ).ne_zero).mp hz
    apply Complex.norm_eq_one_of_pow_eq_one (n:=m) _ hm.ne'
    apply sub_eq_zero.mp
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

/-- Divide out the full common factor of a given period and the base exponent. -/
theorem compressed {A : Type*} [Monoid A] (y : A) {v E : ℕ}
    (h : y^E=1) : (y^v)^(E / E.gcd v)=1 := by
  let g := E.gcd v
  have hv : v/g*g = v := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have he : E/g*g = E := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hx : v*(E/g)=E*(v/g) := by
    calc
      _ = (v/g*g)*(E/g) := by rw [hv]
      _ = (E/g*g)*(v/g) := by ring
      _ = _ := by rw [he]
  rw [←pow_mul,hx,pow_mul,h,one_pow]

end HaslerPeriodicHeight
#print axioms HaslerPeriodicHeight.bound
#print axioms HaslerPeriodicHeight.compressed