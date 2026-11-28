import HaslerLayerRootNorm
import Batteries.Tactic.OpenPrivate

namespace HaslerSparseAffine
open Polynomial HaslerLayerPolynomial

open private shift shift_degree eval_shift norm_product from HaslerResultantHeight

/-- Evaluate the resultant at the roots of 1-2^b X^a, which all belong
to the closed unit disk. Its leading coefficient supplies the degree term. -/
theorem disk_bound {P : ℤ[X]} (hm : P.Monic) {L a b d : ℕ}
    (hP : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖aeval z P‖ ≤ (2:ℝ)^L)
    (ha : 0 < a) (hb : 0 < b) (x : ZMod d) (hx : (2:ZMod d)^b*x^a=1)
    (hp : aeval x P=0) : d ≤ 2^(P.natDegree*b+L*a) := by
  classical
  let G := shift a b
  let T := G.resultant P a P.natDegree
  let φ := algebraMap ℤ ℂ
  let roots := (G.map φ).roots
  have hcoef : G.coeff a = -(2:ℤ)^b := by
    simp only [G,shift,coeff_sub,coeff_one,ite_eq_right ha.ne',coeff_C_mul,coeff_X_pow_self,mul_one,zero_sub]
  have hgdeg : G.natDegree = a := Nat.le_antisymm (shift_degree a b)
    (le_natDegree_of_ne_zero (by rw [hcoef]; exact neg_ne_zero.mpr (pow_ne_zero _ (by decide))))
  have hlead : G.leadingCoeff = -(2:ℤ)^b := by rw [←coeff_natDegree,hgdeg,hcoef]
  have hdeg : (G.map φ).natDegree = a := (natDegree_map_eq_of_injective
    (FaithfulSMul.algebraMap_injective ℤ ℂ) _).trans hgdeg
  have hG : G ≠ 0 := fun hh => ha.ne' (by rw [←hgdeg,hh,natDegree_zero])
  have hprod := resultant_eq_prod_eval (G.map φ) (P.map φ) P.natDegree natDegree_map_le
    (IsAlgClosed.splits _)
  rw [hdeg,resultant_map_map,leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ),
    hlead,map_neg,map_pow,map_ofNat] at hprod
  change φ T = (-(2:ℂ)^b)^P.natDegree*(roots.map (P.map φ).eval).prod at hprod
  have hball (z : ℂ) (hz : z ∈ roots) : ‖z‖ ≤ 1 := by
    have hh := (mem_roots ((Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℂ)).mpr hG)).mp hz
    have haev : aeval z G=0 := by simpa only [IsRoot,eval_map,φ,aeval_def] using hh
    rw [show G=shift a b from rfl,eval_shift] at haev
    have hzabs := congrArg norm (sub_eq_zero.mp haev).symm
    rw [norm_mul,norm_pow,norm_pow,RCLike.norm_ofNat,norm_one] at hzabs
    by_contra! hgt
    have hgtpow := one_lt_pow₀ hgt ha.ne'
    have h2 : 1 ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
    nlinarith only [hzabs,hgtpow,mul_nonneg (sub_nonneg.mpr h2) (pow_nonneg (norm_nonneg z) a)]
  have hnorm := norm_product roots (P.map φ).eval L (fun z hz => by
    simpa only [eval_map,aeval_def,φ] using hP z (hball z hz))
  have hcard : roots.card = a := (splits_iff_card_roots.mp (IsAlgClosed.splits _)).trans hdeg
  have hheight : ‖(T:ℂ)‖ ≤ (2:ℝ)^(P.natDegree*b+L*a) := by
    change ‖φ T‖ ≤ _
    rw [hprod,norm_mul,norm_pow,norm_neg,norm_pow,RCLike.norm_ofNat]
    rw [hcard] at hnorm
    rw [pow_add,mul_comm P.natDegree b,pow_mul,mul_comm L a]
    gcongr
  have hnon : T ≠ 0 := by
    let ψ := Int.castRingHom (ZMod 2)
    have htwo : ψ ((2:ℤ)^b)=0 := by
      rw [map_pow,map_ofNat,show (2:ZMod 2)=0 by decide,zero_pow hb.ne']
    have hmod : G.map ψ=1 := by
      simp only [G,shift,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,
        Polynomial.map_C,htwo,C_0,zero_mul,sub_zero]
    have hT : ψ T=1 := by
      change ψ (G.resultant P a P.natDegree)=1
      rw [← resultant_map_map,hmod,resultant_one_left,coeff_map,coeff_natDegree,hm.leadingCoeff]
      simp [show (-1 : ZMod 2)=1 by decide]
    intro hz
    simp [hz] at hT
  have hbnd : T.natAbs ≤ 2^(P.natDegree*b+L*a) := by
    rw [Complex.norm_intCast] at hheight
    have hi : |T| ≤ ((2^(P.natDegree*b+L*a) : ℕ):ℤ) := by exact_mod_cast hheight
    exact_mod_cast (show (T.natAbs:ℤ) ≤ _ from (Int.natCast_natAbs T) ▸ hi)
  obtain ⟨U,V,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant G P (shift_degree a b) le_rfl
    (Or.inl ha.ne')
  have hFx : aeval x G=0 := by rw [show G=shift a b from rfl,eval_shift,hx,sub_self]
  have hev := congrArg (aeval x : ℤ[X] →ₐ[ℤ] ZMod d) he
  simp only [map_add,map_mul,hFx,hp,zero_mul,zero_add,aeval_C] at hev
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd T d).mp hev.symm
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hnon) (by simpa using Int.natAbs_dvd_natAbs.mpr hd)).trans hbnd

private noncomputable def S (H : ℕ) : ℤ[X] := (X+1)^3*P H

private theorem sparse_identity {H : ℕ} (h4 : 4 ∣ H) :
    S H=(X^H+X+(X+1))*((X^H+X)^2+(X+1)^2) := by
  rw [S,P,← K_identity h4]
  ring

/-- Both successor factors and all their prime-power multiplicities are
covered. The bound has no additive term proportional to H alone. -/
theorem sparse_affine_bound {H a b d k x : ℕ} (hH : 4 ≤ H) (h4 : 4 ∣ H) (ha : 0<a)
    (hb : 0<b) (hk : 1 < k) (hx : 1 ≤ x) (hC : x^H-1=(k-1)*(x+1))
    (hper : (2 : ZMod d)^b*(x:ZMod d)^a=1) (hd : d ∣ (k+1)*(k^2+1)) :
    d ≤ 2^(3*H*b+5*a) := by
  have hx1 : (X+1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1:ℤ)
  have hm := (hx1.pow 3).mul (P_monic hH h4)
  have hdeg : (S H).natDegree=3*H := by
    rw [S,natDegree_mul (hx1.pow 3).ne_zero (P_monic hH h4).ne_zero,natDegree_pow,
      HaslerLayerRootNorm.degree_P hH h4]
    have he : (X+1 : ℤ[X]).natDegree = 1 := by simp
    rw [he]; omega
  have hdisk (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖aeval z (S H)‖ ≤ (2:ℝ)^5 := by
    rw [sparse_identity h4]
    simp only [map_mul,map_add,map_pow,aeval_X,map_one,norm_mul]
    have hA : ‖z^H+z‖≤2 := (norm_add_le ..).trans (by rw [norm_pow]; linarith [pow_le_one₀ (n:=H) (norm_nonneg _) hz])
    have hB : ‖z+1‖≤2 := (norm_add_le ..).trans (by rw [norm_one]; linarith)
    have h1 := (norm_add_le (z^H+z) (z+1)).trans (add_le_add hA hB)
    have h2 := norm_add_le ((z^H+z)^2) ((z+1)^2)
    rw [norm_pow,norm_pow] at h2
    have hq := h2.trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hA 2)
      (pow_le_pow_left₀ (norm_nonneg _) hB 2))
    exact (mul_le_mul h1 hq (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hp : aeval (x:ZMod d) (P H)=0 := (eval_P h4 hk hx hC).trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd)
  have hs : aeval (x:ZMod d) (S H)=0 := by simp [S,hp]
  have h := disk_bound (P:=S H) (d:=d) hm hdisk ha hb (x:ZMod d) hper hs
  rwa [hdeg] at h

#print axioms disk_bound
#print axioms sparse_affine_bound
end HaslerSparseAffine