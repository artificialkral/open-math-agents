import HaslerSparseAffine

namespace HaslerSparseSuccessors
open Polynomial

/-- Each successor has its own sparse polynomial and height estimate. The
period is shifted by a positive power of two. Neither primality of the
common divisor nor divisibility by four of the layer width is needed. -/
theorem separate {H a b d k x : ℕ} (hH : 2 ≤ H) (ha : 0<a)
    (hb : 0<b) (hk : 1 < k) (hx : 1 ≤ x) (hC : x^H-1=(k-1)*(x+1))
    (hper : (2 : ZMod d)^b*(x:ZMod d)^a=1) :
    (d ∣ k+1 → d ≤ 2^(H*b+2*a)) ∧
    (d ∣ k^2+1 → d ≤ 2^(2*H*b+3*a)) := by
  let U := (X^H+X : ℤ[X])
  let V := (X+1 : ℤ[X])
  have hxlt : (X : ℤ[X]).natDegree < (X^H : ℤ[X]).natDegree := by simp; omega
  have hUm : U.Monic := (monic_X_pow (R:=ℤ) H).add_of_left (degree_lt_degree hxlt)
  have hVm : V.Monic := by simpa [V] using monic_X_add_C (1:ℤ)
  have hU : U.natDegree=H := by dsimp [U]; rw [natDegree_add_eq_left_of_natDegree_lt hxlt,natDegree_X_pow]
  have hV : V.natDegree=1 := by simp [V]
  have hUV : V.natDegree < U.natDegree := by rw [hV,hU]; omega
  have hUV2 : (V^2).natDegree < (U^2).natDegree := by rw [natDegree_pow,natDegree_pow,hV,hU]; omega
  have hcut : k*(x+1)=x^H+x := by
    have := Nat.sub_add_cancel hk.le
    have := Nat.sub_add_cancel (Nat.one_le_pow H x hx)
    nlinarith
  have hmod : (k:ZMod d)*aeval (x:ZMod d) V=aeval (x:ZMod d) U := by
    simpa [U,V] using congrArg (fun a : ℕ => (a:ZMod d)) hcut
  have hnorms (z : ℂ) (hz : ‖z‖≤1) : ‖aeval z U‖≤2 ∧ ‖aeval z V‖≤2 := by
    simp only [U,V,map_add,map_pow,aeval_X,map_one]
    constructor
    · exact (norm_add_le ..).trans (by rw [norm_pow]; linarith [pow_le_one₀ (n:=H) (norm_nonneg _) hz])
    · exact (norm_add_le ..).trans (by rw [norm_one]; linarith)
  constructor
  · intro hd
    have hm := hUm.add_of_left (degree_lt_degree hUV)
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at he
    have hp : aeval (x:ZMod d) (U+V)=0 := by
      rw [map_add,←hmod]
      linear_combination (aeval (x:ZMod d) V)*he
    have hball (z : ℂ) (hz : ‖z‖≤1) : ‖aeval z (U+V)‖ ≤ (2:ℝ)^2 := by
      rw [map_add]
      obtain ⟨hu,hv⟩ := hnorms z hz
      exact (norm_add_le ..).trans ((add_le_add hu hv).trans (by norm_num))
    have h := HaslerSparseAffine.disk_bound (d:=d) hm hball ha hb (x:ZMod d) hper hp
    rwa [natDegree_add_eq_left_of_natDegree_lt hUV,hU] at h
  · intro hd
    have hm := (hUm.pow 2).add_of_left (degree_lt_degree hUV2)
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at he
    have hp : aeval (x:ZMod d) (U^2+V^2)=0 := by
      rw [map_add,map_pow,map_pow,←hmod]
      linear_combination (aeval (x:ZMod d) V)^2*he
    have hball (z : ℂ) (hz : ‖z‖≤1) : ‖aeval z (U^2+V^2)‖ ≤ (2:ℝ)^3 := by
      rw [map_add,map_pow,map_pow]
      obtain ⟨hu,hv⟩ := hnorms z hz
      refine (norm_add_le ..).trans ?_
      rw [norm_pow,norm_pow]
      exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu 2)
        (pow_le_pow_left₀ (norm_nonneg _) hv 2)).trans (by norm_num)
    have h := HaslerSparseAffine.disk_bound (d:=d) hm hball ha hb (x:ZMod d) hper hp
    simpa only [natDegree_add_eq_left_of_natDegree_lt hUV2,natDegree_pow,hU,Nat.mul_comm H 2] using h

#print axioms separate
end HaslerSparseSuccessors