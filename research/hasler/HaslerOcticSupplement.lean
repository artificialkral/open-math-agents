import HaslerGaussianGrid
import Mathlib.Algebra.BigOperators.Intervals

namespace HaslerOcticSupplement
open HaslerGaussianGrid
open Finset

private theorem fold_sum (n : ℕ) (f : ℕ → ℕ) :
    (∑ a∈range (2*n),f a)=∑ a∈range n,(f a+f (2*n-1-a)) := by
  rw [two_mul,sum_range_add,sum_add_distrib]
  apply congrArg (_+·)
  rw [←sum_range_reflect (fun a ↦ f (n+a)) n]
  apply sum_congr rfl
  intro a ha
  have := mem_range.mp ha
  congr 1
  omega

private def quad (n a b : ℕ) :=
  weight (2*n) a b + weight (2*n) a (2*n-1-b) +
  (weight (2*n) (2*n-1-a) b + weight (2*n) (2*n-1-a) (2*n-1-b))

private theorem pair {n a b : ℕ} (ha : a<n) (hb : b<n) :
    quad n a b+quad n b a=12+(if a=b then 2 else 0) := by
  rcases lt_trichotomy a b with h|h|h
  all_goals simp (disch := omega) only [quad,weight,ite_eq_left,ite_eq_right]

/-- The four reflections and coordinate transposition count all
Gauss sectors of the even square without an approximation. -/
theorem total (u : ℕ) :
    (∑ s : Cell (2*u), weight (2*u) s.1.val s.2.val)=6*u^2+u := by
  have heq : (∑ s : Cell (2*u),weight (2*u) s.1.val s.2.val)=
      ∑ a∈range u,∑ b∈range u,quad u a b := by
    rw [Fintype.sum_prod_type (fun s : Fin (2*u) × Fin (2*u) ↦ weight (2*u) s.1.val s.2.val)]
    simp_rw [Fin.sum_univ_eq_sum_range]
    rw [Fin.sum_univ_eq_sum_range (fun a ↦ ∑ b∈range (2*u), weight (2*u) a b) (2*u)]
    rw [fold_sum]
    apply sum_congr rfl
    intro a _
    rw [fold_sum,fold_sum,←sum_add_distrib]
    rfl
  let F := ∑ a∈range u,∑ b∈range u,quad u a b
  have hd : F+F=12*u^2+2*u := calc
    _ = ∑ a∈range u,∑ b∈range u,(quad u a b+quad u b a) := by
      simp only [sum_add_distrib]
      congr 1
      exact sum_comm
    _ = ∑ a∈range u,∑ b∈range u,(12+(if a=b then 2 else 0)) := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      exact pair (mem_range.mp ha) (mem_range.mp hb)
    _ = _ := by
      have hdiag : (∑ a∈range u, if a<u then 2 else 0)=u*2 := by
        calc
          _ = ∑ _a∈range u, (2:ℕ) := sum_congr rfl (fun a ha ↦ ite_eq_left (mem_range.mp ha))
          _ = _ := by simp
      simp [sum_add_distrib,hdiag]
      <;> ring
  rw [heq]
  change F=6*u^2+u
  omega

/-- The octic character of two for every prime 16u²+1. -/
theorem supplement {k u : ℕ} (hu : 0<u) (hk : k=4*u) (hq : (k^2+1).Prime) :
    (2:R k)^(2*u^2)=(k:R k)^u := by
  have hg := HaslerGaussianGrid.product (by omega : 0<2*u) (show k=2*(2*u) by omega) hq
  rw [total] at hg
  have hh : (1+(k:R k))^2=2*(k:R k) := by linear_combination axis_sq k
  have he : (2*u)*(2*u)=2*(2*u^2) := by ring
  rw [he,pow_mul,hh,mul_pow] at hg
  have hrem : (k:R k)^(6*u^2+u)=(k:R k)^(2*u^2)*(k:R k)^u := by
    rw [show 6*u^2+u=(4*u^2+2*u^2)+u by ring,pow_add,pow_add,pow_mul (k:R k) 4,
      axis_four,one_pow,one_mul]
  rw [hrem,mul_comm ((k:R k)^(2*u^2)) ((k:R k)^u)] at hg
  have hbase : IsUnit (k:R k) := .of_pow_eq_one (axis_four k) (by decide)
  exact (hbase.pow (2*u^2)).mul_left_inj.mp hg

/-- If k is an odd multiple of eight, a prime k²+1 already violates
the Hasler quadratic successor condition. -/
theorem eight_class {k : ℕ} (hk : k%16=8) (hq : (k^2+1).Prime) :
    ¬orderOf (2 : ZMod (k^2+1)) ∣ k := by
  intro h
  let u := k/4
  let v := k/8
  have hku : k=4*u := by dsimp [u];omega
  have hv : u=2*v := by dsimp [u,v];omega
  have he : 2*u^2=k*v := by rw [hku,hv];ring
  have hpow := HaslerOcticSupplement.supplement (by dsimp [u];omega : 0<u) hku hq
  rw [he,pow_mul,orderOf_dvd_iff_pow_eq_one.mp h,one_pow] at hpow
  have hmod : u ≡ 2 [MOD 4] := by change u%4=2%4; dsimp [u];omega
  have hi := pow_eq_pow_of_modEq hmod (axis_four k)
  have hneg : (1:R k)= -1 := hpow.trans (hi.trans (axis_sq k))
  have htwo : (2:R k)=0 := by linear_combination 1*hneg
  have hdl := (ZMod.natCast_eq_zero_iff 2 (k^2+1)).mp (by simpa using htwo)
  have hle := Nat.le_of_dvd (by decide : 0<2) hdl
  nlinarith [show 8≤k by omega]

end HaslerOcticSupplement
#print axioms HaslerOcticSupplement.total
#print axioms HaslerOcticSupplement.supplement
#print axioms HaslerOcticSupplement.eight_class
