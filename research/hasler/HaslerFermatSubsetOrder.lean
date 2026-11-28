import HaslerFermatSubset
import HaslerAntiPolynomial

namespace HaslerFermatSubsetOrder
open Polynomial HaslerFermatSubset

private theorem layers_norm (S : Finset ℕ) (z : ℂ) (hz : ‖z‖=1) :
    ‖aeval z (layers S)‖ ≤ (2:ℝ)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [layers]
  | @insert i S hi ih =>
    have hf : ‖z^(2^i)+1‖≤2 := (norm_add_le ..).trans (by rw [norm_pow,hz,one_pow,norm_one]; norm_num)
    simp only [layers,Finset.prod_insert hi,map_mul,map_add,map_pow,aeval_X,map_one,
      norm_mul,Finset.card_insert_of_notMem hi,pow_succ'] at *
    exact mul_le_mul hf ih (norm_nonneg _) (by norm_num)

theorem successor_norm (S : Finset ℕ) (j : ℕ) {z : ℂ} (hz : ‖z‖=1) :
    ‖aeval z ((candidate S)^j+1)‖ ≤ (2:ℝ)^(j*(S.card+2)+1) := by
  have hsub : ‖z-1‖≤2 := (norm_sub_le ..).trans (by rw [hz,norm_one]; norm_num)
  have hK : ‖aeval z (candidate S)‖≤(2:ℝ)^(S.card+2) := by
    simp only [candidate,map_add,map_mul,map_sub,aeval_X,map_one]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_one]
    have h := mul_le_mul hsub (layers_norm S z hz) (norm_nonneg _) (by norm_num)
    rw [show S.card+2=(S.card+1)+1 by omega,pow_succ,pow_succ]
    linarith [one_le_pow₀ (n:=S.card) (by norm_num : (1:ℝ)≤2)]
  simp only [map_add,map_pow,map_one]
  refine (norm_add_le ..).trans ?_
  rw [norm_pow,norm_one,Nat.mul_comm j,pow_succ,pow_mul]
  have hp := pow_le_pow_left₀ (norm_nonneg _) hK j
  linarith [one_le_pow₀ (n:=j) (one_le_pow₀ (n:=S.card+2) (by norm_num : (1:ℝ)≤2))]

/-- At a prime factor with local order 2^e the relative exponent e-u is
strictly positive, and the logarithmic size bound uses e itself. -/
theorem local_bound (S : Finset ℕ) (hne : S.Nonempty) (h0 : 0∉S)
    {k u e i q : ℕ} (hq : q.Prime)
    (hval : aeval ((2:ZMod q)^(2^u)) (candidate S) = k)
    (hdiv : q ∣ k^(2^i)+1) (he : orderOf (2:ZMod q)=2^e) :
    u<e ∧ 2*e*2^u < (2^i*(S.card+2)+1)*orderOf (2:ZMod q) := by
  let : Fact q.Prime := ⟨hq⟩
  let v := (2:ℕ)^u
  let X := (2:ZMod q)^v
  let m := (2:ℕ)^(e-u-1)
  let B := 2^i*(S.card+2)+1
  have hv : 0<v := by dsimp [v]; positivity
  have hm : 0<m := by dsimp [m]; positivity
  have htwo : (2:ZMod q)≠0 := by
    intro hh
    have hp := pow_orderOf_eq_one (2:ZMod q)
    rw [he,hh,zero_pow (by positivity : (2:ℕ)^e≠0)] at hp
    exact zero_ne_one hp
  have hqk := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast at hqk
  have hlarge : u<e := by
    by_contra! hh
    have hor : orderOf (2:ZMod q) ∣ v := he ▸ pow_dvd_pow 2 hh
    have hX : (2:ZMod q)^(2^u)=1 := orderOf_dvd_iff_pow_eq_one.mp hor
    have hk1 : (k:ZMod q)=1 := by simpa [hX,candidate] using hval.symm
    rw [hk1,one_pow] at hqk
    exact htwo (by simpa only [one_add_one_eq_two] using hqk)
  have hfac : v*m*2=2^e := by
    dsimp [v,m]
    rw [←pow_add,←pow_succ,show u+(e-u-1)+1=e by omega]
  have hper : X^m = -1 := by
    have hs : (X^m)^2=1 := by
      change (((2:ZMod q)^v)^m)^2=1
      rw [←pow_mul,←pow_mul,←Nat.mul_assoc,hfac,←he,pow_orderOf_eq_one]
    apply (sq_eq_one_iff.mp hs).resolve_left
    intro hbad
    change ((2:ZMod q)^v)^m=1 at hbad
    rw [←pow_mul] at hbad
    have hd := Nat.le_of_dvd (Nat.mul_pos hv hm) (orderOf_dvd_of_pow_eq_one hbad)
    rw [he,←hfac] at hd
    have hp := Nat.mul_pos hv hm
    omega
  have hz : aeval X ((candidate S)^(2^i)+1) = 0 := by
    change aeval ((2:ZMod q)^(2^u)) ((candidate S)^(2^i)+1)=0
    rw [map_add,map_pow,map_one,hval]
    exact hqk
  have hsize : q ≤ 2^(B*m) := HaslerAntiPolynomial.unit_circle _ hm
    (fun _ hz => no_unit_root S hne h0 i hz)
    (fun _ hz => successor_norm S (2^i) hz) X hper hz
  have horder := Nat.le_of_dvd (show 0<q-1 by have := hq.two_le; omega)
    (ZMod.orderOf_dvd_card_sub_one htwo)
  rw [he] at horder
  have hl : e < B*m := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
    ((horder.trans_lt (Nat.sub_lt hq.pos (by decide : 0<1))).trans_le hsize)
  refine ⟨hlarge,?_⟩
  rw [he,←hfac]
  change 2*e*v < B*(v*m*2)
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
    Nat.mul_lt_mul_of_pos_right hl (Nat.mul_pos hv (by decide : 0<2))

/-- For the actual integer candidate, the order estimate for every
dyadic successor depends on the number of selected layers. -/
theorem single (S : Finset ℕ) (hne : S.Nonempty) (h0 : 0∉S)
    {k u e i q : ℕ} (hq : q.Prime)
    (hval : (candidate S).eval ((2:ℤ)^(2^u)) = k)
    (hdiv : q ∣ k^(2^i)+1) (he : orderOf (2:ZMod q)=2^e) :
    2*u*2^u < (2^i*(S.card+2)+1)*orderOf (2:ZMod q) := by
  have hc := aeval_algebraMap_apply_eq_algebraMap_eval (A:=ZMod q)
    ((2:ℤ)^(2^u)) (candidate S)
  rw [hval] at hc
  have heval : aeval ((2:ZMod q)^(2^u)) (candidate S) = k := by simpa using hc
  obtain ⟨hue,h⟩ := local_bound S hne h0 hq heval hdiv he
  exact (Nat.mul_le_mul_right (2^u) (Nat.mul_le_mul_left 2 hue.le)).trans_lt h

#print axioms successor_norm
#print axioms local_bound
#print axioms single
end HaslerFermatSubsetOrder