import HaslerFermatSubsetOrder
import HaslerPeriodicHeight

namespace HaslerWholeSuccessor
open Polynomial HaslerFermatSubset

/-- The candidate as a natural number at a positive integral base. -/
def value (S : Finset ℕ) (x : ℕ) : ℕ := (x-1)*(∏ i ∈ S, (x^(2^i)+1))+1

theorem value_cast (S : Finset ℕ) {x : ℕ} (hx : 1≤x) :
    (candidate S).eval (x:ℤ) = value S x := by
  simp [candidate,layers,value,eval_prod,Nat.cast_sub hx]

private theorem size (S : Finset ℕ) {v : ℕ} (hv : 0<v) :
    (2:ℕ)^(v*(∑ i ∈ S, 2^i)) < value S (2^v) := by
  let x := (2:ℕ)^v
  have hx : 1<x := one_lt_pow₀ (by decide) hv.ne'
  have hl : (∏ i ∈ S, x^(2^i)) ≤ ∏ i ∈ S, (x^(2^i)+1) :=
    Finset.prod_le_prod (fun i _ => Nat.le_succ _)
  have hp := Nat.le_mul_of_pos_left (∏ i ∈ S, (x^(2^i)+1)) (by omega : 0<x-1)
  rw [pow_mul,←Finset.prod_pow_eq_pow_sum]
  exact Nat.lt_succ_of_le (hl.trans hp)

/-- Every divisor shared by a whole successor and a Mersenne number is
bounded independently of the largest selected layer once the compressed
period and the number of selected layers are fixed. -/
theorem divisor (S : Finset ℕ) (hne : S.Nonempty) (h0 : 0∉S)
    {v E i n : ℕ} (hE : 0<E)
    (hn : n ∣ (value S (2^v))^(2^i)+1) (hm : n ∣ 2^E-1) :
    n ≤ 2^((2^i*(S.card+2)+1)*(E/E.gcd v)) := by
  have hx := (ZMod.natCast_eq_zero_iff _ _).mpr hm
  rw [Nat.cast_sub (Nat.one_le_pow E 2 (by decide)), Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] at hx
  have hp := HaslerPeriodicHeight.compressed (v:=v) (2:ZMod n) (sub_eq_zero.mp hx)
  have hv' := value_cast S (Nat.one_le_pow v 2 (by decide))
  have heval := aeval_algebraMap_apply_eq_algebraMap_eval (A:=ZMod n) ((2^v:ℕ):ℤ) (candidate S)
  rw [hv'] at heval
  have hcast : aeval ((2:ZMod n)^v) (candidate S) = value S (2^v) := by simpa using heval
  have hzero : aeval ((2:ZMod n)^v) ((candidate S)^(2^i)+1)=0 := by
    rw [map_add,map_pow,map_one,hcast]
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hn
  have hpos : 0<E/E.gcd v := Nat.div_pos (Nat.le_of_dvd hE (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hE)
  exact HaslerPeriodicHeight.bound _ hpos (fun _ hz => no_unit_root S hne h0 i hz)
    (fun _ hz => HaslerFermatSubsetOrder.successor_norm S (2^i) hz) _ hp hzero

/-- This period need not be a power of two. The estimate uses the
size of the entire successor, including prime powers. -/
theorem whole (S : Finset ℕ) (hne : S.Nonempty) (h0 : 0∉S)
    {v E i : ℕ} (hv : 0<v) (hE : 0<E)
    (hm : (value S (2^v))^(2^i)+1 ∣ 2^E-1) :
    v*(∑ a ∈ S, 2^a)*2^i < (2^i*(S.card+2)+1)*(E/E.gcd v) := by
  have hb := divisor S hne h0 hE (dvd_refl _) hm
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
  apply lt_of_lt_of_le _ hb
  rw [pow_mul]
  exact Nat.lt_succ_of_le (Nat.pow_le_pow_left (size S hv).le _)

/-- Every period that is also a multiple of the base exponent must
grow at least quadratically in that exponent, for any fixed layer set. -/
theorem aligned (S : Finset ℕ) (hne : S.Nonempty) (h0 : 0∉S)
    {v E i : ℕ} (hv : 0<v) (hE : 0<E) (hvE : v∣E)
    (hm : (value S (2^v))^(2^i)+1 ∣ 2^E-1) :
    v^2*(∑ a ∈ S, 2^a)*2^i < (2^i*(S.card+2)+1)*E := by
  have h := whole S hne h0 hv hE hm
  rw [Nat.gcd_eq_right hvE] at h
  have hh := Nat.mul_lt_mul_of_pos_right h hv
  rwa [Nat.mul_assoc (2^i*(S.card+2)+1),Nat.div_mul_cancel hvE,
    show v*(∑ a ∈ S, 2^a)*2^i*v=v^2*(∑ a ∈ S, 2^a)*2^i by ring] at hh

end HaslerWholeSuccessor
#print axioms HaslerWholeSuccessor.divisor
#print axioms HaslerWholeSuccessor.whole
#print axioms HaslerWholeSuccessor.aligned