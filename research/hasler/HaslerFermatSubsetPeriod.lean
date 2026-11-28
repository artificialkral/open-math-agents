import HaslerWholeSuccessor
import HaslerFermatBoundary
import HaslerOrderInterface

namespace HaslerFermatSubsetPeriod
open HaslerWholeSuccessor
open private order_test from HaslerOrderInterface
open private fermat_order from HaslerFermatBoundary

private theorem product_identity (x : ℕ) (hx : 1≤x) (t : ℕ) :
    (x-1)*(∏ i ∈ Finset.range t, (x^(2^i)+1)) = x^(2^t)-1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ,←Nat.mul_assoc,ih,pow_succ 2 t,pow_mul]
    have h : 1≤x^(2^t) := Nat.one_le_pow _ _ hx
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le h
    rw [hc]
    have he : (1+c)^2 = c*(1+c+1)+1 := by ring
    rw [he]
    simp

/-- The highest retained whole Fermat layer determines the exact order
at the predecessor, even if lower layers have arbitrary gaps. -/
theorem predecessor (S : Finset ℕ) {a v : ℕ} (hv : 0<v) (ha : a∈S)
    (hmax : ∀ b∈S, b≤a) :
    orderOf (2:ZMod (value S (2^v)-1))=2*(v*2^a) := by
  let x := (2:ℕ)^v
  let d := orderOf (2:ZMod (value S x-1))
  have hx : 1≤x := Nat.one_le_pow _ _ (by decide)
  have hd : 2*(v*2^a) ∣ d := by
    have hfa : x^(2^a)+1 ∣ value S x-1 := by
      have hp := Finset.dvd_prod_of_mem (fun i : ℕ => x^(2^i)+1) ha
      simpa only [value,Nat.add_sub_cancel] using hp.trans (dvd_mul_left _ (x-1))
    have hm := hfa.trans ((order_test _ _).mp (dvd_refl d))
    have hl := (order_test (x^(2^a)+1) d).mpr hm
    dsimp only [x] at hl
    rw [←pow_mul,fermat_order (by positivity)] at hl
    exact hl
  have hper : value S x-1 ∣ x^(2^(a+1))-1 := by
    have hsub : S ⊆ Finset.range (a+1) := fun b hb => Finset.mem_range.mpr (by have := hmax b hb; omega)
    have hp := Finset.prod_dvd_prod_of_subset S (Finset.range (a+1)) (fun i => x^(2^i)+1) hsub
    rw [←product_identity x hx]
    simpa [value] using Nat.mul_dvd_mul_left (x-1) hp
  have hper' : value S x-1 ∣ 2^(2*(v*2^a))-1 := by
    simpa only [x,←pow_mul,pow_succ,show v*(2^a*2)=2*(v*2^a) by ring] using hper
  exact Nat.dvd_antisymm ((order_test _ _).mpr hper') hd

/-- If both the predecessor and a whole successor pass at period E,
the ratio to the exact predecessor period is bounded from below. -/
theorem ratio (S : Finset ℕ) {a v E i : ℕ} (hv : 0<v) (hE : 0<E)
    (h0 : 0∉S) (ha : a∈S) (hmax : ∀ b∈S, b≤a)
    (hprev : value S (2^v)-1 ∣ 2^E-1)
    (hnext : (value S (2^v))^(2^i)+1 ∣ 2^E-1) :
    v*2^i < 2*(2^i*(S.card+2)+1)*(E/(2*(v*2^a))) := by
  let D := 2*(v*2^a)
  have hD : D∣E := by
    change 2*(v*2^a) ∣ E
    rw [← predecessor S hv ha hmax]
    exact (order_test _ _).mpr hprev
  have hvD : v ∣ D := (dvd_mul_right v (2^a)).trans (dvd_mul_left _ 2)
  have hb := aligned S ⟨a,ha⟩ h0 hv hE (hvD.trans hD) hnext
  have ha' : 2^a ≤ ∑ s ∈ S, 2^s := Finset.single_le_sum (fun b _ => Nat.zero_le (2^b)) ha
  have hh := (Nat.mul_le_mul_right (2^i) (Nat.mul_le_mul_left (v^2) ha')).trans_lt hb
  have he : E/D*D=E := Nat.div_mul_cancel hD
  change v*2^i < 2*(2^i*(S.card+2)+1)*(E/D)
  apply Nat.lt_of_mul_lt_mul_right (a:=v*2^a)
  calc
    _ = v^2*2^a*2^i := by ring
    _ < _ := hh
    _ = (2*(2^i*(S.card+2)+1)*(E/D))*(v*2^a) := by
      conv_lhs => rw [←he]
      dsimp only [D]; ring

end HaslerFermatSubsetPeriod
#print axioms HaslerFermatSubsetPeriod.predecessor
#print axioms HaslerFermatSubsetPeriod.ratio