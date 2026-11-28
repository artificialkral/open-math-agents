import HaslerInternalPolynomial

namespace HaslerInternalRigidity
open Polynomial
open private at_roots circle_bound grows from HaslerInternalPolynomial
open private order_test from HaslerOrderInterface

private theorem mirror_prod (S : Multiset ℂ) (H : ∀z∈S, ‖z‖=1) (x : ℂ) (hx : x≠0) :
    (S.map (x-·)).prod = (S.map (0-·)).prod*x^S.card*
      star ((S.map (star x⁻¹-·)).prod) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z S ih =>
    have hz := H z (Multiset.mem_cons_self _ _)
    have H' : ∀y∈S, ‖y‖=1 := fun y hy => H y (Multiset.mem_cons_of_mem hy)
    have hnorm : z*star z=1 := by
      change z*(starRingEnd ℂ) z=1
      simpa only [hz,one_pow,Complex.ofReal_one] using Complex.mul_conj' z
    have hprod : x-z=(0-z)*x*star (star x⁻¹-z) := by
      rw [star_sub,star_star,zero_sub]
      calc
        x-z = x*(z*star z)-z*(x*x⁻¹) := by rw [hnorm,mul_inv_cancel₀ hx]; ring
        _ = _ := by ring
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ,star_mul]
    rw [hprod,ih H']
    ring

private theorem mirror (Q : ℂ[X]) (hm : Q.Monic) (hU : ∀ z : ℂ, Q.eval z=0 → ‖z‖=1)
    (x : ℂ) (hx : x≠0) :
    Q.eval x=Q.eval 0*x^Q.natDegree*star (Q.eval (star x⁻¹)) := by
  have hs := IsAlgClosed.splits Q
  rw [hs.eval_eq_prod_roots_of_monic hm,hs.eval_eq_prod_roots_of_monic hm,
    hs.eval_eq_prod_roots_of_monic hm,←splits_iff_card_roots.mp hs]
  exact mirror_prod Q.roots (fun z hz => hU z ((mem_roots hm.ne_zero).mp hz)) x hx

/-- If both signs of a monic polynomial with zero constant term have
only unit-modulus roots, the polynomial is the pure monomial. -/
theorem rigidity {P : ℂ[X]} (hm : P.Monic) (h0 : P.eval 0=0)
    (hplus : ∀ z : ℂ, P.eval z=1 → ‖z‖=1)
    (hminus : ∀ z : ℂ, P.eval z= -1 → ‖z‖=1) : P=X^P.natDegree := by
  have hd : 0<P.natDegree := by
    by_contra! h
    have he := eq_C_of_natDegree_eq_zero (show P.natDegree=0 by omega)
    have hcz : P.coeff 0=0 := by rwa [coeff_zero_eq_eval_zero]
    exact hm.ne_zero (he.trans (hcz ▸ C_0))
  have hdl : (1:ℂ[X]).degree<P.degree := by
    rw [degree_one,degree_eq_natDegree hm.ne_zero]; exact_mod_cast hd
  have hM : (P-1).Monic := hm.sub_of_left hdl
  have hP : (P+1).Monic := hm.add_of_left hdl
  have hmdeg : (P-1).natDegree=P.natDegree := natDegree_sub_eq_left_of_natDegree_lt (by simpa using hd)
  have hpdeg : (P+1).natDegree=P.natDegree := natDegree_add_eq_left_of_natDegree_lt (by simpa using hd)
  apply Polynomial.funext
  intro x
  by_cases hx : x=0
  · subst x; simp [h0,hd.ne']
  have hneg := mirror (P-1) hM (fun z hz => hplus z (by exact sub_eq_zero.mp (by simpa using hz))) x hx
  have hpos := mirror (P+1) hP (fun z hz => hminus z (by linear_combination (by simpa using hz : P.eval z+1=0))) x hx
  simp only [eval_sub,eval_add,eval_one,h0,zero_add,zero_sub,star_sub,star_add,star_one,
    hmdeg,hpdeg] at hneg hpos
  rw [eval_pow,eval_X]
  linear_combination (hneg+hpos)/2

private theorem no_periodic {r : ℂ} (hr : IsIntegral ℤ r) (hr1 : ‖r‖≠1)
    {n : ℕ} (hn : 0<n) {z : ℂ} (hz : z^n=1) : aeval z (minpoly ℤ r)≠0 := by
  intro h
  let F : ℤ[X] := X^n-1
  have hf : F.Monic := monic_X_pow_sub_one hn.ne'
  have hF : aeval z F=0 := by simp [F,hz]
  have hzint : IsIntegral ℤ z := ⟨F,hf,hF⟩
  have hdz := minpoly.isIntegrallyClosed_dvd hzint h
  have hdf := minpoly.isIntegrallyClosed_dvd hzint hF
  have has := ((minpoly.irreducible hr).dvd_iff.mp hdz).resolve_left (minpoly.not_isUnit ℤ z)
  have hd : minpoly ℤ r ∣ F := has.dvd.trans hdf
  have he := aeval_eq_zero_of_dvd_aeval_eq_zero hd (minpoly.aeval ℤ r)
  have h1 : r^n=1 := sub_eq_zero.mp (by simpa [F] using he)
  exact hr1 (Complex.norm_eq_one_of_pow_eq_one h1 hn.ne')



/-- The norm bound also holds with one complex zero off the unit circle. -/
theorem complex_height (F : ℤ[X]) (hm : F.Monic) {r : ℂ} (hr1 : ‖r‖≠1)
    (hf : aeval r F=0) : ∃ C : ℕ, 0<C ∧ ∀ x n : ℕ, 0<n →
      F.eval (x:ℤ)∣(x:ℤ)^n-1 → x≤2^(C*n) := by
  have hr : IsIntegral ℤ r := ⟨F,hm,hf⟩
  let Q := minpoly ℤ r
  have hQ : Q∣F := minpoly.isIntegrallyClosed_dvd hr hf
  obtain ⟨B,hB⟩ := circle_bound Q
  obtain ⟨U,hU⟩ := grows Q (minpoly.natDegree_pos hr)
  obtain ⟨A,hA⟩ := pow_unbounded_of_one_lt U (by decide : 1<(2:ℕ))
  let C := max A B+1
  refine ⟨C,by dsimp [C]; omega,fun x n hn hd => ?_⟩
  have hlarge : 2^(max A B*n)+2^(max A B*n)≤(2:ℕ)^(C*n) := by
    rw [show C*n=max A B*n+n by dsimp [C]; ring,pow_add]
    have hpow : 2≤(2:ℕ)^n := by simpa using (pow_le_pow_right₀ (by decide : 1≤(2:ℕ)) hn)
    nlinarith only [Nat.mul_le_mul_left (2^(max A B*n)) hpow]
  have hu : U≤2^(max A B*n) := hA.le.trans (pow_le_pow_right₀ (by decide)
    ((le_max_left A B).trans (Nat.le_mul_of_pos_right _ hn)))
  by_cases hx : U<x
  · let V := Q.eval (x:ℤ)
    let d := V.natAbs
    have hV : V∣(x:ℤ)^n-1 := (Polynomial.eval_dvd (x:=(x:ℤ)) hQ).trans hd
    have hper : (x:ZMod d)^n=1 := sub_eq_zero.mp (by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((x:ℤ)^n-1) d).mpr
        (((Int.associated_natAbs V).dvd'.trans hV))
      simpa using hz)
    have hroot : aeval (x:ZMod d) Q=0 := by
      have he := aeval_algebraMap_apply_eq_algebraMap_eval (A:=ZMod d) (x:ℤ) Q
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd V d).mpr (Int.associated_natAbs V).dvd'
      simpa using he.trans hz
    have hdle := at_roots Q hn
      (fun z hz => no_periodic hr hr1 hn hz)
      (fun z hz => hB z (Complex.norm_eq_one_of_pow_eq_one hz hn.ne')) (x:ZMod d) hper hroot
    have hmax : (2:ℕ)^(B*n)≤2^(max A B*n) := pow_le_pow_right₀ (by decide)
      (Nat.mul_le_mul_right _ (le_max_right A B))
    exact (hU x hx).trans ((Nat.add_le_add (hdle.trans hmax) hu).trans hlarge)
  · omega


private theorem exists_off_circle {P : ℤ[X]} (hm : P.Monic) (h0 : P.eval 0=0)
    (hpoly : P≠X^P.natDegree) : ∃ r : ℂ, aeval r (P^2-1)=0 ∧ ‖r‖≠1 := by
  let φ := algebraMap ℤ ℂ
  let Q := P.map φ
  have hi : Function.Injective φ := FaithfulSMul.algebraMap_injective ℤ ℂ
  have hdeg : Q.natDegree=P.natDegree := natDegree_map_eq_of_injective hi _
  have h0' : Q.eval 0=0 := by simpa [Q,eval_map,←coeff_zero_eq_eval_zero] using congrArg φ h0
  by_contra! h
  have unit (z : ℂ) (hz : Q.eval z=1 ∨ Q.eval z= -1) : ‖z‖=1 := by
    apply h
    have he : aeval z P=Q.eval z := by simp [Q,φ,eval_map,aeval_def]
    rw [map_sub,map_pow,map_one,he]
    rcases hz with h|h <;> rw [h] <;> norm_num
  have e := rigidity (hm.map φ) h0' (fun z hz => unit z (Or.inl hz)) (fun z hz => unit z (Or.inr hz))
  apply hpoly
  apply map_injective φ hi
  simpa only [Polynomial.map_pow,map_X,←hdeg] using e

/-- Uniform period growth for every monic integral polynomial P with zero
constant term other than a pure monomial. It suffices to test k²−1. -/
theorem paired_period {P : ℤ[X]} (hm : P.Monic) (h0 : P.eval 0=0) (hpoly : P≠X^P.natDegree) :
    ∃ C : ℕ, 0<C ∧ ∀ k v n : ℕ, 1<k → 0<n → P.eval (2^v:ℤ)=k →
      k^2-1∣2^(v*n)-1 → v≤C*n := by
  obtain ⟨r,hr,hz⟩ := exists_off_circle hm h0 hpoly
  have hdeg : 0<P.natDegree := by
    by_contra! h
    have e := eq_C_of_natDegree_eq_zero (show P.natDegree=0 by omega)
    rw [coeff_zero_eq_eval_zero,h0,C_0] at e
    exact hm.ne_zero e
  have hm' : (P^2-1).Monic := (hm.pow 2).sub_of_left (by
    rw [degree_one,degree_eq_natDegree (pow_ne_zero 2 hm.ne_zero),natDegree_pow]
    exact_mod_cast (by omega : 0<2*P.natDegree))
  obtain ⟨C,hC,hh⟩ := complex_height (P^2-1) hm' hz hr
  refine ⟨C,hC,fun k v n hk hn he hd => ?_⟩
  have hgd : ((k^2-1:ℕ):ℤ)∣((2^(v*n)-1:ℕ):ℤ) := by exact_mod_cast hd
  have hdiv : (P^2-1).eval ((2^v:ℕ):ℤ)∣(((2^v:ℕ):ℤ)^n-1) := by
    push_cast
    rw [eval_sub,eval_pow,eval_one,he,←pow_mul]
    rw [Nat.cast_sub (Nat.one_le_pow 2 k hk.le),Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0<(2:ℕ)))] at hgd
    push_cast at hgd
    exact hgd
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp (hh (2^v) n hn hdiv)

/-- In the absorbed H2 branch, the square of the binary block width
is bounded by a fixed multiple of the allowed period, even for signed
polynomials that have cyclotomic predecessors. -/
theorem internal_depth {P : ℤ[X]} (hm : P.Monic) (h0 : P.eval 0=0) (hpoly : P≠X^P.natDegree) :
    ∃ C : ℕ, 0<C ∧ ∀ k u t : ℕ, 1<k → u≤t → P.eval (2^(2^u):ℤ)=k →
      k^4-1∣2^(2^t)-1 → (2^u)^2≤C*2^t := by
  obtain ⟨C,hC,h⟩ := paired_period hm h0 hpoly
  refine ⟨C,hC,fun k u t hk hut he hd => ?_⟩
  have hp : (2:ℕ)^u*2^(t-u)=2^t := by rw [←pow_add,Nat.add_sub_of_le hut]
  have hsq : k^2-1∣k^4-1 := Nat.pow_sub_one_dvd_pow_sub_one k (by decide : 2∣4)
  have H := h k (2^u) (2^(t-u)) hk (Nat.two_pow_pos _) he (hp ▸ hsq.trans hd)
  calc
    (2^u)^2 = 2^u*2^u := sq _
    _ ≤ C*2^(t-u)*2^u := Nat.mul_le_mul_right _ H
    _ = C*2^t := by rw [←hp]; ring


/-- Without any dyadic ordering assumption, the common divisor of the
block width v and the passing period D pays an additional factor v. -/
theorem period_gcd {P : ℤ[X]} (hm : P.Monic) (h0 : P.eval 0=0) (hpoly : P≠X^P.natDegree) :
    ∃ C : ℕ, 0<C ∧ ∀ k v D : ℕ, 1<k → 0<D → P.eval (2^v:ℤ)=k →
      k^2-1∣2^D-1 → v*(v.gcd D)≤C*D := by
  obtain ⟨C,hC,h⟩ := paired_period hm h0 hpoly
  refine ⟨C,hC,fun k v D hk hD he hd => ?_⟩
  let G := v.gcd D
  have hg : 0<G := Nat.gcd_pos_of_pos_right v hD
  have hgD : G∣D := Nat.gcd_dvd_right _ _
  have hv : G∣v := Nat.gcd_dvd_left _ _
  have H := Nat.div_mul_cancel hgD
  have hn : 0<D/G := Nat.div_pos (Nat.le_of_dvd hD hgD) hg
  have hlong : D∣v*(D/G) := by
    rw [mul_comm v _]
    calc
      D = (D/G)*G := H.symm
      _ ∣ (D/G)*v := mul_dvd_mul_left _ hv
  have hsmall := h k v (D/G) hk hn he (hd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hlong))
  calc
    v*G ≤ (C*(D/G))*G := Nat.mul_le_mul_right _ hsmall
    _ = C*D := by rw [mul_assoc,H]

end HaslerInternalRigidity
#print axioms HaslerInternalRigidity.rigidity
#print axioms HaslerInternalRigidity.complex_height
#print axioms HaslerInternalRigidity.paired_period
#print axioms HaslerInternalRigidity.internal_depth
#print axioms HaslerInternalRigidity.period_gcd