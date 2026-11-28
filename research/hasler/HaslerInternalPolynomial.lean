import HaslerAntiPolynomial
import HaslerOrderInterface
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Analysis.Polynomial.Basic

namespace HaslerInternalPolynomial
open Polynomial Filter
open private norm_product from HaslerResultantHeight
open private order_test from HaslerOrderInterface

private theorem at_roots (P : ℤ[X]) {B m d : ℕ} (hm : 0<m)
    (hn : ∀ z : ℂ, z^m = 1 → aeval z P ≠ 0)
    (hb : ∀ z : ℂ, z^m = 1 → ‖aeval z P‖ ≤ (2:ℝ)^B)
    (x : ZMod d) (hper : x^m = 1) (hx : aeval x P=0) : d ≤ 2^(B*m) := by
  classical
  let F : ℤ[X] := X^m-1
  let T := F.resultant P
  let φ := algebraMap ℤ ℂ
  let s := (F.map φ).roots
  let f (z:ℂ) := (P.map φ).eval z
  have hfm : F.Monic := monic_X_pow_sub_one hm.ne'
  have hfdeg : F.natDegree=m := by simpa [F] using natDegree_X_pow_sub_C (n:=m) (1:ℤ)
  have hpoint (z:ℂ) (hz:z∈s) : z^m = 1 := by
    have hr := (mem_roots (hfm.map φ).ne_zero).mp hz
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


private theorem circle_bound (P : ℤ[X]) : ∃ B : ℕ, ∀ z : ℂ, ‖z‖=1 → ‖aeval z P‖≤(2:ℝ)^B := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨B,hB⟩ := hf
    obtain ⟨C,hC⟩ := hg
    refine ⟨max B C+1,fun z hz => ?_⟩
    rw [map_add,pow_succ]
    have hb := (hB z hz).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (le_max_left B C))
    have hc := (hC z hz).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (le_max_right B C))
    linarith [norm_add_le (aeval z f) (aeval z g)]
  | monomial n a =>
    obtain ⟨B,hB⟩ := pow_unbounded_of_one_lt ‖(a:ℂ)‖ (by norm_num : (1:ℝ)<2)
    refine ⟨B,fun z hz => ?_⟩
    simpa [aeval_monomial,norm_mul,norm_pow,hz] using hB.le

/-- The minimal polynomial of a real integral root strictly between zero
and one has no root of unity among its conjugates. -/
private theorem no_periodic_conjugate {r : ℝ} (hr : IsIntegral ℤ r) (hr0 : 0<r) (hr1 : r<1)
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
  have hless := pow_lt_one₀ hr0.le hr1 hn.ne'
  have h1 : r^n=1 := sub_eq_zero.mp (by simpa [F] using he)
  exact hless.ne h1


private theorem grows (Q : ℤ[X]) (hQ : 0<Q.natDegree) : ∃ U : ℕ, ∀ x : ℕ,
    U<x → x≤(Q.eval (x:ℤ)).natAbs+U := by
  classical
  let W : ℤ[X] := Q-C (Q.eval 0)
  have hW : W≠0 := by
    intro h
    have e := sub_eq_zero.mp (show Q-C (Q.eval 0)=0 from h)
    have hd := congrArg natDegree e
    rw [natDegree_C] at hd
    omega
  let S := W.roots.map Int.natAbs
  refine ⟨S.sum+(Q.eval 0).natAbs,fun x hx => ?_⟩
  have hn : Q.eval (x:ℤ)-Q.eval 0≠0 := by
    intro H
    have hyd : (x:ℤ)∈W.roots := (mem_roots hW).mpr (by simpa [IsRoot,W] using H)
    have hy : x∈S := Multiset.mem_map.mpr ⟨(x:ℤ),hyd,rfl⟩
    have hh : x≤S.sum := Multiset.le_sum_of_mem hy
    omega
  have hd : (x:ℤ)∣Q.eval (x:ℤ)-Q.eval 0 := by simpa using (sub_dvd_eval_sub (x:ℤ) 0 Q)
  have hd' : x∣(Q.eval (x:ℤ)-Q.eval 0).natAbs := Int.natAbs_dvd_natAbs.mpr hd
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd'
  have hh := Int.natAbs_add_le (Q.eval (x:ℤ)) (-(Q.eval 0))
  rw [Int.natAbs_neg,←sub_eq_add_neg] at hh
  omega

/-- A monic polynomial with a real zero strictly between zero and one
forces exponential growth in the period of any of its values. This
also applies when the polynomial has additional cyclotomic factors. -/
theorem period_height (F : ℤ[X]) (hm : F.Monic) {r : ℝ} (hr0 : 0<r) (hr1 : r<1)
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
      (fun z hz => no_periodic_conjugate hr hr0 hr1 hn hz)
      (fun z hz => hB z (Complex.norm_eq_one_of_pow_eq_one hz hn.ne')) (x:ZMod d) hper hroot
    have hmax : (2:ℕ)^(B*n)≤2^(max A B*n) := pow_le_pow_right₀ (by decide)
      (Nat.mul_le_mul_right _ (le_max_right A B))
    exact (hU x hx).trans ((Nat.add_le_add (hdle.trans hmax) hu).trans hlarge)
  · omega

/-- For a fixed polynomial k=P(2^v) with P(0)=0 and P(1)>1,
a period v*n at the predecessor costs at least v/C blocks. -/
theorem predecessor {P : ℤ[X]} (hm : (P-1).Monic) (h0 : P.eval 0=0) (h1 : 1<P.eval 1) :
    ∃ C : ℕ, 0<C ∧ ∀ k v n : ℕ, 1<k → 0<n → P.eval (2^v:ℤ)=k →
      orderOf (2:ZMod (k-1))∣v*n → v≤C*n := by
  let f := (P-1).map (Int.castRingHom ℝ)
  have hhval (z : ℤ) : f.eval ((Int.castRingHom ℝ) z) = ((P.eval z:ℤ):ℝ)-1 := by
    dsimp only [f]
    rw [eval_map_apply,eval_sub,eval_one,map_sub,map_one]; rfl
  have hf0 : f.eval 0<0 := by simpa only [map_zero,h0,Int.cast_zero,zero_sub] using
    (show f.eval ((Int.castRingHom ℝ) 0)<0 by rw [hhval,h0]; norm_num)
  have hf1 : 0<f.eval 1 := by
    have H : (1:ℝ)<(P.eval 1:ℤ) := by exact_mod_cast h1
    simpa only [map_one] using (show 0<f.eval ((Int.castRingHom ℝ) 1) by rw [hhval]; linarith)
  obtain ⟨r,hr,hroot⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ)≤1) f.continuous.continuousOn ⟨hf0,hf1⟩
  have hF : aeval r (P-1)=0 := by simpa [f,eval_map,aeval_def] using hroot
  obtain ⟨C,hC,hh⟩ := period_height (P-1) hm hr.1 hr.2 hF
  refine ⟨C,hC,fun k v n hk hn he ho => ?_⟩
  have hd := (order_test _ _).mp ho
  have hgd : ((k-1:ℕ):ℤ)∣((2:ℕ)^(v*n)-1:ℕ) := by exact_mod_cast hd
  have hdiv : (P-1).eval ((2^v:ℕ):ℤ)∣(((2^v:ℕ):ℤ)^n-1) := by
    push_cast
    rw [eval_sub,eval_one,he]
    rw [Nat.cast_sub hk.le,Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0<(2:ℕ)))] at hgd
    push_cast at hgd
    rw [←pow_mul]; exact hgd
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp (hh (2^v) n hn hdiv)


/-- A dominant coefficient gives a bound independent of both digit positions.
The binary exponents may be arbitrarily large and have arbitrary relative size. -/
theorem dominant_binomial {k d j v n c B : ℕ} (hn : 0<n) (hc : 3≤c) (hB : c+2≤2^B)
    (he : k=2^(d*v)+c*2^(j*v)) (ho : orderOf (2:ZMod (k-1))∣v*n) :
    d*v≤B*n := by
  let F : ℤ[X] := X^d+C (c:ℤ)*X^j-1
  have eval_F {T : Type} [CommRing T] [Algebra ℤ T] (z : T) :
      aeval z F=z^d+(c:T)*z^j-1 := by simp [F]
  have hpos : 0<c*2^(j*v) := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have hk : 1≤k := by rw [he]; exact (Nat.two_pow_pos _).trans_le (Nat.le_add_right _ _)
  have hkz : (k:ZMod (k-1))=1 := by
    have h := congrArg (fun b:ℕ => (b:ZMod (k-1))) (Nat.sub_add_cancel hk)
    simpa using h.symm
  let x := (2:ZMod (k-1))^v
  have hFx : aeval x F=0 := by
    have h := congrArg (fun b:ℕ => (b:ZMod (k-1))) he
    push_cast at h
    dsimp [x]; rw [eval_F,←pow_mul,←pow_mul,mul_comm v d,mul_comm v j,←h,hkz,sub_self]
  have hper : x^n=1 := by dsimp [x]; rw [←pow_mul]; exact orderOf_dvd_iff_pow_eq_one.mp ho
  have hz0 (z:ℂ) (hz:z^n=1) : aeval z F≠0 := by
    have h1 := Complex.norm_eq_one_of_pow_eq_one hz hn.ne'
    intro hh
    rw [eval_F] at hh
    have heq : (c:ℂ)*z^j=1-z^d := by linear_combination hh
    have hsize := norm_sub_le (1:ℂ) (z^d)
    rw [←heq,norm_mul,norm_one,norm_pow,norm_pow,h1,one_pow,one_pow,mul_one,Complex.norm_natCast] at hsize
    have hcn : (3:ℝ)≤c := by exact_mod_cast hc
    linarith
  have hzB (z:ℂ) (hz:z^n=1) : ‖aeval z F‖≤(2:ℝ)^B := by
    have h1 := Complex.norm_eq_one_of_pow_eq_one hz hn.ne'
    have H := (norm_sub_le (z^d+(c:ℂ)*z^j) 1).trans
      (add_le_add_left (norm_add_le (z^d) ((c:ℂ)*z^j)) _)
    rw [norm_one,norm_mul,norm_pow,norm_pow,h1,one_pow,one_pow,mul_one,Complex.norm_natCast] at H
    have hu : (c:ℝ)+2≤(2:ℝ)^B := by exact_mod_cast hB
    rw [eval_F]; linarith
  have hcap := at_roots F hn hz0 hzB x hper hFx
  apply (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
  rw [he] at hcap
  omega

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem residue_certificate : ∀ a b : Fin 49, 0<b.val → b.val<a.val →
    ¬ (2^a.val+3*2^b.val-1)∣2^(16*(a.val.gcd b.val))-1 := by decide

/-- Complete exclusion at a fixed depth of four dyadic layers, uniformly
over all exponents and both binary digit positions. -/
theorem four_layers {d j v : ℕ} (hv : 0<v) (hj : 0<j) (hjd : j<d) :
    let k := 2^(d*v)+3*2^(j*v)
    ¬orderOf (2:ZMod (k-1))∣16*v := by
  intro k ho
  have ho' : orderOf (2:ZMod (k-1))∣v*16 := by rwa [Nat.mul_comm v 16]
  have hcap := dominant_binomial (c:=3) (B:=3) (by decide : 0<16) (by decide) (by decide)
    (show k=2^(d*v)+3*2^(j*v) from rfl) ho'
  have hpro := Nat.mul_lt_mul_of_pos_right hjd hv
  have hpos := Nat.mul_pos hj hv
  let a : Fin 49 := ⟨d*v,by omega⟩
  let b : Fin 49 := ⟨j*v,by omega⟩
  have hdiv : v∣(d*v).gcd (j*v) := Nat.dvd_gcd (dvd_mul_left _ _) (dvd_mul_left _ _)
  exact residue_certificate a b hpos hpro ((order_test _ _).mp (ho.trans (mul_dvd_mul_left 16 hdiv)))


/-- A dyadic block width 2^u cannot have a square exceeding a fixed
multiple of the exact dyadic predecessor period, for the entire family. -/
theorem dyadic_depth {P : ℤ[X]} (hm : (P-1).Monic) (h0 : P.eval 0=0) (h1 : 1<P.eval 1) :
    ∃ C : ℕ, 0<C ∧ ∀ k u t : ℕ, 1<k → u≤t → P.eval (2^(2^u):ℤ)=k →
      orderOf (2:ZMod (k-1))=2^t → (2^u)^2≤C*2^t := by
  obtain ⟨C,hC,h⟩ := predecessor hm h0 h1
  refine ⟨C,hC,fun k u t hk hut he ho => ?_⟩
  have hp : (2:ℕ)^u*2^(t-u)=2^t := by rw [←pow_add,Nat.add_sub_of_le hut]
  have H := h k (2^u) (2^(t-u)) hk (Nat.two_pow_pos _) he (by rw [hp,ho])
  calc
    (2^u)^2 = 2^u*2^u := sq _
    _ ≤ C*2^(t-u)*2^u := Nat.mul_le_mul_right _ H
    _ = C*2^t := by rw [←hp]; ring

end HaslerInternalPolynomial
#print axioms HaslerInternalPolynomial.period_height
#print axioms HaslerInternalPolynomial.predecessor
#print axioms HaslerInternalPolynomial.dominant_binomial
#print axioms HaslerInternalPolynomial.four_layers
#print axioms HaslerInternalPolynomial.dyadic_depth