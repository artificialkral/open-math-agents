import HaslerPolynomialBound

namespace HaslerResultantHeight
open Polynomial

private theorem power_bound (s : Multiset ℂ) :
    ∃ N : ℕ, ∀ z ∈ s, ‖z‖ ≤ (2:ℝ)^N := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨A,hA⟩ := pow_unbounded_of_one_lt ‖z‖ (by norm_num : 1 < (2:ℝ))
    refine ⟨max A N,?_⟩
    intro w hw
    rcases Multiset.mem_cons.mp hw with rfl | h
    · exact hA.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_left ..))
    · exact (hN w h).trans (pow_le_pow_right₀ (by norm_num) (le_max_right ..))

private theorem norm_product (s : Multiset ℂ) (f : ℂ → ℂ) (N : ℕ)
    (h : ∀ z ∈ s, ‖f z‖ ≤ (2:ℝ)^N) :
    ‖(s.map f).prod‖ ≤ (2:ℝ)^(s.card*N) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz := h z (Multiset.mem_cons_self _ _)
    have hs := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    simpa [Nat.add_mul,Nat.mul_add,pow_add,mul_comm] using mul_le_mul hz hs (norm_nonneg _) (by positivity)

private noncomputable def shift (a b : ℕ) : ℤ[X] := 1 - C ((2 : ℤ)^b) * X^a

private theorem shift_degree (a b : ℕ) : (shift a b).natDegree ≤ a := by
  dsimp [shift]; compute_degree

private theorem eval_shift {A : Type*} [CommRing A] [Algebra ℤ A] (a b : ℕ) (x : A) :
    aeval x (shift a b) = 1 - (2:A)^b*x^a := by
  simp only [shift,map_sub,map_one,map_mul,map_pow,aeval_X,map_ofNat]

/-- Every admissible modulus is bounded by the complex norm of the explicit
product over all roots, with their algebraic multiplicities. -/
theorem le_root_product (P : ℤ[X]) (hm : P.Monic)
    (hc : ∀ z : ℂ, ‖z‖=1 → aeval z P ≠ 0)
    (a b d : ℕ) (x : ZMod d) (ha : 0 < a) (hx : (2:ZMod d)^b*x^a=1) (hp : aeval x P=0) :
    (d:ℝ) ≤ ‖(((P.map (algebraMap ℤ ℂ)).roots).map (fun z => 1-(2:ℂ)^b*z^a)).prod‖ := by
  classical
  let F := shift a b
  let T := P.resultant F P.natDegree a
  let φ := algebraMap ℤ ℂ
  let roots := (P.map φ).roots
  let f (z : ℂ) := (F.map φ).eval z
  have heval (z : ℂ) : f z = 1 - (2:ℂ)^b*z^a := by
    simpa only [f,eval_map,φ,aeval_def,F] using eval_shift a b z
  have hprod : φ T = (roots.map f).prod := by
    have ht := resultant_eq_prod_eval (P.map φ) (F.map φ) a
      (natDegree_map_le.trans (shift_degree a b)) (IsAlgClosed.splits _)
    rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ),
      resultant_map_map, (hm.map φ).leadingCoeff, one_pow,one_mul] at ht
    exact ht
  have hT : T ≠ 0 := by
    by_cases hb : b=0
    · subst b
      intro hzero
      have hz : (roots.map f).prod = 0 := by rw [←hprod,hzero,map_zero]
      obtain ⟨z,hzP,hzf⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
      have hz1 : z^a=1 := by rw [heval,pow_zero,one_mul] at hzf; exact (sub_eq_zero.mp hzf).symm
      apply hc z (Complex.norm_eq_one_of_pow_eq_one hz1 ha.ne')
      have hr := (mem_roots (hm.map φ).ne_zero).mp hzP
      simpa only [IsRoot,eval_map,φ,aeval_def] using hr
    · let ψ := Int.castRingHom (ZMod 2)
      have hzero : (2 : ZMod 2) = 0 := by decide
      have hh : ψ ((2:ℤ)^b)=0 := by
        rw [map_pow,map_ofNat,hzero,zero_pow hb]
      have hFmap : F.map ψ=1 := by
        simp only [F,shift,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,
          Polynomial.map_C,hh,C_0,zero_mul,sub_zero]
      have hT1 : ψ T=1 := by
        change ψ (P.resultant F P.natDegree a)=1
        rw [←resultant_map_map,hFmap,resultant_one_right,coeff_map,coeff_natDegree,hm.leadingCoeff]
        simp
      intro hz
      simp [hz] at hT1
  obtain ⟨U,V,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant P F le_rfl (shift_degree a b) (Or.inr ha.ne')
  have hFx : aeval x F=0 := by rw [show F=shift a b from rfl,eval_shift,hx,sub_self]
  have hev := congrArg (aeval x : ℤ[X] →ₐ[ℤ] ZMod d) he
  simp only [map_add,map_mul,hFx,hp,zero_mul,zero_add,aeval_C] at hev
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd T d).mp hev.symm
  have hd' : d ≤ T.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hT) (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
  have hf : (fun z => 1-(2:ℂ)^b*z^a) = f := funext (fun z => (heval z).symm)
  rw [hf,←hprod]
  change (d:ℝ) ≤ ‖(T:ℂ)‖
  rw [Complex.norm_intCast]
  have hi : (d:ℤ) ≤ |T| := by rw [←Int.natCast_natAbs]; exact_mod_cast hd'
  exact_mod_cast hi
private theorem affine_bound_aux (P : ℤ[X]) (hm : P.Monic)
    (hc : ∀ z : ℂ, ‖z‖=1 → aeval z P ≠ 0)
    (N : ℕ) (hN : ∀ z ∈ (P.map (algebraMap ℤ ℂ)).roots, ‖z‖ ≤ (2:ℝ)^N)
    (a b d : ℕ) (x : ZMod d) (ha : 0 < a) (hx : (2:ZMod d)^b*x^a=1) (hp : aeval x P=0) :
    d ≤ 2^(P.natDegree*(N*a+b+1)) := by
  let roots := (P.map (algebraMap ℤ ℂ)).roots
  let f (z : ℂ) := 1-(2:ℂ)^b*z^a
  have heval (z : ℂ) : f z = 1-(2:ℂ)^b*z^a := rfl
  have hbound : ∀ z ∈ roots, ‖f z‖ ≤ (2:ℝ)^(N*a+b+1) := by
    intro z hz
    rw [heval]
    calc
      _ ≤ ‖(1:ℂ)‖ + ‖(2:ℂ)^b*z^a‖ := norm_sub_le _ _
      _ ≤ 1 + (2:ℝ)^b*((2:ℝ)^N)^a := by
        rw [norm_one,norm_mul,norm_pow,norm_pow,RCLike.norm_ofNat]
        gcongr
        exact hN z hz
      _ ≤ (2:ℝ)^(N*a+b+1) := by
        rw [←pow_mul, ←pow_add, Nat.add_comm b (N*a),pow_succ]
        have : 1 ≤ (2:ℝ)^(N*a+b) := one_le_pow₀ (by norm_num)
        linarith
  have hbnd := norm_product roots f _ hbound
  have hcard : roots.card ≤ P.natDegree := (card_roots' _).trans natDegree_map_le
  have hr := hbnd.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
    (Nat.mul_le_mul_right (N*a+b+1) hcard))
  exact_mod_cast (le_root_product P hm hc a b d x ha hx hp).trans hr


theorem affine_bound_explicit (P : ℤ[X]) (hm : P.Monic)
    (hc : ∀ z : ℂ, ‖z‖=1 → aeval z P ≠ 0)
    (hnorm : ∀ z : ℂ, aeval z P=0 → ‖z‖≤2)
    (a b d : ℕ) (x : ZMod d) (ha : 0<a)
    (hx : (2:ZMod d)^b*x^a=1) (hp : aeval x P=0) :
    d ≤ 2^(P.natDegree*(a+b+1)) := by
  have hroots (z : ℂ) (hz : z ∈ (P.map (algebraMap ℤ ℂ)).roots) : ‖z‖ ≤ (2:ℝ)^1 := by
    rw [pow_one]
    apply hnorm
    have hr := (mem_roots (hm.map (algebraMap ℤ ℂ)).ne_zero).mp hz
    simpa only [IsRoot,eval_map,aeval_def] using hr
  simpa only [one_mul] using affine_bound_aux P hm hc 1 hroots a b d x ha hx hp

theorem affine_bound (P : ℤ[X]) (hm : P.Monic) (hc : ∀ z : ℂ, ‖z‖=1 → aeval z P ≠ 0) :
    ∃ C : ℕ, 0 < C ∧ ∀ (a b d : ℕ) (x : ZMod d),
      0<a → (2:ZMod d)^b*x^a=1 → aeval x P=0 → d ≤ 2^(C*(a+b+1)) := by
  obtain ⟨N,hN⟩ := power_bound (P.map (algebraMap ℤ ℂ)).roots
  refine ⟨(P.natDegree+1)*(N+1),by positivity,?_⟩
  intro a b d x ha hx hp
  apply (affine_bound_aux P hm hc N hN a b d x ha hx hp).trans
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.zero_le (P.natDegree*N*b),Nat.zero_le (P.natDegree*N),
    Nat.zero_le (P.natDegree*a),Nat.zero_le (N*a),Nat.zero_le (N*b),Nat.zero_le b,
    Nat.zero_le a,Nat.zero_le N]

private theorem multiset_power_bound (s : Multiset ℂ) (f : ℂ → ℂ) (j : ℕ) {Y : ℝ}
    (hY : 0 ≤ Y) (h : ∀ z ∈ s, ‖f z‖^j ≤ Y) :
    ‖(s.map f).prod‖^j ≤ Y^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz := h z (Multiset.mem_cons_self _ _)
    have hs := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    simpa only [Multiset.map_cons, Multiset.prod_cons, norm_mul,mul_pow,
      Multiset.card_cons,pow_succ',mul_comm] using
      mul_le_mul hz hs (pow_nonneg (norm_nonneg _) _) hY

/-- The size of the coefficient of a in the logarithmic bound depends only on the
root-power bound M and the quotient r of the degree by the root-power exponent j. -/
theorem affine_bound_root_power (P : ℤ[X]) (hm : P.Monic)
    (hc : ∀ z : ℂ, ‖z‖=1 → aeval z P ≠ 0) {M j r : ℕ} (hM : 0 < M)
    (hj : 0 < j) (hdeg : P.natDegree ≤ j*r)
    (hnorm : ∀ z : ℂ, aeval z P=0 → ‖z‖^j ≤ M)
    (a b d : ℕ) (x : ZMod d) (ha : 0<a)
    (hx : (2:ZMod d)^b*x^a=1) (hp : aeval x P=0) :
    d ≤ (2^(j*(b+1))*M^a)^r := by
  classical
  let s := (P.map (algebraMap ℤ ℂ)).roots
  let f (z : ℂ) := 1-(2:ℂ)^b*z^a
  let Y : ℝ := (2:ℝ)^(j*(b+1))*(M:ℝ)^a
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hM1)
  have hfac (z : ℂ) (hz : z ∈ s) : ‖f z‖^j ≤ Y := by
    let m := max (1:ℝ) ‖z‖
    have hm1 : 1 ≤ m := le_max_left .. 
    have hm0 : 0 ≤ m := by linarith
    have hroot : aeval z P=0 := by
      have hr := (mem_roots (hm.map (algebraMap ℤ ℂ)).ne_zero).mp hz
      simpa only [IsRoot,eval_map,aeval_def] using hr
    have hmp : m^j ≤ (M:ℝ) := by
      by_cases h : ‖z‖≤1
      · simpa only [m,max_eq_left h,one_pow] using hM1
      · simpa only [m,max_eq_right (le_of_not_ge h)] using hnorm z hroot
    have hsingle : ‖f z‖ ≤ (2:ℝ)^(b+1)*m^a := by
      have ht := norm_sub_le (1:ℂ) ((2:ℂ)^b*z^a)
      rw [norm_one,norm_mul,norm_pow,norm_pow,RCLike.norm_ofNat] at ht
      apply ht.trans
      have hg : ‖z‖^a ≤ m^a := pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) _
      have h1 : 1 ≤ (2:ℝ)^b*m^a := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hm1)
      rw [pow_succ]
      nlinarith only [h1,mul_le_mul_of_nonneg_left hg (by positivity : 0≤(2:ℝ)^b)]
    apply (pow_le_pow_left₀ (norm_nonneg _) hsingle j).trans
    rw [mul_pow, ←pow_mul, mul_comm (b+1) j,←pow_mul,mul_comm a j,pow_mul m j a]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hm0 _) hmp _) (by positivity)
  have hmul := multiset_power_bound s f j (by linarith : 0≤Y) hfac
  have hcard : s.card ≤ j*r := ((card_roots' _).trans natDegree_map_le).trans hdeg
  have hb := hmul.trans (pow_le_pow_right₀ hY hcard)
  rw [Nat.mul_comm j r, pow_mul] at hb
  have hreal := (le_root_product P hm hc a b d x ha hx hp).trans
    (le_of_pow_le_pow_left₀ hj.ne' (pow_nonneg (by linarith : 0≤Y) _) hb)
  change (d:ℝ) ≤ ((2:ℝ)^(j*(b+1))*(M:ℝ)^a)^r at hreal
  exact_mod_cast hreal

#print axioms affine_bound_root_power

#print axioms affine_bound_explicit
#print axioms affine_bound
end HaslerResultantHeight