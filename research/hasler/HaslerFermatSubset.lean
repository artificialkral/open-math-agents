import HaslerDyadicIrreducible
import HaslerUnitCircle
import Mathlib.Algebra.Polynomial.BigOperators

namespace HaslerFermatSubset
open Polynomial
open scoped BigOperators ComplexConjugate

/-- Indices are relative to the first omitted Fermat layer. -/
noncomputable def layers (S : Finset ℕ) : ℤ[X] := ∏ i ∈ S, (X^(2^i)+1)
noncomputable def candidate (S : Finset ℕ) : ℤ[X] := (X-1)*layers S+1
def weight (S : Finset ℕ) : ℕ := (∑ i ∈ S, 2^i)+1

private theorem monic_factor (i : ℕ) : (X^(2^i)+1 : ℤ[X]).Monic := by
  simpa using monic_X_pow_add_C (1:ℤ) (pow_ne_zero i (by decide : (2:ℕ)≠0))

private theorem top (S : Finset ℕ) :
    (candidate S).Monic ∧ (candidate S).natDegree = weight S := by
  have hB : (layers S).Monic := monic_prod_of_monic S _ (fun i _ => monic_factor i)
  have hdeg : (layers S).natDegree = ∑ i ∈ S, 2^i := by
    unfold layers
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_factor i)]
    simp
  have hX : (X-1 : ℤ[X]).Monic := by simpa using monic_X_sub_C (1:ℤ)
  have hd : ((X-1)*layers S).natDegree=weight S := by
    rw [natDegree_mul hX.ne_zero hB.ne_zero,hdeg]
    rw [show (X-1 : ℤ[X]).natDegree=1 by simpa using natDegree_X_sub_C (1:ℤ)]
    simp [weight,add_comm]
  have hlt : (1 : ℤ[X]).natDegree < ((X-1)*layers S).natDegree := by
    rw [hd]; simp [weight]
  exact ⟨(hX.mul hB).add_of_left (degree_lt_degree hlt),
    (natDegree_add_eq_left_of_natDegree_lt hlt).trans hd⟩

private theorem reduction (S : Finset ℕ) :
    (candidate S).map (Int.castRingHom (ZMod 2))+1=(X+1)^(weight S) := by
  have hB : (layers S).map (Int.castRingHom (ZMod 2)) = (X+1)^(∑ i ∈ S, 2^i) := by
    induction S using Finset.induction_on with
    | empty => simp [layers]
    | @insert i S hi ih =>
      simp only [layers,Finset.prod_insert hi,Polynomial.map_mul,Polynomial.map_add,
        Polynomial.map_pow,map_X,Polynomial.map_one,Finset.sum_insert hi,pow_add] at *
      rw [ih,add_pow_char_pow _ _ 2 i,one_pow]
  simp only [candidate,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,map_X,
    Polynomial.map_one,weight,pow_succ,hB,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw [sub_eq_add_neg,CharTwo.neg_eq]
  exact mul_comm _ _

/-- Both successors, and all their dyadic iterates and substitutions,
are irreducible over the rationals for every selection of whole layers. -/
theorem irreducible (S : Finset ℕ) (i j : ℕ) :
    let F := ((candidate S).comp (X^(2^j)))^(2^i)+1
    (F.comp (X+1)).IsEisensteinAt (Ideal.span {(2:ℤ)}) ∧
    Irreducible F ∧ Irreducible (F.map (Int.castRingHom ℚ)) := by
  exact HaslerDyadicIrreducible.of_mod_two _ _ _ _ (by simp [weight]) (top S).1
    (by simp [candidate]) (reduction S)

private theorem product_reciprocal (S : Finset ℕ) (z : ℂ) (hz : z * conj z = 1) :
    z^(∑ i ∈ S, 2^i) * (∏ i ∈ S, ((conj z)^(2^i)+1)) = ∏ i ∈ S, (z^(2^i)+1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi,pow_add]
    have h : z^(2^i)*((conj z)^(2^i)+1)=z^(2^i)+1 := by
      rw [mul_add,←mul_pow,hz,one_pow,mul_one,add_comm]
    rw [mul_mul_mul_comm,h,ih]

/-- The reciprocal identity forces any second unit-circle value to
coincide with the leading monomial. -/
private theorem rigidity (S : Finset ℕ) {z w : ℂ} (hz : ‖z‖=1) (hw : ‖w‖=1)
    (hne : w≠1) (he : w=(z-1)*(∏ i ∈ S, (z^(2^i)+1))+1) : w=z^(weight S) := by
  let b := ∏ i ∈ S, (z^(2^i)+1)
  let l := ∑ i ∈ S, 2^i
  have hz' : z*conj z=1 := by rw [Complex.mul_conj,← Complex.sq_norm,hz]; norm_num
  have hw' : w*conj w=1 := by rw [Complex.mul_conj,← Complex.sq_norm,hw]; norm_num
  have hc : z^l * conj b = b := by simpa [b,l] using product_reciprocal S z hz'
  change w=(z-1)*b+1 at he
  have he' := congrArg (conj : ℂ → ℂ) he
  simp only [map_add,map_mul,map_sub,map_one] at he'
  have hrev : z^(weight S)*conj w = z^(weight S)+1-w := by
    change z^(l+1)*conj w = z^(l+1)+1-w
    rw [pow_succ,he',he]
    calc
      _ = z^l*z+(z*conj z-z)*(z^l*conj b) := by ring
      _ = _ := by rw [hz',hc]; ring
  have hzero : (w-1)*(w-z^(weight S))=0 := by
    linear_combination w*hrev - z^(weight S)*hw'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne))


private theorem not_monomial (S : Finset ℕ) (hne : S.Nonempty) (h0 : 0 ∉ S) :
    (X^(weight S) - (candidate S).map (Int.castRingHom ℚ) : ℚ[X]) ≠ 0 := by
  intro he
  have hz := congrArg (eval (-1:ℚ)) he
  have hp (i : ℕ) (hi : i∈S) : (-1:ℚ)^(2^i)=1 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun h => h0 (h ▸ hi))
    rw [pow_succ, mul_comm, pow_mul]; norm_num
  have hh : (∏ i ∈ S, ((-1:ℚ)^(2^i)+1))=2^S.card := by
    calc
      _ = ∏ _i ∈ S, (2:ℚ) := Finset.prod_congr rfl (fun i hi => by rw [hp i hi]; norm_num)
      _ = _ := by simp
  have hmap : (layers S).map (Int.castRingHom ℚ) = ∏ i ∈ S, (X^(2^i)+1 : ℚ[X]) := by
    change (Polynomial.mapRingHom (Int.castRingHom ℚ)) (∏ i ∈ S, (X^(2^i)+1 : ℤ[X])) = _
    rw [map_prod]
    simp
  simp [candidate,hmap,eval_prod,hh] at hz
  have hg : (1:ℚ)<2^S.card := one_lt_pow₀ (by norm_num) (Finset.card_pos.mpr hne).ne'
  rcases neg_one_pow_eq_or ℚ (weight S) with h|h <;> rw [h] at hz <;> linarith

/-- No successor at any dyadic height has a root on the complex unit circle
when the first missing layer is omitted and a higher layer is retained. -/
theorem no_unit_root (S : Finset ℕ) (hne : S.Nonempty) (h0 : 0∉S) (i : ℕ)
    {z : ℂ} (hz : ‖z‖=1) : aeval z ((candidate S)^(2^i)+1) ≠ 0 := by
  let A := (candidate S).map (Int.castRingHom ℚ)
  let P : ℚ[X] := A^(2^i)+1
  let d := weight S
  let G : ℚ[X] := X^d-A
  let w := aeval z (candidate S)
  have hm : A.Monic := (top S).1.map _
  have hd : A.natDegree=d := ((top S).1.natDegree_map _).trans (top S).2
  have hd0 : 0<d := Nat.zero_lt_succ _
  have hle : d ≤ d*2^i := Nat.le_mul_of_pos_right _ (by positivity)
  have hdegP : P.natDegree = d*2^i := by
    have hlt : (1:ℚ[X]).natDegree < (A^(2^i)).natDegree := by rw [natDegree_pow,hd,natDegree_one]; positivity
    exact (natDegree_add_eq_left_of_natDegree_lt hlt).trans (by rw [natDegree_pow,hd,mul_comm])
  have hIr : Irreducible P := by
    simpa [P,A] using (irreducible S i 0).2.2
  have hG : G ≠ 0 := not_monomial S hne h0
  have hlt : G.degree < (X^d : ℚ[X]).degree := by
    refine degree_sub_lt_left ?_ (pow_ne_zero _ X_ne_zero) ?_
    · rw [degree_X_pow,degree_eq_natDegree hm.ne_zero,hd]
    · rw [(monic_X_pow d).leadingCoeff,hm.leadingCoeff]
  have hc : IsCoprime P G := hIr.coprime_iff_not_dvd.mpr (by
    intro hdiv
    have := natDegree_le_of_dvd hdiv hG
    rw [degree_eq_natDegree hG,degree_X_pow] at hlt
    have hlt' : G.natDegree < d := WithBot.coe_lt_coe.mp hlt
    omega)
  intro hb
  have hwp : w^(2^i) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa [w] using hb
  have hnorm : ‖w‖=1 := Complex.norm_eq_one_of_pow_eq_one (n:=2^i*2)
    (by rw [pow_mul,hwp]; norm_num) (by positivity)
  have hne1 : w ≠ 1 := by rintro h; rw [h,one_pow] at hwp; norm_num at hwp
  have hrig := rigidity S hz hnorm hne1 (by simp [w,candidate,layers])
  have hval : aeval z A = w :=
    (aeval_eq_aeval_map (by ext; simp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ) _ _).symm
  have hpz : aeval z P=0 := by simp [P,hval,hwp]
  have hgz : aeval z G=0 := by simp [G,d,hval,hrig]
  obtain ⟨U,V,hh⟩ := hc
  have hfalse := congrArg (aeval z) hh
  simp [hpz,hgz] at hfalse

end HaslerFermatSubset
#print axioms HaslerFermatSubset.irreducible
#print axioms HaslerFermatSubset.no_unit_root