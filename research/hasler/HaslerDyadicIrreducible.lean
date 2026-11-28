import HaslerLayerPolynomial
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

namespace HaslerDyadicIrreducible
open Polynomial HaslerLayerPolynomial

/-- A translated Eisenstein criterion stable under iterated square roots of the
variable and under the dyadic outer power. Reduction modulo two certifies
the degree, so callers only supply the reduction of A+1 and its value at 1. -/
theorem of_mod_two (A : ℤ[X]) (d i j : ℕ) (hd : 0<d) (hA : A.Monic)
    (hA1 : A.eval 1=1) (hbase : A.map (Int.castRingHom (ZMod 2))+1=(X+1)^d) :
    let F : ℤ[X] := (A.comp (X^(2^j)))^(2^i)+1
    (F.comp (X+1)).IsEisensteinAt (Ideal.span {(2:ℤ)}) ∧
    Irreducible F ∧ Irreducible (F.map (Int.castRingHom ℚ)) := by
  let F := (A.comp (X^(2^j)))^(2^i)+1
  let G := F.comp (X+1)
  let e := (2:ℕ)^j*d*2^i
  let φ := Int.castRingHom (ZMod 2)
  let B := A.map φ
  let I : Ideal ℤ := Ideal.span {2}
  have hp : I.IsPrime := (Ideal.span_singleton_prime (by decide : (2:ℤ)≠0)).mpr Int.prime_two
  have hlin : (X+1 : ℤ[X]).Monic := by simpa using (monic_X_add_C (1:ℤ))
  change B+1=(X+1)^d at hbase
  have hApos : 0 < A.natDegree := by
    have hb := natDegree_add_le B 1
    rw [hbase,natDegree_pow,show (X+1 : (ZMod 2)[X]).natDegree=1 by simp,
      mul_one,natDegree_one,Nat.max_zero] at hb
    exact hd.trans_le (hb.trans (hA.natDegree_map φ).le)
  have hMon : (A.comp (X^(2^j))).Monic :=
    hA.comp (monic_X_pow _) (by rw [natDegree_X_pow]; positivity)
  have hF : F.Monic := by
    apply (hMon.pow _).add_of_left
    apply degree_lt_degree
    rw [natDegree_pow,natDegree_comp,natDegree_X_pow,natDegree_one]
    positivity
  have hG : G.Monic := hF.comp hlin (by simp)
  have hG0 : G.coeff 0 = 2 := by simp [G,F,coeff_zero_eq_eval_zero,eval_comp,hA1]
  have hsubst : B.comp ((X+1)^(2^j))+1 = (X^(2^j))^(d) := by
    have hh := congrArg (fun z : (ZMod 2)[X] => z.comp ((X+1)^(2^j))) hbase
    simp only [add_comp,one_comp,pow_comp,X_comp] at hh
    rw [add_pow_char_pow _ _ 2 j,one_pow,add_assoc,CharTwo.add_self_eq_zero,add_zero] at hh
    simpa only [add_pow_char_pow _ _ 2 j,one_pow] using hh
  have hred : G.map φ = X^e := by
    dsimp [G,F]
    simp only [map_comp,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_one,map_X,
      add_comp,one_comp,pow_comp,comp_assoc,X_comp]
    change B.comp ((X+1)^(2^j))^(2^i)+1 = X^e
    calc
      _ = (B.comp ((X+1)^(2^j))+1)^(2^i) := by rw [add_pow_char_pow _ _ 2 i,one_pow]
      _ = X^e := by rw [hsubst,←pow_mul,←pow_mul]; simp [e,mul_assoc]
  have hdeg := hG.natDegree_map φ
  rw [hred,natDegree_X_pow] at hdeg
  have hE : G.IsEisensteinAt I := by
    refine hG.isEisensteinAt_of_mem_of_notMem hp.ne_top (fun {a} ha => ?_) ?_
    · have he := congrArg (fun z : (ZMod 2)[X] => z.coeff a) hred
      rw [coeff_map,coeff_X_pow,ite_eq_right (by omega : a≠e)] at he
      exact Ideal.mem_span_singleton.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp he)
    · change G.coeff 0 ∉ (Ideal.span {(2:ℤ)})^2
      rw [hG0,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      decide
  have hepos : 0<e := Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (by omega)) (pow_pos (by decide) _)
  have hIr := hE.irreducible hp hG.isPrimitive (by omega)
  have hIrF : Irreducible F := by
    apply (MulEquiv.irreducible_iff (algEquivAevalXAddC (1:ℤ))).mp
    simpa [G,algEquivAevalXAddC,aeval_def,comp] using hIr
  exact ⟨hE,hIrF,(IsPrimitive.Int.irreducible_iff_irreducible_map_cast hF.isPrimitive).mp hIrF⟩


/-- All dyadic towers above either successor stay irreducible over the
rationals after extracting any number of square roots of the base.
The shifted integral polynomial is Eisenstein at 2. -/
theorem tower (n i j : ℕ) (hn : 2≤n) :
    let F : ℤ[X] := ((K (2^n)).comp (X^(2^j)))^(2^i)+1
    (F.comp (X+1)).IsEisensteinAt (Ideal.span {(2:ℤ)}) ∧
    Irreducible F ∧ Irreducible (F.map (Int.castRingHom ℚ)) := by
  let H := (2:ℕ)^n
  let A := K H
  let φ := Int.castRingHom (ZMod 2)
  let B := A.map φ
  have h4 : 4 ∣ H := pow_dvd_pow 2 hn
  have hH : 4≤H := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
  have hId := K_identity h4
  change A*(X+1)=X^H+X at hId
  have hl : (X : ℤ[X]).natDegree < (X^H : ℤ[X]).natDegree := by simp; omega
  have hlin : (X+1 : ℤ[X]).Monic := by simpa using (monic_X_add_C (1:ℤ))
  have hlin' : (X+1 : (ZMod 2)[X]).Monic := by simpa using (monic_X_add_C (1:ZMod 2))
  have hA : A.Monic := hlin.of_mul_monic_right (hId.symm ▸ (monic_X_pow (R:=ℤ) H).add_of_left (degree_lt_degree hl))
  have hA1 : A.eval 1=1 := by
    have hz := congrArg (eval (1:ℤ)) hId
    simp only [eval_mul,eval_add,eval_pow,eval_X,eval_one,one_pow] at hz
    omega
  have hbase : B+1 = (X+1)^(H-1) := by
    apply mul_right_cancel₀ hlin'.ne_zero
    have hh := congrArg (Polynomial.map φ) hId
    simp only [Polynomial.map_mul,Polynomial.map_add,map_X,Polynomial.map_one,Polynomial.map_pow] at hh
    change B*(X+1) = X^H+X at hh
    rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤H),show (X+1 : (ZMod 2)[X])^H=X^H+1 by
      dsimp [H]; rw [add_pow_char_pow _ _ 2 n,one_pow]]
    rw [add_mul,hh,one_mul]
    linear_combination CharTwo.add_self_eq_zero (X:(ZMod 2)[X])
  exact of_mod_two A (H-1) i j (by omega) hA hA1 hbase

end HaslerDyadicIrreducible
#print axioms HaslerDyadicIrreducible.of_mod_two
#print axioms HaslerDyadicIrreducible.tower