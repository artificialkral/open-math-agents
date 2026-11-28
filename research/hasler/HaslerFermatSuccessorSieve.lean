import HaslerSixCofactor
import HaslerOrderInterface

namespace HaslerFermatSuccessorSieve

open private subproducts mem_subproducts from HaslerSixCofactor
open private order_test from HaslerOrderInterface

private abbrev Row := ℕ × ℕ

private def bit (j : ℕ) (r : Row) : Bool := (r.1 % 1048573).testBit j

/-- Equal keys always take the same branch. The hash affects only the cost of the test. -/
private def join (P : Row → Row → Bool) : ℕ → List Row → List Row → Bool
  | 0, xs, ys => xs.all fun x => ys.all (P x)
  | _+1, [], _ => true
  | _+1, _, [] => true
  | j+1, x::xs, y::ys =>
    join P j ((x::xs).filter (bit j)) ((y::ys).filter (bit j)) &&
    join P j ((x::xs).filter (fun r => !bit j r)) ((y::ys).filter (fun r => !bit j r))

private theorem join_sound {P : Row → Row → Bool} {i : ℕ} {xs ys : List Row} {x y : Row}
    (h : join P i xs ys=true) (hx : x∈xs) (hy : y∈ys) (he : x.1=y.1) : P x y=true := by
  induction i generalizing xs ys with
  | zero => exact List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy
  | succ j ih =>
    cases xs with
    | nil => simp at hx
    | cons u us =>
      cases ys with
      | nil => simp at hy
      | cons v vs =>
        simp only [join,Bool.and_eq_true] at h
        have hb : bit j x=bit j y := by simp only [bit,he]
        cases hh : bit j x with
        | true => exact ih h.1 (List.mem_filter.mpr ⟨hx,hh⟩) (List.mem_filter.mpr ⟨hy,hb ▸ hh⟩)
        | false =>
          exact ih h.2 (List.mem_filter.mpr ⟨hx,by simp [hh]⟩)
            (List.mem_filter.mpr ⟨hy,by simp [←hb,hh]⟩)

def table (L R : List ℕ) (m c F depth : ℕ) : Bool :=
  let v := R.prod
  let X := (subproducts L).map fun x => ((v*x)%m,x)
  let Y := (subproducts R).map fun z => ((c*z)%m,z)
  join (fun x y => x.1 != y.1 || (x.2*(v/y.2)-2).gcd F == 1) depth X Y

/-- A meet-in-the-middle certificate for every divisor of a squarefree product.
No assumption about the factorization of F enters its verification. -/
theorem table_sound {L R : List ℕ} {m c F depth n : ℕ}
    (hL : ∀ q∈L, Nat.Prime q) (hR : ∀ q∈R, Nat.Prime q)
    (h : table L R m c F depth=true) (hn : n∣L.prod*R.prod)
    (hm : n≡c [MOD m]) : (n-2).Coprime F := by
  obtain ⟨x,y,hx,hy,hxy⟩ := dvd_mul.mp hn
  obtain ⟨z,hz⟩ := hy
  have hzpos : 0<z := by
    by_contra! hle
    have hzero : R.prod=0 := by rw [hz,show z=0 by omega,mul_zero]
    exact (hR 0 (List.prod_eq_zero_iff.mp hzero)).ne_zero rfl
  have h1 := mem_subproducts L hL hx
  have h2 := mem_subproducts R hR (show z∣R.prod from hz ▸ dvd_mul_left _ _)
  have hr : (R.prod*x)%m=(c*z)%m := by
    have he : R.prod*x=n*z := by rw [hxy,hz]; ring
    rw [he]; exact hm.mul_right z
  have r := join_sound (P:=fun a b : Row => a.1 != b.1 || (a.2*(R.prod/b.2)-2).gcd F == 1) h
    (List.mem_map.mpr ⟨x,h1,rfl⟩) (List.mem_map.mpr ⟨z,h2,rfl⟩) hr
  change (((R.prod*x)%m != (c*z)%m) || (x*(R.prod/z)-2).gcd F == 1)=true at r
  rw [hr] at r
  change (n-2).gcd F=1
  simpa only [bne_self_eq_false,Bool.false_or,beq_iff_eq,hz,Nat.mul_div_cancel _ hzpos,←hxy] using r

/-- Transfer all powers of a listed prime to any fixed Mersenne number containing that
prime. This uses coprimality of the exponent and the modulus. -/
theorem support_saturation {k n T K : ℕ} (hk : 0<k) (hn : n.Coprime k)
    (ha : n∣2^k-1) (hK : K∣2^T-1) (hsep : K.Coprime ((2^T-1)/K))
    (hs : ∀ q : ℕ, q.Prime → q∣n → q∣K) : n∣K := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q j hq hj
  rcases Nat.eq_zero_or_pos j with rfl|hjpos
  · simp
  have hqn := (dvd_pow_self q hjpos.ne').trans hj
  have hqk : ¬q∣k := fun h => hq.not_dvd_one (hn.gcd_eq_one ▸ Nat.dvd_gcd hqn h)
  have hqK := hs q hq hqn
  have hsT := (order_test q T).mpr (hqK.trans hK)
  have hpower := HaslerPartial.prime_power_dvd_mersenne_order hk hq hjpos hqk (hj.trans ha)
  have hdiv := hpower.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hsT)
  have hcop := (Nat.Coprime.of_dvd_left hqK hsep).pow_left j
  apply hcop.dvd_of_dvd_mul_right
  rwa [Nat.mul_div_cancel' hK]

end HaslerFermatSuccessorSieve
#print axioms HaslerFermatSuccessorSieve.table_sound
#print axioms HaslerFermatSuccessorSieve.support_saturation
