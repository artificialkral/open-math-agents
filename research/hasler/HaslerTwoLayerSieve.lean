import HaslerFiniteSieveLimit

namespace HaslerTwoLayerSieve
open private generic from HaslerFiniteSieveLimit
open private order_test from HaslerOrderInterface

/-- Opposite signs at odd-related powers cannot occur in an odd residue
field. This handles entire composite exceptional values in one step. -/
private theorem incompatible {q a b m : ℕ} (hq : q.Prime) (hq2 : q≠2) (hm : Odd m)
    (hp : (2 : ZMod q)^(a*m)=1) (hn : (2 : ZMod q)^(a*b)=-1) : False := by
  have hh : ((2 : ZMod q)^(a*m))^b=((2 : ZMod q)^(a*b))^m := by
    rw [←pow_mul,←pow_mul]; congr 1; ring
  rw [hp,one_pow,hn,hm.neg_one_pow] at hh
  have hq' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by push_cast; linear_combination hh)
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq')

private theorem minus_of_dvd {q s : ℕ} (h : q ∣ 2^s+1) : (2 : ZMod q)^s=-1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz; exact eq_neg_of_add_eq_zero_left hz

set_option exponentiation.threshold 4096 in
/-- In the specified residual class, any fixed finite collection of
local tests whose orders have two-adic valuation at most two misses
arbitrarily large non-dyadic candidates. Neither successor even contains
a prime from the test set. M can contain arbitrary odd prime powers. -/
theorem escapes (M B : ℕ) (hM : Odd M) :
    ∃ u k : ℕ, B<u ∧ u ≡ 1 [MOD 24] ∧ (¬ ∃ a : ℕ, k=2^a) ∧
      (k-1)*(2^(2^u)+1)=2^(2^(u+2))-1 ∧
      orderOf (2 : ZMod (k-1))=2^(u+2) ∧ 2^(u+2) ∣ k ∧
      ((k+1)*(k^2+1)).Coprime (2^(4*M)-1) := by
  let u := 1+24*(M.totient*(B+1))
  have hφ := Nat.totient_pos.mpr hM.pos
  have hL := Nat.le_mul_of_pos_left (B+1) hφ
  have huB : B<u := by dsimp [u]; omega
  have hu : 2≤u := by dsimp [u]; omega
  have h24 : u ≡ 1 [MOD 24] := by
    apply Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 24 (M.totient*(B+1))) |>.add_left 1
  have h2M := Nat.prime_two.coprime_iff_not_dvd.mpr hM.not_two_dvd_nat
  have hvM : 2^u ≡ 2 [MOD M] := by
    rw [show u=M.totient*(24*(B+1))+1 by dsimp [u]; ring,pow_succ,pow_mul]
    simpa only [one_pow,one_mul] using ((Nat.ModEq.pow_totient h2M).pow (24*(B+1))).mul_right 2
  have hbound (a : ℕ) (ha : 2≤a) : a+2≤2^a := by
    induction a,ha using Nat.le_induction with
    | base => decide
    | succ a ha ih => rw [pow_succ]; omega
  obtain ⟨k,hxk,hk,hnp,hmod,hfac,hord,hdk⟩ := generic (M:=1) (r:=0) (by decide) hu
    (by simpa using hbound u hu) (by simp only [Nat.ModEq,Nat.mod_one])
  let v := (2:ℕ)^u
  let x := (2:ℕ)^v
  change (k-1)*(x+1)=2^(2^(u+2))-1 at hfac
  refine ⟨u,k,huB,h24,hnp,hfac,hord,hdk,?_⟩
  have hK : k+x^2=x^3+x := by
    have he : (2:ℕ)^(2^(u+2))=x^4 := by dsimp [x,v]; rw [pow_add 2 u 2,pow_mul]; rfl
    rw [he] at hfac
    have hp1 := Nat.sub_add_cancel hk.le
    have hp2 := Nat.sub_add_cancel (Nat.one_le_pow 4 x (Nat.one_le_pow v 2 (by decide)))
    have hp : (k+x^2)*(x+1)=(x^3+x)*(x+1) := by nlinarith
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos x) hp
  by_contra hh
  obtain ⟨q,hq,hqN,hqM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  let : Fact q.Prime := ⟨hq⟩
  have hp := orderOf_dvd_iff_pow_eq_one.mp ((order_test q _).mpr hqM)
  have hq2 : q ≠ 2 := by
    rintro rfl
    have he := dvd_pow_self 2 (by have := hM.pos; omega : 4*M≠0)
    have hp0 := Nat.one_le_pow (4*M) 2 (by decide)
    omega
  have hkv := congrArg (fun a : ℕ => (a : ZMod q)) hK
  push_cast at hkv
  have hsucc := (ZMod.natCast_eq_zero_iff _ _).mpr hqN
  push_cast at hsucc
  have h4 : 4 ∣ v := pow_dvd_pow 2 hu
  have hA2 : ((2 : ZMod q)^(2*M))^2=1 := by
    rw [←pow_mul,show 2*M*2=4*M by ring]; exact hp
  rcases sq_eq_one_iff.mp hA2 with hpos|hneg
  · have hc : v ≡ 2 [MOD 2*M] := (Nat.modEq_and_modEq_iff_modEq_mul h2M).mp
      ⟨(Nat.modEq_zero_iff_dvd.mpr ((by decide : 2∣4).trans h4)).trans (by decide),hvM⟩
    have hxq : (x : ZMod q)=4 := by
      dsimp [x]; push_cast; rw [pow_eq_pow_of_modEq hc hpos]; ring
    rw [hxq] at hkv
    have hkq : (k:ZMod q)=52 := by linear_combination hkv
    rw [hkq] at hsucc
    have hdiv : q ∣ 143365 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; linear_combination hsucc)
    exact incompatible hq hq2 hM hpos
      (minus_of_dvd (hdiv.trans (by decide : 143365 ∣ 2^(2*1755)+1)))
  · have hm4 : 2+2*M ≡ 0 [MOD 4] := by
      obtain ⟨c,hc⟩ := hM
      exact Nat.modEq_zero_iff_dvd.mpr ⟨c+1,by omega⟩
    have hv4M : v ≡ 2+2*M [MOD 4*M] := (Nat.modEq_and_modEq_iff_modEq_mul (h2M.pow_left 2)).mp
      ⟨(Nat.modEq_zero_iff_dvd.mpr h4).trans hm4.symm,
        hvM.trans (by simpa only [add_zero] using ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left M 2)).add_left 2).symm)⟩
    have hxq : (x : ZMod q)=-4 := by
      dsimp [x]; push_cast; rw [pow_eq_pow_of_modEq hv4M hp,pow_add,hneg]; ring
    rw [hxq] at hkv
    have hkq : (k:ZMod q)=-84 := by linear_combination hkv
    rw [hkq] at hsucc
    have hdiv : q ∣ 83*7057 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; linear_combination -hsucc)
    rcases hq.dvd_mul.mp hdiv with h83|h7057
    · have hh := orderOf_dvd_iff_pow_eq_one.mp ((order_test q 82).mpr (h83.trans (by decide : 83 ∣ 2^82-1)))
      exact incompatible hq hq2 (by decide : Odd 41) hh hneg
    · exact incompatible hq hq2 hM hp (minus_of_dvd (h7057.trans (by decide : 7057 ∣ 2^(4*49)+1)))

end HaslerTwoLayerSieve
#print axioms HaslerTwoLayerSieve.escapes