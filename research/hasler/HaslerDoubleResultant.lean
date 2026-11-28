import HaslerAdjacentOmissions

namespace HaslerDoubleResultant
open private order_test from HaslerOrderInterface

/-- Integral Bézout identities for the two successor polynomials at
two consecutive missing layers. The constants also bound multiplicities. -/
theorem constants {B : ℕ} (x z : ZMod B) (hf : 4*x^8+1=0)
    (hk : (z-1)*((x+1)*(x^2+1))+1= -4*x^4) :
    (z+1=0 → (325:ZMod B)=0) ∧ (z^2+1=0 → (66625:ZMod B)=0) := by
  let C := (x+1)*(x^2+1)
  have hx : z*C=C-4*x^4-1 := by dsimp [C];linear_combination hk
  constructor
  · intro hz
    have hlin : 2*C-4*x^4-1=0 := by linear_combination C*hz-hx
    dsimp [C] at hlin
    linear_combination (-24*x^3-80*x^2-78*x+298)*hf+
      (-24*x^7-92*x^6-136*x^5+172*x^4-34*x^3-22*x^2+24*x+27)*hlin
  · intro hz
    have hs : (C-4*x^4-1)^2+C^2=0 := by linear_combination C^2*hz-(z*C+(C-4*x^4-1))*hx
    dsimp [C] at hs
    linear_combination (85088*x^7-1712*x^6-65796*x^5+6744*x^4+15464*x^3+14074*x^2+9448*x+73843)*hf+
      (-21272*x^7-10208*x^6+3368*x^5-9148*x^4-1752*x^3+4822*x^2+4988*x-7218)*hs

/-- For these adjacent omissions the moving index L=2^e+1 misses
both successors for every height. Neither successor needs to be prime. -/
theorem misses_pair {e h t k : ℕ} (he : 4 ≤ e) (he4 : 4 ∣ e) (ht : 0 < t)
    (hdt : 2*e ∣ t) (hk : 1 < k)
    (hc : let I := (2*e)*h+(e-2); let X := 2^(2^I)
      (k-1)*((X+1)*(X^2+1))=2^(2^t)-1) :
    (2^(2*(2^e+1))+1).Coprime ((k+1)*(k^2+1)) := by
  let a := 2^(e-2)
  let L := 2^e+1
  let I := (2*e)*h+(e-2)
  let X := 2^(2^I)
  let D := 2^t
  let U := 2^(2*L)+1
  have ha : 4*a+1=L := by
    change 4*2^(e-2)+1=2^e+1
    rw [show 4=(2:ℕ)^2 by decide,←pow_add,show 2+(e-2)=e by omega]
  have hL2 : (2:ℕ).Coprime L := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hLper : (2:ZMod L)^(2*e)=1 := by
    have hx : (2:ZMod L)^e+1=0 := by
      have hz := (ZMod.natCast_eq_zero_iff (2^e+1) L).mpr (dvd_refl L)
      push_cast at hz; exact hz
    rw [mul_comm 2 e,pow_mul];linear_combination ((2:ZMod L)^e-1)*hx
  have hdl : D ≡ 1 [MOD L] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    change ((2^t:ℕ):ZMod L)=((1:ℕ):ZMod L)
    push_cast
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hLper).trans hdt)
  have hil : 2^I ≡ a [MOD L] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    dsimp only [I,a];push_cast
    rw [pow_add,pow_mul,hLper,one_pow,one_mul]
  have hfa : 4 ∣ a := pow_dvd_pow 2 (by omega : 2 ≤ e-2)
  have hfi : 4 ∣ 2^I := pow_dvd_pow 2 (by dsimp [I];omega : 2 ≤ I)
  have hfd : 4 ∣ D := pow_dvd_pow 2 (by have := Nat.le_of_dvd ht hdt;omega : 2 ≤ t)
  have hIres := (Nat.modEq_and_modEq_iff_modEq_mul (hL2.pow_left 2)).mp
    ⟨(Nat.modEq_zero_iff_dvd.mpr hfi).trans (Nat.modEq_zero_iff_dvd.mpr hfa).symm,hil⟩
  have hDres : D ≡ 3*L+1 [MOD 4*L] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul (hL2.pow_left 2)).mp
    refine ⟨(Nat.modEq_zero_iff_dvd.mpr hfd).trans (Nat.modEq_zero_iff_dvd.mpr (by omega)).symm,?_⟩
    have hback : 3*L+1 ≡ 1 [MOD L] := by
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left L 3)).add_right 1
    exact hdl.trans hback.symm
  have hnat : (k-1)*((X+1)*(X^2+1))+1=2^D := hc ▸ Nat.sub_add_cancel (Nat.one_le_pow D 2 (by decide))
  have hL5 : L ≡ 2 [MOD 5] := by
    obtain ⟨v,hv⟩ := he4
    dsimp [L];rw [hv,pow_mul]
    simpa only [one_pow] using (((by decide : 2^4 ≡ 1 [MOD 5]).pow v).add_right 1)
  have hL3 : L ≡ 2 [MOD 3] := by
    obtain ⟨v,hv⟩ := he4
    dsimp [L];rw [hv,pow_mul]
    simpa only [one_pow] using (((by decide : 2^4 ≡ 1 [MOD 3]).pow v).add_right 1)
  have hpow5 {j : ℕ} (hh : 4 ∣ j) : (2:ZMod 5)^j=1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (by decide : (2:ZMod 5)^4=1)).trans hh)
  have h5cast : (X:ZMod 5)=1 := by change ((2^(2^I):ℕ):ZMod 5)=1;push_cast;exact hpow5 hfi
  have h5k := congrArg (fun v : ℕ ↦ (v:ZMod 5)) hnat
  push_cast [Nat.cast_sub hk.le] at h5k
  rw [h5cast,hpow5 hfd] at h5k
  have h5k' : (k:ZMod 5)=1 := by linear_combination (norm := (ring_nf;reduce_mod_char)) (4:ZMod 5)*h5k
  have hkill {q : ℕ} (hq : q.Prime) (hqU : q ∣ U) :
      ¬q ∣ k+1 ∧ ¬q ∣ k^2+1 := by
    let R := ZMod q
    let x := (2:R)^a
    have hneg : (2:R)^(2*L)= -1 := by
      have hh := (ZMod.natCast_eq_zero_iff _ q).mpr hqU
      dsimp only [U] at hh;push_cast at hh
      linear_combination hh
    have hper : (2:R)^(4*L)=1 := by rw [show 4*L=2*L*2 by ring,pow_mul,hneg];ring
    have hX : (X:R)=x := by change ((2^(2^I):ℕ):R)=x;push_cast;exact pow_eq_pow_of_modEq hIres hper
    have hf : 4*x^8+1=0 := by
      have hh : 2*L=a*8+2 := by omega
      rw [hh,pow_add,pow_mul] at hneg
      dsimp only [x];linear_combination hneg
    have hE : (2:R)^D= -4*x^4 := by
      rw [pow_eq_pow_of_modEq hDres hper,show 3*L+1=2*L+(a*4+2) by omega,pow_add,hneg,pow_add,pow_mul]
      dsimp only [x];ring
    have hkc := congrArg (fun v : ℕ ↦ (v:R)) hnat
    push_cast [Nat.cast_sub hk.le] at hkc;rw [hX,hE] at hkc
    have hh := constants x (k:R) hf hkc
    have hn13 : q ≠ 13 := by
      rintro rfl
      have hred : 2*L ≡ 4 [MOD 12] ∨ 2*L ≡ 10 [MOD 12] := by
        change L%3=2%3 at hL3
        change 2*L%12=4%12 ∨ 2*L%12=10%12
        omega
      rcases hred with hz|hz <;>
        rw [pow_eq_pow_of_modEq hz (by decide : (2:ZMod 13)^12=1)] at hneg <;> revert hneg <;> decide
    have hn41 : q ≠ 41 := by
      rintro rfl
      have hred : 2*L ≡ 4 [MOD 20] ∨ 2*L ≡ 14 [MOD 20] := by
        change L%5=2%5 at hL5
        change 2*L%20=4%20 ∨ 2*L%20=14%20
        omega
      rcases hred with hz|hz <;>
        rw [pow_eq_pow_of_modEq hz (by decide : (2:ZMod 41)^20=1)] at hneg <;> revert hneg <;> decide
    have first {v : ℕ} (hd : q ∣ v) (h : v=325 ∨ v=66625) : q=5 := by
      have hfactors : q ∣ 5^3*13*41 := hd.trans (by rcases h with rfl|rfl <;> decide)
      rcases hq.dvd_mul.mp hfactors with hh|hh
      · rcases hq.dvd_mul.mp hh with hh|hh
        · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow hh)
        · exact (hn13 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hh)).elim
      · exact (hn41 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hh)).elim
    constructor
    · intro hd
      have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hd;push_cast at hz
      have hf' := first ((ZMod.natCast_eq_zero_iff 325 q).mp (by simpa using hh.1 hz)) (Or.inl rfl)
      subst q
      rw [h5k'] at hz
      revert hz;decide
    · intro hd
      have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hd;push_cast at hz
      have hf' := first ((ZMod.natCast_eq_zero_iff 66625 q).mp (by simpa using hh.2 hz)) (Or.inr rfl)
      subst q
      rw [h5k'] at hz
      revert hz;decide
  by_contra hh
  obtain ⟨q,hq,hqU,hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  exact (hq.dvd_mul.mp hqk).elim (hkill hq hqU).1 (hkill hq hqU).2

end HaslerDoubleResultant
#print axioms HaslerDoubleResultant.constants
#print axioms HaslerDoubleResultant.misses_pair
