import HaslerCofactorResidues

namespace HaslerComplementAllIndices
open private order_test from HaslerOrderInterface

/-- Exact intersection of a Fermat-type factor with the tested Mersenne
number, with all prime multiplicities and for every odd index L. -/
theorem common_part (L h : ℕ) (hL : Odd L) :
    (2^(2*L)+1).gcd (2^(4*h)-1)=2^(2*L.gcd h)+1 := by
  let g := L.gcd h
  let G := (2^(2*L)+1).gcd (2^(4*h)-1)
  obtain ⟨r,hr⟩ := Nat.gcd_dvd_left L h
  have hr' : L=g*r := hr
  have hor := (Nat.odd_mul.mp (hr' ▸ hL)).2
  have hsplit : 2*L=2*g*r := by rw [hr',mul_assoc]
  have lower : 2^(2*g)+1 ∣ 2^(2*L)+1 := by
    rw [hsplit,pow_mul 2 (2*g) r]
    simpa only [one_pow] using hor.nat_add_dvd_pow_add_pow (2^(2*g)) 1
  have minus (n a : ℕ) (hn : n ∣ 2^(2*a)+1) : (2:ZMod n)^(2*a)= -1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hn
    push_cast at hh;linear_combination hh
  have period (n a : ℕ) (hn : n ∣ 2^(2*a)+1) : orderOf (2 : ZMod n) ∣ 4*a := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4*a=2*a*2 by ring,pow_mul,minus n a hn];ring
  have hg4 := period G L (Nat.gcd_dvd_left _ _)
  have hk4 := (order_test G _).mpr (Nat.gcd_dvd_right _ _)
  have hgc := Nat.dvd_gcd hg4 hk4
  rw [Nat.gcd_mul_left] at hgc
  let z := (2:ZMod G)^(2*g)
  have hz : z^2=1 := by
    rw [show z^2=(2:ZMod G)^(4*g) by dsimp [z];rw [←pow_mul];congr 1;ring]
    exact orderOf_dvd_iff_pow_eq_one.mp hgc
  have hneg := minus G L (Nat.gcd_dvd_left _ _)
  rw [hsplit,pow_mul] at hneg
  change z^r= -1 at hneg
  obtain ⟨v,hv⟩ := hor
  rw [hv,pow_succ,pow_mul,hz,one_pow,one_mul] at hneg
  apply Nat.dvd_antisymm
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    change z+1=0
    rw [hneg];ring
  · apply Nat.dvd_gcd lower
    exact (order_test _ _).mp ((period _ g (dvd_refl _)).trans (mul_dvd_mul_left 4 (Nat.gcd_dvd_right L h)))

/-- Every odd divisor of D-1 supplies simultaneous local tests at all
prime powers away from five, with no restriction modulo eight. -/
theorem cofactor_tests {B k C D L : ℕ} (hk : 1 < k) (hD : 0 < D) (he : Even D)
    (hLD : L ∣ D-1) (hB : B ∣ 2^(2*L)+1) (h5 : B.Coprime 5)
    (hc : 2^D-1=(k-1)*C) :
    let E := (2:ZMod B)^D
    (B ∣ k+1 ↔ 2*(C:ZMod B)+E=1) ∧
    (B ∣ k^2+1 ↔ (4*(C:ZMod B)+E-6)*(4*(C:ZMod B)+3*E+2)=0) := by
  let E := (2:ZMod B)^D
  have hodd : Odd (D-1) := Nat.Even.sub_odd hD he odd_one
  obtain ⟨r,hr⟩ := hLD
  have hor := (Nat.odd_mul.mp (hr ▸ hodd)).2
  have hLpos := (Nat.odd_mul.mp (hr ▸ hodd)).1.pos
  have hneg : (2:ZMod B)^(2*L)= -1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hB
    push_cast at hh; linear_combination hh
  have hQ : E^2+4=0 := by
    have hidx : D*2=2*L*r+2 := by have := Nat.sub_add_cancel hD; nlinarith only [this,hr]
    dsimp only [E]; rw [←pow_mul,hidx,pow_add,pow_mul,hneg,hor.neg_one_pow];ring
  have htwo : IsUnit (2:ZMod B) := by
    have hpar := dvd_pow_self 2 (by omega : 2*L ≠ 0)
    have hh : ¬2 ∣ B := fun h ↦ (show ¬2 ∣ 2^(2*L)+1 by omega) (h.trans hB)
    simpa using (ZMod.isUnit_iff_coprime 2 B).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr hh)
  have hunit5 : IsUnit (5:ZMod B) := by simpa using (ZMod.isUnit_iff_coprime 5 B).mpr h5.symm
  have hnat : (k-1)*C+1=2^D := hc ▸ Nat.sub_add_cancel (Nat.one_le_pow D 2 (by decide))
  have hkc := congrArg (fun v : ℕ ↦ (v:ZMod B)) hnat
  push_cast [Nat.cast_sub hk.le] at hkc
  change ((k:ZMod B)-1)*C+1=E at hkc
  have hcu : IsUnit (C:ZMod B) := by
    apply isUnit_of_mul_isUnit_right (x:=((k:ZMod B)-1)*(-E-1))
    rwa [show ((k:ZMod B)-1)*(-E-1)*C=5 by linear_combination (-E-1)*hkc-hQ]
  have hx : (k:ZMod B)*C=C+E-1 := by linear_combination hkc
  have hlin : ((k:ZMod B)+1)*C=2*C+E-1 := by linear_combination hx
  have hquad : 8*(((k:ZMod B)^2+1)*(C:ZMod B)^2)=(4*C+E-6)*(4*C+3*E+2) := by
    linear_combination 8*((k:ZMod B)*C+(C+E-1))*hx+5*hQ
  have h8 : IsUnit (8:ZMod B) := by convert htwo.pow 3 using 1; norm_num
  constructor
  · rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,←hcu.mul_left_eq_zero,hlin,sub_eq_zero]
  · rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,
      ←(hcu.pow 2).mul_left_eq_zero,←h8.mul_right_eq_zero,hquad]

/-- On the maximal predecessor branch with prime odd part, a candidate
passing Hasler has exactly five in common with this entire moving modulus. -/
theorem prime_part {k p t : ℕ} (ht : 2 ≤ t) (hp : p.Prime) (hk : k=2^t*p)
    (hd : orderOf (2:ZMod (k-1))=2^t) (h : k^4-1 ∣ 2^k-1) :
    let U := 2^(2*(2^t-1))+1
    U.gcd (2^k-1)=5 ∧ ∀ n : ℕ, n ∣ k^4-1 → U.gcd n ∣ 5 := by
  let D := 2^t
  have hD : 1 < D := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : t ≠ 0)
  have hk1 : 1 < k := hk ▸ hD.trans_le (Nat.le_mul_of_pos_right _ hp.pos)
  have hb := HaslerPartial.prime_power_order_sub_one_bound hk1 h Nat.prime_two (e:=t) (hd ▸ dvd_refl _)
  rw [two_mul,pow_add,hk] at hb
  have hDp : D ≤ p := Nat.le_of_mul_le_mul_left hb hD.le
  have hcp : (D-1).Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have hcd : (D-1).Coprime D := by
    conv_rhs => rw [←Nat.sub_add_cancel hD.le]
    simp
  have hck : (D-1).Coprime k := hk ▸ hcd.mul_right hcp
  have h4 : 4 ∣ k := (pow_dvd_pow 2 ht).trans (hk ▸ dvd_mul_right _ _)
  obtain ⟨v,hv⟩ := h4
  have hcv := hck.of_dvd_right (hv ▸ dvd_mul_left v 4)
  have hodd : Odd (D-1) := Nat.Even.sub_odd hD.le
    (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : t ≠ 0))) odd_one
  have hg : (2^(2*(D-1))+1).gcd (2^k-1)=5 := by
    rw [hv,common_part _ _ hodd,hcv.gcd_eq_one]
    decide
  refine ⟨hg,fun n hn ↦ ?_⟩
  exact hg ▸ Nat.dvd_gcd (Nat.gcd_dvd_left _ n) ((Nat.gcd_dvd_right _ n).trans (hn.trans h))

end HaslerComplementAllIndices
#print axioms HaslerComplementAllIndices.common_part
#print axioms HaslerComplementAllIndices.cofactor_tests
#print axioms HaslerComplementAllIndices.prime_part
