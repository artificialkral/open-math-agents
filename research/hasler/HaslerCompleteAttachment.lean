import HaslerFiniteTests

namespace HaslerCompleteAttachment
open private order_test from HaslerOrderInterface

private theorem strip {a b c : ℕ} (hc : a.Coprime c) : a.gcd (b*c)=a.gcd b := by
  apply Nat.dvd_antisymm
  · have hga := Nat.gcd_dvd_left a (b*c)
    exact Nat.dvd_gcd hga ((hc.of_dvd_left hga).dvd_of_dvd_mul_right (Nat.gcd_dvd_right ..))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right a b).trans (dvd_mul_right b c))

/-- Exact contribution of all primes and prime powers of Y²-1 to both successors
when the full last factor Y+1 occurs in k-1. -/
theorem gcds {A Y k : ℕ} (hY : 1<Y) (he : 2∣Y) (hk : k=A*(Y+1)+1) :
    (k+1).gcd (Y^2-1)=(A+1).gcd (Y-1) ∧
    (k^2+1).gcd (Y^2-1)=(2*A^2+2*A+1).gcd (Y-1) := by
  have hsub := Nat.sub_add_cancel hY.le
  have hf : Y^2-1=(Y-1)*(Y+1) := by
    apply Nat.sub_eq_of_eq_add; generalize Y-1=z at hsub ⊢; rw [←hsub]; ring
  have hout : k≡1 [MOD Y+1] := by rw [hk]; simp [Nat.ModEq,Nat.add_mod]
  have hin : Y≡1 [MOD Y-1] := ((Nat.modEq_iff_dvd' hY.le).mpr (dvd_refl _)).symm
  have hlow : k≡A*2+1 [MOD Y-1] := hk ▸ ((hin.add_right 1).mul_left A).add_right 1
  have hcop₁ : (2:ℕ).Coprime (Y-1) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop₂ : (2:ℕ).Coprime (Y+1) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have aux {n c : ℕ} (hup : n≡2 [MOD Y+1]) (hlo : n≡c*2 [MOD Y-1]) :
      n.gcd (Y^2-1)=c.gcd (Y-1) := by
    have hn : n.Coprime (Y+1) := hup.gcd_eq.trans hcop₂.gcd_eq_one
    rw [hf,strip hn,hlo.gcd_eq,Nat.gcd_comm (c*2) (Y-1),strip hcop₁.symm,Nat.gcd_comm]
  constructor
  · apply aux (hout.add_right 1)
    exact (show A*2+1+1=(A+1)*2 by ring) ▸ hlow.add_right 1
  · apply aux (by simpa using (hout.pow 2).add_right 1)
    exact (show (A*2+1)^2+1=(2*A^2+2*A+1)*2 by ring) ▸ (hlow.pow 2).add_right 1

/-- Even when every prime of k+1 has order outside the predecessor period,
no fixed congruence modulus distinguishes all such nonpowers from true solutions. -/
theorem outside_everywhere (M H : ℕ) (hM : 0<M) :
    ∃ i j k : ℕ, H<k ∧ 2≤ i ∧ i<j ∧
      orderOf (2:ZMod (k-1))=2^(j+1) ∧ 2^(j+1)∣k ∧ (¬∃ a : ℕ, k=2^a) ∧
      k≡2^(2^(i+1)) [MOD M] ∧ j+1≡ i+1 [MOD M] ∧
      (2^(2^(i+1)))^4-1∣2^(2^(2^(i+1)))-1 ∧
      (k+1).Coprime (2^(2^(j+1))-1) ∧
      ∀ q : ℕ, q.Prime → q∣k+1 → ¬orderOf (2:ZMod q)∣2^(j+1) := by
  obtain ⟨i,j,k,hi,hij,hH,hform,hord,hdiv,hn,hcon,hindices,_,hsol⟩ :=
    HaslerFiniteTests.indistinguishable M H hM
  let x := (2:ℕ)^(2^i)
  let y := (2:ℕ)^(2^j)
  have hy : 1<y := one_lt_pow₀ (by decide : 1<(2:ℕ)) (pow_ne_zero _ (by decide))
  have he : 2∣y := dvd_pow_self 2 (pow_ne_zero _ (by decide))
  have hco : (2:ℕ).Coprime (y-1) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hx : 1≤x := Nat.one_le_pow _ _ (by decide)
  have heq : (2:ℕ)^(2^(j+1))=y^2 := by simp only [y,pow_succ 2 j,pow_mul]
  have hh := (gcds (A:=x-1) hy he hform).1
  rw [Nat.sub_add_cancel hx] at hh
  have hc : (k+1).Coprime (2^(2^(j+1))-1) := by
    rw [heq]; exact hh.trans (hco.pow_left (2^i)).gcd_eq_one
  refine ⟨i,j,k,hH,hi,hij,hord,hdiv,hn,hcon,hindices,hsol,hc,?_⟩
  intro q hq hd ho
  exact hq.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd ((order_test q _).mp ho))

end HaslerCompleteAttachment
#print axioms HaslerCompleteAttachment.gcds
#print axioms HaslerCompleteAttachment.outside_everywhere
