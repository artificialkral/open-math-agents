import HaslerOrderInterface
import Mathlib.NumberTheory.PellMatiyasevic
import Batteries.Tactic.OpenPrivate

namespace HaslerInternalPell
open private order_test from HaslerOrderInterface

/-- The odd Pell coordinates are a times odd integers: their exact
residue modulo 2a follows from the two-step recurrence. The even-index
coordinates are odd irrespective of the parity of a. -/
private theorem residues {a : ℕ} (ha : 1<a) (j : ℕ) :
    Odd (Pell.xn ha (2*j)) ∧ Pell.xn ha (2*j+1) ≡ a [MOD 2*a] := by
  induction j with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,Pell.xn_zero,Pell.xn_one]
    exact ⟨odd_one,Nat.ModEq.rfl⟩
  | succ j ih =>
    have h1 := Pell.xn_succ_succ ha (2*j)
    have h2 := Pell.xn_succ_succ ha (2*j+1)
    rw [show 2*(j+1)=2*j+2 by ring,show 2*j+2+1=2*j+1+2 by omega]
    constructor
    · obtain ⟨c,hc⟩ := ih.1
      rw [mul_assoc] at h1
      exact Nat.odd_iff.mpr (by omega)
    · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      have h := congrArg (fun v : ℕ => (v : ZMod (2*a))) h2
      push_cast at h
      have hA : (2 : ZMod (2*a))*a=0 := by
        have h := ZMod.natCast_self (2*a)
        push_cast at h; exact h
      rw [hA,zero_mul,(ZMod.natCast_eq_natCast_iff _ _ _).mpr ih.2] at h
      linear_combination h-hA

/-- A base-two Mersenne number of even exponent can be a square times
a²-1 only in the tautological case. No primality, order, or dyadic
condition on the half-exponent b is required. -/
theorem square_quotient {a b c : ℕ} (ha : 1<a) (hb : 0<b)
    (hf : 2^(2*b)-1=(a^2-1)*c^2) : 2^b=a ∧ c=1 := by
  have hp : (2^b)*(2^b)-(a*a-1)*c*c=1 := by
    rw [mul_comm 2 b,pow_mul] at hf
    have h := Nat.sub_add_cancel (Nat.one_le_pow 2 (2^b) (Nat.one_le_pow b 2 (by decide)))
    rw [pow_two,pow_two,pow_two] at hf
    rw [pow_two] at h
    rw [mul_assoc (a*a-1),←hf]
    omega
  obtain ⟨n,hn,_⟩ := Pell.eq_pell ha hp
  obtain ⟨j,hj⟩ : Odd n := by
    rcases Nat.even_or_odd n with he|ho
    · obtain ⟨t,ht⟩ := he
      have h := (residues ha t).1
      rw [show 2*t=n by omega,←hn] at h
      exact (h.not_two_dvd_nat (dvd_pow_self 2 hb.ne')).elim
    · exact ho
  have hr := (residues ha j).2
  rw [show 2*j+1=n by omega,←hn] at hr
  have had : a ∣ 2^b := (hr.dvd_iff (dvd_mul_left a 2)).mpr (dvd_refl a)
  obtain ⟨i,hib,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp had
  have he : i=b := by
    by_contra hh
    have hd : 2*a ∣ 2^b := by
      rw [hi,←pow_succ']; exact pow_dvd_pow 2 (by omega)
    have hda := (hr.dvd_iff (dvd_refl (2*a))).mp hd
    have := Nat.le_of_dvd ha.le hda
    omega
  have hbA : 2^b=a := (he ▸ hi).symm
  rw [mul_comm 2 b,pow_mul,hbA] at hf
  have hapos : 0<a^2-1 := Nat.sub_pos_of_lt (one_lt_pow₀ ha (by decide : (2:ℕ)≠0))
  have hcs := Nat.eq_of_mul_eq_mul_left hapos (show (a^2-1)*1=(a^2-1)*c^2 by simpa using hf)
  exact ⟨hbA,(Nat.pow_eq_one.mp hcs.symm).resolve_right (by decide)⟩

/-- For every m>0, the cofactor after k^(2m)-1 in the exact even
predecessor Mersenne number cannot be square. This simultaneously covers
the cofactors after k²-1 and k⁴-1. -/
theorem no_square_cofactor {k b m c : ℕ} (hk : 1<k) (hb : 0<b) (hm : 0<m)
    (hd : orderOf (2 : ZMod (k-1))=2*b) :
    2^(2*b)-1 ≠ (k^(2*m)-1)*c^2 := by
  intro hf
  rw [mul_comm 2 m,pow_mul k m 2] at hf
  have hp := (square_quotient (one_lt_pow₀ hk hm.ne') hb hf).1
  have hp' : k-1 ∣ 2^b-1 := hp ▸ Nat.sub_one_dvd_pow_sub_one k m
  have hdv := (order_test _ _).mpr hp'
  rw [hd] at hdv
  have := Nat.le_of_dvd hb hdv
  omega

/-- In an internal candidate the three factors k²-1, k²+1 and
the residual cofactor are independent modulo squares: all seven
nonempty subset products are nonsquares. -/
theorem independent {k b T : ℕ} (hk : 1<k) (hb : 0<b) (hk2 : 2∣k)
    (hd : orderOf (2 : ZMod (k-1))=2*b) (hf : 2^(2*b)-1=(k^4-1)*T) :
    let A := k^2-1
    let B := k^2+1
    ∀ s ∈ ({A,B,T,A*B,A*T,B*T,A*B*T} : Finset ℕ), ¬IsSquare s := by
  intro A B
  have hsub : k^2-1+1=k^2 := Nat.sub_add_cancel (Nat.one_le_pow 2 k hk.le)
  have hAB : A*B=k^4-1 := by
    apply Nat.eq_sub_of_add_eq
    dsimp [A,B]
    rw [show k^4=(k^2)^2 by ring]
    generalize k^2-1=z at hsub ⊢; rw [←hsub]; ring
  have h4k : 4 ∣ k^2 := by simpa using pow_dvd_pow_of_dvd hk2 2
  have h4X : 4 ∣ 2^(2*b) := pow_dvd_pow 2 (by omega : 2≤2*b)
  have hX1 := Nat.sub_add_cancel (Nat.one_le_pow (2*b) 2 (by decide))
  have hA4 : A%4=3 := by dsimp [A]; omega
  have hB4 : B%4=1 := by dsimp [B]; omega
  have hM4 : (2^(2*b)-1)%4=3 := by omega
  have hT4 : T%4=1 := by
    rw [hf,←hAB,Nat.mul_mod,Nat.mul_mod A B,hA4,hB4] at hM4
    omega
  have hbad {s : ℕ} (hs : s%4=3) : ¬IsSquare s := by
    rintro ⟨y,rfl⟩
    rw [Nat.mul_mod] at hs
    have hy := Nat.mod_lt y (by decide : 0<4)
    interval_cases y%4 <;> contradiction
  have hnB : ¬IsSquare B := by
    rintro ⟨y,hy⟩
    change k^2+1=y*y at hy
    by_cases hle : y≤k
    · have hh := Nat.pow_le_pow_left hle 2; nlinarith only [hy,hh]
    · have hh := Nat.pow_le_pow_left (show k+1≤y by omega) 2; nlinarith only [hy,hh,hk]
  have hnT : ¬IsSquare T := by
    rintro ⟨y,hy⟩
    apply no_square_cofactor hk hb (by decide : 0<2) hd (c:=y)
    simpa only [show 2*2=4 by decide,pow_two y,hy] using hf
  have hnBT : ¬IsSquare (B*T) := by
    rintro ⟨y,hy⟩
    apply no_square_cofactor hk hb (by decide : 0<1) hd (c:=y)
    rw [←hAB,mul_assoc] at hf
    change 2^(2*b)-1=A*y^2
    simpa only [hy,pow_two y] using hf
  intro s hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hbad hA4
  · exact hnB
  · exact hnT
  · exact hbad (by rw [Nat.mul_mod,hA4,hB4])
  · exact hbad (by rw [Nat.mul_mod,hA4,hT4])
  · exact hnBT
  · exact hbad (by rw [Nat.mul_mod,Nat.mul_mod A B,hA4,hB4,hT4])

end HaslerInternalPell
#print axioms HaslerInternalPell.square_quotient
#print axioms HaslerInternalPell.no_square_cofactor
#print axioms HaslerInternalPell.independent