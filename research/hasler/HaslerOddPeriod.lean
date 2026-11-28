import HaslerConjugateFactor
import HaslerFermatOrderLayer
import HaslerFermatBoundary
import HaslerFiniteSieveLimit

namespace HaslerOddPeriod

open private order_test from HaslerOrderInterface
open private fermat_order from HaslerFermatBoundary

/-- An odd common index of 2v+3 and D+1 forces a whole period into
the quadratic successor. The modulus may be composite. -/
theorem complement_witness {k C D v L : ℕ} (hk : 1 < k) (hD4 : 4 ∣ D) (hv4 : 4 ∣ v)
    (hl : 5 ≤ L) (hLv : L ∣ 2*v+3) (hLD : L ∣ D+1)
    (hC : 2^D-1 = (k-1)*C) (hres : C ≡ 2^v+1 [MOD 2^(2*L)+1]) :
    ∃ Q : ℕ, Q ∣ 2^(2*L)+1 ∧ Q ∣ k^2+1 ∧ orderOf (2 : ZMod Q)=4*L := by
  obtain ⟨r,hr⟩ := hLv
  have hodd : Odd (L*r) := hr ▸ (show Odd (2*v+3) from ⟨v+1,by omega⟩)
  obtain ⟨hb,hj⟩ := Nat.odd_mul.mp hodd
  obtain ⟨b,hb⟩ := hb
  obtain ⟨j,hj⟩ := hj
  have hA : 2*v+3 = L*(2*j+1) := hr.trans (congrArg (L*·) hj)
  have hvj : b+1+L*j = v+2 := by
    rw [mul_add,mul_one,show L*(2*j)=2*(L*j) by ring] at hA
    omega
  obtain ⟨Q,hQN,hord,hQB⟩ := HaslerConjugateFactor.inherited (j := j) (by omega : 2 ≤ b) hb
  rw [←hA,hvj] at hQB
  let X := (2 : ZMod Q)^v
  let E := (2 : ZMod Q)^D
  have hper : (2 : ZMod Q)^(4*L) = 1 := hord ▸ pow_orderOf_eq_one _
  have hneg : (2 : ZMod Q)^(2*L) = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr hQN
    push_cast at z; linear_combination z
  have h4L : (4:ℕ).Coprime L :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ L)).pow_left 2
  have hind : D+1+2*L ≡ 2*v+3 [MOD 4*L] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul h4L).mp
    refine ⟨show (D+1+2*L)%4 = (2*v+3)%4 by omega,?_⟩
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_add hLD (dvd_mul_left L 2))).trans
      (Nat.modEq_zero_iff_dvd.mpr (hr ▸ dvd_mul_right L r)).symm
  have hpow := pow_eq_pow_of_modEq hind hper
  rw [pow_add _ (D+1),pow_succ,hneg] at hpow
  change E*2*(-1) = (2:ZMod Q)^(2*v+3) at hpow
  have hB := (ZMod.natCast_eq_zero_iff _ _).mpr hQB
  push_cast at hB
  rw [pow_add _ v] at hB
  change (2 : ZMod Q)^(2*v+3) + X*2^2+1 = 0 at hB
  have hlink : 2*E = 4*X+1 := by linear_combination -hpow-hB
  have hpoly : 8*X^2+4*X+1 = 0 := by
    rw [pow_add _ (2*v),mul_comm 2 v,pow_mul] at hB
    dsimp [X]; linear_combination hB
  have hy5 : (2:ℕ)^v ≡ 1 [MOD 5] := by
    obtain ⟨a,ha⟩ := hv4
    rw [ha,pow_mul]
    simpa only [one_pow] using (by decide : (2:ℕ)^4 ≡ 1 [MOD 5]).pow a
  have hpolyN : Q ∣ 8*(2^v)^2+4*(2^v)+1 := (ZMod.natCast_eq_zero_iff _ _).mp
    (by push_cast; exact hpoly)
  have hb5 : (8*(2^v)^2+4*(2^v)+1).Coprime 5 := by
    have h := (((hy5.pow 2).mul_left 8).add (hy5.mul_left 4)).add_right 1
    exact h.gcd_eq.trans (by decide)
  have h5 : IsUnit (5 : ZMod Q) := (ZMod.isUnit_iff_coprime 5 Q).mpr
    (hb5.coprime_dvd_left hpolyN).symm
  have h1 : IsUnit (X+1) := by
    apply isUnit_of_mul_isUnit_left (y := 4-8*X)
    rw [show (X+1)*(4-8*X) = 5 by linear_combination -hpoly]
    exact h5
  have h2 : IsUnit (2 : ZMod Q) := by
    apply (ZMod.isUnit_iff_coprime 2 Q).mpr
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    have hh := h.trans hpolyN
    omega
  have hkc : k*C+1 = 2^D+C := by
    have := Nat.sub_add_cancel hk.le
    have := Nat.sub_add_cancel (Nat.one_le_pow D 2 (by decide))
    nlinarith
  have hkq : (k : ZMod Q)*(X+1) = E+X := by
    have hz := congrArg (fun z : ℕ => (z : ZMod Q)) hkc
    have hrq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hres.of_dvd hQN)
    push_cast at hz hrq
    rw [hrq] at hz
    dsimp [X,E]; linear_combination hz
  have hshort : (2*(X+1))*(k : ZMod Q) = 6*X+1 := by linear_combination 2*hkq+hlink
  have hunit := (h2.mul h1).pow 2
  have hdiv : Q ∣ k^2+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    apply hunit.mul_right_injective
    linear_combination ((2*(X+1))*(k : ZMod Q)+(6*X+1))*hshort + 5*hpoly
  exact ⟨Q,hQN,hdiv,hord⟩


/-- An odd common index of 2v+3 and D+1 forces a whole period into
the quadratic successor. The modulus may be composite. -/
theorem forced_period {k D v L : ℕ} (hk : 1 < k) (hD4 : 4 ∣ D) (hv4 : 4 ∣ v)
    (hl : 5 ≤ L) (hLv : L ∣ 2*v+3) (hLD : L ∣ D+1)
    (hC : 2^D-1 = (k-1)*(2^v+1)) :
    4*L ∣ orderOf (2 : ZMod (k^2+1)) := by
  obtain ⟨Q,_,hdiv,hord⟩ := complement_witness hk hD4 hv4 hl hLv hLD hC (Nat.ModEq.refl _)
  rw [←hord]
  exact (order_test _ _).mpr (hdiv.trans ((order_test _ _).mp (dvd_refl _)))

/-- A residue test on an arbitrary complement C. A matching residue at
the Aurifeuillean modulus prescribes a second residue at the index L. -/
theorem two_residues {k C D v L : ℕ} (hk : 1 < k) (hD4 : 4 ∣ D) (hv4 : 4 ∣ v)
    (hl : 5 ≤ L) (hLv : L ∣ 2*v+3) (hLD : L ∣ D+1)
    (hC : 2^D-1 = (k-1)*C) (hres : C ≡ 2^v+1 [MOD 2^(2*L)+1])
    (hs : orderOf (2 : ZMod (k^2+1)) ∣ k) : 4*L ∣ k ∧ 2^D+C ≡ 1 [MOD L] := by
  obtain ⟨Q,_,hQ,ho⟩ := complement_witness hk hD4 hv4 hl hLv hLD hC hres
  have hpk := (order_test Q k).mpr (hQ.trans ((order_test _ _).mp hs))
  rw [ho] at hpk
  refine ⟨hpk,?_⟩
  have hcoord : k*C+1 = 2^D+C := by
    have := Nat.sub_add_cancel hk.le
    have := Nat.sub_add_cancel (Nat.one_le_pow D 2 (by decide))
    nlinarith
  rw [←hcoord]
  have hh := Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_left L 4).trans hpk)
  simpa only [zero_mul,zero_add] using (hh.mul_right C).add_right 1

/-- An independent necessary condition for all single omitted Fermat factors.
It remains effective when t is odd. -/
theorem coprime_indices {k t u : ℕ} (hk : 1 < k) (hu : 2 ≤ u)
    (hC : 2^(2^t)-1 = (k-1)*(2^(2^u)+1)) (hd : 2^t ∣ k)
    (hs : orderOf (2 : ZMod (k^2+1)) ∣ k) : (2*2^u+3).Coprime (2^t+1) := by
  let v := (2:ℕ)^u
  have hv : 4 ≤ v := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hu
  have hdiv : 2^v+1 ∣ 2^(2^t)-1 := hC ▸ dvd_mul_left _ _
  have hvo := (order_test _ _).mpr hdiv
  rw [fermat_order (by omega : 0 < v)] at hvo
  have ht := Nat.le_of_dvd (by positivity : 0 < (2:ℕ)^t) hvo
  have hut : u < t := by
    change 2*2^u ≤ 2^t at ht
    rw [←pow_succ'] at ht
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp ht
  have heq : 2^u*2^(t-u) = (2:ℕ)^t := by rw [←pow_add]; congr 1; omega
  by_contra hbad
  obtain ⟨p,hp,hpv,hpD⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  change p ∣ 2*v+3 at hpv
  have hn2 : p ≠ 2 := by intro he; rw [he] at hpv; omega
  have hn3 : p ≠ 3 := by
    intro he
    rw [he] at hpv
    have h3v : 3 ∣ v := by omega
    have h32 := (by decide : Nat.Prime 3).dvd_of_dvd_pow (show 3 ∣ 2^u from h3v)
    omega
  have hp5 : 5 ≤ p := by have := hp.two_le; by_contra! h; interval_cases p <;> norm_num at *
  have hper := forced_period (L := p) hk (pow_dvd_pow 2 (by omega : 2 ≤ t))
    (pow_dvd_pow 2 hu) hp5 hpv hpD hC
  have hpk := (dvd_mul_left p 4).trans (hper.trans hs)
  obtain ⟨w,hw,_,hpord⟩ := (HaslerFermatOrderLayer.spectrum hk (by omega : 0 < t-u)
    (heq ▸ hC) (heq ▸ hd)).2 p hp hn2 hpk
  let : Fact p.Prime := ⟨hp⟩
  have hnz : (2 : ZMod p) ≠ 0 := by
    intro hz
    exact hn2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
  have hle := Nat.le_of_dvd (by omega : 0 < p-1) (ZMod.orderOf_dvd_card_sub_one hnz)
  have hsmall := Nat.le_of_dvd (by omega : 0 < 2*v+3) hpv
  have hbig := Nat.mul_le_mul_left (2*v) (by omega : 2 ≤ w)
  rw [hpord,pow_succ'] at hle
  change 2*v*w ≤ p-1 at hle
  omega

open private generic from HaslerFiniteSieveLimit

/-- Actual predecessor candidates of unbounded size, indexed by u=10i+12
and odd t=u+3. Every one fails the quadratic successor test. -/
theorem odd_family (i : ℕ) :
    let u := 10*i+12
    let t := u+3
    ∃ k : ℕ, 2^(2^u) ∣ k ∧ 1 < k ∧ (¬ ∃ a : ℕ, k=2^a) ∧
      orderOf (2 : ZMod (k-1)) = 2^t ∧ 2^t ∣ k ∧
      (k-1)*(2^(2^u)+1)=2^(2^t)-1 ∧ Odd t ∧ ¬ orderOf (2 : ZMod (k^2+1)) ∣ k := by
  let u := 10*i+12
  let t := u+3
  have hu : 12 ≤ u := by dsimp [u]; omega
  have hg : ∀ j : ℕ, 3 ≤ j → j+3 ≤ (2:ℕ)^j := by
    intro j h
    induction j, h using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  obtain ⟨k,hx,hk,hn,_,hc,ho,hd⟩ := generic (M := 1) (u := u) (r := 1)
    (by decide) (by omega) (hg u (by omega)) (by simp only [Nat.ModEq,Nat.mod_one])
  have he : 2^(10*i) ≡ 1 [MOD 11] := by
    rw [pow_mul]; simpa only [one_pow] using (by decide : (2:ℕ)^10 ≡ 1 [MOD 11]).pow i
  have hv : (2:ℕ)^u ≡ 4 [MOD 11] := by
    dsimp [u]; rw [pow_add]; exact (he.mul_right (2^12)).trans (by decide)
  have ht : (2:ℕ)^t ≡ 10 [MOD 11] := by
    dsimp [t]; rw [pow_add]; exact (hv.mul_right (2^3)).trans (by decide)
  refine ⟨k,hx,hk,hn,ho,hd,hc,⟨5*i+7,by omega⟩,?_⟩
  intro hs
  have hcop := coprime_indices hk (by omega : 2 ≤ u) hc.symm hd hs
  have h1 : 11 ∣ 2*2^u+3 := Nat.modEq_zero_iff_dvd.mp (((hv.mul_left 2).add_right 3).trans (by decide))
  have h2 : 11 ∣ 2^t+1 := Nat.modEq_zero_iff_dvd.mp ((ht.add_right 1).trans (by decide))
  exact (by decide : ¬11 ∣ 1) (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)

end HaslerOddPeriod
#print axioms HaslerOddPeriod.forced_period

#print axioms HaslerOddPeriod.coprime_indices
#print axioms HaslerOddPeriod.odd_family

#print axioms HaslerOddPeriod.complement_witness
#print axioms HaslerOddPeriod.two_residues
