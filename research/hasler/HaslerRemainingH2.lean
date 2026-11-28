import HaslerH2OrbitCompletion
import HaslerMergedComplement

namespace HaslerRemainingH2

/-- Write a complementary Mersenne divisor as 1+2^a z. Removing that
dyadic factor from C-1 leaves a positive odd number coprime to m. -/
theorem normalized_complement {k a m D C : ℕ} (hk : 1 < k) (ha : 0 < a)
    (he : k = 2^a*m) (hm : Odd m) (hD : a < D)
    (hC : 2^D-1 = (k-1)*C) :
    ∃ z : ℕ, C = 1+2^a*z ∧ m*C = 2^(D-a)+z ∧ Odd z ∧ m.Coprime z := by
  have hP : 1 < (2:ℕ)^D := one_lt_pow₀ (by decide) (by omega)
  have hCp : 0 < C := by
    by_contra! hz; rw [show C=0 by omega,mul_zero] at hC; omega
  have hkc : k*C = 2^D+(C-1) := by
    calc
      k*C = ((k-1)+1)*C := by rw [Nat.sub_add_cancel hk.le]
      _ = (k-1)*C+C := by rw [Nat.add_mul,one_mul]
      _ = 2^D+(C-1) := by omega
  have hpow : (2:ℕ)^D = 2^a*2^(D-a) := by rw [←pow_add]; congr 1; omega
  rw [he,mul_assoc,hpow] at hkc
  have hle : 2^(D-a) ≤ m*C := Nat.le_of_mul_le_mul_left
    (by omega : 2^a*2^(D-a) ≤ 2^a*(m*C)) (by positivity)
  let z := m*C-2^(D-a)
  have hz : m*C = 2^(D-a)+z := by dsimp [z]; omega
  have heq : C = 1+2^a*z := by rw [hz,Nat.mul_add] at hkc; omega
  have hCodd : Odd C := by
    rw [heq,Nat.add_comm]
    apply Even.add_one
    exact even_iff_two_dvd.mpr ((dvd_pow_self 2 ha.ne').trans (dvd_mul_right _ _))
  have h2 : 2 ∣ (2:ℕ)^(D-a) := dvd_pow_self 2 (by omega)
  have hzo : Odd z := by
    have hh := hm.mul hCodd
    rw [hz] at hh
    apply Nat.odd_iff.mpr
    obtain ⟨w,hw⟩ := hh
    omega
  refine ⟨z,heq,hz,hzo,?_⟩
  by_contra hc
  obtain ⟨q,hq,hqm,hqz⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hsum : q ∣ 2^(D-a)+z := hz ▸ hqm.trans (dvd_mul_right _ _)
  have hqp := (Nat.dvd_add_iff_left hqz).mpr hsum
  have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqp)
  exact hm.not_two_dvd_nat (hq2 ▸ hqm)

/-- Direct statement in the hypotheses of the merged R2.H2, together
with the negation of its target. The dyadic decomposition is a conclusion. -/
theorem remaining {k t : ℕ} (ht : 5 ≤ t) (hk : 1 < k)
    (hd : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k)
    (hp : orderOf (2 : ZMod (k+1)) ∣ k) (hs : orderOf (2 : ZMod (k^2+1)) ∣ k)
    (hn : ¬ ∃ s : ℕ, k = 2^s) :
    ∃ a m C z : ℕ, k = 2^a*m ∧ Odd m ∧ 10 ≤ t ∧ t ≤ a ∧ 65539 ≤ m ∧
      m%255 ∈ ([1,2,4,8,16,32,64,128] : List ℕ) ∧
      ¬ m ≡ 65537 [MOD 2^32768-1] ∧
      2^(2^t)-1 = (k-1)*C ∧ C = 1+2^a*z ∧
      m*C = 2^(2^t-a)+z ∧ Odd z ∧ m.Coprime z := by
  obtain ⟨a,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
  obtain ⟨ht10,hmmin,h255⟩ := HaslerOrderCases.remaining_H2_cases hk ht he hm hd hdk hp hs hn
  have hclass : ¬ m ≡ 65537 [MOD 2^32768-1] := fun hh =>
    HaslerH2OrbitCompletion.excluded hk (he.trans (mul_comm ..)) hm hh hd hdk
  have hne : m ≠ 65537 := fun hh => hclass (hh ▸ Nat.ModEq.rfl)
  have hbound : 65539 ≤ m := by obtain ⟨b,hb⟩ := hm; omega
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat).pow_left t
  have hta := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2:ℕ))).mp
    (hc.dvd_mul_left.mp (show 2^t ∣ m*2^a by simpa only [he,mul_comm m] using hdk))
  obtain ⟨C,hC⟩ := HaslerPartial.predecessor_dvd_mersenne_of_dyadic_order hd (le_refl t)
  have hab := HaslerPartial.h2_two_adic_exponent_strict hk hd (show 2^a ∣ k from ⟨m,he⟩) hn
  obtain ⟨z,hz,hp',hzo,hcop⟩ := normalized_complement hk (by omega) he hm (by omega : a < 2^t) hC
  exact ⟨a,m,C,z,he,hm,ht10,hta,hbound,h255,hclass,hC,hz,hp',hzo,hcop⟩

/-- When both successors divide the predecessor complement, removing them
forces the new complementary quotient to be 1 modulo 2^(4a), with
exact dyadic valuation and a strict lower bound on the joint period. -/
theorem absorbed {k m a D C : ℕ} (ha : 0 < a) (hm : 1 < m) (ho : Odd m)
    (he : k = 2^a*m) (hD : 0 < D) (hC : 2^D-1 = (k-1)*C)
    (hB : (k+1)*(k^2+1) ∣ C) :
    8*a < D ∧ ∃ W z : ℕ, C = (k+1)*(k^2+1)*W ∧
      W = 1+2^(4*a)*z ∧ m^4*W = 2^(D-4*a)+z ∧ Odd z ∧ m.Coprime z := by
  obtain ⟨W,hW⟩ := hB
  have hpos : 1 < k := he ▸ one_lt_mul_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) hm
  have hfac : (k-1)*((k+1)*(k^2+1)) = k^4-1 := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [hu]; simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
    symm; apply Nat.sub_eq_of_eq_add; ring
  have h4 : 2^D-1 = (k^4-1)*W := by rwa [hW, ←mul_assoc,hfac] at hC
  have hf : k^4 = 2^(4*a)*m^4 := by rw [he,mul_pow,←pow_mul,mul_comm a 4]
  have hA : 0 < (2:ℕ)^(4*a) := by positivity
  have hmb := one_lt_pow₀ hm (by decide : 4 ≠ 0)
  have hlt : (2:ℕ)^(4*a) < k^4 := by
    rw [hf]; simpa using Nat.mul_lt_mul_of_pos_left hmb hA
  have hpow : 1 < (2:ℕ)^D := one_lt_pow₀ (by decide) hD.ne'
  have hle := Nat.le_of_dvd (by omega : 0 < 2^D-1) (show k^4-1 ∣ 2^D-1 from ⟨W,h4⟩)
  have hD4 : 4*a < D := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).lt_iff_lt.mp (by omega)
  obtain ⟨z,hz,heq,hodd,hcop⟩ := normalized_complement (one_lt_pow₀ hpos (by decide : 4 ≠ 0))
    (by omega : 0 < 4*a) hf ho.pow hD4 h4
  have hWlt : (2:ℕ)^(4*a) < W := by
    have hh := Nat.le_mul_of_pos_right (2^(4*a)) hodd.pos
    omega
  have hAW := Nat.mul_lt_mul_of_pos_left hWlt hA
  have hAprod := Nat.mul_le_mul_right W (show (2:ℕ)^(4*a) ≤ k^4-1 by omega)
  have hD8 : 8*a < D := by
    apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).lt_iff_lt.mp
    rw [show 8*a = 4*a+4*a by omega,pow_add]
    omega
  exact ⟨hD8,W,z,hW,hz,heq,hodd,hcop.coprime_dvd_left (dvd_pow_self m (by decide : 4 ≠ 0))⟩

private theorem neg_one_power_iff {q b : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    (∃ x : ZMod q, x^(2^b) = -1) ↔ 2^(b+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2 < q) := ⟨by have := hq.two_le; omega⟩
  constructor
  · rintro ⟨x,hx⟩
    have hne : x ≠ 0 := by
      intro hh
      rw [hh,zero_pow (by positivity : (2:ℕ)^b ≠ 0)] at hx
      exact (neg_ne_zero.mpr one_ne_zero) hx.symm
    have hfull : x^(2^(b+1)) = 1 := by rw [pow_succ,pow_mul,hx]; ring
    have hnot : x^(2^b) ≠ 1 := hx ▸ ZMod.neg_one_ne_one
    have horder := orderOf_eq_prime_pow hnot hfull
    exact horder ▸ ZMod.orderOf_dvd_card_sub_one hne
  · intro hd
    obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic (ZMod q)ˣ)
    rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
    let u := g^(orderOf g / 2^(b+1))
    have hdu : orderOf u = 2^(b+1) := orderOf_pow_orderOf_div
      (by rw [hg]; have := hq.two_le; omega) (by rwa [hg])
    let x : ZMod q := u
    have hx : orderOf x = 2^(b+1) := orderOf_units.trans hdu
    have hfull : x^(2^(b+1)) = 1 := hx ▸ pow_orderOf_eq_one x
    rw [pow_succ,pow_mul] at hfull
    refine ⟨x,(sq_eq_one_iff.mp hfull).resolve_left ?_⟩
    intro hh
    have hd' := orderOf_dvd_of_pow_eq_one hh
    rw [hx] at hd'
    have hpos : 0 < (2:ℕ)^b := by positivity
    have hh' := Nat.le_of_dvd hpos hd'
    rw [pow_succ] at hh'
    omega

/-- Local dyadic power character of the residual z. In the absorbed
branch E=D-4a and n=m^4. At every prime q|m the residual is locally a
fourth power exactly for q=1 modulo 8 if 4 divides D. -/
theorem residual_power_iff {m n W E z b q : ℕ} (hm : Odd m) (hq : q.Prime)
    (hqm : q ∣ m) (hmn : m ∣ n) (heq : n*W = 2^E+z) (hE : 2^b ∣ E) :
    (∃ y : ZMod q, y^(2^b) = (z : ZMod q)) ↔ 2^(b+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := fun h => hm.not_two_dvd_nat (h ▸ hqm)
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    apply hq2
    apply (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
    exact (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa only [Nat.cast_ofNat] using h)
  obtain ⟨j,hj⟩ := hE
  let B := (2 : ZMod q)^j
  have hB : B^(2^b) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ htwo)
  have hzero := (ZMod.natCast_eq_zero_iff (2^E+z) q).mpr
    (heq ▸ (hqm.trans hmn).trans (dvd_mul_right _ _))
  push_cast at hzero
  rw [hj,mul_comm (2^b) j,pow_mul] at hzero
  have hneg : (z : ZMod q) = -(B^(2^b)) := by dsimp [B]; linear_combination hzero
  rw [← neg_one_power_iff (b := b) hq hq2]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y/B,by rw [div_pow,hy,hneg,neg_div,div_self hB]⟩
  · rintro ⟨y,hy⟩
    exact ⟨y*B,by rw [mul_pow,hy,neg_one_mul,hneg]⟩

/-- In the absorbed H2 branch, a globally fourth-power residual forces
every prime of the odd part to be 1 modulo 8. -/
theorem absorbed_fourth_power {k m a t C w q : ℕ} (ha : 0 < a) (ht : 2 ≤ t)
    (hm : 1 < m) (ho : Odd m) (he : k = 2^a*m) (hC : 2^(2^t)-1 = (k-1)*C)
    (hW : C = ((k+1)*(k^2+1))*(1+2^(4*a)*w^4))
    (hq : q.Prime) (hqm : q ∣ m) : 8 ∣ q-1 := by
  let B := (k+1)*(k^2+1)
  obtain ⟨_,W,z,hCW,hz,heq,_,_⟩ :=
    absorbed ha hm ho he (by positivity) hC (hW ▸ dvd_mul_right _ _)
  have hB : 0 < B := by dsimp [B]; positivity
  have heW : W = 1+2^(4*a)*w^4 := Nat.eq_of_mul_eq_mul_left hB (hCW.symm.trans hW)
  have hmul : 2^(4*a)*z = 2^(4*a)*w^4 := by omega
  have hez : z = w^4 := Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  have hfour : 2^2 ∣ 2^t-4*a := Nat.dvd_sub (pow_dvd_pow 2 ht) (dvd_mul_right 4 a)
  apply (residual_power_iff ho hq hqm (dvd_pow_self m (by decide : 4 ≠ 0)) heq hfour).mp
  exact ⟨(w : ZMod q),by rw [hez,Nat.cast_pow]; rfl⟩

end HaslerRemainingH2
#print axioms HaslerRemainingH2.normalized_complement
#print axioms HaslerRemainingH2.remaining
#print axioms HaslerRemainingH2.absorbed

#print axioms HaslerRemainingH2.residual_power_iff

#print axioms HaslerRemainingH2.absorbed_fourth_power
