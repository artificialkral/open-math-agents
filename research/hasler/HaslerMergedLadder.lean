import HaslerQuadraticGap
import Batteries.Tactic.OpenPrivate

open private pow_two_eq_one_of_dvd modEq_one_of_prime_divisors coprime_sub_one_of_dvd from HaslerQuadraticGap

namespace HaslerPartial

/-- A prime with a large dyadic order of 2 has one additional factor of 2
in its predecessor, by the supplementary law for the quadratic character of 2. -/
theorem h2_prime_extra_two {q t : ℕ} (hq : q.Prime) (ht3 : 3 ≤ t)
    (ht : orderOf (2 : ZMod q) = 2^t) : 2^(t+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hpow : (2 : ZMod q)^(2^t) = 1 := by
    rw [← ht]
    exact pow_orderOf_eq_one _
  have hn : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by positivity : (2:ℕ)^t ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    exact hn (ZMod.natCast_self 2)
  have hd := ZMod.orderOf_dvd_card_sub_one hn
  rw [ht] at hd
  have h8 : 8 ∣ q-1 := (show (8:ℕ) ∣ 2^t from pow_dvd_pow 2 ht3).trans hd
  have hq8 : q%8 = 1 := by have := hq.two_le; omega
  obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl hq8)
  have hx0 : x ≠ 0 := by
    intro he
    exact hn (by simpa [he] using hx)
  have hhalf : (2 : ZMod q)^(q/2) = 1 := by
    rw [hx, ← pow_two, ← pow_mul, show 2*(q/2) = q-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have hhalfD := orderOf_dvd_of_pow_eq_one hhalf
  rw [ht] at hhalfD
  obtain ⟨u,hu⟩ := hhalfD
  refine ⟨u,?_⟩
  rw [pow_succ]
  calc
    q-1 = (q/2)*2 := by omega
    _ = (2^t*2)*u := by rw [hu]; ring

/-- If the order is 2^t, a modulus of the form 2^j+1 is impossible
whenever 2*j is strictly less than the order. -/
theorem h2_prime_not_short_fermat {q t j : ℕ}
    (ht : orderOf (2 : ZMod q) = 2^t) (hj0 : 0 < j) (hj : 2*j < 2^t) :
    q ≠ 2^j+1 := by
  intro he
  have hz : ((2^j+1 : ℕ) : ZMod q) = 0 := by rw [← he]; exact ZMod.natCast_self q
  push_cast at hz
  have hneg : (2 : ZMod q)^j = -1 := by linear_combination hz
  have hpow : (2 : ZMod q)^(2*j) = 1 := by
    rw [mul_comm, pow_mul, hneg]
    norm_num
  have hd := orderOf_dvd_of_pow_eq_one hpow
  rw [ht] at hd
  exact (not_le_of_gt hj) (Nat.le_of_dvd (by omega) hd)

private theorem h2_short_exponent_lt (t : ℕ) (ht : 5 ≤ t) : 2*(t+2) < 2^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : 5 ≤ t
    · have hi := ih h
      rw [pow_succ]
      omega
    · have he : t = 4 := by omega
      subst t
      decide

/-- For t >= 5 the first two positive cofactors of 2^(t+1) are impossible.
In particular the prime is at least 6*2^t+1. -/
theorem h2_prime_order_gap {q t : ℕ} (hq : q.Prime) (ht5 : 5 ≤ t)
    (ht : orderOf (2 : ZMod q) = 2^t) : 6*2^t+1 ≤ q := by
  obtain ⟨u,hu⟩ := h2_prime_extra_two hq (by omega) ht
  have hqu : q = 2^(t+1)*u+1 := by have := hq.two_le; omega
  have hq1 : q ≠ 2^(t+1)+1 := h2_prime_not_short_fermat ht (by omega)
    (by have hh := h2_short_exponent_lt t ht5; omega)
  have hq2 : q ≠ 2^(t+2)+1 := h2_prime_not_short_fermat ht (by omega)
    (h2_short_exponent_lt t ht5)
  have hu3 : 3 ≤ u := by
    by_contra! hh
    interval_cases u
    · simp at hqu
      have := hq.two_le
      omega
    · exact hq1 (by simpa using hqu)
    · exact hq2 (by simpa [pow_succ] using hqu)
  have hb := Nat.mul_le_mul_left (2^(t+1)) hu3
  rw [pow_succ] at hb hqu
  omega

/-- A maximal dyadic local order occurs at a prime factor of k-1.
Uses only the predecessor order condition, not the successor tests. -/
theorem h2_maximal_prime_witness {k t : ℕ} (hk : 1 < k) (ht5 : 5 ≤ t)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k) :
    ∃ q : ℕ, q.Prime ∧ q ∣ k-1 ∧ orderOf (2 : ZMod q) = 2^t := by
  have hD := predecessor_dvd_mersenne_of_dyadic_order ht (le_refl t)
  have hdk' : orderOf (2 : ZMod (k-1)) ∣ k := by rw [ht]; exact hdk
  have hpow := orderOf_dvd_iff_pow_eq_one.mp hdk'
  have hminus : k-1 ∣ 2^k-1 := by
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow k 2 (by decide))).mp
    apply (ZMod.natCast_eq_natCast_iff 1 (2^k) (k-1)).mp
    simpa using hpow.symm
  have hc : (k-1).Coprime k := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  obtain ⟨q,hq,hqd,hqo⟩ := prime_order_witness (by omega : 0 < k) hc hminus
    Nat.prime_two (by omega : 0 < t) (by rw [ht])
  exact ⟨q,hq,hqd,Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_dvd (hqd.trans hD))) hqo⟩

/-- If q divides k-1 and d divides both k and q-1, its cofactor
must be at least d-1. -/
private theorem h2_cofactor_lower {k q d r : ℕ} (hk : 1 < k) (hq : 1 < q)
    (hr : k-1 = q*r) (hdk : d ∣ k) (hdq : d ∣ q-1) : d ≤ r+1 := by
  have hkb : k = q*r+1 := by omega
  have hqmod : 1 ≡ q [MOD d] := Nat.modEq_of_dvd' (by omega) hdq
  have hbmod : q*r+1 ≡ r+1 [MOD d] := by
    simpa using (hqmod.symm.mul_right r).add_right 1
  have hdmod : k ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hdk
  rw [hkb] at hdmod
  exact Nat.le_of_dvd (Nat.succ_pos r)
    (Nat.modEq_zero_iff_dvd.mp (hbmod.symm.trans hdmod))

/-- Uniform H2 lower bound, growing quadratically in the predecessor order. -/
theorem h2_order_gap_uniform {k t : ℕ} (hk : 1 < k) (ht5 : 5 ≤ t)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k) :
    6*(2^t)^2 ≤ k+5*2^t := by
  obtain ⟨q,hq,hqd,hqo⟩ := h2_maximal_prime_witness hk ht5 ht hdk
  have hg := h2_prime_order_gap hq ht5 hqo
  have hdq := h2_prime_extra_two hq (by omega) hqo
  obtain ⟨r,hr⟩ := hqd
  have hDq : 2^t ∣ q-1 := (pow_dvd_pow 2 (by omega : t ≤ t+1)).trans hdq
  have hlow := h2_cofactor_lower hk hq.one_lt hr hdk hDq
  let D : ℕ := 2^t
  change 6*D+1 ≤ q at hg
  change D ≤ r+1 at hlow
  change 6*D^2 ≤ k+5*D
  have hprod := Nat.mul_le_mul hg (show D-1 ≤ r by omega)
  have hDpos : 0 < D := by dsimp [D]; positivity
  have he : D-1+1 = D := by omega
  have hprod' : (6*D+1)*D ≤ q*r+(6*D+1) := by
    calc
      (6*D+1)*D = (6*D+1)*(D-1)+(6*D+1) := by
        calc
          (6*D+1)*D = (6*D+1)*(D-1+1) := congrArg (fun x : ℕ => (6*D+1)*x) he.symm
          _ = _ := by ring
      _ ≤ q*r+(6*D+1) := Nat.add_le_add_right hprod _
  have hkprod : k = q*r+1 := by omega
  nlinarith only [hprod',hkprod]

/-- A stronger gap when the two-adic valuation of k exceeds t. -/
theorem h2_order_gap_extra_two {k t : ℕ} (hk : 1 < k) (ht5 : 5 ≤ t)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^(t+1) ∣ k) :
    12*(2^t)^2 ≤ k+4*2^t := by
  have hDk : 2^t ∣ k := (pow_dvd_pow 2 (by omega : t ≤ t+1)).trans hdk
  obtain ⟨q,hq,hqd,hqo⟩ := h2_maximal_prime_witness hk ht5 ht hDk
  have hg := h2_prime_order_gap hq ht5 hqo
  have hdq := h2_prime_extra_two hq (by omega) hqo
  obtain ⟨r,hr⟩ := hqd
  have hlow := h2_cofactor_lower hk hq.one_lt hr hdk hdq
  let D : ℕ := 2^t
  change 6*D+1 ≤ q at hg
  rw [pow_succ] at hlow
  change D*2 ≤ r+1 at hlow
  change 12*D^2 ≤ k+4*D
  have hprod := Nat.mul_le_mul hg (show 2*D-1 ≤ r by omega)
  have hDpos : 0 < D := by dsimp [D]; positivity
  have he : 2*D-1+1 = 2*D := by omega
  have hprod' : (6*D+1)*(2*D) ≤ q*r+(6*D+1) := by
    calc
      (6*D+1)*(2*D) = (6*D+1)*(2*D-1)+(6*D+1) := by
        calc
          (6*D+1)*(2*D) = (6*D+1)*(2*D-1+1) := congrArg (fun x : ℕ => (6*D+1)*x) he.symm
          _ = _ := by ring
      _ ≤ q*r+(6*D+1) := Nat.add_le_add_right hprod _
  have hkprod : k = q*r+1 := by omega
  nlinarith only [hprod',hkprod]

end HaslerPartial

#print axioms HaslerPartial.h2_prime_extra_two
#print axioms HaslerPartial.h2_prime_not_short_fermat
#print axioms HaslerPartial.h2_prime_order_gap
#print axioms HaslerPartial.h2_maximal_prime_witness
#print axioms HaslerPartial.h2_order_gap_uniform
#print axioms HaslerPartial.h2_order_gap_extra_two

namespace HaslerPartial

/-- For dyadic orders, quadratic reciprocity strengthens the ordinary
Mersenne gcd congruence by one power of two at every level s >= 2. -/
theorem h2_strong_mersenne_gcd {n t s : ℕ} (hn : n ≠ 0)
    (hs : 2 ≤ s) (hst : s < t) (hc : n.Coprime 2)
    (h : n ∣ 2^(2^t)-1) :
    n.gcd (2^(2^s)-1) ≡ n [MOD 2^(s+2)] := by
  let u : ℕ := 2^s
  let v : ℕ := 2^(t-s)
  let A : ℕ := 2^u-1
  let S : ℕ := ∑ i ∈ Finset.range v, ((2 : ℕ)^u)^i
  let G := n.gcd A
  have huv : u*v = 2^t := by
    dsimp [u,v]
    rw [← pow_add, Nat.add_sub_of_le hst.le]
  have hfact : S*A = 2^(2^t)-1 := by
    rw [← huv, pow_mul]
    exact geom_sum_mul_of_one_le (Nat.one_le_pow u 2 (by decide)) v
  obtain ⟨c,hgc⟩ : G ∣ n := Nat.gcd_dvd_left _ _
  have hG : G ≠ 0 := by
    intro he
    exact hn (by simp [hgc,he])
  have hc0 : c ≠ 0 := by
    intro he
    exact hn (by simp [hgc,he])
  have hg : n ∣ S*G := dvd_mul_gcd_of_dvd_mul (hfact.symm ▸ h)
  have hcs : c ∣ S := by
    rw [hgc, mul_comm S G, mul_dvd_mul_iff_left hG] at hg
    exact hg
  have hcm : c ≡ 1 [MOD 2^(s+2)] := by
    apply modEq_one_of_prime_divisors hc0
    intro q hq hqc
    let : Fact q.Prime := ⟨hq⟩
    have hqn : q ∣ n := dvd_trans hqc ⟨G, by simpa only [mul_comm] using hgc⟩
    have hqS : q ∣ S := hqc.trans hcs
    have hpow := pow_two_eq_one_of_dvd (hqn.trans h)
    let d := orderOf (2 : ZMod q)
    have hd : d ∣ 2^t := orderOf_dvd_of_pow_eq_one hpow
    have hdu : ¬ d ∣ u := by
      intro hdu'
      have hz : (2 : ZMod q)^u = 1 := orderOf_dvd_iff_pow_eq_one.mp hdu'
      have hqv : q ∣ v := by
        have hzero := (ZMod.natCast_eq_zero_iff S q).mpr hqS
        apply (ZMod.natCast_eq_zero_iff v q).mp
        simpa [S,hz] using hzero
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqn,hq.dvd_of_dvd_pow hqv⟩) hc
    obtain ⟨i,hi,hdi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hsi : s+1 ≤ i := by
      by_contra hh
      apply hdu
      rw [hdi]
      exact pow_dvd_pow 2 (by omega)
    have hqi : orderOf (2 : ZMod q) = 2^i := hdi
    have hstrong := h2_prime_extra_two hq (by omega : 3 ≤ i) hqi
    have hdiv : 2^(s+2) ∣ q-1 := (pow_dvd_pow 2 (by omega : s+2 ≤ i+1)).trans hstrong
    exact (Nat.modEq_of_dvd' hq.pos hdiv).symm
  change G ≡ n [MOD 2^(s+2)]
  rw [hgc]
  simpa using (hcm.mul_left G).symm

/-- The stronger ladder applies directly to H2, without assuming the full
Hasler divisibility condition or either successor test. -/
theorem h2_strong_ladder {k t s : ℕ} (hk : 1 < k)
    (hs : 2 ≤ s) (hst : s < t)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k)
    (hsk : 2^(s+2) ∣ k) :
    2^(s+2) ∣ (k-1).gcd (2^(2^s)-1)+1 := by
  have hd := predecessor_dvd_mersenne_of_dyadic_order ht (le_refl t)
  have h2k : 2 ∣ k := (show (2:ℕ) ∣ 2^t from pow_dvd_pow 2 (by omega : 1 ≤ t)).trans hdk
  have hc := coprime_sub_one_of_dvd hk.le Nat.prime_two h2k
  have hm := h2_strong_mersenne_gcd (by omega : k-1 ≠ 0) hs hst hc hd
  apply Nat.modEq_zero_iff_dvd.mp
  have hz : k ≡ 0 [MOD 2^(s+2)] := Nat.modEq_zero_iff_dvd.mpr hsk
  exact (hm.add_right 1).trans (by rwa [Nat.sub_add_cancel hk.le])

/-- All H2 candidates have 255 as a factor of k-1. -/
theorem h2_predecessor_dvd_255 {k t : ℕ} (hk : 1 < k) (ht5 : 5 ≤ t)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k) : 255 ∣ k-1 := by
  have h32 : 2^(3+2) ∣ k := (pow_dvd_pow 2 ht5).trans hdk
  have hm := h2_strong_ladder hk (s := 3) (by decide) (by omega) ht hdk h32
  change 32 ∣ (k-1).gcd 255+1 at hm
  have hd := Nat.gcd_dvd_right (k-1) 255
  obtain ⟨a,b,ha,hb,hab⟩ := dvd_mul.mp (show (k-1).gcd 255 ∣ (3*5)*17 from hd)
  obtain ⟨x,y,hx,hy,rfl⟩ := dvd_mul.mp ha
  rw [hab] at hm
  have hh : (k-1).gcd 255 = 255 := by
    rw [hab]
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hx with rfl | rfl <;>
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hy with rfl | rfl <;>
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp hb with rfl | rfl <;>
      (try norm_num at hm) <;> norm_num
  exact hh ▸ Nat.gcd_dvd_left (k-1) 255

end HaslerPartial
#print axioms HaslerPartial.h2_strong_ladder
#print axioms HaslerPartial.h2_predecessor_dvd_255
