import HaslerRemainingH2

namespace HaslerCrossedFactors

/-- For a dyadic period 2^(t+2), scale x by 2^a to its quarter-period
power. The primes of the real and quadratic factors exchange roles
in the x²+m² column: maximal order on k²-1, shorter order on k²+1. -/
theorem local_selector {k m a t x q : ℕ} (hk : 1 < k) (hq : q.Prime) (hq2 : q ≠ 2)
    (he : k = 2^a*m) (hx : 2^a*x = 2^(2^t))
    (hd : orderOf (2 : ZMod q) ∣ 2^(t+2)) :
    (q ∣ k^2-1 → (q ∣ x^2+m^2 ↔ orderOf (2 : ZMod q) = 2^(t+2))) ∧
    (q ∣ k^2+1 → (q ∣ x^2+m^2 ↔ orderOf (2 : ZMod q) ∣ 2^(t+1))) := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2 < q) := ⟨by have := hq.two_le; omega⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro hz
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa only [Nat.cast_ofNat] using hz)))
  let y := (2 : ZMod q)^(2^(t+1))
  have hper := orderOf_dvd_iff_pow_eq_one.mp hd
  have hy2 : y^2 = 1 := by
    dsimp [y]; rw [←pow_mul,←pow_succ]; exact hper
  have hky : (2 : ZMod q)^a*(m : ZMod q) = k := by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod q)) he.symm
  have hxy : (2 : ZMod q)^a*(x : ZMod q) = 2^(2^t) := by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod q)) hx
  have hys : ((2 : ZMod q)^a * x)^2 = y := by
    dsimp [y]; rw [hxy,←pow_mul,←pow_succ]
  have hprod : ((2 : ZMod q)^a)^2 *((x : ZMod q)^2+(m : ZMod q)^2) = y+(k : ZMod q)^2 := by
    rw [←hys,←hky]; ring
  have hsel : q ∣ x^2+m^2 ↔ y+(k : ZMod q)^2 = 0 := by
    rw [← ZMod.natCast_eq_zero_iff,←hprod]
    push_cast
    rw [mul_eq_zero,or_iff_right (pow_ne_zero _ (pow_ne_zero _ htwo))]
  have hmax : orderOf (2 : ZMod q) = 2^(t+2) ↔ y ≠ 1 := by
    constructor
    · intro h hy
      have hh := orderOf_dvd_of_pow_eq_one hy
      rw [h] at hh
      have hle := Nat.le_of_dvd (by positivity : 0 < (2:ℕ)^(t+1)) hh
      rw [pow_succ 2 (t+1)] at hle
      have hP : 0 < (2:ℕ)^(t+1) := by positivity
      omega
    · intro hh
      exact orderOf_eq_prime_pow hh hper
  constructor
  · intro hn
    have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (Nat.modEq_of_dvd' (Nat.one_le_pow 2 k hk.le) hn)
    have hh : (k : ZMod q)^2 = 1 := by simpa using h1.symm
    rw [hsel,hh,hmax]
    have alt := sq_eq_one_iff.mp hy2
    constructor
    · intro hz hy
      have hn : y = -1 := by linear_combination hz
      exact ZMod.neg_one_ne_one (hn.symm.trans hy)
    · intro hy; rw [alt.resolve_left hy]; ring
  · intro hn
    have hz := (ZMod.natCast_eq_zero_iff (k^2+1) q).mpr hn
    push_cast at hz
    have hh : (k : ZMod q)^2 = -1 := by linear_combination hz
    rw [hsel,hh,orderOf_dvd_iff_pow_eq_one]
    change y + -1 = 0 ↔ y = 1
    constructor <;> intro h <;> linear_combination h

/-- A largest-order prime of k-1 and the full short-period part of
k²+1 simultaneously divide the same quadratic factor. The short portion
is a gcd, so repeated prime factors are counted with their multiplicities. -/
theorem quadratic_column_bound {k m a t x : ℕ} (hk : 1 < k) (ht : 5 ≤ t+2)
    (he : k = 2^a*m) (hx : 2^a*x = 2^(2^t))
    (hd : orderOf (2 : ZMod (k-1)) = 2^(t+2)) (hdk : 2^(t+2) ∣ k) :
    (6*2^(t+2)+1) * (k^2+1).gcd (2^(2^(t+1))-1) ≤ x^2+m^2 := by
  let g := (k^2+1).gcd (2^(2^(t+1))-1)
  obtain ⟨q,hq,hqk,hqo⟩ := HaslerPartial.h2_maximal_prime_witness hk ht hd hdk
  have hqmin := HaslerPartial.h2_prime_order_gap hq ht hqo
  have hq2 : q ≠ 2 := by
    have hpos : 0 < (2:ℕ)^(t+2) := by positivity
    omega
  have hqminus := hqk.trans (Nat.sub_one_dvd_pow_sub_one k 2)
  have hqcol := ((local_selector hk hq hq2 he hx (hqo ▸ dvd_refl _)).1 hqminus).mpr hqo
  have hgplus : g ∣ k^2+1 := Nat.gcd_dvd_left _ _
  have hgshort : g ∣ 2^(2^(t+1))-1 := Nat.gcd_dvd_right _ _
  have hP : 1 ≤ (2:ℕ)^(2^(t+1)) := Nat.one_le_pow _ _ (by decide)
  have hgprod := Nat.dvd_add hgshort hgplus
  have hmul : (2^a)^2*(x^2+m^2) = 2^(2^(t+1))+k^2 := by
    calc
      _ = (2^a*x)^2+(2^a*m)^2 := by ring
      _ = _ := by rw [hx,←he,←pow_mul,←pow_succ]
  have hg0 : g ∣ (2^a)^2*(x^2+m^2) := by
    rw [hmul]; convert hgprod using 1; omega
  have h2k : 2 ∣ k := ((by exact pow_dvd_pow 2 (by omega : 1 ≤ t+2)) :
    (2:ℕ)^1 ∣ 2^(t+2)).trans hdk
  have h2k2 := h2k.trans (dvd_pow_self k (by decide : 2 ≠ 0))
  have h2g : ¬2 ∣ g := by intro hg; have hh := hg.trans hgplus; omega
  have hgcol : g ∣ x^2+m^2 :=
    (((Nat.prime_two.coprime_iff_not_dvd.mpr h2g).symm.pow_right a).pow_right 2).dvd_mul_left.mp hg0
  have hqg : q.Coprime g := hq.coprime_iff_not_dvd.mpr (by
    intro hh
    have hqp := hh.trans hgplus
    have hqd : q ∣ (k^2-1)+2 := by
      rw [show k^2-1+2 = k^2+1 by have := Nat.one_le_pow 2 k hk.le; omega]
      exact hqp
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((Nat.dvd_add_iff_right hqminus).mpr hqd)))
  have hpos : 0 < x := by
    by_contra! hz
    have hpow : 0 < (2:ℕ)^(2^t) := by positivity
    rw [show x = 0 by omega,mul_zero] at hx
    omega
  exact (Nat.mul_le_mul_right g hqmin).trans
    (Nat.le_of_dvd (by positivity) (hqg.mul_dvd_of_dvd_of_dvd hqcol hgcol))

private theorem fourth_gap_of_lt {u v b : ℕ} (hu : Odd u) (hv : Odd v) (hlt : v < u)
    (hmod : u^4 ≡ v^4 [MOD 2^(b+3)]) : 2^(b+1) ≤ u+v := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  let d := i-j
  let s := v+d
  have hd : 0 < d := by dsimp [d]; omega
  have he : u = v+2*d := by dsimp [d]; omega
  have hs : 0 < s := by dsimp [s]; omega
  have hsum : u+v = 2*s := by dsimp [s]; omega
  have hfac : u^4 = v^4+8*(s*d*(s^2+d^2)) := by rw [he]; dsimp [s]; ring
  have hle := Nat.pow_le_pow_left hlt.le 4
  have hdiv := (Nat.modEq_iff_dvd' hle).mp hmod.symm
  rw [hfac,Nat.add_sub_cancel_left,pow_add,show (2:ℕ)^3 = 8 by decide,mul_comm (2^b) 8] at hdiv
  have h1 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 8)).mp hdiv
  have hpar : s%2+d%2 = 1 := by dsimp [s]; omega
  have hor : s%2=1 ∧ d%2=0 ∨ s%2=0 ∧ d%2=1 := by omega
  have hodd : Odd (s^2+d^2) := by
    apply Nat.odd_iff.mpr
    rw [Nat.add_mod, Nat.pow_mod s, Nat.pow_mod d]
    rcases hor with ⟨hs',hd'⟩ | ⟨hs',hd'⟩ <;> rw [hs',hd']
  have h2 := ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).pow_left b).dvd_mul_right.mp h1
  rw [pow_succ,hsum]
  rcases hor with ⟨hs',_⟩ | ⟨_,hd'⟩
  · have hds := ((Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.odd_iff.mpr hs').not_two_dvd_nat).pow_left b).dvd_mul_left.mp h2
    have hle := Nat.le_of_dvd hd hds
    dsimp [s]; omega
  · have hss := ((Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.odd_iff.mpr hd').not_two_dvd_nat).pow_left b).dvd_mul_right.mp h2
    have hle := Nat.le_of_dvd hs hss
    omega

/-- A fourth-power residual cannot be small together with m. For w=1
this requires m at least 2^(4a-2)-1, regardless of the period. -/
theorem absorbed_fourth_gap {k m a D C w : ℕ} (ha : 0 < a) (hm : 1 < m) (ho : Odd m)
    (he : k = 2^a*m) (hD : 0 < D) (hC : 2^D-1 = (k-1)*C)
    (hW : C = (k+1)*(k^2+1)*(1+2^(4*a)*w^4)) : 2^(4*a-2) ≤ m+w := by
  let B := (k+1)*(k^2+1)
  obtain ⟨hD8,W,z,hCW,hz,heq,hzo,hcop⟩ :=
    HaslerRemainingH2.absorbed ha hm ho he hD hC (hW ▸ dvd_mul_right _ _)
  have hB : 0 < B := by dsimp [B]; positivity
  have heW : W = 1+2^(4*a)*w^4 := Nat.eq_of_mul_eq_mul_left hB (hCW.symm.trans hW)
  have hmul : 2^(4*a)*z = 2^(4*a)*w^4 := by omega
  have hez : z = w^4 := Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  have hwodd : Odd w := by
    rw [hez] at hzo
    by_contra hn
    have h2 : 2 ∣ w := by have := Nat.odd_iff.not.mp hn; omega
    exact hzo.not_two_dvd_nat (h2.trans (dvd_pow_self w (by decide : 4 ≠ 0)))
  have hdiff : m ≠ w := by
    rintro rfl
    rw [hez] at hcop
    have hc := hcop.coprime_dvd_right (dvd_pow_self m (by decide : 4 ≠ 0))
    change m.gcd m = 1 at hc
    rw [Nat.gcd_self] at hc
    omega
  have hmodW : W ≡ 1 [MOD 2^(4*a)] := by
    rw [heW]
    simpa only [Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (2^(4*a)) (w^4))).add_left 1
  have hzero : 2^(D-4*a) ≡ 0 [MOD 2^(4*a)] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega))
  have hcon : m^4 ≡ w^4 [MOD 2^(4*a)] := by
    calc
      m^4 ≡ m^4*W [MOD 2^(4*a)] := by simpa using (hmodW.mul_left (m^4)).symm
      _ = 2^(D-4*a)+z := heq
      _ ≡ w^4 [MOD 2^(4*a)] := by simpa only [zero_add,hez] using hzero.add_right z
  let b := 4*a-3
  have hb : 4*a = b+3 := by dsimp [b]; omega
  rw [hb] at hcon
  rw [show 4*a-2 = b+1 by omega]
  rcases lt_or_gt_of_ne hdiff with hlt|hlt
  · simpa only [Nat.add_comm w] using fourth_gap_of_lt hwodd ho hlt hcon.symm
  · exact fourth_gap_of_lt ho hwodd hlt hcon

end HaslerCrossedFactors
#print axioms HaslerCrossedFactors.local_selector

#print axioms HaslerCrossedFactors.quadratic_column_bound

#print axioms HaslerCrossedFactors.absorbed_fourth_gap
