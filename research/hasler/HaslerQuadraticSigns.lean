import HaslerQuadraticLayer
import Mathlib.Data.Nat.Dist

namespace HaslerQuadraticSigns
open private order_test from HaslerOrderInterface
open private top_order from HaslerInternalTop

private theorem diff_cases (k x : ℕ) :
    (k+x)*(k.dist x)+(k^2+1)=x^2+1 ∨
    (k+x)*(k.dist x)+(x^2+1)=k^2+1 := by
  rcases le_total k x with h|h
  · left
    rw [Nat.dist_eq_sub_of_le h]
    have H := Nat.sub_add_cancel h
    generalize x-k=b at H ⊢
    rw [←H]; ring
  · right
    rw [Nat.dist_eq_sub_of_le_right h]
    have H := Nat.sub_add_cancel h
    generalize k-x=b at H ⊢
    rw [←H]; ring

private theorem sign_coprime {k x : ℕ} (hx : 2∣x) :
    ((x^2+1).gcd (k+x)).Coprime ((x^2+1).gcd (k.dist x)) := by
  by_contra h
  obtain ⟨p,hp,hplus,hminus⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hpF := hplus.trans (Nat.gcd_dvd_left _ _)
  have hpk := hplus.trans (Nat.gcd_dvd_right _ _)
  have hpg := hminus.trans (Nat.gcd_dvd_right _ _)
  have hp2x : p∣2*x := by
    rcases le_total k x with h|h
    · rw [Nat.dist_eq_sub_of_le h] at hpg
      have := Nat.dvd_add hpk hpg
      rwa [show k+x+(x-k)=2*x by omega] at this
    · rw [Nat.dist_eq_sub_of_le_right h] at hpg
      have := Nat.dvd_sub hpk hpg
      rwa [show k+x-(k-x)=2*x by omega] at this
  have hpx : p∣x := (hp.dvd_mul.mp hp2x).elim (fun hp2 => hp2.trans hx) id
  have hpsq := hpx.trans (dvd_pow_self x (by decide : 2≠0))
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpsq).mpr hpF)

private theorem gcd_product {f a b : ℕ} (hc : (f.gcd a).Coprime (f.gcd b)) :
    f.gcd (a*b) = f.gcd a * f.gcd b := by
  apply Nat.dvd_antisymm
  · obtain ⟨r,s,hr,hs,h⟩ := dvd_mul.mp (Nat.gcd_dvd_right f (a*b))
    have hf := Nat.gcd_dvd_left f (a*b)
    rw [h] at hf ⊢
    exact mul_dvd_mul (Nat.dvd_gcd ((dvd_mul_right r s).trans hf) hr)
      (Nat.dvd_gcd ((dvd_mul_left s r).trans hf) hs)
  · apply hc.mul_dvd_of_dvd_of_dvd
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _))

/-- The common factor of two sums of squares splits exactly, including all prime powers,
into pairwise coprime factors belonging to the two signs. -/
theorem upper_split {k x : ℕ} (hx : 2∣x) :
    (k^2+1).gcd (x^2+1) = (x^2+1).gcd (k+x) * (x^2+1).gcd (k.dist x) ∧
    ((x^2+1).gcd (k+x)).Coprime ((x^2+1).gcd (k.dist x)) := by
  have hc := sign_coprime (k:=k) hx
  refine ⟨?_,hc⟩
  rw [←gcd_product hc]
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
    have ha := Nat.gcd_dvd_left (k^2+1) (x^2+1)
    have hb := Nat.gcd_dvd_right (k^2+1) (x^2+1)
    rcases diff_cases k x with h|h
    · exact (Nat.dvd_add_iff_left ha).mpr (h ▸ hb)
    · exact (Nat.dvd_add_iff_left hb).mpr (h ▸ ha)
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_left _ _)
    have ha := Nat.gcd_dvd_left (x^2+1) ((k+x)*(k.dist x))
    have hb := Nat.gcd_dvd_right (x^2+1) ((k+x)*(k.dist x))
    rcases diff_cases k x with h|h
    · exact (Nat.dvd_add_iff_right hb).mpr (h ▸ ha)
    · exact h ▸ Nat.dvd_add hb ha

private theorem neighbors_coprime {x : ℕ} (hx : 2∣x) (hpos : 0<x) :
    (x^2-1).Coprime (x^2+1) := by
  by_contra h
  obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hle := Nat.one_le_pow 2 x hpos
  have hd := Nat.dvd_sub hb ha
  rw [show x^2+1-(x^2-1)=2 by omega] at hd
  have hpx := (hd.trans hx).trans (dvd_pow_self x (by decide : 2≠0))
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpx).mpr hb)

private theorem period_div {k u : ℕ} (he : orderOf (2:ZMod (k^2+1))=2^(u+2)) :
    let x := (2:ℕ)^(2^u)
    k^2+1 ∣ (x^2-1)*(x^2+1) := by
  let x := (2:ℕ)^(2^u)
  change k^2+1∣(x^2-1)*(x^2+1)
  have hh := (order_test (k^2+1) (2^(u+2))).mp (by rw [he])
  have hpow : (2:ℕ)^(2^(u+2))=(x^2)^2 := by dsimp [x]; rw [pow_succ 2 (u+1),pow_succ 2 u,pow_mul,pow_mul]
  have h1 : 1≤x^2 := Nat.one_le_pow 2 x (by dsimp [x]; positivity)
  have h2 := Nat.sub_add_cancel h1
  rw [hpow,show (x^2)^2-1=(x^2-1)*(x^2+1) by
    apply Nat.sub_eq_of_eq_add; generalize x^2-1=y at h2 ⊢; rw [←h2]; ring] at hh
  exact hh

/-- At the exact dyadic order of the quadratic successor, its three factors are
the lower-order part and the two signed parts of its highest Fermat layer. -/
theorem decomposition {k u : ℕ} (he : orderOf (2:ZMod (k^2+1))=2^(u+2)) :
    let x := (2:ℕ)^(2^u)
    let N := k^2+1
    N = N.gcd (x^2-1) * ((x^2+1).gcd (k+x) * (x^2+1).gcd (k.dist x)) := by
  let x := (2:ℕ)^(2^u)
  have hx : 2∣x := dvd_pow_self _ (pow_ne_zero u (by decide))
  have hp : 0<x := by dsimp [x]; positivity
  change k^2+1 = _ * _
  rw [←(upper_split (k:=k) hx).1,←(neighbors_coprime hx hp).gcd_mul, Nat.gcd_eq_left (period_div he)]

private theorem gcd_square_coprime (k x : ℕ) : (k.gcd x).Coprime (k^2+1) := by
  by_contra h
  obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hpk := (ha.trans (Nat.gcd_dvd_left _ _)).trans (dvd_pow_self k (by decide : 2≠0))
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpk).mpr hb)

private theorem upper_when_no_lower {k u : ℕ} (he : orderOf (2:ZMod (k^2+1))=2^(u+2))
    (hlo : (k^2+1).gcd (((2:ℕ)^(2^u))^2-1)=1) :
    k^2+1 ∣ ((2:ℕ)^(2^u))^2+1 := by
  let x := (2:ℕ)^(2^u)
  have hx : 2∣x := dvd_pow_self _ (pow_ne_zero u (by decide))
  have H := decomposition he
  change k^2+1 = (k^2+1).gcd (x^2-1) * _ at H
  rw [←(upper_split (k:=k) hx).1,hlo,one_mul] at H
  exact H ▸ Nat.gcd_dvd_right _ _

private theorem lower_witness {k u : ℕ} (hlo : (k^2+1).gcd (((2:ℕ)^(2^u))^2-1)≠1) :
    ∃ p : ℕ, p.Prime ∧ p∣k^2+1 ∧ orderOf (2:ZMod p)∣2^(u+1) := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hlo
  refine ⟨p,hp,hd.trans (Nat.gcd_dvd_left _ _),(order_test _ _).mpr ?_⟩
  rw [pow_succ 2 u,pow_mul]
  exact hd.trans (Nat.gcd_dvd_right _ _)

/-- If the entire successor comes from the highest layer, its two square roots
must be separated by more than the common dyadic divisor times the smaller root. -/
theorem full_upper_window {k x : ℕ} (hk : 0<k) (hx : k≠x) (hd : k^2+1∣x^2+1) :
    k.gcd x * k < x := by
  have hle := Nat.le_of_dvd (by positivity : 0<x^2+1) hd
  have hlt : k<x := by
    by_contra! h
    have h' : x<k := by omega
    have hs := Nat.pow_lt_pow_left h' (by decide : 2≠0)
    omega
  let g := k.gcd x
  have hgk : g^2∣k^2 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) _
  have hgx : g^2∣x^2 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ _) _
  have hN : k^2+1∣x^2-k^2 := by
    have H := Nat.dvd_sub hd (dvd_refl (k^2+1))
    simpa using H
  have hgN := (gcd_square_coprime k x).pow_left 2
  have hprod := hgN.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hgx hgk) hN
  have hsq := Nat.pow_lt_pow_left hlt (by decide : 2≠0)
  have H := Nat.le_of_dvd (by omega : 0<x^2-k^2) hprod
  have H' := Nat.sub_add_cancel hsq.le
  change g*k<x
  by_contra! hn
  have h := Nat.pow_le_pow_left hn 2
  have hkpos : 0<k^2 := by positivity
  nlinarith only [h,H,H',hkpos]

/-- The small-root window forces a distinct lower-order prime in addition to
the obligatory prime of exact order. -/
theorem lower_prime_in_window {k u : ℕ} (hk : 0<k) (he : orderOf (2:ZMod (k^2+1))=2^(u+2))
    (hne : k≠2^(2^u)) (hwin : (2:ℕ)^(2^u)≤k.gcd (2^(2^u))*k) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣k^2+1 ∧ q∣k^2+1 ∧
      orderOf (2:ZMod p)∣2^(u+1) ∧ orderOf (2:ZMod q)=2^(u+2) := by
  have hlo : (k^2+1).gcd (((2:ℕ)^(2^u))^2-1)≠1 := by
    intro h
    exact (Nat.not_lt_of_ge hwin) (full_upper_window hk hne (upper_when_no_lower he h))
  obtain ⟨p,hp,hpN,hpo⟩ := lower_witness hlo
  obtain ⟨q,hq,hqN,hqo⟩ := HaslerLocalWitness.dyadic_exact (by omega : 0<u+2) he
  refine ⟨p,q,hp,hq,?_,hpN,hqN,hpo,hqo⟩
  rintro rfl
  rw [hqo] at hpo
  have hle := Nat.le_of_dvd (Nat.two_pow_pos (u+1)) hpo
  rw [pow_succ 2 (u+1)] at hle
  have hpos := Nat.two_pow_pos (u+1)
  omega

private theorem sign_has_prime {n d g : ℕ} (hd : 0<d) (hN : n∣d)
    (hg : g∣d) (hc : g.Coprime n) (hsmall : d<g*n) : False := by
  exact (Nat.not_le_of_gt hsmall) (Nat.le_of_dvd hd (hc.mul_dvd_of_dvd_of_dvd hg hN))

/-- Above the signed-factor threshold either a lower-order prime occurs, or
two different primes of full order occur, one at each sign of the square root. -/
theorem signed_witnesses {k u : ℕ} (hk : 0<k) (he : orderOf (2:ZMod (k^2+1))=2^(u+2))
    (hne : k≠2^(2^u)) (hwin : k+2^(2^u)<k.gcd (2^(2^u))*(k^2+1)) :
    (∃ p : ℕ, p.Prime ∧ p∣k^2+1 ∧ orderOf (2:ZMod p)∣2^(u+1)) ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣k^2+1 ∧ q∣k^2+1 ∧
      p∣k+2^(2^u) ∧ q∣k.dist (2^(2^u)) ∧
      orderOf (2:ZMod p)=2^(u+2) ∧ orderOf (2:ZMod q)=2^(u+2)) := by
  let x := (2:ℕ)^(2^u)
  let f := x^2+1
  let N := k^2+1
  let A := f.gcd (k+x)
  let B := f.gcd (k.dist x)
  let g := k.gcd x
  have hx : 2∣x := dvd_pow_self _ (pow_ne_zero u (by decide))
  have hX : 0<x := by dsimp [x]; positivity
  by_cases hl : N.gcd (x^2-1)=1
  · right
    have hN : N=A*B := by
      have H := decomposition he
      change N=N.gcd (x^2-1)*(A*B) at H
      simpa [hl] using H
    have hgk : g∣k := Nat.gcd_dvd_left _ _
    have hgx : g∣x := Nat.gcd_dvd_right _ _
    have hgdiff : g∣k.dist x := by
      rcases le_total k x with h|h
      · rw [Nat.dist_eq_sub_of_le h]; exact Nat.dvd_sub hgx hgk
      · rw [Nat.dist_eq_sub_of_le_right h]; exact Nat.dvd_sub hgk hgx
    have hd : 0<k.dist x ∧ k.dist x≤k+x := by
      change k≠x at hne
      rcases le_total k x with h|h
      · rw [Nat.dist_eq_sub_of_le h]; omega
      · rw [Nat.dist_eq_sub_of_le_right h]; omega
    have hc : g.Coprime N := gcd_square_coprime k x
    have hA : A≠1 := by
      intro h
      rw [h,one_mul] at hN
      exact sign_has_prime hd.1 (hN ▸ Nat.gcd_dvd_right _ _) hgdiff hc (hd.2.trans_lt hwin)
    have hB : B≠1 := by
      intro h
      rw [h,mul_one] at hN
      exact sign_has_prime (by omega : 0<k+x) (hN ▸ Nat.gcd_dvd_right _ _)
        (Nat.dvd_add hgk hgx) hc hwin
    obtain ⟨p,hp,hpA⟩ := Nat.exists_prime_and_dvd hA
    obtain ⟨q,hq,hqB⟩ := Nat.exists_prime_and_dvd hB
    have hAN : A∣N := hN ▸ dvd_mul_right _ _
    have hBN : B∣N := hN ▸ dvd_mul_left _ _
    refine ⟨p,q,hp,hq,?_,hpA.trans hAN,
      hqB.trans hBN,hpA.trans (Nat.gcd_dvd_right _ _),
      hqB.trans (Nat.gcd_dvd_right _ _),top_order hp (hpA.trans (Nat.gcd_dvd_left _ _)),
      top_order hq (hqB.trans (Nat.gcd_dvd_left _ _))⟩
    rintro rfl
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpA,hqB⟩) (sign_coprime hx)
  · exact Or.inl (lower_witness hl)

/-- Any prime-power quadratic successor has to meet the stronger quadratic
signed-root threshold, even when its exponent is greater than one. -/
theorem prime_power_window {k u p a : ℕ} (hk : 0<k)
    (he : orderOf (2:ZMod (k^2+1))=2^(u+2)) (hne : k≠2^(2^u)) (hp : p.Prime)
    (hn : k^2+1=p^a) : k.gcd (2^(2^u))*(k^2+1) ≤ k+2^(2^u) := by
  have hall : ∀ q : ℕ, q.Prime → q∣k^2+1 → q=p := by
    intro q hq hd
    rw [hn] at hd
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
  by_contra! h
  rcases signed_witnesses hk he hne h with ⟨q,hq,hqN,hqo⟩|⟨q,r,hq,hr,hqr,hqN,hrN,_⟩
  · obtain ⟨r,hr,hrN,hro⟩ := HaslerLocalWitness.dyadic_exact (by omega : 0<u+2) he
    have heq : q=r := (hall q hq hqN).trans (hall r hr hrN).symm
    rw [heq,hro] at hqo
    have H := Nat.le_of_dvd (Nat.two_pow_pos (u+1)) hqo
    rw [pow_succ 2 (u+1)] at H
    have := Nat.two_pow_pos (u+1)
    omega
  · exact hqr ((hall q hq hqN).trans (hall r hr hrN).symm)

end HaslerQuadraticSigns
#print axioms HaslerQuadraticSigns.upper_split
#print axioms HaslerQuadraticSigns.decomposition
#print axioms HaslerQuadraticSigns.full_upper_window
#print axioms HaslerQuadraticSigns.lower_prime_in_window
#print axioms HaslerQuadraticSigns.signed_witnesses
#print axioms HaslerQuadraticSigns.prime_power_window