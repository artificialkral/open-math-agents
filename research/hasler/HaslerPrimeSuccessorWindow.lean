import HaslerPrimeResidue
import HaslerComplementAllIndices

namespace HaslerPrimeSuccessorWindow
open private order_test from HaslerOrderInterface

/-- For a prime of the form k²+1 the four fourth roots of unity are
1, -1, k and -k. Their ordinary integer representatives give a gap for
powers of two at every nonpower k. -/
theorem fourth_gap {k s : ℕ} (hk : 1 < k) (hq : (k^2+1).Prime)
    (hnp : ¬∃ a : ℕ, k=2^a) (hs : 0 < s) (hsmall : 2^s+k < k^2+1) :
    ¬k^2+1 ∣ 2^(4*s)-1 := by
  let q := k^2+1
  let : Fact q.Prime := ⟨hq⟩
  let a := (2:ℕ)^s
  have ha : 1 < a := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hs.ne'
  change a+k < q at hsmall
  intro h
  have hpow := orderOf_dvd_iff_pow_eq_one.mp ((order_test q (4*s)).mpr h)
  rw [mul_comm 4 s,pow_mul] at hpow
  have he : (a:ZMod q)^4=1 := by simpa only [a,Nat.cast_pow,Nat.cast_ofNat] using hpow
  have hi : (k:ZMod q)^2+1=0 := by
    have hh := (ZMod.natCast_eq_zero_iff (k^2+1) q).mpr (dvd_refl q)
    push_cast at hh
    exact hh
  have hz : ((a:ZMod q)-1)*((a:ZMod q)+1)*(((a:ZMod q)-k)*((a:ZMod q)+k))=0 := by
    linear_combination he-((a:ZMod q)^2-1)*hi
  rcases mul_eq_zero.mp hz with h|h
  · rcases mul_eq_zero.mp h with h|h
    · have ha1 : a ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff a 1 q).mp (by simpa only [Nat.cast_one] using sub_eq_zero.mp h)
      exact ha.ne' (ha1.eq_of_lt_of_lt (by omega) (by omega))
    · have hd : q ∣ a+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast;exact h)
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega) hd
  · rcases mul_eq_zero.mp h with h|h
    · have hak := (ZMod.natCast_eq_natCast_iff a k q).mp (sub_eq_zero.mp h)
      exact hnp ⟨s,(hak.eq_of_lt_of_lt (by omega) (by omega)).symm⟩
    · have hd : q ∣ a+k := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast;exact h)
      exact Nat.not_dvd_of_pos_of_lt (by omega) hsmall hd

/-- Simultaneous automatic avoidance up to the entire predecessor period.
The two primality hypotheses suffice. No Hasler divisibility, power-residue
condition at the quadratic successor, or exact predecessor order is assumed. -/
theorem both_avoid {k p t : ℕ} (ht : 5 ≤ t) (hp : p.Prime) (ho : p ≠ 2)
    (hk : k=2^t*p) (hF : 2^(2^(t-1))+1 ∣ k-1)
    (hr : (k+1).Prime) (hq : (k^2+1).Prime) :
    let D := 2^t
    D < p ∧ p ∣ orderOf (2:ZMod (k+1)) ∧
      ∀ s : ℕ, 0 < s → s ≤ D → ((k+1)*(k^2+1)).Coprime (2^(4*s)-1) := by
  let b := 2^(t-1)
  let Y := 2^b
  let D := 2^t
  have hD : 1 < D := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : t ≠ 0)
  have hk1 : 1 < k := hk ▸ hD.trans_le (Nat.le_mul_of_pos_right _ hp.pos)
  have hb : 0 < b := by dsimp [b];positivity
  have hY : 1 < Y := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hb.ne'
  have htwo : b*2=D := by change 2^(t-1)*2=2^t;rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ t)]
  have hy2 : 2^D=Y^2 := by change 2^D=(2^b)^2;rw [←pow_mul,htwo]
  obtain ⟨A,hA⟩ := hF
  have hApos : 0 < A := by
    by_contra! h
    rw [show A=0 by omega,mul_zero] at hA
    omega
  have hform : k=A*(Y+1)+1 := by rw [mul_comm,←hA];omega
  have hlo : Y+1 ≤ k-1 := Nat.le_of_dvd (by omega) ⟨A,hA⟩
  have htlarge (n : ℕ) (hn : 5 ≤ n) : n*2 ≤ 2^(n-1) := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [show n+1-1=(n-1)+1 by omega,pow_succ];omega
  have hYbig : D^2 ≤ Y := by change (2^t)^2 ≤ 2^b;rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (htlarge t ht)
  have hDp : D < p := by
    by_contra! hh
    have he := Nat.mul_le_mul_left D hh
    change k=D*p at hk
    rw [←hk,←pow_two] at he
    omega
  have hnp : ¬∃ a : ℕ, k=2^a := by
    rintro ⟨a,ha⟩
    have hpd : p ∣ 2^a := ha ▸ hk ▸ dvd_mul_left _ _
    exact ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpd))
  let r := k+1
  let : Fact r.Prime := ⟨hr⟩
  have hkodd : (2:ZMod r) ≠ 0 := fun h ↦ Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by dsimp [r];omega)
    ((ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h))
  have hpass : orderOf (2:ZMod r) ∣ k := by simpa only [r,Nat.add_sub_cancel] using ZMod.orderOf_dvd_card_sub_one hkodd
  have hout := (HaslerTerminalSuccessors.neither_internal hY (dvd_pow_self 2 hb.ne') hApos hform).1
  rw [←hy2] at hout
  have hrd : p ∣ orderOf (2:ZMod r) := by
    by_contra hn
    have hc := (hp.coprime_iff_not_dvd.mpr hn).symm
    exact hout ((order_test r D).mp (hc.dvd_mul_right.mp (hk ▸ hpass)))
  have hqbound : 2^D+k < k^2+1 := by
    rw [hy2]
    have hh : Y+1 ≤ k := by omega
    nlinarith only [Nat.pow_le_pow_left (by omega : Y+1 ≤ k-1) 2,Nat.sub_add_cancel hk1.le,
      congrArg (fun z : ℕ ↦ z^2) (Nat.sub_add_cancel hk1.le),hY,hh]
  refine ⟨hDp,hrd,?_⟩
  intro s hs hsD
  have hsp : ¬p ∣ s := Nat.not_dvd_of_pos_of_lt hs (hsD.trans_lt hDp)
  apply Nat.Coprime.mul_left
  · apply hr.coprime_iff_not_dvd.mpr
    intro hh
    have hpd := hrd.trans ((order_test r _).mpr hh)
    exact (hp.dvd_mul.mp hpd).elim (fun h ↦ ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ (2:ℕ)^2 from h)))) hsp
  · exact hq.coprime_iff_not_dvd.mpr (fourth_gap hk1 hq hnp hs
      ((Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hsD) k).trans_lt hqbound))

end HaslerPrimeSuccessorWindow
#print axioms HaslerPrimeSuccessorWindow.fourth_gap
#print axioms HaslerPrimeSuccessorWindow.both_avoid
