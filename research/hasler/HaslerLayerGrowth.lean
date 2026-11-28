import HaslerLocalOrderShape
import HaslerLayerPolynomial

namespace HaslerLayerGrowth

/-- A uniform threshold from a finite grid of integer divisibility bounds.
Every local order passing the successor test eventually exceeds M*2^u. -/
private theorem from_bounds {n M B : ℕ} (hn : 2 ≤ n) (hB : 0 < B)
    (circle : ∀ {u k q : ℕ}, 1 < k →
      2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1) →
      ((2 : ZMod q)^(2^u))^(2^M)=1 → q ∣ (k+1)*(k^2+1) → q ∣ B)
    (affine : ∀ {u k q a b : ℕ}, 1 < k →
      2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1) →
      0<a → a≤M → 0<b → b≤M →
      (2 : ZMod q)^b*((2 : ZMod q)^(2^u))^a=1 → q ∣ (k+1)*(k^2+1) → q ∣ B) :
    ∀ {u k q : ℕ}, B ≤ u → 1 < k → q.Prime →
      2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1) → 2^u*2^n ∣ k →
      q ∣ (k+1)*(k^2+1) → orderOf (2 : ZMod q) ∣ k →
      M*2^u < orderOf (2 : ZMod q) := by
  intro u k q hu hk hq hc hd hqs htest
  let d := orderOf (2 : ZMod q)
  by_contra! hsmall
  change d ≤ M*2^u at hsmall
  let : Fact q.Prime := ⟨hq⟩
  have full : (2 : ZMod q)^d = 1 := pow_orderOf_eq_one _
  have hnz : (2 : ZMod q) ≠ 0 := by
    intro he
    have hpos := Nat.pos_of_dvd_of_pos htest (by omega : 0<k)
    rw [he,zero_pow (show d ≠ 0 from hpos.ne')] at full
    exact zero_ne_one full
  have hdp : d ∣ q-1 := ZMod.orderOf_dvd_card_sub_one hnz
  have hqp := hq.two_le
  have hle := Nat.le_of_dvd (by omega : 0 < q-1) hdp
  have hv : B ≤ 2^u := hu.trans Nat.lt_two_pow_self.le
  rcases HaslerLocalOrderShape.small_divisor hk (by omega : 0<n) hc hd htest hsmall with ⟨e,he⟩ | ⟨a,b,ha,haM,hb,hbM,hab⟩
  · change d = 2^e at he
    have hbig : 2^e ≤ 2^(u+M) := by
      rw [←he,pow_add,mul_comm (2^u)]
      exact hsmall.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
    have hdiv : d ∣ 2^u*2^M := by
      rw [he,←pow_add]
      exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp hbig)
    have hbase : ((2 : ZMod q)^(2^u))^(2^M)=1 := by
      rw [←pow_mul]; exact orderOf_dvd_iff_pow_eq_one.mp hdiv
    have hqle := (Nat.le_of_dvd hB (circle hk hc hbase hqs)).trans hv
    apply HaslerLocalOrderShape.not_dvd_base hk hq hc hqs
    change d ∣ 2^u
    rw [he]
    exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp (by omega : 2^e ≤ 2^u))
  · change d = a*2^u+b at hab
    have hshift : (2 : ZMod q)^b*((2 : ZMod q)^(2^u))^a=1 := by
      rw [←pow_mul,←pow_add,show b+2^u*a=d by rw [hab]; ring]
      exact full
    have hqle := (Nat.le_of_dvd hB (affine hk hc ha haM hb hbM hshift hqs)).trans hv
    have hab' := Nat.mul_le_mul_right (2^u) (show 1 ≤ a from ha)
    simp only [one_mul] at hab'
    omega


/-- In each fixed strip n=t-u≥2, passing local orders at both successors
eventually exceed every fixed multiple of the full predecessor period. -/
theorem large_local_orders (n M : ℕ) (hn : 2 ≤ n) :
    ∃ U : ℕ, ∀ {u k q : ℕ}, U ≤ u → 1 < k → q.Prime →
      2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1) → 2^u*2^n ∣ k →
      q ∣ (k+1)*(k^2+1) → orderOf (2 : ZMod q) ∣ k →
      M*(2^u*2^n) < orderOf (2 : ZMod q) := by
  classical
  let H := (2:ℕ)^n
  let A := M*H
  have hH : 4 ≤ H := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn
  have h4 : 4 ∣ H := pow_dvd_pow 2 hn
  obtain ⟨T,hT,hperiod⟩ := HaslerLayerPolynomial.circle_bound hH h4 (by positivity : 0 < (2:ℕ)^A)
  have cert (i j : ℕ) := HaslerLayerPolynomial.nonunit_bound hH h4 (Nat.succ_pos i) (Nat.succ_pos j)
  choose f _ fpos hshift using cert
  let grid := ∏ i ∈ Finset.range A, ∏ j ∈ Finset.range A, f i j
  let B := T*grid
  have hgrid : 0 < grid := Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => fpos i j))
  have hB : 0 < B := Nat.mul_pos hT hgrid
  refine ⟨B,?_⟩
  intro u k q hu hk hq hc hd hqs htest
  have hresult := from_bounds (u := u) (k := k) (q := q) (M := A) hn hB (fun {u k q} hk hc hbase hqs => by
    have hp := hperiod (x := (2:ℕ)^(2^u)) hk (Nat.one_le_pow _ _ (by decide))
      (by simpa only [H,←pow_mul] using hc) (by push_cast; exact hbase) hqs
    exact hp.trans (dvd_mul_right T grid)) (fun {u k q a b} hk hc ha haM hb hbM heq hqs => by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    have hw := hshift i j (x := (2:ℕ)^(2^u)) hk (Nat.one_le_pow _ _ (by decide))
      (by simpa only [H,←pow_mul] using hc) (by push_cast; exact heq) hqs
    have hrow := Finset.dvd_prod_of_mem (f i) (Finset.mem_range.mpr (by omega : j < A))
    have hcol := Finset.dvd_prod_of_mem (fun i => ∏ j ∈ Finset.range A, f i j)
      (Finset.mem_range.mpr (by omega : i < A))
    exact hw.trans (hrow.trans (hcol.trans (dvd_mul_left grid T))))
  have hh := hresult hu hk hq hc hd hqs htest
  simpa only [A,H,mul_assoc,mul_left_comm,mul_comm] using hh

/-- Consequently every small prime divisor of a successor supplies a
countercertificate for that local test in a sufficiently high fixed strip. -/
theorem small_prime_fails (n M : ℕ) (hn : 2 ≤ n) :
    ∃ U : ℕ, ∀ {u k q : ℕ}, U ≤ u → 1 < k → q.Prime →
      2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1) → 2^u*2^n ∣ k →
      q ∣ (k+1)*(k^2+1) → q ≤ M*(2^u*2^n) → ¬orderOf (2 : ZMod q) ∣ k := by
  obtain ⟨U,hU⟩ := large_local_orders n M hn
  refine ⟨U,?_⟩
  intro u k q hu hk hq hc hd hqs hsmall hpass
  have hlarge := hU hu hk hq hc hd hqs hpass
  let : Fact q.Prime := ⟨hq⟩
  have hnz : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hp := Nat.pos_of_dvd_of_pos hpass (by omega : 0 < k)
    have hf := pow_orderOf_eq_one (2 : ZMod q)
    rw [hz] at hf
    rw [hz] at hp
    rw [zero_pow hp.ne'] at hf
    exact zero_ne_one hf
  have htwo := hq.two_le
  have hle := Nat.le_of_dvd (by omega : 0 < q-1) (ZMod.orderOf_dvd_card_sub_one hnz)
  omega

end HaslerLayerGrowth
#print axioms HaslerLayerGrowth.large_local_orders
#print axioms HaslerLayerGrowth.small_prime_fails
