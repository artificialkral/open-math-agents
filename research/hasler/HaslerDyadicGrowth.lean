import HaslerLayerRootNorm
import HaslerFermatQuadraticLayers

namespace HaslerDyadicGrowth
open private order_test from HaslerOrderInterface

/-- A successor prime with purely dyadic order obeys a logarithmic lower
bound, uniform in both the omitted Fermat index and the layer width.
The order need not divide k for this conclusion. -/
theorem uniform {k u n q e : ℕ} (hk : 1<k) (hu : 2 ≤ u) (hn : 2 ≤ n)
    (hC : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) (hD : 2^u*2^n ∣ k)
    (hq : q.Prime) (hqs : q ∣ (k+1)*(k^2+1)) (he : orderOf (2 : ZMod q) = 2^e) :
    8*u*2^u < 43*orderOf (2 : ZMod q) := by
  let : Fact q.Prime := ⟨hq⟩
  let v := (2:ℕ)^u
  let H := (2:ℕ)^n
  let a := (2:ℕ)^(e-u)
  have hv : 0<v := by dsimp [v]; positivity
  have ha : 0<a := by dsimp [a]; positivity
  have hold : ¬orderOf (2 : ZMod q) ∣ 4*(v*H) := by
    intro hd
    have hl := HaslerFermatLinearGap.coprime_four_periods hk hn hC hD
    have hr := HaslerFermatQuadraticLayers.quadratic_coprime hk hu hn hC
    exact hq.not_dvd_one ((hl.mul_left hr).gcd_eq_one ▸ Nat.dvd_gcd hqs ((order_test q _).mp hd))
  have hperiod : 4*(v*H) = 2^(u+n+2) := by dsimp [v,H]; rw [pow_add 2 (u+n) 2,pow_add]; ring
  have hbig : u+n+3 ≤ e := by
    by_contra! hsmall
    apply hold
    rw [hperiod,he]
    exact pow_dvd_pow 2 (by omega)
  have hea : v*a = 2^e := by
    dsimp [v,a]
    rw [←pow_add,show u+(e-u)=e by omega]
  have hbase : 8*H ≤ a := by
    have hle := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show n+3 ≤ e-u by omega)
    simpa [a,H,pow_add,mul_comm] using hle
  have hq0 : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hp := pow_orderOf_eq_one (2 : ZMod q)
    rw [he,hz,zero_pow (by positivity : (2:ℕ)^e ≠ 0)] at hp
    exact zero_ne_one hp
  have hqp : v*a ≤ q-1 := by
    rw [hea,←he]
    exact Nat.le_of_dvd (by have := hq.two_le; omega) (ZMod.orderOf_dvd_card_sub_one hq0)
  have hqgt : v < q := by
    have h1 : v*1 ≤ v*a := Nat.mul_le_mul_left _ ha
    omega
  let x := (2:ℕ)^v
  have hper : (2:ZMod q)^0*(x:ZMod q)^a=1 := by
    dsimp [x]
    push_cast
    rw [pow_zero,one_mul,←pow_mul,hea,←he,pow_orderOf_eq_one]
  have hH : 4≤H := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
  have h4 : 4∣H := pow_dvd_pow 2 hn
  have hxc : x^H-1=(k-1)*(x+1) := by simpa only [x,v,H,←pow_mul] using hC
  have hsize := HaslerLayerRootNorm.affine_bound_sharp hH h4 ha hk (Nat.one_le_pow v 2 (by decide)) hxc hper hqs
  simp only [Nat.zero_add,mul_one] at hsize
  have hu' : u < 3*(H-1)+5*a :=
    (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (hqgt.trans_le hsize)
  have hcoeff : 8*u < 43*a := by omega
  rw [he,←hea]
  change 8*u*v < 43*(v*a)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hcoeff hv

/-- The complete successor product is coprime to every Mersenne number in
the indicated range of dyadic periods. -/
theorem coprime {k u n j : ℕ} (hk : 1<k) (hu : 2 ≤ u) (hn : 2 ≤ n)
    (hC : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) (hD : 2^u*2^n ∣ k)
    (hrange : 43*2^j*2^n ≤ 8*u) :
    ((k+1)*(k^2+1)).Coprime (2^(2^j*(2^u*2^n))-1) := by
  by_contra hg
  obtain ⟨q,hq,hqs,hqt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
  have hd := (order_test q _).mpr hqt
  have hpow : (2:ℕ)^j*(2^u*2^n)=2^(j+(u+n)) := by rw [pow_add 2 j (u+n),pow_add]
  obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hpow ▸ hd)
  have hbound := uniform hk hu hn hC hD hq hqs he
  have hle := Nat.le_of_dvd (by positivity : 0<(2:ℕ)^j*(2^u*2^n)) hd
  have ht := Nat.mul_le_mul_left 43 hle
  have hscale := Nat.mul_le_mul_right (2^u) hrange
  apply (Nat.not_lt_of_ge (ht.trans _)) hbound
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hscale

#print axioms coprime
#print axioms uniform
end HaslerDyadicGrowth