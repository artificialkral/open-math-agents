import HaslerDyadicGrowth

namespace HaslerSparseDyadic
open Polynomial
open private norm_product from HaslerResultantHeight
open private order_test from HaslerOrderInterface

/-- A primitive dyadic root can be tested against thin numerators.
Their norms on the unit circle depend only on j, not on H. -/
theorem anti_bound {H j m d k x : ℕ} (hH : 4≤H) (h4 : 4∣H) (hj : j=1 ∨ j=2)
    (hm : 0<m) (hme : Even m) (hk : 1<k) (hx : 1≤x)
    (hC : x^H-1=(k-1)*(x+1)) (hper : (x : ZMod d)^m = -1) (hd : d ∣ k^j+1) :
    d ≤ 2^((j+1)*m) := by
  classical
  let F : ℤ[X] := X^m+1
  let G : ℤ[X] := (X^H+X)^j+(X+1)^j
  let φ := algebraMap ℤ ℂ
  let s := (F.map φ).roots
  let f (z:ℂ) := (G.map φ).eval z
  have hfm : F.Monic := by simpa [F] using (monic_X_pow_add_C (1:ℤ) hm.ne')
  have hfdeg : F.natDegree=m := by simp [F]
  have hf (z:ℂ) : f z = (z^H+z)^j + (z+1)^j := by simp [f,G,φ]
  have hpoint (z:ℂ) (hz : z ∈ s) : ‖z‖=1 ∧ z≠-1 := by
    have hr := (mem_roots (hfm.map φ).ne_zero).mp hz
    have hzpow : z^m = -1 := by
      apply eq_neg_of_add_eq_zero_left
      simpa [IsRoot,F,φ] using hr
    have ht : z^(m*2)=1 := by rw [pow_mul,hzpow]; norm_num
    refine ⟨Complex.norm_eq_one_of_pow_eq_one ht (by positivity),?_⟩
    rintro rfl
    rw [hme.neg_one_pow] at hzpow
    norm_num at hzpow
  have htest (z:ℂ) (hz:z ∈ s) : f z ≠ 0 := by
    obtain ⟨hn,hnot⟩ := hpoint z hz
    let w := (z^H+z)/(z+1)
    have hnz : z+1≠0 := fun h => hnot (eq_neg_of_add_eq_zero_left h)
    have hw : w*(z+1)=z^H+z := div_mul_cancel₀ _ hnz
    have hgood := HaslerUnitCircle.excludes hH h4 hn hw (fun he => (hnot he).elim)
    have hjw : w^j+1 ≠ 0 := by
      rcases hj with rfl|rfl
      · rw [pow_one]
        exact fun h => hgood.1 (eq_neg_of_add_eq_zero_left h)
      · exact hgood.2
    rw [hf,←hw,mul_pow,show w^j*(z+1)^j+(z+1)^j=(w^j+1)*(z+1)^j by ring]
    exact mul_ne_zero hjw (pow_ne_zero _ hnz)
  let T := F.resultant G
  have hprod : φ T=(s.map f).prod := by
    have ht := resultant_eq_prod_eval (F.map φ) (G.map φ) G.natDegree natDegree_map_le (IsAlgClosed.splits _)
    rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ),
      resultant_map_map,(hfm.map φ).leadingCoeff,one_pow,one_mul] at ht
    exact ht
  have hT : T ≠ 0 := by
    intro he
    have hz : (s.map f).prod=0 := by rw [←hprod,he,map_zero]
    obtain ⟨z,hz,hf0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    exact htest z hz hf0
  have hbound : ∀ z ∈ s, ‖f z‖ ≤ (2:ℝ)^(j+1) := by
    intro z hz
    have hnorm := (hpoint z hz).1
    have ha : ‖z^H+z‖ ≤ 2 := by
      apply (norm_add_le _ _).trans
      rw [norm_pow,hnorm,one_pow]; norm_num
    have hb : ‖z+1‖ ≤ 2 := by
      apply (norm_add_le _ _).trans
      rw [norm_one,hnorm]; norm_num
    rw [hf]
    apply (norm_add_le _ _).trans
    rw [norm_pow,norm_pow,pow_succ]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) ha j,pow_le_pow_left₀ (norm_nonneg _) hb j]
  have hbnd := norm_product s f _ hbound
  have hcard : s.card ≤ m := ((card_roots' _).trans natDegree_map_le).trans hfdeg.le
  have hr := hbnd.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.mul_le_mul_right (j+1) hcard))
  rw [←hprod] at hr
  change ‖(T:ℂ)‖ ≤ _ at hr
  rw [Complex.norm_intCast] at hr
  have hi : |T| ≤ ((2 ^ ((j+1)*m) : ℕ):ℤ) := by rw [Nat.mul_comm]; exact_mod_cast hr
  have hB : T.natAbs ≤ 2^((j+1)*m) := by exact_mod_cast (show (T.natAbs:ℤ)≤_ from (Int.natCast_natAbs T) ▸ hi)
  have hknat : k*(x+1)=x^H+x := by
    have := Nat.sub_add_cancel hk.le
    have := Nat.sub_add_cancel (Nat.one_le_pow H x hx)
    nlinarith
  have hkr : (k:ZMod d)*((x:ZMod d)+1)=(x:ZMod d)^H+x := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one] using congrArg (fun i:ℕ => (i:ZMod d)) hknat
  have hd0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hd0
  have hFx : aeval (x:ZMod d) F=0 := by simp [F,hper]
  have hGx : aeval (x:ZMod d) G=0 := by
    simp only [G,map_add,map_pow,aeval_X,map_one]
    rw [←hkr,mul_pow]
    linear_combination ((x:ZMod d)+1)^j * hd0
  obtain ⟨U,V,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant F G le_rfl le_rfl (Or.inl (hfdeg ▸ hm.ne'))
  have hev := congrArg (aeval (x:ZMod d) : ℤ[X] →ₐ[ℤ] ZMod d) he
  simp only [map_add,map_mul,hFx,hGx,zero_mul,zero_add,aeval_C] at hev
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd T d).mp hev.symm
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hT) (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv)).trans hB

/-- The dyadic lower bound distinguishes the linear and quadratic successors. -/
theorem single {k u n q e j : ℕ} (hk : 1<k) (hu : 2 ≤ u) (hn : 2 ≤ n)
    (hC : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) (hD : 2^u*2^n ∣ k)
    (hq : q.Prime) (hj : j=1 ∨ j=2) (hqs : q ∣ k^j+1)
    (he : orderOf (2 : ZMod q) = 2^e) :
    2*u*2^u < (j+1)*orderOf (2 : ZMod q) := by
  let : Fact q.Prime := ⟨hq⟩
  let v := (2:ℕ)^u
  let H := (2:ℕ)^n
  let m := (2:ℕ)^(e-u-1)
  have hv : 0<v := by dsimp [v]; positivity
  have hm : 0<m := by dsimp [m]; positivity
  have hcop : (k^j+1).Coprime (2^(4*(v*H))-1) := by
    rcases hj with rfl | rfl
    · simpa only [pow_one] using HaslerFermatLinearGap.coprime_four_periods hk hn hC hD
    · exact HaslerFermatQuadraticLayers.quadratic_coprime hk hu hn hC
  have hold : ¬orderOf (2 : ZMod q) ∣ 4*(v*H) := by
    intro hd
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqs ((order_test q _).mp hd))
  have hperiod : 4*(v*H) = 2^(u+n+2) := by dsimp [v,H]; rw [pow_add 2 (u+n) 2,pow_add]; ring
  have hbig : u+n+3 ≤ e := by
    by_contra! hsmall
    apply hold
    rw [hperiod,he]
    exact pow_dvd_pow 2 (by omega)
  have hea : v*m*2 = 2^e := by
    dsimp [v,m]
    rw [←pow_add,←pow_succ,show u+(e-u-1)+1=e by omega]
  have hme : Even m := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : e-u-1≠0))
  have hq0 : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hp := pow_orderOf_eq_one (2 : ZMod q)
    rw [he,hz,zero_pow (by positivity : (2:ℕ)^e ≠ 0)] at hp
    exact zero_ne_one hp
  have hqp : v*m*2 ≤ q-1 := by
    rw [hea,←he]
    exact Nat.le_of_dvd (by have := hq.two_le; omega) (ZMod.orderOf_dvd_card_sub_one hq0)
  have hqgt : v < q := by
    have h1 : v*1 ≤ v*m := Nat.mul_le_mul_left _ hm
    omega
  let x := (2:ℕ)^v
  have hcast : (x:ZMod q)=(2:ZMod q)^v := by dsimp [x]; push_cast; rfl
  have hper : (x:ZMod q)^m=-1 := by
    have hh : ((x:ZMod q)^m)^2=1 := by rw [hcast,←pow_mul,←pow_mul,←Nat.mul_assoc,hea,←he,pow_orderOf_eq_one]
    refine (sq_eq_one_iff.mp hh).resolve_left ?_
    intro hbad
    rw [hcast,←pow_mul] at hbad
    have hd := Nat.le_of_dvd (Nat.mul_pos hv hm) (orderOf_dvd_of_pow_eq_one hbad)
    rw [he,←hea] at hd
    have hp := Nat.mul_pos hv hm
    omega
  have hH : 4≤H := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
  have h4 : 4∣H := pow_dvd_pow 2 hn
  have hxc : x^H-1=(k-1)*(x+1) := by simpa only [x,v,H,←pow_mul] using hC
  have hsize := anti_bound hH h4 hj hm hme hk (Nat.one_le_pow v 2 (by decide)) hxc hper hqs
  have hu' : u < (j+1)*m :=
    (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (hqgt.trans_le hsize)
  rw [he,←hea]
  change 2*u*v < (j+1)*(v*m*2)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hu' (Nat.mul_pos hv (by decide : 0<2))

theorem uniform {k u n q e : ℕ} (hk : 1<k) (hu : 2 ≤ u) (hn : 2 ≤ n)
    (hC : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) (hD : 2^u*2^n ∣ k)
    (hq : q.Prime) (hqs : q ∣ (k+1)*(k^2+1)) (he : orderOf (2 : ZMod q) = 2^e) :
    2*u*2^u < 3*orderOf (2 : ZMod q) := by
  rcases hq.dvd_mul.mp hqs with hl|hr
  · have h := single hk hu hn hC hD hq (j:=1) (Or.inl rfl) (by simpa using hl) he
    omega
  · simpa using single hk hu hn hC hD hq (j:=2) (Or.inr rfl) hr he

theorem coprime {k u n i : ℕ} (hk : 1<k) (hu : 2 ≤ u) (hn : 2 ≤ n)
    (hC : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) (hD : 2^u*2^n ∣ k)
    (hrange : 3*2^i*2^n ≤ 2*u) :
    ((k+1)*(k^2+1)).Coprime (2^(2^i*(2^u*2^n))-1) := by
  by_contra hg
  obtain ⟨q,hq,hqs,hqt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
  have hd := (order_test q _).mpr hqt
  have hpow : (2:ℕ)^i*(2^u*2^n)=2^(i+(u+n)) := by rw [pow_add 2 i (u+n),pow_add]
  obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hpow ▸ hd)
  have hbound := uniform hk hu hn hC hD hq hqs he
  have hle := Nat.le_of_dvd (by positivity : 0<(2:ℕ)^i*(2^u*2^n)) hd
  have ht := Nat.mul_le_mul_left 3 hle
  have hscale := Nat.mul_le_mul_right (2^u) hrange
  apply (Nat.not_lt_of_ge (ht.trans _)) hbound
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hscale

#print axioms anti_bound
#print axioms single
#print axioms uniform
#print axioms coprime
end HaslerSparseDyadic