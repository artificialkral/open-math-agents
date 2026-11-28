import HaslerSparseSquare

namespace HaslerSquareContinuation

private theorem root_jacobi {s : ℕ} (hs : s%4 = 2) :
    jacobiSym (s:ℤ) ((s^2)^2+1) = 1 := by
  let u := s/2
  have he : s = 2*u := by dsimp [u]; omega
  have hu : Odd u := ⟨u/2, by dsimp [u]; omega⟩
  let N := (s^2)^2+1
  change jacobiSym (s:ℤ) N = 1
  have hN : N = 16*u^4+1 := by dsimp [N]; rw [he]; ring
  have hNo : Odd N := ⟨8*u^4, by omega⟩
  have htwo : jacobiSym 2 N = 1 := by
    rw [jacobiSym.at_two hNo, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show N%8=1 by omega, show N%2=1 by omega]
  have hred : (N:ℤ) % (u:ℤ) = (1:ℤ) % u := by
    rw [hN]; push_cast
    rw [show 16*(u:ℤ)^4+1 = 1+(16*(u:ℤ)^3)*u by ring]; simp
  rw [he, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, htwo,one_mul]
  exact (jacobiSym.quadratic_reciprocity_one_mod_four' hu (by omega : N%4=1)).trans
    ((jacobiSym.mod_left' hred).trans (jacobiSym.one_left u))

private theorem square_of_short_period {q m u : ℕ} [Fact q.Prime] {x : ZMod q}
    (hqo : Odd q) (hu : Odd u) (hm : m ∣ q/2) (hx : x^(m*u) = 1) : IsSquare x := by
  by_cases hz : x = 0
  · rw [hz]; exact ⟨0,by simp⟩
  apply (ZMod.euler_criterion q hz).mpr
  let y := x^(q/2)
  change y = 1
  obtain ⟨v,hv⟩ := hm
  have hy : y^2 = 1 := by
    dsimp [y]; rw [← pow_mul,show q/2*2 = q-1 by obtain ⟨a,ha⟩ := hqo; omega]
    exact ZMod.pow_card_sub_one_eq_one hz
  have h1 : y^u = 1 := by
    dsimp [y]; rw [hv,← pow_mul,show m*v*u=m*u*v by ring,pow_mul,hx,one_pow]
  obtain ⟨a,ha⟩ := hu
  rw [ha,pow_succ,pow_mul,hy,one_pow,one_mul] at h1
  exact h1

private theorem local_signs {s q : ℕ} (hs : s%4=2) (hq : q.Prime)
    (hqd : q ∣ (s^2)^2+1) (h : (s^2)^4-1 ∣ 2^(s^2)-1) :
    ((¬IsSquare ((s:ZMod q)^2+1)) →
      q%16=9 ∧ (2:ZMod q)^(s^2/2)=1) ∧
    ((¬IsSquare ((s:ZMod q)*((s:ZMod q)^2+1))) →
      q%16=9 ∧ (2:ZMod q)^(s^2/2)=-1) := by
  letI : Fact q.Prime := ⟨hq⟩
  have hk8 : s^2%8=4 := by
    obtain ⟨a,ha⟩ : ∃ a, s=4*a+2 := ⟨s/4,by omega⟩
    rw [ha,show (4*a+2)^2=8*(2*a^2+2*a)+4 by ring]; omega
  let u := s^2/4
  have hku : s^2 = 4*u := by dsimp [u]; omega
  have hu : Odd u := ⟨u/2,by dsimp [u]; omega⟩
  have hq2 : q ≠ 2 := by
    intro hh; subst q
    have hs2 : 2 ∣ s^2 := by omega
    have hs4 := hs2.trans (dvd_pow_self (s^2) (by decide : 2 ≠ 0))
    omega
  have hqo := hq.odd_of_ne_two hq2
  have hx := (ZMod.natCast_eq_zero_iff _ q).mpr hqd
  push_cast at hx
  have hs4 : (s : ZMod q)^4 = -1 := by linear_combination hx
  have hneg : (-1:ZMod q) ≠ 1 := by
    intro heq
    have heq2 : (2 : ZMod q) = 0 := by linear_combination -heq
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp heq2))
  have hs8 : (s:ZMod q)^8 = 1 := by rw [show (8:ℕ) = 4*2 by decide,pow_mul,hs4]; ring
  have hord : orderOf (s:ZMod q) = 8 :=
    orderOf_eq_prime_pow (p := 2) (n := 2) (by change (s:ZMod q)^4 ≠ 1; rwa [hs4]) hs8
  have hsn : (s:ZMod q) ≠ 0 := by intro heq; rw [heq,zero_pow (by decide : 8 ≠ 0)] at hs8; exact zero_ne_one hs8
  have h8 : 8 ∣ q-1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hsn
  have htwo : (2:ZMod q)^(s^2) = 1 := by
    have hh := hqd.trans (HaslerPartial.square_add_one_dvd_of_divisibility h)
    have hm := (Nat.modEq_of_dvd' (Nat.one_le_pow (s^2) 2 (by decide)) hh).symm
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  let y : ZMod q := (s:ZMod q)^2+1
  let z : ZMod q := (s:ZMod q)*y
  let b : ZMod q := (2:ZMod q)^(s^2/2)
  have hb : b^2=1 := by dsimp [b]; rwa [← pow_mul,show s^2/2*2 = s^2 by omega]
  have hy2 : y^2 = 2*(s:ZMod q)^2 := by dsimp [y]; linear_combination hs4
  have hz2 : z^2 = -2 := by dsimp [z]; rw [mul_pow,hy2]; linear_combination 2*hs4
  have hye : y^(4*u) = -b := by
    rw [show 4*u=2*(s^2/2) by omega,pow_mul,hy2,mul_pow,← pow_mul]
    change b*(s:ZMod q)^(2*(s^2/2)) = -b
    obtain ⟨j,hj⟩ := hu
    rw [show 2*(s^2/2)=8*j+4 by omega,pow_add,pow_mul,hs8,one_pow,one_mul,hs4]; ring
  have hze : z^(4*u) = b := by
    rw [show 4*u=2*(s^2/2) by omega,pow_mul,hz2,Even.neg_pow (show Even (s^2/2) from ⟨u,by omega⟩)]
  have hh (x : ZMod q) (hp : (x^(4*u))^2=1) (hn : ¬IsSquare x) :
      q%16=9 ∧ x^(4*u) ≠ 1 := by
    have hq0 := hq.pos
    refine ⟨?_,fun heq => hn (square_of_short_period hqo hu (by omega : 4∣q/2) heq)⟩
    by_contra! h16
    apply hn
    apply square_of_short_period hqo hu (by omega : 8∣q/2)
    rw [show 8*u=4*u*2 by ring,pow_mul]; exact hp
  constructor
  · intro hn
    obtain ⟨h9,hn1⟩ := hh y (by rw [hye,neg_sq,hb]) hn
    exact ⟨h9,(sq_eq_one_iff.mp hb).resolve_right (fun hb' => hn1 (by rw [hye,hb',neg_neg]))⟩
  · intro hn
    obtain ⟨h9,hn1⟩ := hh z (by rw [hze,hb]) hn
    exact ⟨h9,(sq_eq_one_iff.mp hb).resolve_left (fun hb' => hn1 (hze.trans hb'))⟩

/-- For an admissible square whose root has dyadic valuation one, the
quadratic successor has two different 9 (mod 16) prime divisors. They lie
on opposite sides of the half-exponent Mersenne factorization. -/
theorem split_quadratic_successor {s : ℕ} (hs : s%4=2)
    (h : (s^2)^4-1 ∣ 2^(s^2)-1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q%16=9 ∧ r%16=9 ∧
      q ∣ (s^2)^2+1 ∧ r ∣ (s^2)^2+1 ∧
      (2:ZMod q)^(s^2/2)=1 ∧ (2:ZMod r)^(s^2/2)=-1 := by
  have hk : s^2%8=4 := by
    rw [show s=4*(s/4)+2 by omega,show (4*(s/4)+2)^2=8*(2*(s/4)^2+2*(s/4))+4 by ring]; omega
  have hj := HaslerPartial.jacobi_quadratic_successor_neg hk
  have hprod : jacobiSym ((s:ℤ)*((s^2+1:ℕ):ℤ)) ((s^2)^2+1) = -1 := by
    rw [jacobiSym.mul_left,root_jacobi hs,one_mul]; exact hj
  obtain ⟨q,hq,hqd,hjq⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
  obtain ⟨r,hr,hrd,hjr⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hprod
  have ⟨hq9,hq1⟩ := (local_signs hs hq hqd h).1 (by simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hjq)
  have ⟨hr9,hr1⟩ := (local_signs hs hr hrd h).2 (by simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hjr)
  refine ⟨q,r,hq,hr,?_,hq9,hr9,hqd,hrd,hq1,hr1⟩
  rintro rfl
  have hz : (2:ZMod q)=0 := by linear_combination hr1-hq1
  have hd := (ZMod.natCast_eq_zero_iff 2 q).mp hz
  have heq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
  omega

end HaslerSquareContinuation
#print axioms HaslerSquareContinuation.split_quadratic_successor
