import HaslerEisensteinCube

namespace HaslerEisensteinMirror
open NumberField IsCyclotomicExtension HaslerEisensteinCube

local instance : IsCyclotomicExtension {3} ℚ K := by
  let : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension (n:=3) (K:=ℚ)

/-- In the negative cubic residue class the Eisenstein root is η−w.
Negating w gives the class one modulo three of the integer obstruction. -/
theorem no_normalized_factorization (w : ℕ) (hw2 : Even w) (hw3 : w%3=2)
    (u : (𝓞 K)ˣ) (β : 𝓞 K) (hα : eta-(w:𝓞 K)=(u:𝓞 K)*β)
    (hβ2 : (2:𝓞 K)∣β-1) (hβ3 : ∃n : ℤ, (3:𝓞 K)∣β-n) : False := by
  apply HaslerEisensteinCube.no_normalized_factorization_int (-(w:ℤ)) _ _ u β _ hβ2 hβ3
  · obtain ⟨v,hv⟩ := hw2
    exact ⟨-(v:ℤ),by omega⟩
  · omega
  · simpa only [Int.cast_neg,Int.cast_natCast,sub_eq_add_neg,add_comm] using hα

theorem norm_dvd_pred {w : ℕ} (hw : 0<w) : w^2+w+1∣w^3-1 := by
  refine ⟨w-1,Nat.sub_eq_of_eq_add ?_⟩
  have h := Nat.sub_add_cancel hw
  generalize w-1=v at h ⊢
  rw [←h]; ring

/-- Every prime divisor of the mirrored norm is odd and has a primitive cubic
root given by w modulo the prime. The ramified prime 3 is absent. -/
theorem rational_primes {q w : ℕ} (hw : w%3=2) (hq : q.Prime) (hd : q∣w^2+w+1) :
    q≠2 ∧ 3∣q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hzero : (w:ZMod q)^2+w+1=0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (w:ZMod q)^3=1 := by linear_combination ((w:ZMod q)-1)*hzero
  have hx : (w:ZMod q)≠1 := by
    intro hw1
    rw [hw1] at hzero
    have h3z : (3:ZMod q)=0 := by convert hzero using 1; ring
    have hq3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h3z)
    have H := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
    rw [H] at hd
    have hmod : (w^2+w+1)%3=1 := by
      rw [Nat.add_mod, Nat.add_mod (w^2) w, Nat.pow_mod, hw]
    exact (by omega : ¬ (w^2+w+1)%3=0) (Nat.mod_eq_zero_of_dvd hd)
  have hx0 : (w:ZMod q)≠0 := by intro h; simp [h] at hpow
  have ho : orderOf (w:ZMod q)=3 := (orderOf_eq_prime_iff (x:=(w:ZMod q))).mpr ⟨hpow,hx⟩
  have hdiv := ZMod.orderOf_dvd_card_sub_one hx0
  rw [ho] at hdiv
  exact ⟨by rintro rfl; norm_num at hdiv,hdiv⟩

theorem alpha_dvd_norm (w : ℕ) : eta-(w:𝓞 K) ∣ ((w^2+w+1:ℕ):𝓞 K) := by
  refine ⟨eta^2-(w:𝓞 K),?_⟩
  push_cast
  have H := Rat.Three.eta_sq_add_eta_add_one (zeta_spec 3 ℚ K)
  have G := (zeta_spec 3 ℚ K).toInteger_cube_eq_one
  change eta^2+eta+1=0 at H
  change eta^3=1 at G
  linear_combination (w:𝓞 K)*H-G

end HaslerEisensteinMirror
#print axioms HaslerEisensteinMirror.no_normalized_factorization
#print axioms HaslerEisensteinMirror.norm_dvd_pred
#print axioms HaslerEisensteinMirror.rational_primes
#print axioms HaslerEisensteinMirror.alpha_dvd_norm