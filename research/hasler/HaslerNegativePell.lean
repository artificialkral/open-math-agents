import HaslerDyadicSquareClass
import Batteries.Tactic.OpenPrivate

namespace HaslerNegativePell
open private common_form from HaslerDyadicSquareClass

/-- Dividing a negative Pell solution by the square of a smaller
negative Pell unit produces a signed solution with smaller absolute
first coordinate and preserves that coordinate modulo 2a. -/
private theorem descent {a c x y d : ℤ} (ha : 0<a) (hax : a<x)
    (hc : 0<c) (hy : 0<y) (hd : 0<d)
    (haC : a^2+1=d*c^2) (hxY : x^2+1=d*y^2) :
    ∃ U V w : ℤ, U^2+1=d*V^2 ∧ -x<U ∧ U<x ∧ U=x+2*a*w := by
  let z := d*c*y
  let U := (2*a^2+1)*x-2*a*z
  let V := (2*a^2+1)*y-2*a*c*x
  have hz : 0<z := mul_pos (mul_pos hd hc) hy
  have hx : 0<x := ha.trans hax
  have hz2 : z^2=(a^2+1)*(x^2+1) := by dsimp [z]; rw [haC,hxY]; ring
  have hlo : a*x<z := by
    apply (sq_lt_sq₀ (mul_nonneg ha.le hx.le) hz.le).mp
    rw [hz2]; nlinarith only [sq_nonneg a,sq_nonneg x]
  have hup : a*z<(a^2+1)*x := by
    apply (sq_lt_sq₀ (mul_nonneg ha.le hz.le) (by positivity)).mp
    have hsq := (sq_lt_sq₀ ha.le hx.le).mpr hax
    have hprod := mul_pos (show 0<a^2+1 by positivity) (sub_pos.mpr hsq)
    rw [mul_pow,hz2]
    nlinarith only [hprod]
  have hu : (2*a^2+1)^2-d*(2*a*c)^2=1 := by
    linear_combination 4*a^2*haC
  have hnorm : U^2+1=d*V^2 := by
    have h : U^2-d*V^2=((2*a^2+1)^2-d*(2*a*c)^2)*(x^2-d*y^2) := by
      dsimp [U,V,z]; ring
    rw [hu,one_mul] at h
    linear_combination h+hxY
  refine ⟨U,V,a*x-z,hnorm,?_,?_,?_⟩
  · dsimp [U]; nlinarith only [hup]
  · dsimp [U]; nlinarith only [mul_lt_mul_of_pos_left hlo ha]
  · dsimp [U]; ring

private theorem odd_multiple {d a c : ℕ} (hd : 1<d) (ha : 0<a) (hc : 0<c)
    (haC : a^2+1=d*c^2)
    (hmin : ∀ x y : ℕ, 0<x → x^2+1=d*y^2 → a≤x) {x y : ℕ} (hx : 0<x)
    (hxY : x^2+1=d*y^2) : ∃ j : ℤ, (x:ℤ)=a*(2*j+1) := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    have hax := hmin x y hx hxY
    by_cases heq : a=x
    · exact ⟨0,by simp [heq]⟩
    have hy : 0<y := by
      by_contra! hh
      rw [show y=0 by omega,zero_pow (by decide : 2≠0),mul_zero] at hxY
      omega
    obtain ⟨U,V,w,hsol,hlo,hhi,hw⟩ := descent (a:=(a:ℤ)) (x:=(x:ℤ)) (y:=(y:ℤ))
      (c:=(c:ℤ)) (d:=(d:ℤ)) (by exact_mod_cast ha)
      (by exact_mod_cast (show a<x by omega)) (by exact_mod_cast hc)
      (by exact_mod_cast hy) (by exact_mod_cast hd.le) (by exact_mod_cast haC) (by exact_mod_cast hxY)
    have hnat : U.natAbs^2+1=d*V.natAbs^2 := by
      zify
      simp only [sq_abs]
      exact hsol
    have hu : 0<U.natAbs := by
      by_contra! hz
      rw [show U.natAbs=0 by omega,zero_pow (by decide : 2≠0),zero_add] at hnat
      exact (by omega : ¬d≤1) ((Nat.dvd_one.mp (hnat ▸ dvd_mul_right _ _)).le)
    have hlt : U.natAbs<x := by
      zify
      exact abs_lt.mpr ⟨hlo,hhi⟩
    obtain ⟨j,hj⟩ := ih U.natAbs hlt hu hnat
    rw [Int.natCast_natAbs] at hj
    by_cases hsgn : 0≤U
    · rw [abs_of_nonneg hsgn] at hj
      exact ⟨j-w,by linear_combination hj-hw⟩
    · rw [abs_of_neg (by omega : U<0)] at hj
      exact ⟨-j-1-w,by linear_combination -hj-hw⟩

/-- If k²+1 and (2^b)²+1 share their rational square class, then k
is an odd multiple of 2^b. The larger binary coordinate is impossible. -/
theorem orientation {k b : ℕ} (hk : 0<k) (hs : IsSquare ((k^2+1)*((2^b)^2+1))) :
    ∃ m : ℕ, Odd m ∧ k=2^b*m := by
  classical
  let X := (2:ℕ)^b
  have hx : 0<X := pow_pos (by decide) _
  obtain ⟨d,y,z,hd,hy,hz,hkY,hxZ⟩ := common_form (by positivity : 0<k^2+1)
    (by positivity : 0<X^2+1) hs
  have hd' : 1<d := by
    by_contra! hh
    rw [show d=1 by omega,one_mul] at hkY
    by_cases hle : y≤k
    · have h := Nat.pow_le_pow_left hle 2; omega
    · have h := Nat.pow_le_pow_left (show k+1≤y by omega) 2
      nlinarith only [hkY,h,hk]
  let P := fun x : ℕ => 0<x ∧ ∃ y : ℕ, x^2+1=d*y^2
  have hP : ∃ x, P x := ⟨k,hk,y,hkY⟩
  let a := Nat.find hP
  obtain ⟨ha,c,hc⟩ := Nat.find_spec hP
  change 0<a at ha
  change a^2+1=d*c^2 at hc
  have hcp : 0<c := by by_contra! hh; rw [show c=0 by omega,zero_pow (by decide : 2≠0),mul_zero] at hc; omega
  have hm (s t : ℕ) (hp : 0<s) (hf : s^2+1=d*t^2) : a≤s :=
    Nat.find_min' hP ⟨hp,t,hf⟩
  obtain ⟨j,hj⟩ := odd_multiple hd' ha hcp hc hm hx hxZ
  obtain ⟨l,hl⟩ := odd_multiple hd' ha hcp hc hm hk hkY
  have hdiv : a ∣ X := by exact_mod_cast (show (a:ℤ)∣(X:ℤ) from ⟨2*j+1,hj⟩)
  obtain ⟨i,hi,hai⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hib : i=b := by
    by_contra hne
    have h2 : 2*a ∣ X := by rw [hai,←pow_succ']; exact pow_dvd_pow 2 (by omega)
    obtain ⟨v,hv⟩ := h2
    have hvi : (X:ℤ)=2*a*v := by exact_mod_cast hv
    have ha0 : (a:ℤ)≠0 := by exact_mod_cast ha.ne'
    have he := mul_left_cancel₀ ha0 (show (a:ℤ)*(2*j+1)=a*(2*v) by linear_combination -hj+hvi)
    omega
  have haX : a=X := by rw [hai,hib]
  rw [haX] at hl
  have hl0 : 0≤l := by
    by_contra! hn
    have hX0 : 0<(X:ℤ) := by exact_mod_cast hx
    have hK0 : 0<(k:ℤ) := by exact_mod_cast hk
    have hh := mul_neg_of_pos_of_neg hX0 (show 2*l+1<0 by omega)
    omega
  exact ⟨2*l.toNat+1,⟨l.toNat,rfl⟩,by exact_mod_cast (show (k:ℤ)=X*(2*(l.toNat:ℤ)+1) by simpa [Int.toNat_of_nonneg hl0] using hl)⟩

/-- Two distinct positive coordinates with the larger one a binary power
cannot have square product of their quadratic successors. -/
theorem excludes {k b : ℕ} (hk : 0<k) (hlt : k<2^b) :
    ¬IsSquare ((k^2+1)*((2^b)^2+1)) := by
  intro hs
  obtain ⟨m,hm,he⟩ := orientation hk hs
  have hle := Nat.le_mul_of_pos_right (2^b) hm.pos
  omega

end HaslerNegativePell
#print axioms HaslerNegativePell.orientation
#print axioms HaslerNegativePell.excludes