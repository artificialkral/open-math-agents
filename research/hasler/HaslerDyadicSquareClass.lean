import HaslerInternalPell
import Mathlib.NumberTheory.Pell
import Mathlib.Data.Nat.Squarefree

namespace HaslerDyadicSquareClass
open private residues from HaslerInternalPell

private theorem common_form {A B : ℕ} (ha : 0<A) (hb : 0<B) (h : IsSquare (A*B)) :
    ∃ d x y : ℕ, 0<d ∧ 0<x ∧ 0<y ∧ A=d*x^2 ∧ B=d*y^2 := by
  obtain ⟨d,x,hd,hx,had,hsd⟩ := Nat.sq_mul_squarefree_of_pos ha
  obtain ⟨f,y,hf,hy,hbf,hsf⟩ := Nat.sq_mul_squarefree_of_pos hb
  have he : IsSquare ((d*f)*((x*y)*(x*y))) := by
    convert h using 1; rw [←had,←hbf]; ring
  have hdf := IsSquare.of_mul_right (by positivity : (x*y)*(x*y)≠0) he (IsSquare.mul_self _)
  have hsame := Nat.dvd_antisymm (hsd.dvd_of_isSquare_mul hdf) (hsf.dvd_of_isSquare_mul (mul_comm d f ▸ hdf))
  exact ⟨d,x,y,hd,hx,hy,by rw [←had,mul_comm],by rw [←hbf,hsame,mul_comm]⟩

private theorem y_dvd (d : ℤ) (g : Pell.Solution₁ d) (n : ℕ) : g.y ∣ (g^n).y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Pell.Solution₁.y_mul]
    exact dvd_add (dvd_mul_left _ _) (ih.trans (dvd_mul_right _ _))

private theorem fundamental_factor {d : ℤ} {g a : Pell.Solution₁ d} (hg : Pell.IsFundamental g)
    (hx : 0<a.x) (hy : 0≤a.y) :
    ∃ c : ℕ, a.x.toNat^2-1=(g.x.toNat^2-1)*c^2 := by
  obtain ⟨n,hn⟩ := hg.eq_pow_of_nonneg hx hy
  obtain ⟨z,hz⟩ : g.y∣a.y := hn ▸ y_dvd d g n
  have hz' : a.x^2=(g.x^2-1)*z^2+1 := by
    have ha := a.prop
    rw [hz] at ha
    linear_combination ha-z^2*g.prop
  have hg1 : 1≤g.x.toNat^2 := Nat.one_le_pow _ _ (by have := hg.1; omega)
  have hnat : a.x.toNat^2=(g.x.toNat^2-1)*z.natAbs^2+1 := by
    zify [hg1]
    rw [Int.toNat_of_nonneg hx.le,Int.toNat_of_nonneg hg.x_pos.le,sq_abs]
    exact hz'
  exact ⟨z.natAbs,by omega⟩

/-- If a²−1 and an even-exponent binary Mersenne number have the same
square class, the Mersenne number divides a²−1 with square quotient.
No a priori divisibility in either direction is needed. -/
theorem orientation {a b : ℕ} (ha : 1<a) (hb : 0<b)
    (hs : IsSquare ((a^2-1)*(2^(2*b)-1))) :
    ∃ c : ℕ, a^2-1=(2^(2*b)-1)*c^2 := by
  let X := (2:ℕ)^b
  have hX : 1<X := one_lt_pow₀ (by decide) hb.ne'
  have h2 : 2^(2*b)=X^2 := by dsimp [X]; rw [mul_comm 2 b,pow_mul]
  rw [h2] at hs
  obtain ⟨d,y,z,hd,hy,hz,ha',hX'⟩ := common_form (Nat.sub_pos_of_lt (one_lt_pow₀ ha (by decide)))
    (Nat.sub_pos_of_lt (one_lt_pow₀ hX (by decide))) hs
  have hform {u v : ℕ} (hu : 1<u) (h : u^2-1=d*v^2) : (u:ℤ)^2-d*(v:ℤ)^2=1 := by
    have hx := Nat.sub_add_cancel (Nat.one_le_pow 2 u hu.le)
    have he : u^2=d*v^2+1 := by omega
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (he.trans (Nat.add_comm _ _)))
  let U := Pell.Solution₁.mk (d:= (d:ℤ)) (a:ℤ) (y:ℤ) (hform ha ha')
  let V := Pell.Solution₁.mk (d:= (d:ℤ)) (X:ℤ) (z:ℤ) (hform hX hX')
  have hux : 1<U.x := by change 1<(a:ℤ); exact_mod_cast ha
  obtain ⟨g,hg⟩ := Pell.IsFundamental.exists_of_not_isSquare (by exact_mod_cast hd : (0:ℤ)<d)
    (Pell.Solution₁.d_nonsquare_of_one_lt_x hux)
  obtain ⟨c,hc⟩ := fundamental_factor (g:=g) (a:=V) hg
    (by change 0<(X:ℤ); exact_mod_cast hX.le) (by change 0≤(z:ℤ); positivity)
  change (X:ℤ).toNat^2-1=(g.x.toNat^2-1)*c^2 at hc
  rw [Int.toNat_natCast,←h2] at hc
  have hg1 : 1<g.x.toNat := by have := hg.1; omega
  have hG := (HaslerInternalPell.square_quotient hg1 hb hc).1
  obtain ⟨m,hm⟩ := fundamental_factor (g:=g) (a:=U) hg
    (by omega) (by change 0≤(y:ℤ); positivity)
  change (a:ℤ).toNat^2-1=(g.x.toNat^2-1)*m^2 at hm
  exact ⟨m,by simpa [Int.toNat_natCast,←hG,h2,X] using hm⟩

/-- Every larger even coordinate in this square class has odd quotient
by 2^b and is at least the third positive Pell coordinate. -/
theorem even_gap {a b : ℕ} (ha : 1<a) (hea : Even a) (hb : 0<b)
    (hs : IsSquare ((a^2-1)*(2^(2*b)-1))) :
    let X := (2:ℕ)^b
    (∃ u : ℕ, Odd u ∧ a=X*u) ∧ (a=X ∨ 4*X^3 ≤ a+3*X) := by
  let X := (2:ℕ)^b
  have hx : 1<X := one_lt_pow₀ (by decide) hb.ne'
  obtain ⟨c,hc⟩ := orientation ha hb hs
  have hM : (2:ℕ)^(2*b)=X^2 := by dsimp [X]; rw [mul_comm 2 b,pow_mul]
  rw [hM] at hc
  have hp : a*a-(X*X-1)*c*c=1 := by
    have hae := Nat.sub_add_cancel (Nat.one_le_pow 2 a ha.le)
    rw [pow_two,pow_two,pow_two] at hc
    rw [pow_two] at hae
    rw [←Nat.mul_assoc] at hc
    omega
  obtain ⟨n,hn,_⟩ := Pell.eq_pell hx hp
  obtain ⟨j,hj⟩ : Odd n := by
    rcases Nat.even_or_odd n with he|ho
    · obtain ⟨j,hj⟩ := he
      have hh := (residues hx j).1
      rw [show 2*j=n by omega,←hn] at hh
      exact (hh.not_two_dvd_nat (even_iff_two_dvd.mp hea)).elim
    · exact ho
  have hmod := (residues hx j).2
  rw [show 2*j+1=n by omega,←hn] at hmod
  have hle : X≤a := by
    rw [hn]; simpa using (Pell.strictMono_x hx).monotone (show 1≤n by omega)
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
  refine ⟨⟨2*w+1,⟨w,rfl⟩,?_⟩,?_⟩
  · have hh := Nat.sub_add_cancel hle
    rw [hw] at hh
    change a=X*(2*w+1)
    nlinarith only [hh]
  by_cases hn1 : n=1
  · exact Or.inl (by rw [hn,hn1,Pell.xn_one])
  · right
    have hl := (Pell.strictMono_x hx).monotone (show 3≤n by omega)
    have h0 := Pell.xn_succ_succ hx 0
    have h1 := Pell.xn_succ_succ hx 1
    simp only [Nat.reduceAdd,Pell.xn_zero,Pell.xn_one] at h0 h1
    rw [←hn] at hl
    change 4*X^3 ≤ a+3*X
    nlinarith only [hl,h1,congrArg (fun v : ℕ => X*v) h0]

end HaslerDyadicSquareClass
#print axioms HaslerDyadicSquareClass.orientation
#print axioms HaslerDyadicSquareClass.even_gap