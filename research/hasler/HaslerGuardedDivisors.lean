import HaslerFermatSuccessorSieve

namespace HaslerGuardedDivisors
open private subproducts mem_subproducts from HaslerSixCofactor
open private Row join join_sound from HaslerFermatSuccessorSieve

private def common (m : ℕ) : List ℕ → ℕ
  | [] => m
  | p::ps => (p-1).gcd (common m ps)

private theorem common_dvd (m : ℕ) (S : List ℕ) : common m S∣m := by
  induction S with
  | nil => exact dvd_refl _
  | cons p ps ih => exact (Nat.gcd_dvd_right _ _).trans ih

private theorem same_one {m p : ℕ} {S : List ℕ} (hp : p∈S) (hpos : 1≤p) :
    p≡1 [MOD common m S] := by
  apply Nat.ModEq.symm
  apply (Nat.modEq_iff_dvd' hpos).mpr
  induction S with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl|hh
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (ih hh)

private theorem divisor_residue {m d : ℕ} {S : List ℕ} (hP : ∀ p∈S, Nat.Prime p)
    (hd : d∣S.prod) : d≡1 [MOD common m S] := by
  have aux (T : List ℕ) (hT : ∀ p∈T, p≡1 [MOD common m S]) :
      ∀ u∈subproducts T, u≡1 [MOD common m S] := by
    induction T with
    | nil => simp [subproducts,Nat.ModEq]
    | cons p ps ih =>
      intro u hu
      have htail := ih (fun q hq => hT q (List.mem_cons_of_mem p hq))
      rcases List.mem_append.mp hu with ha|hb
      · exact htail u ha
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
        simpa only [Nat.mul_one] using (hT p List.mem_cons_self).mul (htail v hv)
  exact aux S (fun q hq => same_one hq (hP q hq).pos) d (mem_subproducts S hP hd)

private def plan (m : ℕ) (R : List ℕ) : List ℕ → List (ℕ×ℕ)
  | [] => []
  | p::ps => (p,common m (ps++R))::plan m R ps

private def options (c : ℕ) : List (ℕ×ℕ) → ℕ → List ℕ
  | [], x => [x]
  | (p,g)::ps, x =>
    (if x%g=c%g then options c ps x else []) ++
      (if (x*p)%g=c%g then options c ps (x*p) else [])

private theorem options_cover {m c b : ℕ} {R : List ℕ} (hR : ∀q∈R, Nat.Prime q)
    (hb : b∣R.prod) (L : List ℕ) (hL : ∀q∈L, Nat.Prime q) {x d : ℕ}
    (hd : d∣L.prod) (hm : x*d*b≡c [MOD m]) : x*d∈options c (plan m R L) x := by
  induction L generalizing x d with
  | nil =>
    have he : d=1 := Nat.dvd_one.mp hd
    simp [he,plan,options]
  | cons p ps ih =>
    have hP := hL p List.mem_cons_self
    have hp' : ∀q∈ps, Nat.Prime q := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have hs : ∀ q∈ps++R, Nat.Prime q := fun q hq => (List.mem_append.mp hq).elim (hp' q) (hR q)
    obtain ⟨u,v,hu,hv,he⟩ := dvd_mul.mp (show d∣p*ps.prod from hd)
    have hdiv : v*b∣(ps++R).prod := by rw [List.prod_append]; exact Nat.mul_dvd_mul hv hb
    have hmod := divisor_residue (m:=m) hs hdiv
    have hcong : x*u*v*b≡c [MOD m] := by rw [mul_assoc x u v,←he]; exact hm
    have hxmod : (x*u)%common m (ps++R)=c%common m (ps++R) := by
      have hh := hcong.of_dvd (common_dvd m (ps++R))
      rw [mul_assoc (x*u) v b] at hh
      exact (show x*u*(v*b)≡x*u [MOD common m (ps++R)] by
        simpa only [Nat.mul_one] using hmod.mul_left (x*u)).symm.trans hh
    have hmem := ih hp' hv hcong
    rcases (Nat.dvd_prime hP).mp hu with rfl|rfl
    · simp only [mul_one,one_mul] at hxmod he hmem
      rw [he]
      exact List.mem_append_left _ (by simpa only [if_pos hxmod] using hmem)
    · rw [he,←mul_assoc]
      exact List.mem_append_right _ (by simpa only [if_pos hxmod] using hmem)

private def leftRows (m c : ℕ) (L R : List ℕ) : List Row :=
  (options c (plan m R L) 1).map fun x => ((R.prod*x)%m,x)
private def rightRows (m c : ℕ) (R : List ℕ) : List Row :=
  (subproducts R).map fun z => ((c*z)%m,z)

private def slice (j : ℕ) (r : Row) : ℕ := (r.1%1048573)/16384%j

def check (L R : List ℕ) (m c F j i : ℕ) : Bool :=
  join (fun x y => x.1 != y.1 || (x.2*(R.prod/y.2)-2).gcd F == 1) 14
    ((leftRows m c L R).filter fun x => slice j x==i)
    ((rightRows m c R).filter fun y => slice j y==i)

/-- Checks every divisor consistent with the congruence, including those that use
both sides of the split. Each residue block can be verified independently. -/
theorem sound {L R : List ℕ} {m c F j n : ℕ} (hj : 0<j)
    (hL : ∀ q∈L, Nat.Prime q) (hR : ∀ q∈R, Nat.Prime q)
    (h : ∀ i<j, check L R m c F j i=true) (hn : n∣L.prod*R.prod)
    (hm : n≡c [MOD m]) : (n-2).Coprime F := by
  obtain ⟨x,y,hx,hy,hxy⟩ := dvd_mul.mp hn
  obtain ⟨z,hz⟩ := hy
  have hzpos : 0<z := by
    by_contra! hle
    have hzero : R.prod=0 := by rw [hz,show z=0 by omega,mul_zero]
    exact (hR 0 (List.prod_eq_zero_iff.mp hzero)).ne_zero rfl
  have hopt := options_cover hR (show y∣R.prod from ⟨z,hz⟩) L hL hx
    (show 1*x*y≡c [MOD m] by simpa only [one_mul,←hxy] using hm)
  simp only [one_mul] at hopt
  let a : Row := ((R.prod*x)%m,x)
  let b : Row := ((c*z)%m,z)
  have ha : a∈leftRows m c L R := List.mem_map.mpr ⟨x,hopt,rfl⟩
  have hb : b∈rightRows m c R := List.mem_map.mpr ⟨z,mem_subproducts R hR (hz ▸ dvd_mul_left _ _),rfl⟩
  have hr : a.1=b.1 := by
    change (R.prod*x)%m=(c*z)%m
    rw [show R.prod*x=n*z by rw [hxy,hz]; ring]; exact hm.mul_right z
  have hsl : slice j a=slice j b := by simp only [slice,hr]
  have H := h (slice j a) (Nat.mod_lt _ hj)
  have r := join_sound (P:=fun v w : Row => v.1 != w.1 || (v.2*(R.prod/w.2)-2).gcd F == 1) H
    (List.mem_filter.mpr ⟨ha,by simp⟩) (List.mem_filter.mpr ⟨hb,by simp [hsl]⟩) hr
  simp only [hr,bne_self_eq_false,Bool.false_or,beq_iff_eq] at r
  change (x*(R.prod/z)-2).gcd F=1 at r
  simpa only [hz,Nat.mul_div_cancel _ hzpos,←hxy] using r

end HaslerGuardedDivisors
#print axioms HaslerGuardedDivisors.sound
