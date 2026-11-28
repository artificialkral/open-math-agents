import HaslerGuardedDivisors

namespace HaslerScaledDivisors

open private Row join join_sound from HaslerFermatSuccessorSieve
open private subproducts mem_subproducts from HaslerSixCofactor
open private options plan options_cover from HaslerGuardedDivisors

/-- Fix a divisor from a third factor block before forming the two lists. -/
def check (L R : List ℕ) (m c F a : ℕ) : Bool :=
  let X := (options c (plan m R L) a).map fun x => ((R.prod*x)%m,x)
  let Y := (subproducts R).map fun z => ((c*z)%m,z)
  join (fun x y => x.1 != y.1 || (x.2*(R.prod/y.2)-2).gcd F == 1) 14 X Y

theorem sound {L R : List ℕ} {m c F a d : ℕ} (hL : ∀ q∈L, Nat.Prime q) (hR : ∀ q∈R, Nat.Prime q)
    (h : check L R m c F a=true) (hn : d∣L.prod*R.prod)
    (hm : a*d≡c [MOD m]) : (a*d-2).Coprime F := by
  obtain ⟨x,y,hx,hy,hxy⟩ := dvd_mul.mp hn
  obtain ⟨z,hz⟩ := hy
  have hzpos : 0<z := by
    by_contra! hle
    have hzero : R.prod=0 := by rw [hz,show z=0 by omega,mul_zero]
    exact (hR 0 (List.prod_eq_zero_iff.mp hzero)).ne_zero rfl
  have hopt := options_cover hR (show y∣R.prod from ⟨z,hz⟩) L hL hx
    (show a*x*y≡c [MOD m] by rwa [mul_assoc,←hxy])
  have hzlist := mem_subproducts R hR (show z∣R.prod from hz ▸ dvd_mul_left _ _)
  have hr : (R.prod*(a*x))%m=(c*z)%m := by
    rw [show R.prod*(a*x)=a*d*z by rw [hxy,hz]; ring]
    exact hm.mul_right z
  have r := join_sound (P:=fun v w : Row => v.1 != w.1 || (v.2*(R.prod/w.2)-2).gcd F == 1) h
    (List.mem_map.mpr ⟨a*x,hopt,rfl⟩) (List.mem_map.mpr ⟨z,hzlist,rfl⟩) hr
  change (((R.prod*(a*x))%m != (c*z)%m) || ((a*x)*(R.prod/z)-2).gcd F == 1)=true at r
  rw [hr] at r
  simpa only [bne_self_eq_false,Bool.false_or,beq_iff_eq,hz,Nat.mul_div_cancel _ hzpos,
    mul_assoc a x y,←hxy] using r

end HaslerScaledDivisors
#print axioms HaslerScaledDivisors.sound
