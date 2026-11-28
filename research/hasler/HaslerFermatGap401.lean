import HaslerCyclotomicCut
import HaslerFiniteSieveLimit
import HaslerQuadraticIndependence

namespace HaslerFermatGap401

open private residue residue_eq from HaslerQuadraticIndependence
open private order_test from HaslerOrderInterface

private theorem checked {e n r : ℕ} (he : e < 16^5) (h : residue n 5 e = r % n) :
    (2 : ZMod n)^e = r := by
  have hm : 2^e ≡ r [MOD n] := (residue_eq n 5 e he).symm.trans h
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm

private theorem index (j : ℕ) : 2^(153+200*j) ≡ 461792 [MOD 481200] := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 153+200*(j+1)=(153+200*j)+200 by ring,pow_add]
    exact (ih.mul_right (2^200)).trans (by decide)

set_option exponentiation.threshold 512 in
/-- For a missing single Fermat factor x+1, the classes u=153 (mod 200)
and n=2 (mod 200) fail at the quadratic successor for the order prime 401.
Both indices may grow independently. -/
theorem excludes {k j l : ℕ} (hk : 1<k)
    (hF : let x := (2:ℕ)^(2^(153+200*j))
          (k-1)*(x+1) = x^(2^(2+200*l))-1) :
    4813 ∣ k^2+1 ∧ ¬401∣k ∧ 401∣orderOf (2:ZMod 4813) ∧
      ¬orderOf (2:ZMod (k^2+1))∣k := by
  let u := 153+200*j
  let n := 2+200*l
  let x := (2:ℕ)^(2^u)
  change (k-1)*(x+1)=x^(2^n)-1 at hF
  have hx : 1≤x := Nat.one_le_pow _ _ (by decide)
  have he : k*(x+1)=x^(2^n)+x := by
    have h1 := Nat.sub_add_cancel hk.le
    have h2 := Nat.sub_add_cancel (Nat.one_le_pow (2^n) x hx)
    nlinarith
  have hD : (2:ZMod 1930013)^481200=1 := checked (r:=1) (by decide) (by decide)
  have hX : (x : ZMod 1930013)=645834 := by
    dsimp only [x,u]; push_cast
    exact (pow_eq_pow_of_modEq (index j) hD).trans (checked (r:=645834) (by decide) (by decide))
  have hI : 2^(u+n) ≡ 403568 [MOD 481200] := by
    rw [show u+n=153+200*(j+l)+2 by dsimp [u,n];ring,pow_add]
    exact ((index (j+l)).mul_right (2^2)).trans (by decide)
  have hY : (x:ZMod 1930013)^(2^n)=1282192 := by
    dsimp only [x];push_cast
    rw [←pow_mul,←pow_add]
    exact (pow_eq_pow_of_modEq hI hD).trans (checked (r:=1282192) (by decide) (by decide))
  have h := congrArg (fun v:ℕ => (v:ZMod 1930013)) he
  push_cast at h
  rw [hY,hX] at h
  have hK : (k:ZMod 1930013)=507233 := by
    calc _ = k * ((645834+1)*1396503 : ZMod 1930013) := by
            rw [show ((645834+1)*1396503 : ZMod 1930013)=1 by decide,mul_one]
         _ = (1282192+645834)*1396503 := by rw [←mul_assoc,h]
         _ = _ := by decide
  have hM : k ≡ 507233 [MOD 1930013] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hK
  have hq := (hM.of_dvd (by decide : 4813∣1930013)).pow 2
  have hdiv := ((hq.add_right 1).dvd_iff dvd_rfl).mpr (by decide : 4813∣507233^2+1)
  have hnp : ¬401∣k := fun h => (by decide : ¬401∣507233) <|
    ((hM.of_dvd (by decide : 401∣1930013)).dvd_iff dvd_rfl).mp h
  have ho := HaslerCyclotomicCut.base_two_witness (p:=401) (j:=0) (a:=3) (q:=4813)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [zero_add,pow_one] at ho
  exact ⟨hdiv,hnp,ho,fun hper => hnp (ho.trans
    ((order_test 4813 k).mpr (hdiv.trans ((order_test _ _).mp hper))))⟩

open private generic from HaslerFiniteSieveLimit in
/-- These exclusions apply to actual non-dyadic integers with the exact
H2 predecessor order. The size condition guarantees that order divides k. -/
theorem h2_predecessors (j l : ℕ)
    (hsize : (153+200*j)+200*l+2 ≤ 2^(153+200*j)) :
    let u := 153+200*j
    let n := 2+200*l
    let t := u+n
    let x := (2:ℕ)^(2^u)
    ∃ k : ℕ, 1<k ∧ (¬∃ a : ℕ,k=2^a) ∧ (k-1)*(x+1) = 2^(2^t)-1 ∧
      orderOf (2:ZMod (k-1))=2^t ∧ 2^t∣k ∧
      4813∣k^2+1 ∧ ¬401∣k ∧ ¬orderOf (2:ZMod (k^2+1))∣k := by
  intro u n t x
  have ht : u+200*l+2=t := by dsimp [t,n];omega
  obtain ⟨k,_,hk,hn,_,hc,hd,hkD⟩ := generic (M:=1) (u:=u) (r:=200*l)
    (by decide) (by dsimp [u];omega) hsize Nat.modEq_one
  rw [ht] at hc hd hkD
  have hx : x^(2^n) = 2^(2^t) := by dsimp [x,t];rw [←pow_mul,←pow_add]
  have hF : (k-1)*(x+1)=x^(2^n)-1 := by rw [hx];exact hc
  obtain ⟨hq,hp,_,hbad⟩ := excludes (j:=j) (l:=l) hk hF
  exact ⟨k,hk,hn,hc,hd,hkD,hq,hp,hbad⟩

/-- At distance two these true H2 predecessor candidates occur in the
previously surviving class u = 1 modulo 24. -/
theorem narrow (s : ℕ) :
    let u := 553+600*s
    let x := (2:ℕ)^(2^u)
    ∃ k : ℕ, 1<k ∧ (¬∃ a : ℕ,k=2^a) ∧ (k-1)*(x+1)=2^(2^(u+2))-1 ∧
      orderOf (2:ZMod (k-1))=2^(u+2) ∧ 2^(u+2)∣k ∧
      4813∣k^2+1 ∧ ¬401∣k ∧ ¬orderOf (2:ZMod (k^2+1))∣k := by
  let j := 2+3*s
  have hu : 153+200*j=553+600*s := by dsimp [j];ring
  have big {u : ℕ} (hh : 2≤u) : u+2≤2^u := by
    induction u, hh using Nat.le_induction with
    | base => decide
    | succ u h ih => rw [pow_succ];omega
  have h := h2_predecessors j 0 (by simpa only [Nat.mul_zero,Nat.add_zero] using big (u:=153+200*j) (by omega))
  simpa only [hu,Nat.mul_zero,Nat.add_zero] using h

#print axioms narrow
#print axioms h2_predecessors
#print axioms excludes
end HaslerFermatGap401