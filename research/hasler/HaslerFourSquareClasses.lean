import HaslerNegativePell
import HaslerInternalPell

namespace HaslerFourSquareClasses
open private order_test from HaslerOrderInterface

private theorem partner {C T F M : ℕ} (ht : 0<T) (hf : 0<F)
    (he : C*T=F*M) (hs : IsSquare (F*T)) : IsSquare (C*M) := by
  apply IsSquare.of_mul_right (Nat.mul_pos hf ht).ne' _ hs
  refine ⟨F*M,?_⟩
  calc
    _ = (C*T)*(F*M) := by ring
    _ = _ := by rw [he]

/-- Independence of the predecessor pair product, the quadratic
successor, the residual cofactor and the top factor of the even
Mersenne decomposition. This holds for any exact period 4b. -/
theorem independent {k b T : ℕ} (hk : 1<k) (hb : 0<b) (hke : 2∣k)
    (hd : orderOf (2:ZMod (k-1))=4*b) (ht : 2^(4*b)-1=(k^4-1)*T) :
    let A := k^2-1
    let B := k^2+1
    let F := 2^(2*b)+1
    ∀ n ∈ ({A,B,T,F,A*B,A*T,A*F,B*T,B*F,T*F,A*B*T,A*B*F,A*T*F,B*T*F,A*B*T*F} : Finset ℕ),
      ¬IsSquare n := by
  let A := k^2-1
  let B := k^2+1
  let X := (2:ℕ)^b
  let F := X^2+1
  let M := X^2-1
  have hx : 1<X := one_lt_pow₀ (by decide) hb.ne'
  have hx2 : X^2=2^(2*b) := by dsimp [X]; rw [mul_comm 2 b,pow_mul]
  have hx4 : X^4=2^(4*b) := by dsimp [X]; rw [mul_comm 4 b,pow_mul]
  have hks := Nat.sub_add_cancel (Nat.one_le_pow 2 k hk.le)
  have hxs := Nat.sub_add_cancel (Nat.one_le_pow 2 X hx.le)
  have hAB : A*B=k^4-1 := by
    symm; apply Nat.sub_eq_of_eq_add
    dsimp [A,B]; generalize k^2-1=z at hks ⊢
    rw [show k^4=(k^2)^2 by ring,←hks]; ring
  have hFM : F*M=X^4-1 := by
    symm; apply Nat.sub_eq_of_eq_add
    dsimp [F,M]; generalize X^2-1=z at hxs ⊢
    rw [show X^4=(X^2)^2 by ring,←hxs]; ring
  have hprod : A*B*T=F*M := by rw [hAB,hFM,hx4,ht]
  have hwhole := Nat.le_of_dvd (by have h := one_lt_pow₀ hx (by decide : 4≠0); omega : 0<X^4-1)
    (show k^4-1∣X^4-1 from ⟨T,hx4 ▸ ht⟩)
  have hkX : k≤X := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
    have hh := Nat.add_le_add_right hwhole 1
    rwa [Nat.sub_add_cancel (Nat.one_le_pow 4 k hk.le),Nat.sub_add_cancel (Nat.one_le_pow 4 X hx.le)] at hh
  have hne {j : ℕ} (_hj : 0<j) : k^j≠X := by
    intro he
    have hh : k-1∣2^b-1 := by change k-1∣X-1; rw [←he]; exact Nat.sub_one_dvd_pow_sub_one k j
    have hle := Nat.le_of_dvd hb ((order_test _ _).mpr hh)
    rw [hd] at hle; omega
  have hklt : k<X := lt_of_le_of_ne hkX (by simpa using hne (j:=1) (by decide))
  have hT : 0<T := by
    by_contra! hh
    have h := one_lt_pow₀ hx (by decide : 4≠0)
    rw [←hx4,show T=0 by omega,mul_zero] at ht; omega
  have hF : 0<F := Nat.succ_pos _
  have hB : 0<B := Nat.succ_pos _
  have hneg := HaslerNegativePell.excludes (by omega : 0<k) hklt
  change ¬IsSquare (B*F) at hneg
  have hnone {a : ℕ} (ha : 1<a) (hea : 2∣a) (hlt : a≤X^2) (hneA : a≠X) :
      ¬IsSquare ((a^2-1)*M) := by
    intro hs
    change IsSquare ((a^2-1)*(X^2-1)) at hs
    rw [hx2] at hs
    have hh := ((HaslerDyadicSquareClass.even_gap ha (even_iff_two_dvd.mpr hea) hb hs).2).resolve_left hneA
    change 4*X^3≤a+3*X at hh
    have hsq : X<X^2 := by nlinarith only [hx,Nat.mul_lt_mul_of_pos_left hx (by omega : 0<X)]
    have hcu := Nat.le_mul_of_pos_right (X^2) (by omega : 0<X)
    nlinarith only [hh,hlt,hsq,hcu]
  have hTF : ¬IsSquare (T*F) := by
    intro hs
    have hh := partner hT hF hprod (mul_comm T F ▸ hs)
    rw [hAB,show k^4=(k^2)^2 by ring] at hh
    exact hnone (one_lt_pow₀ hk (by decide)) (hke.trans (dvd_pow_self _ (by decide : 2≠0)))
      (Nat.pow_le_pow_left hkX 2) (hne (j:=2) (by decide)) hh
  have hBTF : ¬IsSquare (B*T*F) := by
    intro hs
    apply hnone hk hke (hkX.trans (Nat.le_mul_of_pos_right X (by omega : 0<X) : X≤X*X)
      |>.trans (by rw [pow_two])) (by simpa using hne (j:=1) (by decide))
    exact partner (Nat.mul_pos hB hT) hF (by simpa [Nat.mul_assoc] using hprod) (mul_comm (B*T) F ▸ hs)
  have hnsF : ¬IsSquare F := by
    rintro ⟨w,hw⟩
    change X^2+1=w*w at hw
    by_cases hle : w≤X
    · have := Nat.pow_le_pow_left hle 2; nlinarith only [this,hw]
    · have := Nat.pow_le_pow_left (show X+1≤w by omega) 2; nlinarith only [this,hw,hx]
  have hbase := HaslerInternalPell.independent hk (b:=2*b) (by omega) hke
    (by simpa [show 2*(2*b)=4*b by ring] using hd)
    (by simpa [show 2*(2*b)=4*b by ring] using ht)
  have h4k : 4∣k^2 := by simpa using pow_dvd_pow_of_dvd hke 2
  have h4X : 4∣X^2 := by
    have hh : 2∣X := dvd_pow_self 2 hb.ne'
    simpa using pow_dvd_pow_of_dvd hh 2
  have hA4 : A%4=3 := by dsimp [A]; omega
  have hB4 : B%4=1 := by dsimp [B]; omega
  have hF4 : F%4=1 := by dsimp [F]; omega
  have hT4 : T%4=1 := by
    have hmain := congrArg (fun n => n%4) hprod
    change (A*B*T)%4=(F*M)%4 at hmain
    have hm4 : M%4=3 := by dsimp [M]; omega
    rw [Nat.mul_mod,Nat.mul_mod A B,Nat.mul_mod F M,hA4,hB4,hF4,hm4] at hmain
    omega
  have hbad {v : ℕ} (hv : v%4=3) : ¬IsSquare v := by
    rintro ⟨y,rfl⟩
    rw [Nat.mul_mod] at hv
    have h := Nat.mod_lt y (by decide : 0<4)
    interval_cases y%4 <;> contradiction
  intro A' B' F' n hn
  change n∈({A,B,T,2^(2*b)+1,A*B,A*T,A*(2^(2*b)+1),B*T,B*(2^(2*b)+1),T*(2^(2*b)+1),
    A*B*T,A*B*(2^(2*b)+1),A*T*(2^(2*b)+1),B*T*(2^(2*b)+1),A*B*T*(2^(2*b)+1)} : Finset ℕ) at hn
  rw [←hx2] at hn
  change n∈({A,B,T,F,A*B,A*T,A*F,B*T,B*F,T*F,A*B*T,A*B*F,A*T*F,B*T*F,A*B*T*F} : Finset ℕ) at hn
  simp only [Finset.mem_insert,Finset.mem_singleton] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact hnsF
    | exact hneg
    | exact hTF
    | exact hBTF
    | exact hbad (v:=A*F) (by rw [Nat.mul_mod,hA4,hF4])
    | exact hbad (v:=A*B*F) (by rw [Nat.mul_mod,Nat.mul_mod A B,hA4,hB4,hF4])
    | exact hbad (v:=A*T*F) (by rw [Nat.mul_mod,Nat.mul_mod A T,hA4,hT4,hF4])
    | exact hbad (v:=A*B*T*F) (by rw [Nat.mul_mod,Nat.mul_mod (A*B) T,Nat.mul_mod A B,hA4,hB4,hT4,hF4])
    | exact hbase _ (by simp [A,B])

end HaslerFourSquareClasses
#print axioms HaslerFourSquareClasses.independent