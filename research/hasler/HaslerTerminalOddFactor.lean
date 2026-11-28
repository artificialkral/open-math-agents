import HaslerTerminalBlock

namespace HaslerTerminalOddFactor
open HaslerWholeSuccessor (value)
open private product_identity from HaslerFermatSubsetPeriod

private theorem interval_identity {X l T : ℕ} (hX : 1≤X) (hlt : l≤T) :
    (X^(2^l)-1)*(∏ j∈Finset.range T \ Finset.range l, (X^(2^j)+1))=X^(2^T)-1 := by
  rw [←product_identity X hX l,←product_identity X hX T,mul_assoc,
    mul_comm (∏ j∈Finset.range l,(X^(2^j)+1)) _,Finset.prod_sdiff (Finset.range_mono hlt)]

/-- Any odd common divisor of the two specified Mersenne exponents gives a
whole alternating geometric sum dividing the cofactor m. Cancellation takes
place over the integers and also covers primes ramified in X+1. -/
theorem alternating_factor {X l T u k m : ℕ} (hX : 1<X) (hl : 0<l) (hlt : l<T)
    (hu : Odd u) (hlo : u∣2^(l-1)-1) (hhi : u∣2^T-1)
    (hk : k=value (Finset.range T \ Finset.range l) X) (hm : k=X*m) :
    (X^u+1)/(X+1) ∣ m := by
  let P := ∏ j∈Finset.range T \ Finset.range l, (X^(2^j)+1)
  let R := ZMod (X^u+1)
  let x : R := X
  have hz : x^u=-1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [x,Nat.cast_add,Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_self (X^u+1))
  obtain ⟨b,hb⟩ := hlo
  obtain ⟨c,hc⟩ := hhi
  have h1 := Nat.one_le_pow (l-1) 2 (by decide)
  have h2 := Nat.one_le_pow T 2 (by decide)
  have hT : 0<T := hl.trans hlt
  have he := dvd_pow_self 2 hT.ne'
  have hco : Odd c := by
    apply Nat.odd_iff.mpr
    by_contra hh
    have hec : 2∣c := by omega
    have hmul := hec.trans (dvd_mul_left c u)
    omega
  have hlow : x^(2^l)=x^2 := by
    have hE : 2^l=(u*b)*2+2 := calc
      2^l = 2^(l-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel hl]
      _ = _ := by omega
    rw [hE,pow_add,pow_mul,pow_mul,hz]
    rcases neg_one_pow_eq_or R b with h|h <;> simp [h]
  have hhigh : x^(2^T) = -x := by
    rw [show 2^T=u*c+1 by omega,pow_succ,pow_mul,hz,hco.neg_one_pow];ring
  have hpN := interval_identity (l:=l) (T:=T) hX.le hlt.le
  change (X^(2^l)-1)*P=X^(2^T)-1 at hpN
  have hp := congrArg (fun z : ℕ ↦ (z:R)) hpN
  simp only [Nat.cast_mul,Nat.cast_sub (Nat.one_le_pow _ X hX.le),Nat.cast_one,Nat.cast_pow] at hp
  change (x^(2^l)-1)*(P:R)=x^(2^T)-1 at hp
  rw [hlow,hhigh] at hp
  change k=(X-1)*P+1 at hk
  have hk' := congrArg (fun z : ℕ ↦ (z:R)) hk
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hX.le,Nat.cast_one] at hk'
  have hzero : (x+1)*(k:R)=0 := by
    rw [hk']; change (x+1)*((x-1)*(P:R)+1)=0
    linear_combination hp
  have hprod : X^u+1∣(X+1)*k := (ZMod.natCast_eq_zero_iff _ _).mp
    (by simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,x] using hzero)
  have hf : X+1∣X^u+1 := by simpa using hu.nat_add_dvd_pow_add_pow (x:=X) (y:=1)
  let C := (X^u+1)/(X+1)
  have hC : (X+1)*C=X^u+1 := Nat.mul_div_cancel' hf
  have hCk : C∣k := Nat.dvd_of_mul_dvd_mul_left (Nat.succ_pos X) (hC.symm ▸ hprod)
  have hCbase : C.Coprime X := Nat.Coprime.of_dvd_left (hC ▸ dvd_mul_left _ _)
    (Nat.Coprime.of_dvd_right (dvd_pow_self X hu.pos.ne')
      (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (X^u))))
  exact hCbase.dvd_of_dvd_mul_left (hm ▸ hCk)

/-- With at least two missing low layers, a shared index divisor g>1
gives an explicit proper factor of the odd part, without any size limit
or assumption concerning either successor. -/
theorem proper_factor {X l T k m g : ℕ} (hX : 1<X) (hl : 2≤l) (hlt : l<T)
    (hg : 1<g) (hgl : g∣l-1) (hgT : g∣T)
    (hk : k=value (Finset.range T \ Finset.range l) X) (hm : k=X*m) :
    let C := (X^(2^g-1)+1)/(X+1)
    1<C ∧ C<m ∧ C∣m := by
  let u := 2^g-1
  let C := (X^u+1)/(X+1)
  have h2 := dvd_pow_self 2 hg.ne_zero
  have hu : Odd u := by
    apply Nat.odd_iff.mpr
    have hpos := Nat.one_le_pow g 2 (by decide)
    dsimp [u]; omega
  have hu1 : 1<u := by
    have hh : 2^2≤2^g := Nat.pow_le_pow_right (by decide) hg
    dsimp [u]; omega
  have hf : X+1∣X^u+1 := by simpa using hu.nat_add_dvd_pow_add_pow (x:=X) (y:=1)
  have hC : (X+1)*C=X^u+1 := Nat.mul_div_cancel' hf
  have hpow : X<X^u := by simpa using (Nat.pow_lt_pow_right hX hu1)
  have hC1 : 1<C := by
    by_contra! h
    have := Nat.mul_le_mul_left (X+1) h
    omega
  have hge := Nat.le_of_dvd (by omega : 0<l-1) hgl
  have hul : u≤2^l := (Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide) (by omega : g≤l))
  have hlmem : l∈Finset.range T \ Finset.range l := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt,by simp⟩
  let P := ∏ j∈Finset.range T \ Finset.range l, (X^(2^j)+1)
  have hle : X^(2^l)+1≤P := Finset.single_le_prod (f:=fun j : ℕ ↦ X^(2^j)+1)
    (fun _ _ ↦ Nat.succ_pos _) hlmem
  have hPk := Nat.le_mul_of_pos_left P (by omega : 0<X-1)
  change k=(X-1)*P+1 at hk
  have hCu : X*C≤X^u+1 := hC ▸ Nat.mul_le_mul_right C (Nat.le_succ X)
  have hpu := Nat.pow_le_pow_right hX.le hul
  have hCm : C<m := by
    by_contra! h
    have := Nat.mul_le_mul_left X h
    omega
  exact ⟨hC1,hCm,alternating_factor hX (by omega : 0<l) hlt hu
    (Nat.pow_sub_one_dvd_pow_sub_one 2 hgl) (Nat.pow_sub_one_dvd_pow_sub_one 2 hgT) hk hm⟩

/-- A prime cofactor forces coprime layer indices. -/
theorem coprime_of_prime {X l T k m : ℕ} (hX : 1<X) (hl : 2≤l) (hlt : l<T)
    (hk : k=value (Finset.range T \ Finset.range l) X) (hm : k=X*m) (hp : m.Prime) :
    (l-1).Coprime T := by
  by_contra hn
  have hg : 1<(l-1).gcd T := by
    have hh := Nat.gcd_pos_of_pos_left T (by omega : 0<l-1)
    change (l-1).gcd T≠1 at hn
    omega
  obtain ⟨hc,hlm,hd⟩ := proper_factor hX hl hlt hg (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hk hm
  rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

end HaslerTerminalOddFactor
#print axioms HaslerTerminalOddFactor.alternating_factor
#print axioms HaslerTerminalOddFactor.proper_factor
#print axioms HaslerTerminalOddFactor.coprime_of_prime
