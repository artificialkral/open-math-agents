import HaslerSixCofactor
import Batteries.Tactic.OpenPrivate

namespace HaslerSixSquare
open private order_test from HaslerOrderInterface
open private primes M passes row periodic passes_congr necessary from HaslerSixCofactor

private abbrev bases : List ℕ := [5,11,31,61,401,43691,86201]
private instance (p s : ℕ) : Decidable (passes p s) := by unfold passes; infer_instance

/- This certificate combines the previously proved rows with the two
dyadic orders. Every row is one full exponent class. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem row_certificate :
    ∀ p∈bases, ∀ i : Fin 216, passes p (row p i.val) →
      (p=5 ∧ i.val%36=33) ∨ (p=43691 ∧ i.val%108=0) ∨
      (6*p^(i.val+1))^8%17=1 ∨ (6*p^(i.val+1))^8%97=1 := by decide

private theorem order_eight {q : ℕ} (h : q=17 ∨ q=97) : 8∣orderOf (2:ZMod q) := by
  rcases h with rfl|rfl
  · have he : orderOf (2:ZMod 17)=8 :=
      orderOf_eq_prime_pow (p:=2) (n:=2) (by decide) (by decide)
    rw [he]
  · have he : orderOf (2:ZMod 97)=48 := (orderOf_eq_iff (by decide : 0<48)).mpr
      ⟨by decide,by intro j hj hh; interval_cases j <;> decide⟩
    rw [he]; decide

private theorem obstructed_row {q p e i : ℕ} (hq : q=17 ∨ q=97) (hp : p.Prime) (hp2 : p≠2)
    (hpb : p∈bases) (ht : ∃ d, e=216*d+(i+1)) (hr : (6*p^(i+1))^8%q=1)
    (hh : ((6*p^e)^2)^4-1∣2^((6*p^e)^2)-1) : False := by
  have hc : ∀ t∈bases, ¬17∣t ∧ ¬97∣t := by decide
  have hcycle : (p:ZMod q)^(216*8)=1 := by
    rcases hq with rfl|rfl
    · have : Fact (Nat.Prime 17) := ⟨by decide⟩
      have hne : (p:ZMod 17)≠0 := fun hz ↦ (hc p hpb).1 ((ZMod.natCast_eq_zero_iff _ _).mp hz)
      exact orderOf_dvd_iff_pow_eq_one.mp ((ZMod.orderOf_dvd_card_sub_one hne).trans (by decide))
    · have : Fact (Nat.Prime 97) := ⟨by decide⟩
      have hne : (p:ZMod 97)≠0 := fun hz ↦ (hc p hpb).2 ((ZMod.natCast_eq_zero_iff _ _).mp hz)
      exact orderOf_dvd_iff_pow_eq_one.mp ((ZMod.orderOf_dvd_card_sub_one hne).trans (by decide))
  obtain ⟨d,hd⟩ := ht
  have hpow : (6*(p:ZMod q)^e)^8=(6*(p:ZMod q)^(i+1))^8 := by
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul,hd,show (216*d+(i+1))*8=(216*8)*d+(i+1)*8 by ring,
      pow_add,pow_mul,hcycle,one_pow,one_mul]
  have hm : (6*p^(i+1))^8 ≡ 1 [MOD q] := by
    change _=1%q
    rw [Nat.mod_eq_of_lt (show 1<q by rcases hq with rfl|rfl <;> decide)]
    exact hr
  have hsmall : (6*(p:ZMod q)^(i+1))^8=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  have hbig : ((6*p^e)^2)^4 ≡ 1 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [←pow_mul]
    exact hpow.trans hsmall
  have hpos : 0<(6*p^e)^2 := pow_pos (Nat.mul_pos (by decide) (pow_pos hp.pos e)) 2
  have hdiv := (Nat.modEq_iff_dvd' (Nat.one_le_pow 4 _ hpos)).mp hbig.symm
  have h8 := (order_eight hq).trans ((order_test _ _).mpr (hdiv.trans hh))
  obtain ⟨j,hj⟩ := (hp.odd_of_ne_two hp2).pow (n:=e)
  rw [hj,show (6*(2*j+1))^2=8*(18*j^2+18*j+4)+4 by ring] at h8
  omega

/-- In the full cofactor-six family, only these two unbounded
progressions can pass the Hasler quartic. -/
theorem restrict {p e : ℕ} (hp : p.Prime) (hp2 : p≠2) (he : 0<e)
    (hh : ((6*p^e)^2)^4-1∣2^((6*p^e)^2)-1) :
    (p=5 ∧ e%36=34) ∨ (p=43691 ∧ e%108=1) := by
  have hb := HaslerSixCofactor.prime_bases hp hp2 he hh
  have hsub : ∀ t∈bases,t∈primes := by decide
  let i : Fin 216 := ⟨(e-1)%216,Nat.mod_lt _ (by decide)⟩
  have hp0 : 1≤6*p^e := Nat.mul_pos (by decide) (pow_pos hp.pos _)
  have hr0 : 1≤row p i.val := by unfold row M; omega
  have hw := passes_congr hp0 hr0 (periodic (hsub _ hb) he) (necessary hp he hh)
  have hm : ∃ d, e=216*d+(i.val+1) := ⟨(e-1)/216,by dsimp [i]; omega⟩
  rcases row_certificate p hb i hw with ha|ha|h17|h97
  · left; refine ⟨ha.1,?_⟩; have h := ha.2; dsimp [i] at h; omega
  · right; refine ⟨ha.1,?_⟩; have h := ha.2; dsimp [i] at h; omega
  · exact (obstructed_row (Or.inl rfl) hp hp2 hb hm h17 hh).elim
  · exact (obstructed_row (Or.inr rfl) hp hp2 hb hm h97 hh).elim

/-- In the H1 square exception with c = 6, the prime root successor
excludes the remaining p = 5 exponent class. -/
theorem prime_successor {p e : ℕ} (hp : p.Prime) (hp2 : p≠2) (he : 0<e)
    (hplus : (6*p^e+1).Prime) (hh : ((6*p^e)^2)^4-1∣2^((6*p^e)^2)-1) :
    p=43691 ∧ e%108=1 := by
  rcases restrict hp hp2 he hh with ⟨rfl,hm⟩|ha
  · have he3 : e=3*(e/3)+1 := by omega
    have hdiv : 31∣6*5^e+1 := by
      rw [←ZMod.natCast_eq_zero_iff]; push_cast
      rw [he3,pow_add,pow_mul,show (5:ZMod 31)^3=1 by decide,one_pow]
      decide
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 31) hplus).mp hdiv
    have hpow := Nat.pow_le_pow_right (by decide : 0<5) (by omega : 2≤e)
    omega
  · exact ha

/-- A failed congruence one level beyond the known Mersenne gcd forces
a prime witness at precisely the next order layer when p is coprime to r. -/
theorem order_layer {n r p a j : ℕ} (hn : n≠0) (hr : 0<r) (hp : p.Prime) (hj : j+1<a)
    (hc : n.Coprime (r*p^a)) (hd : n∣2^(r*p^a)-1)
    (hfail : ¬n.gcd (2^(r*p^j)-1) ≡ n [MOD p^(j+2)]) :
    ∃ q : ℕ, q.Prime ∧ q∣n ∧ p^(j+1)∣orderOf (2:ZMod q) ∧ orderOf (2:ZMod q)∣r*p^(j+1) := by
  let E := r*p^(j+1)
  let G := n.gcd (2^E-1)
  have hE : 0<E := Nat.mul_pos hr (pow_pos hp.pos _)
  have hpE : p∣r*p^a := (dvd_pow_self p (by omega : a≠0)).trans (dvd_mul_left _ _)
  have hGC := HaslerPartial.gcd_mersenne_mod_prime_pow (b:=j+1) hn hr.ne' hp hj (hc.coprime_dvd_right hpE) hd
  have hGn : G∣n := Nat.gcd_dvd_left _ _
  have hGE : G∣2^E-1 := Nat.gcd_dvd_right _ _
  have hGexp := (order_test G E).mpr hGE
  have hGshort : ¬orderOf (2:ZMod G)∣r*p^j := by
    intro hh
    have hGshort' := (order_test _ _).mp hh
    have hEE : 2^(r*p^j)-1∣2^E-1 := by
      rw [show E=(r*p^j)*p by dsimp [E]; rw [pow_succ,mul_assoc],pow_mul 2 (r*p^j) p]
      exact Nat.sub_one_dvd_pow_sub_one _ _
    have heq : G=n.gcd (2^(r*p^j)-1) :=
      Nat.dvd_antisymm (Nat.dvd_gcd hGn hGshort') (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans hEE))
    exact hfail (heq ▸ hGC : n.gcd (2^(r*p^j)-1) ≡ n [MOD p^(j+2)])
  obtain ⟨x,y,hx,hy,hxy⟩ := dvd_mul.mp hGexp
  obtain ⟨i,hi,hy'⟩ := (Nat.dvd_prime_pow hp).mp hy
  have hi' : i=j+1 := by
    by_contra h
    apply hGshort
    rw [hxy,hy']
    exact Nat.mul_dvd_mul hx (pow_dvd_pow p (by omega))
  have hGorder : p^(j+1)∣orderOf (2:ZMod G) := by rw [hxy,hy',hi']; exact dvd_mul_left _ _
  have hEa : E∣r*p^a := mul_dvd_mul_left _ (pow_dvd_pow p hj.le)
  obtain ⟨q,hq,hqG,hqo⟩ := HaslerPartial.prime_order_witness hE ((hc.coprime_dvd_left hGn).coprime_dvd_right hEa)
    hGE hp (Nat.succ_pos _) hGorder
  exact ⟨q,hq,hqG.trans hGn,hqo,(order_test _ _).mpr (hqG.trans hGE)⟩

/-- The remaining prime-successor case must supply four fixed small
prime factors of s−1 and a fifth from a fixed finite Mersenne layer. -/
theorem five_factors {p e : ℕ} (hp : p.Prime) (hp2 : p≠2) (he : 0<e)
    (hplus : (6*p^e+1).Prime) (hh : ((6*p^e)^2)^4-1∣2^((6*p^e)^2)-1) :
    let n := 6*p^e-1
    ∃ q : ℕ, q.Prime ∧ q∣n ∧ 43691∣orderOf (2:ZMod q) ∧ orderOf (2:ZMod q)∣36*43691 ∧
      ({5,13,37,109,q} : Finset ℕ) ⊆ n.primeFactors ∧ 5≤n.primeFactors.card := by
  obtain ⟨rfl,hemod⟩ := prime_successor hp hp2 he hplus hh
  let p : ℕ := 43691
  let s := 6*p^e
  let n := s-1
  have he1 : 1<e := by
    by_contra! h
    have : e=1 := by omega
    subst e
    have hd : 1409∣((6*43691^1)^2)^4-1 := by decide
    have hf : ¬(2:ZMod 1409)^((6*43691^1)^2)=1 := by reduce_mod_char; decide
    exact hf (orderOf_dvd_iff_pow_eq_one.mp ((order_test _ _).mpr (hd.trans hh)))
  have hs1 : 1<s := by dsimp [s]; have h := Nat.one_le_pow e p (by decide); omega
  have hn : n≠0 := by dsimp [n]; omega
  have h36 : s^2=36*p^(2*e) := by dsimp [s]; rw [mul_pow,←pow_mul,Nat.mul_comm e 2]; rfl
  have hnd : n∣2^(36*p^(2*e))-1 := by
    rw [←h36]
    exact (Nat.sub_one_dvd_pow_sub_one s 8).trans (by simpa only [←pow_mul] using hh)
  have hc : n.Coprime (36*p^(2*e)) := by
    rw [←h36]
    apply Nat.Coprime.pow_right
    dsimp [n]
    conv_rhs => rw [←Nat.sub_add_cancel hs1.le]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hmod : s ≡ 6*p [MOD 2^36-1] := by
    have hper : p^108 ≡ 1 [MOD 2^36-1] := by decide
    have ee : e=108*(e/108)+1 := by omega
    dsimp [s]
    rw [ee,pow_add,pow_mul,pow_one]
    simpa using (((hper.pow (e/108)).mul_right p).mul_left 6)
  have hG : n.gcd (2^36-1)=262145 := by
    exact (hmod.sub hs1.le (by decide : 1≤6*p) Nat.ModEq.rfl).gcd_eq.trans (by decide)
  have hfail : ¬n.gcd (2^(36*p^0)-1) ≡ n [MOD p^(0+2)] := by
    rw [pow_zero,mul_one,hG]
    intro H
    have h := H.add_right 1
    change 262146≡s-1+1 [MOD p^2] at h
    rw [Nat.sub_add_cancel hs1.le] at h
    have hz : p^2∣s := (pow_dvd_pow p (by omega : 2≤e)).trans (dvd_mul_left _ _)
    exact (by decide : ¬p^2∣262146) (Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr hz)))
  obtain ⟨q,hq,hqn,hqo,hqord⟩ := order_layer (j:=0) hn (by decide : 0<36) hp (by omega) hc hnd hfail
  simp only [zero_add,pow_one] at hqo hqord
  have hbase : 262145∣n := hG ▸ Nat.gcd_dvd_left n (2^36-1)
  have hq0 : (2:ZMod q)≠0 := by
    intro hz
    have hloc := orderOf_dvd_iff_pow_eq_one.mp hqord
    rw [hz,zero_pow (by decide : 36*43691≠0)] at hloc
    have : Fact q.Prime := ⟨hq⟩
    exact zero_ne_one hloc
  have : Fact q.Prime := ⟨hq⟩
  have hL := Nat.le_of_dvd (by have := hq.one_lt; omega : 0<q-1) (hqo.trans (ZMod.orderOf_dvd_card_sub_one hq0))
  have hqnmem := hq.mem_primeFactors hqn hn
  have H : ∀ t∈({5,13,37,109}:Finset ℕ), t.Prime ∧ t∣262145 := by decide
  have hset : ({5,13,37,109,q}:Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    by_cases heq : t=q
    · simpa [heq] using hqnmem
    · have hm : t∈({5,13,37,109}:Finset ℕ) := by simpa [heq] using ht
      exact (H _ hm).1.mem_primeFactors ((H _ hm).2.trans hbase) hn
  have hcard : ({5,13,37,109,q}:Finset ℕ).card=5 := by
    have hq5 : 5≠q := by omega
    have hq13 : 13≠q := by omega
    have hq37 : 37≠q := by omega
    have hq109 : 109≠q := by omega
    simp [hq5,hq13,hq37,hq109]
  exact ⟨q,hq,hqn,hqo,hqord,hset,hcard ▸ Finset.card_le_card hset⟩

#print axioms order_layer
#print axioms five_factors

#print axioms restrict
#print axioms prime_successor
end HaslerSixSquare