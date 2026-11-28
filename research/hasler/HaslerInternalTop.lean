import HaslerLocalWitness
import HaslerWidthFour

namespace HaslerInternalTop
open private order_test from HaslerOrderInterface
open private odd_power_ancestry from HaslerWidthFour

private theorem no_power {p e h : ℕ} (hh : 0<h) (hp : 1<p)
    (he : (2^h)^2+1=p^e) : e=1 := by
  let X := (2:ℕ)^h
  have hx : 0<X := pow_pos (by decide) _
  change X^2+1=p^e at he
  rcases Nat.even_or_odd e with hev|hod
  · obtain ⟨b,hb⟩ := hev
    have hsq : X^2+1=(p^b)^2 := by rw [he,hb,pow_add,pow_two]
    by_cases hle : p^b ≤ X
    · have := Nat.pow_le_pow_left hle 2; omega
    · have := Nat.pow_le_pow_left (show X+1≤p^b by omega) 2
      nlinarith only [this,hsq,hx]
  · have hm : p^e ≡ 1 [MOD 2^(h*2)] := by rw [←he,pow_mul]; simp [X,Nat.ModEq]
    have hb := odd_power_ancestry (by positivity) hod hm
    have hge := Nat.le_of_dvd (by omega : 0<p-1) ((Nat.modEq_iff_dvd' hp.le).mp hb.symm)
    rw [pow_mul] at hge
    have hpos : 0<e := by obtain ⟨c,h⟩ := hod; omega
    by_contra hn
    have hlt := Nat.pow_lt_pow_right hp (by omega : 1<e)
    rw [pow_one] at hlt
    dsimp [X] at he
    omega

private theorem cross_primes {A B h : ℕ} (hh : 0<h) (hA : 1<A) (hB : 1<B)
    (hab : (2^h)^2+1=A*B) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q∣A ∧ r∣B ∧ q≠r := by
  obtain ⟨q,hq,hqA⟩ := Nat.exists_prime_and_dvd hA.ne'
  obtain ⟨r,hr,hrB⟩ := Nat.exists_prime_and_dvd hB.ne'
  by_contra hn
  have same {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (ha : p∣A) (hb : l∣B) : p=l :=
    by_contra (fun h => hn ⟨p,l,hp,hl,ha,hb,h⟩)
  have eq := same hq hr hqA hrB
  let F := (2^h)^2+1
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (n:=F) (p:=q) (Nat.succ_ne_zero _) (by
    intro p hp hd
    change p∣(2^h)^2+1 at hd
    rw [hab] at hd
    rcases hp.dvd_mul.mp hd with ha|hb
    · exact (same hp hr ha hrB).trans eq.symm
    · exact (same hq hp hqA hb).symm)
  have he := no_power hh hq.one_lt hpow
  rw [he,pow_one] at hpow
  have hprod : q=A*B := hpow.symm.trans hab
  exact Nat.not_prime_mul hA.ne' hB.ne' (hprod ▸ hq)

/-- In the internal branch of R2.H2.R1, the highest Fermat layer must
split across the predecessor and its complement, with distinct prime
witnesses on the two sides. -/
theorem split {k t C : ℕ} (hk : 1<k)
    (hd : orderOf (2:ZMod (k-1))=2^(t+2))
    (hC : 2^(2^(t+2))-1=(k-1)*C) (hi : (k+1)*(k^2+1) ∣ C) :
    let X := (2:ℕ)^(2^t)
    k≤X ∧ ∃ A B q r : ℕ, X^2+1=A*B ∧ 1<A ∧ A<X ∧ X+1<B ∧ A∣k-1 ∧ B∣C ∧
      q.Prime ∧ r.Prime ∧ q∣A ∧ r∣B ∧ q≠r := by
  let X := (2:ℕ)^(2^t)
  have hx : 1<X := one_lt_pow₀ (by decide) (pow_ne_zero _ (by decide))
  have ht : (2:ℕ)^(t+2)=2^t*4 := by rw [pow_add]; norm_num
  have he : 2^(2^(t+2))=X^4 := by rw [ht,pow_mul]
  have hks := Nat.sub_add_cancel hk.le
  have hxs := Nat.sub_add_cancel (Nat.one_le_pow 4 X hx.le)
  have hzs := Nat.sub_add_cancel (Nat.one_le_pow 2 X hx.le)
  have hfac : (k-1)*((k+1)*(k^2+1))+1=k^4 := by
    generalize k-1=y at hks ⊢; rw [←hks]; ring
  have hdiff : X^4-1=(X^2+1)*(X^2-1) := by
    apply Nat.sub_eq_of_eq_add
    generalize X^2-1=z at hzs ⊢
    rw [show X^4=(X^2)^2 by ring,←hzs]; ring
  rw [he] at hC
  have hpos : 0<C := by
    by_contra! h
    have := Nat.pow_lt_pow_left hx (by decide : 4≠0)
    simp [show C=0 by omega] at hC
    omega
  have hcard := Nat.mul_le_mul_left (k-1) (Nat.le_of_dvd hpos hi)
  have hkX : k≤X := by
    by_contra! h
    have := Nat.pow_lt_pow_left h (by decide : 4≠0)
    omega
  have hf : X^2+1 ∣ (k-1)*C := ⟨X^2-1,hC.symm.trans hdiff⟩
  obtain ⟨A,B,hA,hB,hab⟩ := dvd_mul.mp hf
  have halt : ¬X^2+1∣C := by
    rintro ⟨z,hz⟩
    have hh : (X^2+1)*(X^2-1)=(X^2+1)*((k-1)*z) := by
      rw [←hdiff,hC,hz]; ring
    have hh' := Nat.eq_of_mul_eq_mul_left (by positivity) hh
    have hper : k-1 ∣ 2^(2^(t+1))-1 := by
      rw [pow_succ 2 t,pow_mul]; exact ⟨z,hh'⟩
    have hle := Nat.le_of_dvd (by positivity) ((order_test _ _).mpr hper)
    rw [hd,pow_succ 2 (t+1)] at hle
    have : 0<(2:ℕ)^(t+1) := by positivity
    omega
  have ha0 : A≠0 := by rintro rfl; simp at hab
  have ha1 : 1<A := by
    by_contra! hs
    have heq : A=1 := by omega
    rw [heq,one_mul] at hab
    exact halt (hab ▸ hB)
  have has : A<X := (Nat.le_of_dvd (by omega : 0<k-1) hA).trans_lt (by omega)
  have hbs : X+1<B := by
    by_contra! hs
    have h := Nat.mul_le_mul (show A≤X-1 by omega) hs
    have hh : (X-1)*(X+1)+1=X^2 := by
      have hx' := Nat.sub_add_cancel hx.le
      generalize X-1=y at hx' ⊢; rw [←hx']; ring
    omega
  obtain ⟨q,r,hq,hr,hqA,hrB,hne⟩ := cross_primes (by positivity : 0<2^t) ha1 (by omega : 1<B) hab
  exact ⟨hkX,A,B,q,r,hab,ha1,has,hbs,hA,hB,hq,hr,hqA,hrB,hne⟩


private theorem top_order {p t : ℕ} (hp : p.Prime) (hd : p ∣ ((2:ℕ)^(2^t))^2+1) :
    orderOf (2:ZMod p)=2^(t+2) := by
  have hp2 : p≠2 := by
    rintro rfl
    have he := dvd_pow_self 2 (pow_ne_zero t (by decide : (2:ℕ)≠0))
    have h2 := he.trans (dvd_pow_self ((2:ℕ)^(2^t)) (by decide : 2≠0))
    omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2<p) := ⟨by have := hp.two_le; omega⟩
  have ha : (2:ZMod p)^(2^(t+1)) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [pow_succ 2 t,pow_mul]
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  apply orderOf_eq_prime_pow
  · rw [ha]; exact ZMod.neg_one_ne_one
  · rw [pow_succ 2 (t+1),pow_mul,ha]; ring

/-- Two distinct primes of the full predecessor order occur on opposite
sides of the Mersenne factorization in the internal branch. -/
theorem two_maximal_primes {k t C : ℕ} (hk : 1<k)
    (hd : orderOf (2:ZMod (k-1))=2^(t+2))
    (hC : 2^(2^(t+2))-1=(k-1)*C) (hi : (k+1)*(k^2+1) ∣ C) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q≠r ∧ q∣k-1 ∧ r∣C ∧
      orderOf (2:ZMod q)=2^(t+2) ∧ orderOf (2:ZMod r)=2^(t+2) := by
  obtain ⟨_,A,B,q,r,hab,_,_,_,ha,hb,hq,hr,hqa,hrb,hne⟩ := split hk hd hC hi
  exact ⟨q,r,hq,hr,hne,hqa.trans ha,hrb.trans hb,
    top_order hq (hab ▸ hqa.trans (dvd_mul_right A B)),
    top_order hr (hab ▸ hrb.trans (dvd_mul_left B A))⟩

/-- A prime highest Fermat layer rules out the internal branch outright. -/
theorem prime_top_excludes {k t C : ℕ} (hk : 1<k)
    (hd : orderOf (2:ZMod (k-1))=2^(t+2))
    (hC : 2^(2^(t+2))-1=(k-1)*C) (hp : (((2:ℕ)^(2^t))^2+1).Prime) :
    ¬(k+1)*(k^2+1) ∣ C := by
  intro hi
  obtain ⟨_,A,B,q,r,hab,ha,_,hb,_,_,_,_,_,_,_⟩ := split hk hd hC hi
  exact Nat.not_prime_mul ha.ne' (by omega) (hab ▸ hp)

end HaslerInternalTop
#print axioms HaslerInternalTop.split
#print axioms HaslerInternalTop.two_maximal_primes
#print axioms HaslerInternalTop.prime_top_excludes