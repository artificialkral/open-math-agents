import HaslerFermatWindow

namespace HaslerQuadraticLayer
open private order_test from HaslerOrderInterface

private theorem prime_in_layer {q u : ℕ} (hq : q.Prime) (he : orderOf (2:ZMod q)=2^(u+2)) :
    q ∣ 2^(2^(u+1))+1 := by
  let : Fact q.Prime := ⟨hq⟩
  let v := (2:ℕ)^(u+1)
  have ht : 2^(u+2)=v*2 := pow_succ _ _
  have hp : ((2:ZMod q)^v)^2=1 := by
    rw [←pow_mul,←ht,←he,pow_orderOf_eq_one]
  have hneg := (sq_eq_one_iff.mp hp).resolve_left (by
    intro h
    have hh := Nat.le_of_dvd (pow_pos (by decide) _) (orderOf_dvd_of_pow_eq_one h)
    rw [he,ht] at hh
    have : 0<v := by dsimp [v]; positivity
    omega)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  change (((2^v+1:ℕ):ZMod q))=0
  push_cast
  rw [hneg,neg_add_cancel]

/-- The largest-order layer seen by the quadratic successor cannot be
a Fermat prime for any even non-power of two, independently of Hasler. -/
theorem composite {k u : ℕ} (hk : 1<k) (hke : 2∣k) (hnon : ¬∃ n : ℕ,k=2^n)
    (he : orderOf (2:ZMod (k^2+1))=2^(u+2)) :
    ¬((2:ℕ)^(2^(u+1))+1).Prime ∧
    ∃ r : ℕ, r.Prime ∧ r∣k^2+1 ∧ r∣2^(2^(u+1))+1 ∧ orderOf (2:ZMod r)=2^(u+2) := by
  let Y := (2:ℕ)^(2^u)
  let V := (2:ℕ)^(2^(u+1))
  have hy : 1<Y := one_lt_pow₀ (by decide) (pow_ne_zero _ (by decide))
  have hY : Y^2=V := by dsimp [Y,V]; rw [pow_succ 2 u,pow_mul]
  have hV : V^2=2^(2^(u+2)) := by dsimp [V]; rw [pow_succ 2 (u+1),pow_mul]
  obtain ⟨r,hr,hrk,hord⟩ := HaslerLocalWitness.dyadic_exact (by omega : 0<u+2) he
  have hrF := prime_in_layer hr hord
  refine ⟨?_,r,hr,hrk,hrF,hord⟩
  intro hprime
  have hrp := (Nat.prime_dvd_prime_iff_eq hr hprime).mp hrF
  have hN : k^2+1∣2^(2^(u+2))-1 := (order_test _ _).mp (by rw [he])
  have hpow : 1<(2:ℕ)^(2^(u+2)) := one_lt_pow₀ (by decide) (pow_ne_zero _ (by decide))
  have hs := Nat.le_of_dvd (by omega : 0<2^(2^(u+2))-1) hN
  have hkv : k<V := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left h 2
    omega
  have h4 : k^2+1∣k^4-1 := by
    refine ⟨k^2-1,Nat.sub_eq_of_eq_add ?_⟩
    have hh := Nat.sub_add_cancel (Nat.one_le_pow 2 k hk.le)
    generalize k^2-1=w at hh ⊢; rw [show k^4=(k^2)^2 by ring,←hh]; ring
  have hdiv : Y^2+1∣k^4-1 := by rw [hY]; exact hrp ▸ hrk.trans h4
  rcases HaslerFermatWindow.window (H:=2) (by decide) hy hk
    (dvd_pow_self 2 (pow_ne_zero _ (by decide))) hke (hY ▸ hprime)
    (by rw [hY]; omega) hdiv with h|h
  · exact hnon ⟨2^u,h⟩
  · exact hnon ⟨2^(u+1),h.trans hY⟩

/-- For an internal candidate with semiprime highest predecessor layer
there is a second, strictly lower composite Fermat layer, and a prime
of that layer actually divides the quadratic successor. -/
theorem lower_composite {k t C q r : ℕ} (hk : 1<k)
    (hd : orderOf (2:ZMod (k-1))=2^(t+2)) (hdk : 2^(t+2)∣k)
    (hC : 2^(2^(t+2))-1=(k-1)*C) (hi : (k+1)*(k^2+1)∣C)
    (hq : q.Prime) (hr : r.Prime) (hqr : q≤r) (hF : ((2:ℕ)^(2^t))^2+1=q*r) :
    ∃ u p : ℕ, u<t ∧ ¬((2:ℕ)^(2^(u+1))+1).Prime ∧ p.Prime ∧ p∣k^2+1 ∧
      p∣2^(2^(u+1))+1 ∧ orderOf (2:ZMod p)=2^(u+2) ∧
      orderOf (2:ZMod (k^2+1))=2^(u+2) := by
  obtain ⟨b,z,_,_,hm,_,_⟩ := HaslerSemiprimeTop.descend hk hd hdk hC hi hq hr hqr hF
  have hb : k^2+1 ∣ 2^(2^(t+1))-1 := by
    rw [pow_succ 2 t,pow_mul,hm]
    exact (dvd_mul_left _ (k+1)).trans ((dvd_mul_left _ b).trans (dvd_mul_right _ z))
  obtain ⟨e,het,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((order_test _ _).mpr hb)
  have hke : 2∣k := (dvd_pow_self 2 (by omega : t+2≠0)).trans hdk
  have hge : 2≤e := by
    by_contra! hh
    have h1 := (order_test (k^2+1) 2).mp (he ▸ pow_dvd_pow 2 (show e≤1 by omega))
    have h2 := Nat.le_of_dvd (by decide : 0<2^2-1) h1
    norm_num at h2; nlinarith only [h2,hk]
  let u := e-2
  have hue : u+2=e := by dsimp [u]; omega
  have hnon : ¬∃ n : ℕ,k=2^n := by
    rintro ⟨n,hn⟩
    have hle := (HaslerInternalTop.split hk hd hC hi).1
    rw [hn] at hle
    have hnle := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp hle
    have hp := (order_test (k-1) n).mpr (by rw [hn])
    have hnpos : 0<n := by by_contra! ht; rw [show n=0 by omega,pow_zero] at hn; omega
    have hh := Nat.le_of_dvd hnpos hp
    rw [hd,pow_add] at hh
    norm_num at hh
    have := Nat.two_pow_pos t
    omega
  have he' : orderOf (2:ZMod (k^2+1))=2^(u+2) := hue ▸ he
  obtain ⟨hc,p,hp,hpN,hpF,hpo⟩ := composite hk hke hnon he'
  exact ⟨u,p,by omega,hc,hp,hpN,hpF,hpo,he'⟩

end HaslerQuadraticLayer
#print axioms HaslerQuadraticLayer.composite
#print axioms HaslerQuadraticLayer.lower_composite