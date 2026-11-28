import HaslerInternalSubgroup
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Batteries.Tactic.OpenPrivate

namespace HaslerCubicCover
open private order_test from HaslerOrderInterface

/-- At the three moduli 7, 9 and 13 the fourth power of 2 has order
three. Record whether the fourth power of p attains all three possible
relative logarithms, at one of the moduli for each logarithm. -/
def covered (p : ℕ) : Bool :=
  (List.range 3).all fun i => [7,9,13].any fun q => (p%819)^4%q == 16^i%q

private theorem index (a e : ℕ) (he : ¬3∣e ∨ 3∣a) :
    ∃ i : Fin 3, 3∣a+i.val*e := by
  rcases he with h|h
  · have ht : ∀ b c : Fin 3, c.val≠0 → ∃ i : Fin 3, (b.val+i.val*c.val)%3=0 := by decide
    obtain ⟨i,hi⟩ := ht ⟨a%3,Nat.mod_lt _ (by decide)⟩ ⟨e%3,Nat.mod_lt _ (by decide)⟩
      (fun hh => h (Nat.dvd_of_mod_eq_zero hh))
    have hm := ((Nat.mod_modEq a 3).add ((Nat.mod_modEq e 3).mul_left i.val)).symm
    exact ⟨i,Nat.modEq_zero_iff_dvd.mp (hm.trans hi)⟩
  · exact ⟨0,by simpa using h⟩

private theorem modulus {q : ℕ} (h : q ∈ [7,9,13]) :
    q ∣ 819 ∧ q.totient ∣ 12 ∧ (16:ZMod q)^3=1 ∧ 3 ∣ orderOf (2:ZMod q) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · have ho : orderOf (2:ZMod 7)=3 := (orderOf_eq_prime_iff (x:=(2:ZMod 7))).mpr ⟨by decide,by decide⟩
    exact ⟨by decide,by decide,by decide,ho ▸ dvd_refl _⟩
  · have ho : orderOf (2:ZMod 9)=6 := (orderOf_eq_iff (by decide : 0<6)).mpr
      ⟨by decide,by intro j hj hh; interval_cases j <;> decide⟩
    exact ⟨by decide,by decide,by decide,ho ▸ (by decide : 3∣6)⟩
  · have ho : orderOf (2:ZMod 13)=12 := (orderOf_eq_iff (by decide : 0<12)).mpr
      ⟨by decide,by intro j hj hh; interval_cases j <;> decide⟩
    exact ⟨by decide,by decide,by decide,ho ▸ (by decide : 3∣12)⟩

private theorem witness {p a e r J : ℕ} (hc : covered p = true) (hp : ¬3∣p)
    (hr : r.Coprime 819) (he : ¬3∣e ∨ 3∣a) :
    let K := (2^a*p^e*r^3)^J
    ¬3∣K ∧ ∃ q ∈ [7,9,13], q∣K^4-1 := by
  let s := (2:ℕ)^a*p^e*r^3
  let K := s^J
  change ¬3∣K ∧ ∃ q ∈ [7,9,13], q∣K^4-1
  obtain ⟨i,hi⟩ := index a e he
  obtain ⟨q,hq,hmod⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc i.val (List.mem_range.mpr i.isLt))
  have heq : (p%819)^4 ≡ 16^i.val [MOD q] := beq_iff_eq.mp hmod
  obtain ⟨hq819,hφ,h16,hord⟩ := modulus hq
  have hpr : (p:ZMod q)^4 = 16^i.val := by
    have hz := ((((Nat.mod_modEq p 819).of_dvd hq819).pow 4).symm.trans heq)
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hz
  have hr12 : (r:ZMod q)^12=1 := by
    obtain ⟨b,hb⟩ := hφ
    have hh := (Nat.ModEq.pow_totient (hr.coprime_dvd_right hq819)).pow b
    rw [one_pow,←pow_mul,←hb] at hh
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
  have hs : (s:ZMod q)^4=1 := by
    dsimp [s]; push_cast
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,
      mul_comm a 4,pow_mul 2 4 a,mul_comm e 4,pow_mul (p:ZMod q) 4 e]
    rw [show (2:ZMod q)^4=16 by ring]
    change (16:ZMod q)^a*((p:ZMod q)^4)^e*(r:ZMod q)^12=1
    rw [hr12,mul_one,hpr,←pow_mul,←pow_add]
    obtain ⟨b,hb⟩ := hi
    rw [hb,pow_mul,h16,one_pow]
  have hK : (K:ZMod q)^4=1 := by
    dsimp [K]; push_cast; rw [←pow_mul,mul_comm J 4,pow_mul,hs,one_pow]
  have hr3 : ¬3∣r := (Nat.prime_three.coprime_iff_not_dvd.mp
    ((hr.coprime_dvd_right (by decide : 3∣819)).symm))
  have hK3 : ¬3∣K := by
    intro hbad
    have hds := Nat.prime_three.dvd_of_dvd_pow hbad
    rcases Nat.prime_three.dvd_mul.mp hds with hL|hR
    · rcases Nat.prime_three.dvd_mul.mp hL with h2|hp'
      · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h2)
      · exact hp (Nat.prime_three.dvd_of_dvd_pow hp')
    · exact hr3 (Nat.prime_three.dvd_of_dvd_pow hR)
  have hKpos : 0<K := Nat.pos_of_ne_zero (fun hh => hK3 (hh ▸ dvd_zero _))
  have hqd : q ∣ K^4-1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow 4 K hKpos)).mp
    ((ZMod.natCast_eq_natCast_iff 1 (K^4) q).mp (by push_cast; exact hK.symm))
  exact ⟨hK3,q,hq,hqd⟩

/-- The covering excludes all two-adic exponents, all exponents of p
coprime to 3, arbitrary additional cubes coprime to 819 and every
positive power of the resulting base. It also excludes all e if 3|a. -/
theorem excludes {p a e r J : ℕ} (hc : covered p = true) (hp : ¬3∣p)
    (hr : r.Coprime 819) (he : ¬3∣e ∨ 3∣a) :
    let K := (2^a*p^e*r^3)^J
    ¬ K^4-1 ∣ 2^K-1 := by
  intro K h
  obtain ⟨hK3,q,hq,hqd⟩ := witness (J:=J) hc hp hr he
  exact hK3 ((modulus hq).2.2.2.trans ((order_test _ _).mpr (hqd.trans h)))

/-- In a genuine H2 predecessor candidate, the cubic covering always
finds an inadmissible prime at one of the two successors. The repeated
factor 9 cannot occur in either successor, since 3 divides K-1. -/
theorem h2_external {p a e r J K t : ℕ} (hk : 1<K) (hk4 : 4∣K)
    (hK : K=(2^a*p^e*r^3)^J) (hc : covered p=true) (hp : ¬3∣p)
    (hr : r.Coprime 819) (he : ¬3∣e ∨ 3∣a)
    (hd : orderOf (2 : ZMod (K-1))=2^t) :
    ∃ q : ℕ, (q=7 ∨ q=13) ∧ q.Prime ∧ (q∣K+1 ∨ q∣K^2+1) ∧
      3∣orderOf (2 : ZMod q) ∧ ¬ orderOf (2 : ZMod q)∣K := by
  obtain ⟨hK3,q,hq,hqd⟩ := witness (J:=J) hc hp hr he
  rw [←hK] at hK3 hqd
  have horder := (modulus hq).2.2.2
  have hpred := (order_test _ _).mp (hd ▸ dvd_refl _ : orderOf (2 : ZMod (K-1)) ∣ 2^t)
  have hnp : ¬q∣K-1 := by
    intro h
    have hh := horder.trans ((order_test q (2^t)).mpr (h.trans hpred))
    exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow hh)
  have hfac : K^4-1=(K-1)*((K+1)*(K^2+1)) := by
    apply Nat.sub_eq_of_eq_add
    have h := Nat.sub_add_cancel hk.le; generalize K-1=z at *; rw [←h]; ring
  rw [hfac] at hqd
  have h7or : q=7 ∨ q=13 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h|rfl|h
    · exact Or.inl h
    · have h3 := HaslerInternalSubgroup.predecessor_three hk hk4 hd
      have hneg : (K:ZMod 3)=1 := by
        simpa using ((ZMod.natCast_eq_natCast_iff 1 K 3).mpr (Nat.modEq_of_dvd' hk.le h3)).symm
      have hcop : (3:ℕ).Coprime ((K+1)*(K^2+1)) := by
        apply Nat.prime_three.coprime_iff_not_dvd.mpr
        intro hz
        have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hz
        push_cast at hh
        rw [hneg] at hh
        exact (by decide : ¬((1:ZMod 3)+1)*(1^2+1)=0) hh
      exact (hnp ((hcop.pow_left 2).dvd_mul_right.mp hqd)).elim
    · exact Or.inr h
  have hqP : q.Prime := by rcases h7or with rfl|rfl <;> decide
  have hqs := hqP.dvd_mul.mp ((hqP.dvd_mul.mp hqd).resolve_left hnp)
  exact ⟨q,h7or,hqP,hqs,horder,fun h => hK3 (horder.trans h)⟩

/-- Exact number of residue classes, among 432 units of the modulus. -/
theorem class_count : ((List.range 819).filter fun p => p.Coprime 819 ∧ covered p=true).length=96 ∧
    (List.range 819).countP (fun p => p.Coprime 819)=432 := by decide

/-- There are arbitrarily large prime bases in a progression for which
the obstruction holds simultaneously for all the indicated exponents. -/
theorem primes (B : ℕ) : ∃ p : ℕ, B<p ∧ p.Prime ∧ p ≡ 652 [MOD 819] ∧
    ∀ a e r J : ℕ, r.Coprime 819 → (¬3∣e ∨ 3∣a) →
      ¬ ((2^a*p^e*r^3)^J)^4-1 ∣ 2^((2^a*p^e*r^3)^J)-1 := by
  obtain ⟨p,hpB,hp,hR⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (by decide : (819:ℕ)≠0) (by decide : Nat.Coprime 652 819)
  have hcover : covered p=true := by
    dsimp [covered]; rw [show p%819=652 from hR]; decide
  have hp3 : ¬3∣p := by
    have hz := hR.of_dvd (by decide : 3∣819)
    intro hh
    exact (by decide : ¬3∣652) ((hz.dvd_iff (dvd_refl 3)).mp hh)
  exact ⟨p,hpB,hp,hR,fun _ _ _ _ hr he => excludes hcover hp3 hr he⟩

end HaslerCubicCover
#print axioms HaslerCubicCover.excludes
#print axioms HaslerCubicCover.class_count
#print axioms HaslerCubicCover.primes
#print axioms HaslerCubicCover.h2_external