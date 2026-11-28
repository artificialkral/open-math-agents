import HaslerCubicPowerShape

namespace HaslerSixCofactor
private abbrev M : ℕ := 2545165805

private def primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,47,53,59,61,67,71,79,89,97,101,103,107,113,127,131,151,157,163,173,181,191,193,199,223,239,241,283,293,307,347,349,367,389,401,421,439,457,467,487,499,521,541,557,599,659,683,709,743,787,859,863,967,971,983,1009,1103,1181,1283,1307,1367,1427,2011,2017,2027,2179,2251,2477,2659,3361,3389,3529,4007,4027,4133,5701,6007,6043,7681,8999,9811,10313,10667,11113,14639,19157,21383,24877,26021,43691,51721,53639,86201,87211,90511,98269,99787,148997,157051,173969,228923,297263,301703,467003,649277,1782329,3486529,6878827,23137871]

private def subproducts : List ℕ → List ℕ
  | [] => [1]
  | q::qs => subproducts qs ++ (subproducts qs).map (q*·)

private theorem mem_subproducts {d : ℕ} (L : List ℕ) (hL : ∀ q∈L, Nat.Prime q)
    (hd : d∣L.prod) : d ∈ subproducts L := by
  induction L generalizing d with
  | nil => simpa [subproducts] using Nat.dvd_one.mp hd
  | cons q qs ih =>
    obtain ⟨a,b,ha,hb,hab⟩ := dvd_mul.mp (show d∣q*qs.prod from hd)
    have hb' := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) hb
    have hprime := hL q List.mem_cons_self
    rcases (Nat.dvd_prime hprime).mp ha with rfl|rfl
    · simpa [subproducts,hab] using (Or.inl hb' : b∈subproducts qs ∨ ∃ z∈subproducts qs,q*z=b)
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨b,hb',hab.symm⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem candidate {d p : ℕ} (hp : p.Prime) (hd : d∣M) (hpd : p∣d+1) :
    p ∈ primes := by
  let L : List ℕ := [5,7,13,19,37,73,109]
  have hh : d ∈ subproducts L := mem_subproducts L (by decide) hd
  have cert : ∀ z ∈ subproducts L, z+1 ∣ primes.prod^32 := by decide
  have hprod := hp.dvd_of_dvd_pow (hpd.trans (cert d hh))
  have aux (l : List ℕ) (hall : ∀ q∈l, Nat.Prime q) (hl : p∣l.prod) : p∈l := by
    induction l with
    | nil => exact (hp.not_dvd_one hl).elim
    | cons q qs ih =>
      rcases hp.dvd_mul.mp hl with hq|hqs
      · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (hall q List.mem_cons_self)).mp hq))
      · exact List.mem_cons_of_mem _ (ih (fun z hz => hall z (List.mem_cons_of_mem _ hz)) hqs)
  apply aux primes _ hprod
  intro q hq
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

private def passes (p s : ℕ) : Prop :=
  p∣(s-1).gcd M + 1 ∧ (s+1).gcd M ≡ 1 [MOD p] ∧
    (s^2+1).gcd M ≡ 1 [MOD p] ∧ (s^4+1).gcd M ≡ 1 [MOD p]

private instance (p s : ℕ) : Decidable (passes p s) := by unfold passes; infer_instance

private def row (p i : ℕ) : ℕ := M+(6*p^(i+1))%M
private def remaining : List ℕ := [2,3,5,11,31,61,401,43691,86201]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem period_check : ∀ p∈primes, 6*p^(216+1) ≡ 6*p [MOD M] := by decide

private theorem periodic {p e : ℕ} (hp : p∈primes) (he : 0<e) :
    6*p^e ≡ row p ((e-1)%216) [MOD M] := by
  have base := period_check p hp
  have step (l r : ℕ) : 6*p^(216*l+r+1) ≡ 6*p^(r+1) [MOD M] := by
    induction l with
    | zero => simp only [Nat.mul_zero,Nat.zero_add]; rfl
    | succ l ih =>
      have hh := base.mul_right (p^(216*l+r))
      rw [show 6*p^(216+1)*p^(216*l+r)=6*p^(216*(l+1)+r+1) by rw [mul_assoc,←pow_add]; congr 2; ring,
        show 6*p*p^(216*l+r)=6*p^(216*l+r+1) by rw [pow_succ]; ring] at hh
      exact hh.trans ih
  have he' : e=216*((e-1)/216)+(e-1)%216+1 := by omega
  have hstep := step ((e-1)/216) ((e-1)%216)
  rw [←he'] at hstep
  apply hstep.trans
  change _ % M = (M+_)%M
  simp

private theorem passes_congr {p x y : ℕ} (hx : 1≤x) (hy : 1≤y) (he : x≡y [MOD M]) (hp : passes p x) : passes p y := by
  unfold passes at hp ⊢
  rwa [←(he.sub hx hy Nat.ModEq.rfl).gcd_eq,←(he.add_right 1).gcd_eq,
    ←((he.pow 2).add_right 1).gcd_eq,←((he.pow 4).add_right 1).gcd_eq]

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private def clean (p : ℕ) (x : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => !decide (passes p (M+x)) && clean p (x*p%M) n

private theorem clean_spec (p n x i : ℕ) (hx : x<M) (hn : clean p x n=true) (hi : i<n) :
    ¬passes p (M+(x*p^i)%M) := by
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    obtain ⟨hno,hn⟩ := Bool.and_eq_true_iff.mp hn
    cases i with
    | zero => simpa only [pow_zero,mul_one,Nat.mod_eq_of_lt hx,Bool.not_eq_true',decide_eq_false_iff_not] using hno
    | succ i =>
      have hw := ih (x*p%M) i (Nat.mod_lt _ (by decide)) hn (by omega)
      rwa [Nat.mod_mul_mod, Nat.mul_assoc,mul_comm p (p^i),←pow_succ] at hw

private abbrev chunk0 : List ℕ := [7,13,17,19,23,29,37,41,47,53,59,67]
private theorem blocked0 : chunk0.all (fun p => clean p (6*p%M) 216) = true := by decide

private abbrev chunk1 : List ℕ := [71,79,89,97,101,103,107,113,127,131,151,157]
private theorem blocked1 : chunk1.all (fun p => clean p (6*p%M) 216) = true := by decide

private abbrev chunk2 : List ℕ := [163,173,181,191,193,199,223,239,241,283,293,307]
private theorem blocked2 : chunk2.all (fun p => clean p (6*p%M) 216) = true := by decide

private abbrev chunk3 : List ℕ := [347,349,367,389,421,439,457,467,487,499,521,541]
private theorem blocked3 : chunk3.all (fun p => clean p (6*p%M) 216) = true := by decide

private abbrev chunk4 : List ℕ := [557,599,659,683,709,743,787,859,863,967,971,983]
private theorem blocked4 : chunk4.all (fun p => clean p (6*p%M) 216) = true := by decide

private abbrev chunk5 : List ℕ := [1009,1103,1181,1283,1307,1367,1427,2011,2017,2027,2179,2251]
private theorem blocked5 : chunk5.all (fun p => clean p (6*p%M) 216) = true := by decide

private abbrev chunk6 : List ℕ := [2477,2659,3361,3389,3529,4007,4027,4133,5701,6007,6043,7681]
private theorem blocked6 : chunk6.all (fun p => clean p (6*p%M) 216) = true := by decide

private abbrev chunk7 : List ℕ := [8999,9811,10313,10667,11113,14639,19157,21383,24877,26021,51721,53639]
private theorem blocked7 : chunk7.all (fun p => clean p (6*p%M) 216) = true := by decide

private abbrev chunk8 : List ℕ := [87211,90511,98269,99787,148997,157051,173969,228923,297263,301703,467003,649277]
private theorem blocked8 : chunk8.all (fun p => clean p (6*p%M) 216) = true := by decide

private abbrev chunk9 : List ℕ := [1782329,3486529,6878827,23137871]
private theorem blocked9 : chunk9.all (fun p => clean p (6*p%M) 216) = true := by decide

private theorem sieve {p : ℕ} (hp : p∈primes) (i : Fin 216) (ht : passes p (row p i.val)) : p∈remaining := by
  by_contra hn
  have covers : ∀ z∈primes, z∈remaining ∨ z∈chunk0 ∨ z∈chunk1 ∨ z∈chunk2 ∨ z∈chunk3 ∨ z∈chunk4 ∨ z∈chunk5 ∨ z∈chunk6 ∨ z∈chunk7 ∨ z∈chunk8 ∨ z∈chunk9 := by decide
  have hrow : passes p (M+((6*p%M)*p^i.val)%M) := by
    rw [Nat.mod_mul_mod]
    have hpow : (6*p)*p^i.val=6*p^(i.val+1) := by rw [pow_succ]; ring
    rw [hpow]
    exact ht
  have reject {qs : List ℕ} (checked : qs.all (fun z => clean z (6*z%M) 216) = true) (hq : p∈qs) : False :=
    clean_spec p 216 (6*p%M) i.val (Nat.mod_lt _ (by decide)) ((List.all_eq_true.mp checked) p hq) i.isLt hrow
  obtain hh | h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 := covers p hp
  · exact hn hh
  · exact reject blocked0 h0
  · exact reject blocked1 h1
  · exact reject blocked2 h2
  · exact reject blocked3 h3
  · exact reject blocked4 h4
  · exact reject blocked5 h5
  · exact reject blocked6 h6
  · exact reject blocked7 h7
  · exact reject blocked8 h8
  · exact reject blocked9 h9

private theorem reduce_factor {p e n : ℕ} (hp : p.Prime) (he : 0<e) (hn : n≠0)
    (hcp : n.Coprime p) (hc3 : n.Coprime 3) (hd : n∣2^((6*p^e)^2)-1) :
    n.gcd M ≡ n [MOD p] := by
  have hpow : (6*p^e)^2=36*p^(2*e) := by rw [mul_pow,←pow_mul,Nat.mul_comm e 2]; rfl
  rw [hpow] at hd
  have h := HaslerPartial.gcd_mersenne_mod_prime_pow (r:=36) (a:=2*e) (b:=0)
    hn (by decide) hp (by omega) hcp hd
  have hc27 : n.Coprime 27 := hc3.pow_right 3
  simp only [pow_zero,mul_one,zero_add,pow_one] at h
  change n.gcd (27*M) ≡ n [MOD p] at h
  rwa [Nat.Coprime.gcd_mul_left_cancel_right _ hc27.symm] at h

private theorem necessary {p e : ℕ} (hp : p.Prime) (he : 0<e)
    (hh : ((6*p^e)^2)^4-1 ∣ 2^((6*p^e)^2)-1) : passes p (6*p^e) := by
  let s := 6*p^e
  have hs : 1<s := by dsimp [s]; have := Nat.one_le_pow e p hp.pos; omega
  have hsp : p∣s := (dvd_pow_self p he.ne').trans (dvd_mul_left _ _)
  have hs3 : 3∣s := (by decide : 3∣6).trans (dvd_mul_right _ _)
  have h8 : s^8-1∣2^(s^2)-1 := by simpa only [s,←pow_mul] using hh
  have hsub : s-1∣2^(s^2)-1 := (Nat.sub_one_dvd_pow_sub_one s 8).trans h8
  have hplus {j : ℕ} (hj : j=1 ∨ j=2 ∨ j=4) : s^j+1∣2^(s^2)-1 := by
    have hf : s^j+1∣(s^j)^2-1 := by
      refine ⟨s^j-1,Nat.sub_eq_of_eq_add ?_⟩
      have hz := Nat.sub_add_cancel (Nat.one_le_pow j s hs.le)
      generalize s^j-1=y at hz ⊢; rw [←hz]; ring
    apply hf.trans
    apply dvd_trans _ h8
    rcases hj with rfl|rfl|rfl
    · rw [show s^8=(s^2)^4 by ring,pow_one]; exact Nat.sub_one_dvd_pow_sub_one _ _
    · rw [show s^8=(s^4)^2 by ring,show (s^2)^2=s^4 by ring]; exact Nat.sub_one_dvd_pow_sub_one _ _
    · rw [←pow_mul]
  have cp {r : ℕ} (hr : r.Prime) (hrs : r∣s) : (s-1).Coprime r := by
    apply Nat.Coprime.symm (hr.coprime_iff_not_dvd.mpr ?_)
    intro hd
    exact hr.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr (by rwa [Nat.sub_add_cancel hs.le] : r∣s-1+1))
  have ca {r : ℕ} (hr : r.Prime) (hrs : r∣s) (j : ℕ) (hj : j≠0) : (s^j+1).Coprime r := by
    apply Nat.Coprime.symm (hr.coprime_iff_not_dvd.mpr ?_)
    intro hd
    exact hr.not_dvd_one ((Nat.dvd_add_iff_right (hrs.trans (dvd_pow_self s hj))).mpr hd)
  have hsubc := reduce_factor hp he (by omega : s-1≠0) (cp hp hsp) (cp Nat.prime_three hs3) hsub
  have hsubr : p∣(s-1).gcd M +1 :=
    Nat.modEq_zero_iff_dvd.mp ((hsubc.add_right 1).trans (by simpa [Nat.sub_add_cancel hs.le] using Nat.modEq_zero_iff_dvd.mpr hsp))
  have hmain (j : ℕ) (hj : j=1 ∨ j=2 ∨ j=4) : (s^j+1).gcd M ≡1 [MOD p] := by
    have hz : j≠0 := by rcases hj with rfl|rfl|rfl <;> decide
    have hf := reduce_factor hp he (by omega : s^j+1≠0) (ca hp hsp j hz) (ca Nat.prime_three hs3 j hz) (hplus hj)
    exact hf.trans ((Nat.modEq_zero_iff_dvd.mpr (hsp.trans (dvd_pow_self s hz))).add_right 1)
  exact ⟨hsubr,by simpa only [pow_one] using hmain 1 (Or.inl rfl),hmain 2 (Or.inr (Or.inl rfl)),hmain 4 (Or.inr (Or.inr rfl))⟩

/-- In the cofactor-six square family, independently of any assumption
that a successor be prime, only seven odd primes can occur. -/
theorem prime_bases {p e : ℕ} (hp : p.Prime) (hp2 : p≠2) (he : 0<e)
    (h : ((6*p^e)^2)^4-1 ∣ 2^((6*p^e)^2)-1) :
    p∈[5,11,31,61,401,43691,86201] := by
  have hpass := necessary hp he h
  have hc := candidate hp (Nat.gcd_dvd_right (6*p^e-1) M) hpass.1
  have hrow := periodic hc he
  have hs0 : 1≤6*p^e := Nat.mul_pos (by decide) (pow_pos hp.pos _)
  have hr0 : 1≤row p ((e-1)%216) := by unfold row M; omega
  have hu := sieve hc ⟨(e-1)%216,Nat.mod_lt _ (by decide)⟩ (passes_congr hs0 hr0 hrow hpass)
  have hp3 : p≠3 := by
    rintro rfl
    apply HaslerPartial.no_four_times_odd_prime_pow Nat.prime_three (by decide) (a:=2*e+2) (by omega)
    rwa [show 4*3^(2*e+2)=(6*3^e)^2 by rw [pow_add,mul_pow,←pow_mul,Nat.mul_comm e 2]; ring]
  simpa [remaining,hp2,hp3] using hu

#print axioms prime_bases
end HaslerSixCofactor