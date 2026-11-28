import HaslerFermatWitnesses
import HaslerFermatSuccessorLevel14
import HaslerFermatSuccessorLevel15
import HaslerFermatSuccessorLevel16

set_option exponentiation.threshold 65536
set_option maxHeartbeats 80000
namespace HaslerFourResidualLayers
open HaslerFivePartial (layer remainder)
open HaslerFermatSuccessors (known)
open HaslerFermatWitnesses (surplus)
open private known_prime same_data from HaslerFermatSuccessors
open private no_common from HaslerFermatWitnesses
open private order_test from HaslerOrderInterface

private theorem last {n : ℕ} (hn : n∣(known 16).prod) (hm : n≡65537 [MOD 65535*65536]) :
    (n-2).Coprime (layer 16) := by
  have he : HaslerFermatSuccessorData.known 16=known 16 := same_data (by decide) (by decide)
  have hP : ∀ q∈HaslerFermatSuccessorData.known 16, Nat.Prime q := by
    rw [he]
    exact fun q h => known_prime (by decide : 16≤16) h
  have hn' : n∣(HaslerFermatSuccessorData.known 16).prod := by rw [he]; exact hn
  have hcert : (n-2).Coprime (2^32768+1) :=
    @HaslerFermatLastPlan.sound HaslerFermatLastPlan.level16 hP n hn' hm
  have heF : layer 16 = (2:ℕ)^32768+1 := by rfl
  rw [heF]; exact hcert

private theorem middle_checks {t : ℕ} (ht : 14≤t) (hu : t≤15) :
    ∀ i<HaslerFermatGuardPlan.slices t, HaslerFermatGuardPlan.check t i=true := by
  rcases (by omega : t=14 ∨ t=15) with rfl|rfl
  · exact HaslerFermatGuardPlan.level14
  · exact HaslerFermatGuardPlan.level15

private theorem middle {t n : ℕ} (ht : 14≤t) (hu : t≤15) (hn : n∣(known t).prod)
    (hm : n≡65537 [MOD 65535*2^t]) : (n-2).Coprime (layer t) := by
  have hup : t≤16 := by omega
  have hp := HaslerFermatGuardPlan.covers ht hup
  rw [same_data (by omega) hup] at hp
  have hL : ∀ q∈HaslerFermatGuardPlan.left t, Nat.Prime q :=
    fun q h => known_prime hup (hp.mem_iff.mp (List.mem_append_left _ h))
  have hR : ∀ q∈HaslerFermatGuardPlan.right t, Nat.Prime q :=
    fun q h => known_prime hup (hp.mem_iff.mp (List.mem_append_right _ h))
  have hp' := hp.prod_eq
  rw [List.prod_append] at hp'
  have hdiv : n∣(HaslerFermatGuardPlan.left t).prod*(HaslerFermatGuardPlan.right t).prod := by
    rw [hp']; exact hn
  have hs : 0<HaslerFermatGuardPlan.slices t := by simp [HaslerFermatGuardPlan.slices,show t≠16 by omega]
  have hchecks := middle_checks ht hu
  unfold HaslerFermatGuardPlan.check at hchecks
  unfold HaslerFivePartial.layer
  exact @HaslerGuardedDivisors.sound (HaslerFermatGuardPlan.left t) (HaslerFermatGuardPlan.right t)
    (65535*2^t) 65537 (2^(2^(t-1))+1) (HaslerFermatGuardPlan.slices t) n hs hL hR hchecks hdiv hm

private theorem guarded {t n : ℕ} (ht : 14≤t) (hu : t≤16) (hn : n∣(known t).prod)
    (hm : n≡65537 [MOD 65535*2^t]) : (n-2).Coprime (layer t) := by
  rcases eq_or_lt_of_le hu with rfl|hlt
  · exact last hn hm
  · exact middle ht (by omega) hn hm

/-- In all four remaining five-order cases neither successor can be built entirely
from the certified prime factors up to the corresponding top layer. -/
theorem successor {t B k n : ℕ} (ht : 13≤t) (hu : t≤16)
    (hb : 1<B) (hf : B∣layer t) (hk : k=65535*B+1)
    (ha : k^4-1∣2^k-1) (hn : n=k+1 ∨ n=k^2+1) :
    ∃ q : ℕ, q.Prime ∧ q∣n ∧ ¬q∣(known t).prod ∧
      (q∣surplus t ∨ ¬orderOf (2:ZMod q)∣2^t) := by
  have hex : ∃ q : ℕ, q.Prime ∧ q∣n ∧ ¬q∣(known t).prod := by
    rcases eq_or_lt_of_le ht with h13|h14
    · subst t
      exact HaslerFermatSuccessors.new_prime_of_check (t:=13) (by decide) (by decide)
        HaslerFermatSuccessorData.level13 hb hf hk ha hn
    · exact HaslerFermatSuccessors.new_prime_of_divisors ht hu (fun _ => guarded h14 hu) hb hf hk ha hn
  obtain ⟨q,hq,hd,he⟩ := hex
  exact ⟨q,hq,hd,he,HaslerFermatWitnesses.alternative ht hu hb hf hk hn hq hd he⟩

/-- In the internal branch the product of three distinct primes divides the
remaining Fermat cofactors. Their three locations are specified. -/
theorem three {t B k : ℕ} (ht : 13≤t) (hu : t≤16) (hb : 1<B) (hf : B∣layer t)
    (hk : k=65535*B+1) (ha : k^4-1∣2^k-1) (hi : k^4-1∣2^(2^t)-1) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
      p∣B ∧ q∣k+1 ∧ r∣k^2+1 ∧ p∣remainder t ∧ p*q*r∣surplus t := by
  have hgt : 1<k := by omega
  have he := even_iff_two_dvd.mp (HaslerPartial.even_of_divisibility hgt ha)
  obtain ⟨C,hC⟩ := hf
  obtain ⟨p,_,hp,_,hpB,_,hpu,_,_⟩ := HaslerFivePartial.unknown_split ht hu hb hC.symm (hk ▸ ha)
  obtain ⟨q,hq,hqk,_,hqv⟩ := successor ht hu hb (show B∣layer t from ⟨C,hC⟩) hk ha (n:=k+1) (Or.inl rfl)
  obtain ⟨r,hr,hrk,_,hrv⟩ := successor ht hu hb (show B∣layer t from ⟨C,hC⟩) hk ha (n:=k^2+1) (Or.inr rfl)
  have h4 : k^4-1=(k-1)*(k+1)*(k^2+1) := by
    apply Nat.sub_eq_of_eq_add
    have hh := Nat.sub_add_cancel hgt.le
    generalize k-1=y at hh ⊢; rw [←hh]; ring
  have hq4 : q∣k^4-1 := h4 ▸ (hqk.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)
  have hr4 : r∣k^4-1 := h4 ▸ hrk.trans (dvd_mul_left _ _)
  have hp1 : p∣k-1 := by rw [hk,Nat.add_sub_cancel]; exact hpB.trans (dvd_mul_left _ _)
  have hN := no_common hgt he hp
  have hpq : p≠q := fun hh => hN.1 hp1 (hh ▸ hqk)
  have hpr : p≠r := fun hh => hN.2.1 hp1 (hh ▸ hrk)
  have hqr : q≠r := fun hh => (no_common hgt he hq).2.2 hqk (hh ▸ hrk)
  have hrem : remainder t ∈ (List.range (t-12)).map (fun i => remainder (13+i)) :=
    List.mem_map.mpr ⟨t-13,List.mem_range.mpr (by omega),by rw [show 13+(t-13)=t by omega]⟩
  have hpd : p∣surplus t := hpu.trans (List.dvd_prod hrem)
  have hqd := hqv.resolve_right (not_not_intro ((order_test q _).mpr (hq4.trans hi)))
  have hrd := hrv.resolve_right (not_not_intro ((order_test r _).mpr (hr4.trans hi)))
  have hcpp := (Nat.coprime_primes hp hq).mpr hpq
  have hcpr := (Nat.coprime_primes hp hr).mpr hpr
  have hcqr := (Nat.coprime_primes hq hr).mpr hqr
  exact ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr,hpB,hqk,hrk,hpu,
    (hcpr.mul_left hcqr).mul_dvd_of_dvd_of_dvd (hcpp.mul_dvd_of_dvd_of_dvd hpd hqd) hrd⟩

end HaslerFourResidualLayers
#print axioms HaslerFourResidualLayers.successor
#print axioms HaslerFourResidualLayers.three
