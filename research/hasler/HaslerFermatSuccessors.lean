import HaslerFermatSuccessorData
import HaslerFiveLayers

namespace HaslerFermatSuccessors

open private low nine ten small_primes nine_primes ten_primes from HaslerLayerCheck
open private factors from HaslerTwelfthCore
open private primes from HaslerFivePartial
open private fermat_factor_residue from HaslerLayerDescent
open HaslerFivePartial (published layer)
open HaslerFermatSuccessorSieve (table table_sound support_saturation)

private def base : List ℕ := low.tail ++ nine ++ ten ++ factors

/-- All completely certified prime factors of F4 through F11, followed by the
specified published factors of F12 through F_(t-1). -/
def known (t : ℕ) : List ℕ :=
  base ++ ((List.range (t-12)).flatMap fun u => published (13+u))

private theorem base_prime {q : ℕ} (h : q∈base) : q.Prime := by
  simp only [base,List.mem_append] at h
  rcases h with ((ha|hb)|hc)|hd
  · exact small_primes q (List.mem_of_mem_tail ha)
  · exact nine_primes q hb
  · exact ten_primes q hc
  · exact HaslerFermatEleven.primes q hd

private theorem known_prime {q t : ℕ} (ht : t≤16) (h : q∈known t) : q.Prime := by
  rcases List.mem_append.mp h with h|h
  · exact base_prime h
  · obtain ⟨u,hu,hq⟩ := List.mem_flatMap.mp h
    have hu' := List.mem_range.mp hu
    exact primes (by omega : 13≤13+u) (by omega : 13+u≤16) q hq

set_option exponentiation.threshold 65536 in
private theorem saturated_data {t : ℕ} (ht : 13≤t) (ht' : t≤16) :
    (known t).prod ∣ 2^(2^t)-1 ∧
      (known t).prod.Coprime ((2^(2^t)-1)/(known t).prod) := by
  interval_cases t <;> decide +kernel

open HaslerFermatSuccessorData (leftList rightList check)

private theorem same_data {t : ℕ} (hl : 13≤t) (hu : t≤16) :
    HaslerFermatSuccessorData.known t = known t := by
  interval_cases t <;> decide +kernel

private theorem successor_congr {t B k n : ℕ} (ht : 13≤t) (ht' : t≤16)
    (hf : B∣layer t) (hb : 1<B) (hk : k=65535*B+1)
    (hn : n=k+1 ∨ n=k^2+1) : n≡65537 [MOD 65535*2^t] ∧ B∣n-2 := by
  have hres := fermat_factor_residue (t:=t-1) hf
  rw [Nat.sub_add_cancel (by omega : 1≤t)] at hres
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (by omega : 1≤B)).mp hres.symm
  have hEq : B=2^t*u+1 := by omega
  have hm : k≡65536 [MOD 65535*2^t] := by
    rw [hk,hEq,show 65535*(2^t*u+1)+1=(65535*2^t)*u+65536 by ring]
    simp [Nat.ModEq,Nat.add_mod]
  rcases hn with rfl|rfl
  · exact ⟨hm.add_right 1,by rw [hk,show 65535*B+1+1-2=65535*B by omega]; exact dvd_mul_left _ _⟩
  · refine ⟨((hm.pow 2).add_right 1).trans ?_,?_⟩
    · interval_cases t <;> decide +kernel
    · rw [hk,show (65535*B+1)^2+1-2=B*(65535*(65535*B+2)) by
        apply Nat.sub_eq_of_eq_add; ring]
      exact dvd_mul_right _ _

/-- A successful divisor table forces a prime outside the recorded factors
in each successor. Powers of previously recorded primes are accounted for. -/
theorem new_prime_of_divisors {t B k n : ℕ} (ht : 13≤t) (ht' : t≤16)
    (hc : ∀ u, u∣(known t).prod → u≡65537 [MOD 65535*2^t] → (u-2).Coprime (layer t)) (hb : 1<B) (hf : B∣layer t) (hk : k=65535*B+1)
    (ha : k^4-1∣2^k-1) (hn : n=k+1 ∨ n=k^2+1) :
    ∃ q : ℕ, q.Prime ∧ q∣n ∧ ¬q∣(known t).prod := by
  have hkpos : 1<k := by omega
  obtain ⟨hm,hd⟩ := successor_congr ht ht' hf hb hk hn
  have hd4 : n∣k^4-1 := by
    have he := Nat.sub_add_cancel hkpos.le
    have hf4 : k^4-1=(k-1)*(k+1)*(k^2+1) := by
      apply Nat.sub_eq_of_eq_add; generalize k-1=z at he ⊢; rw [←he]; ring
    rw [hf4]
    rcases hn with rfl|rfl
    · exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    · exact dvd_mul_left _ _
  have hcop : n.Coprime k := by
    rcases hn with rfl|rfl
    · exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    · exact Nat.Coprime.of_dvd_right (dvd_pow_self k (by decide : 2≠0))
        (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _))
  by_contra! hnot
  obtain ⟨hdK,hK⟩ := saturated_data ht ht'
  have hnK := support_saturation hkpos.le hcop (hd4.trans ha) hdK hK hnot
  have hgd := hc n hnK hm
  have hone := hgd.gcd_eq_one ▸ Nat.dvd_gcd hd hf
  exact (by have := Nat.dvd_one.mp hone; omega)

/-- A successful divisor table forces a prime outside the recorded factors
in each successor. Powers of previously recorded primes are accounted for. -/
theorem new_prime_of_check {t B k n : ℕ} (ht : 13≤t) (ht' : t≤16)
    (hc : check t=true) (hb : 1<B) (hf : B∣layer t) (hk : k=65535*B+1)
    (ha : k^4-1∣2^k-1) (hn : n=k+1 ∨ n=k^2+1) :
    ∃ q : ℕ, q.Prime ∧ q∣n ∧ ¬q∣(known t).prod := by
  apply new_prime_of_divisors ht ht' _ hb hf hk ha hn
  intro u hu hm
  have hlr : leftList t ++ rightList t=known t := (HaslerFermatSuccessorData.split t).trans (same_data ht ht')
  have hL : ∀ q∈leftList t, Nat.Prime q := fun q h => known_prime ht' (hlr ▸ List.mem_append_left _ h)
  have hR : ∀ q∈rightList t, Nat.Prime q := fun q h => known_prime ht' (hlr ▸ List.mem_append_right _ h)
  rw [←hlr,List.prod_append] at hu
  exact table_sound hL hR hc hu hm

end HaslerFermatSuccessors
#print axioms HaslerFermatSuccessors.new_prime_of_check
#print axioms HaslerFermatSuccessors.new_prime_of_divisors
