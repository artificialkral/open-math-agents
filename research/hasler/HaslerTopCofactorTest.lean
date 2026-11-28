import HaslerTwelfthCore

namespace HaslerTopCofactorTest
open private subproducts from HaslerSixCofactor
open private low nine ten occurs children small_primes nine_primes ten_primes from HaslerLayerCheck
open private factors from HaslerTwelfthCore
open private order_test from HaslerOrderInterface
open Mathlib.Tactic.Primality (powMod powMod_def)

set_option exponentiation.threshold 65536

def parents : List ℕ :=
  ((subproducts (low++nine++ten)).map (255*·)).filter fun A => (A+1)%4096==0

def tops : List ℕ := (subproducts factors).filter (1<·)

/-- Every admissible value of this predecessor order occurs with one of the
listed 7168 lower parts and one of the 31 nonempty parts of F11. -/
theorem components {k : ℕ} (hk : 1<k) (hd : orderOf (2:ZMod (k-1))=4096)
    (hdk : 4096∣k) : ∃ A∈parents, ∃ b∈tops, A*b+1=k := by
  have hpr : ∀ q∈low++nine++ten, Nat.Prime q := by
    intro q h
    rcases List.mem_append.mp h with h|h
    · exact (List.mem_append.mp h).elim (small_primes q) (nine_primes q)
    · exact ten_primes q h
  have H := occurs (t:=11) (by decide) hk hd hdk (low++nine++ten) factors
    hpr HaslerFermatEleven.primes (by decide +kernel) (by decide +kernel)
  obtain ⟨A,hA,hk'⟩ := List.mem_flatMap.mp H
  obtain ⟨b,hb,he⟩ := List.mem_map.mp hk'
  exact ⟨A,hA,b,hb,he⟩

/-- A small witness needs no primality certificate. Its supplied period
and the failed power at the reduced exponent are checked independently. -/
def check (k w : ℕ) : Bool :=
  if w=0 then k==2^4096
  else if w=1 then powMod 2 k (k+1)!=1
  else if w=2 then powMod 2 k (k^2+1)!=1
  else (k%w)^4%w==1 && powMod 2 (w-1) w==1 && powMod 2 (k%(w-1)) w != 1

private theorem modtest {n k : ℕ} (hn : 1<n) :
    powMod 2 k n=1 ↔ orderOf (2:ZMod n)∣k := by
  rw [powMod_def,order_test,←Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))]
  change 2^k%n=1 ↔ 1%n=2^k%n
  rw [Nat.mod_eq_of_lt hn,eq_comm]

theorem sound {k w : ℕ} (hk : 1<k) (he : 2∣k) (h : k^4-1∣2^k-1)
    (hc : check k w=true) : k=2^4096 := by
  have ho := (HaslerOrderInterface.admissible_iff_three_orders hk he).mp h
  unfold check at hc
  split at hc
  · exact beq_iff_eq.mp hc
  split at hc
  · simp [((modtest (by omega : 1<k+1)).mpr ho.2.1)] at hc
  split at hc
  · simp [((modtest (by nlinarith : 1<k^2+1)).mpr ho.2.2)] at hc
  · have hw : 1<w := by omega
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hc
    obtain ⟨⟨h4,hp⟩,hn⟩ := hc
    have hm : k^4 ≡ 1 [MOD w] := by
      change k^4%w=1%w
      rwa [Nat.pow_mod,Nat.mod_eq_of_lt hw]
    have hdiv := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hk.le)).mp hm.symm
    have hper := (order_test w k).mpr (hdiv.trans h)
    exact (hn ((modtest hw).mpr ((Nat.dvd_mod_iff ((modtest hw).mp hp)).mpr hper))).elim

/-- Each word contains 16 witnesses, least significant first. -/
def word (b : ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => true
  | _+1, [], _ => true
  | j+1, A::as, w => check (A*b+1) (w%2097152) && word b j as (w/2097152)

private theorem word_sound {b w j A : ℕ} {as : List ℕ}
    (h : word b j as w=true) (ha : A∈as.take j) : ∃ u, check (A*b+1) u=true := by
  induction j generalizing as w with
  | zero => simp at ha
  | succ j ih =>
    cases as with
    | nil => simp at ha
    | cons x xs =>
      have hh : check (x*b+1) (w%2097152)=true ∧ word b j xs (w/2097152)=true := by
        simpa only [word,Bool.and_eq_true] using h
      rcases List.mem_cons.mp ha with rfl|hr
      · exact ⟨_,hh.1⟩
      · exact ih hh.2 hr

def table (b : ℕ) : List ℕ → List ℕ → Bool
  | [], as => as.isEmpty
  | w::ws, as => word b 16 as w && table b ws (as.drop 16)

theorem table_sound {b A : ℕ} {as ws : List ℕ} (hc : table b ws as=true) (ha : A∈as) :
    ∃ u, check (A*b+1) u=true := by
  induction ws generalizing as with
  | nil =>
    cases as with
    | nil => simp at ha
    | cons => contradiction
  | cons w ws ih =>
    have hh : word b 16 as w=true ∧ table b ws (as.drop 16)=true := by
      simpa only [table,Bool.and_eq_true] using hc
    rw [←List.take_append_drop 16 as] at ha
    exact (List.mem_append.mp ha).elim (word_sound hh.1) (ih hh.2)

end HaslerTopCofactorTest
#print axioms HaslerTopCofactorTest.components
#print axioms HaslerTopCofactorTest.sound
#print axioms HaslerTopCofactorTest.table_sound
