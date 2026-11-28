import HaslerFiveLucas
import HaslerSixCofactor
import HaslerLayerDescent
import HaslerLowerSurplus

namespace HaslerFivePartial
open Mathlib.Tactic.Primality (powMod powMod_def)
open private subproducts mem_subproducts from HaslerSixCofactor
open private order_test from HaslerOrderInterface
open private reused from HaslerLowerSurplus

/-- The index t denotes the predecessor period 2^t, so the relevant
Fermat number is F_(t-1). -/
def layer (t : ℕ) : ℕ := 2^(2^(t-1))+1

/-- Prime factors listed by FermatSearch (https://www.fermatsearch.org/factors/composite.php) for F12 through F15. Only the entries below
are used. Their primality, divisibility and exact multiplicities are checked. -/
def published : ℕ → List ℕ
  | 13 => [114689,26017793,63766529,190274191361,1256132134125569,568630647535356955169033410940867804839360742060818433]
  | 14 => [2710954639361,2663848877152141313,3603109844542291969,319546020820551643220672513]
  | 15 => [116928085873074369829035993834596371340386703423373313]
  | 16 => [1214251009,2327042503868417,168768817029516972383024127016961]
  | _ => []

def remainder (t : ℕ) : ℕ := layer t/(published t).prod

private theorem primes {t : ℕ} (h1 : 13≤t) (h2 : t≤16) : ∀ p∈published t, Nat.Prime p := by
  interval_cases t <;> intro p hp <;> simp only [published,List.mem_cons,List.not_mem_nil,or_false] at hp
  · rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact HaslerFiveLucas.prime_114689
    · exact HaslerFiveLucas.prime_26017793
    · exact HaslerFiveLucas.prime_63766529
    · exact HaslerFiveLucas.prime_190274191361
    · exact HaslerFiveLucas.prime_1256132134125569
    · exact HaslerFiveLucas.prime_568630647535356955169033410940867804839360742060818433
  · rcases hp with rfl|rfl|rfl|rfl
    · exact HaslerFiveLucas.prime_2710954639361
    · exact HaslerFiveLucas.prime_2663848877152141313
    · exact HaslerFiveLucas.prime_3603109844542291969
    · exact HaslerFiveLucas.prime_319546020820551643220672513
  · rcases hp with rfl
    · exact HaslerFiveLucas.prime_116928085873074369829035993834596371340386703423373313
  · rcases hp with rfl|rfl|rfl
    · exact HaslerFiveLucas.prime_1214251009
    · exact HaslerFiveLucas.prime_2327042503868417
    · exact HaslerFiveLucas.prime_168768817029516972383024127016961

set_option exponentiation.threshold 65536 in
theorem data {t : ℕ} (h1 : 13≤t) (h2 : t≤16) :
    (published t).prod*remainder t=layer t ∧
    ((published t).prod).Coprime (remainder t) ∧ 1<remainder t := by
  interval_cases t <;> decide +kernel

private def G : ℕ := 186413737929528643626754747801001637687717445470990082300513030654087319827771324851478640932825176808596146142552363578472433538266959370154348646836628682763433845123368984001
private def L : ℕ := 195943316318255714546382953105878014428941307257755088589291372292264964947884188800

private def fails (k : ℕ) : Bool :=
  let s := (k^4-1).gcd G
  powMod 2 (k%L) s != 1%s || powMod 2 k (k+1) != 1%(k+1) ||
    powMod 2 k (k^2+1) != 1%(k^2+1)

private theorem period_check : powMod 2 L G=1%G := by decide +kernel

private theorem residue {m a : ℕ} (hd : m∣2^a-1) : powMod 2 a m=1%m := by
  rw [powMod_def]
  exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow a 2 (by decide))).mpr hd).symm

private theorem reduced {k E U : ℕ} (ha : k^4-1∣2^k-1) (hE : powMod 2 E U=1%U) :
    powMod 2 (k%E) ((k^4-1).gcd U)=1%((k^4-1).gcd U) := by
  let s := (k^4-1).gcd U
  have ht : 2^E ≡ 1 [MOD U] := by
    change 2^E%U=1%U
    rw [←powMod_def]; exact hE
  have hL : s ∣ 2^E-1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow E 2 (by decide))).mp
    (ht.of_dvd (Nat.gcd_dvd_right (k^4-1) U)).symm
  have ho : orderOf (2:ZMod s)∣k := (order_test s k).mpr ((Nat.gcd_dvd_left _ _).trans ha)
  have hsL : orderOf (2:ZMod s)∣E := (order_test s E).mpr hL
  exact residue ((order_test s (k%E)).mp ((Nat.dvd_mod_iff hsL).mpr ho))

private theorem passes {k : ℕ} (hk : 1<k) (ha : k^4-1∣2^k-1) : fails k=false := by
  let s := (k^4-1).gcd G
  have hfirst : powMod 2 (k%L) s=1%s := reduced ha period_check
  have hfac : (k+1)*(k^2+1)∣k^4-1 := by
    refine ⟨k-1,Nat.sub_eq_of_eq_add ?_⟩
    have hs := Nat.sub_add_cancel hk.le
    generalize k-1=y at hs ⊢
    rw [←hs]; ring
  have hp1 := residue (((dvd_mul_right (k+1) (k^2+1)).trans hfac).trans ha)
  have hp2 := residue (((dvd_mul_left (k^2+1) (k+1)).trans hfac).trans ha)
  change (powMod 2 (k%L) s != 1%s || _ || _) = false
  simp only [hfirst,hp1,hp2,bne_self_eq_false,Bool.false_or]

set_option exponentiation.threshold 65536 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem certificate {t : ℕ} (h1 : 13≤t) (h2 : t≤16) :
    ∀ d∈subproducts (published t),
      (d=1 ∨ fails (65535*d+1)=true) ∧ fails (65535*(layer t/d)+1)=true := by
  interval_cases t <;> decide +kernel

/-- No surviving attachment is a product of the published prime factors,
and no surviving complementary attachment is such a product either. -/
theorem two_sides {t B C : ℕ} (h1 : 13≤t) (h2 : t≤16) (hB : 1<B)
    (hF : B*C=layer t) (ha : (65535*B+1)^4-1∣2^(65535*B+1)-1) :
    ¬B∣(published t).prod ∧ ¬C∣(published t).prod := by
  have hok := passes (k:=65535*B+1) (by omega) ha
  constructor
  · intro h
    obtain h'|h' := (certificate h1 h2 B (mem_subproducts _ (primes h1 h2) h)).1
    · omega
    · simp [hok] at h'
  · intro h
    have hc : 0<C := by
      by_contra! hh
      rw [show C=0 by omega,mul_zero] at hF
      simp [layer] at hF
    have hrev : layer t/C=B := by rw [←hF,Nat.mul_div_cancel _ hc]
    have hanti := (certificate h1 h2 C (mem_subproducts _ (primes h1 h2) h)).2
    rw [hrev,hok] at hanti
    contradiction

private theorem layer_dvd {t : ℕ} (ht : 0<t) : layer t∣2^(2^t)-1 := by
  let X := (2:ℕ)^(2^(t-1))
  have hX : 0<X := by dsimp [X]; positivity
  have H : (2:ℕ)^(2^t)=X^2 := by
    dsimp [X]
    conv_lhs => rw [show t=t-1+1 by omega,pow_succ 2 (t-1),pow_mul]
  rw [H]
  change X+1∣X^2-1
  refine ⟨X-1,Nat.sub_eq_of_eq_add ?_⟩
  have hh := Nat.sub_add_cancel hX
  generalize X-1=z at hh ⊢; rw [←hh]; ring

/-- In every as-yet admissible case the unknown remainder has a prime
divisor on each side. They are distinct unless a repeated Fermat divisor
satisfies the base-two Wieferich congruence. -/
theorem unknown_split {t B C : ℕ} (h1 : 13≤t) (h2 : t≤16) (hB : 1<B)
    (hF : B*C=layer t) (ha : (65535*B+1)^4-1∣2^(65535*B+1)-1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p∣B ∧ q∣C ∧ p∣remainder t ∧ q∣remainder t ∧
      ¬p∣(published t).prod ∧ ¬q∣(published t).prod ∧
      (p≠q ∨ p^2∣2^(p-1)-1) := by
  obtain ⟨hprod,hcop,_⟩ := data h1 h2
  obtain ⟨hnb,hnc⟩ := two_sides h1 h2 hB hF ha
  have aux (d : ℕ) (hd : d∣layer t) (hn : ¬d∣(published t).prod) :
      ∃ p : ℕ, p.Prime ∧ p∣d ∧ p∣remainder t ∧ ¬p∣(published t).prod := by
    have hc : ¬d.Coprime (remainder t) := by
      intro hc
      exact hn (hc.dvd_of_dvd_mul_right (hprod ▸ hd))
    obtain ⟨p,hp,hpd,hpr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact ⟨p,hp,hpd,hpr,fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hpr)⟩
  obtain ⟨p,hp,hpB,hpU,hpn⟩ := aux B (hF ▸ dvd_mul_right _ _) hnb
  obtain ⟨q,hq,hqC,hqU,hqn⟩ := aux C (hF ▸ dvd_mul_left _ _) hnc
  refine ⟨p,q,hp,hq,hpB,hqC,hpU,hqU,hpn,hqn,?_⟩
  rcases ne_or_eq p q with h|rfl
  · exact Or.inl h
  · right
    apply reused hp hqC hpB (t:=t)
    rw [hF]
    exact layer_dvd (by omega)

/-- A prime-power attachment of exponent at least two must be based on
an unlisted Wieferich prime dividing the remaining cofactor. -/
theorem prime_power {t p C s : ℕ} (h1 : 13≤t) (h2 : t≤16) (hp : p.Prime)
    (hF : p^(s+2)*C=layer t)
    (ha : (65535*p^(s+2)+1)^4-1∣2^(65535*p^(s+2)+1)-1) :
    p∣remainder t ∧ ¬p∣(published t).prod ∧ p^2∣2^(p-1)-1 := by
  have hgt : 1<p^(s+2) := one_lt_pow₀ hp.one_lt (by omega)
  obtain ⟨r,_,hr,_,hrp,_,hrU,_,hn,_,_⟩ := unknown_split h1 h2 hgt hF ha
  have h : r=p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrp)
  subst r
  refine ⟨hrU,hn,reused hp (dvd_refl p) (dvd_refl p) (t:=t) ?_⟩
  have hs : p^2∣p^(s+2) := pow_dvd_pow p (by omega)
  rw [←pow_two]
  exact (hs.trans (hF ▸ dvd_mul_right _ _)).trans (layer_dvd (by omega))

end HaslerFivePartial
#print axioms HaslerFivePartial.data
#print axioms HaslerFivePartial.two_sides
#print axioms HaslerFivePartial.unknown_split
#print axioms HaslerFivePartial.prime_power