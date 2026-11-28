import HaslerLayerDescent
import HaslerSixCofactor

namespace HaslerLayerSupport

open private order_test from HaslerOrderInterface
open private subproducts mem_subproducts from HaslerSixCofactor

/-- Distinct local orders, with each order counted just once. -/
noncomputable def periods (n : ℕ) : Finset ℕ := n.primeFactors.image fun q => orderOf (2 : ZMod q)

private theorem mem_periods {n q : ℕ} (hn : 0<n) (hq : q.Prime) (hd : q∣n) :
    orderOf (2 : ZMod q) ∈ periods n :=
  Finset.mem_image.mpr ⟨q,hq.mem_primeFactors hd hn.ne',rfl⟩

private theorem mono {a n : ℕ} (hd : a∣n) (hn : n≠0) : periods a ⊆ periods n :=
  Finset.image_subset_image (Nat.primeFactors_mono hd hn)

private theorem mersenne_chain {i j : ℕ} (h : i≤j) :
    2^(2^i)-1 ∣ 2^(2^j)-1 :=
  (Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1<(2:ℕ))).mpr (pow_dvd_pow _ h)

private theorem card_drop {k t A B : ℕ} (hk : 1<k) (he : k-1=A*B)
    (hB : 1<B) (hb : B∣2^(2^t)+1) (ha : A∣2^(2^t)-1) :
    (periods A).card < (periods (k-1)).card := by
  have hsub := mono (he ▸ dvd_mul_right A B) (by omega : k-1≠0)
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩)
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hB.ne'
  have hm := mem_periods (by omega : 0<k-1) hq (hqd.trans (he ▸ dvd_mul_left B A))
  rw [HaslerLayerDescent.order_at_fermat_factor hq (hqd.trans hb)] at hm
  intro heq
  obtain ⟨p,hp,hpe⟩ := Finset.mem_image.mp (show 2^(t+1)∈periods A from heq ▸ hm)
  have hd := (order_test p (2^t)).mpr ((Nat.dvd_of_mem_primeFactors hp).trans ha)
  rw [hpe] at hd
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:ℕ))).mp hd
  omega

private def rows : List (ℕ × ℕ) := [(257,3),(65537,4),(641,5),(6700417,5),
    (274177,6),(67280421310721,6)]

private theorem row_spec {v : ℕ × ℕ} (hv : v∈rows) :
    v.1.Prime ∧ v.1 ∣ 2^(2^v.2)+1 ∧ 3≤v.2 ∧ v.2≤6 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact ⟨HaslerPartial.prime_67280421310721,by decide,by decide,by decide⟩
          | exact ⟨HaslerPartial.prime_6700417,by decide,by decide,by decide⟩
          | exact ⟨by norm_num,by decide,by decide,by decide⟩

private theorem low_three {n : ℕ} (hn : 0<n) (h : 255∣n) :
    ({2,4,8} : Finset ℕ) ⊆ periods n := by
  intro d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl
  · have hm := mem_periods hn Nat.prime_three ((by decide : 3∣255).trans h)
    rw [HaslerLayerDescent.order_at_fermat_factor (t:=0) Nat.prime_three (by decide)] at hm
    exact hm
  · have hm := mem_periods hn (by decide : Nat.Prime 5) ((by decide : 5∣255).trans h)
    rw [HaslerLayerDescent.order_at_fermat_factor (t:=1) (by decide : Nat.Prime 5) (by decide)] at hm
    exact hm
  · have hm := mem_periods hn (by decide : Nat.Prime 17) ((by decide : 17∣255).trans h)
    rw [HaslerLayerDescent.order_at_fermat_factor (t:=2) (by decide : Nat.Prime 17) (by decide)] at hm
    exact hm

private theorem small_row {n r : ℕ} {v : ℕ × ℕ} (hn : 0<n)
    (hv : v∈rows) (hd : v.1∣r) (hr : r∣n) : 2^(v.2+1) ∈ periods n := by
  obtain ⟨hp,hf,_,_⟩ := row_spec hv
  exact HaslerLayerDescent.order_at_fermat_factor hp hf ▸ mem_periods hn hp (hd.trans hr)

private theorem possible {g r : ℕ} (he : g=255*r) (hd : g∣2^128-1) :
    r ∈ subproducts (rows.map Prod.fst) := by
  apply mem_subproducts
  · intro q hq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
    exact (row_spec hv).1
  · rw [he] at hd
    change 255*r ∣ 255*(rows.map Prod.fst).prod at hd
    exact (mul_dvd_mul_iff_left (by decide : (255:ℕ)≠0)).mp hd

private theorem four_small {n : ℕ} (hn : 0<n) (h255 : 255∣n)
    (hm : 512 ∣ n.gcd (2^128-1)+1) :
    ∃ b : ℕ, 3≤b ∧ b≤6 ∧ insert (2^(b+1)) ({2,4,8}:Finset ℕ) ⊆ periods n := by
  let G := n.gcd (2^128-1)
  have hG : 255∣G := Nat.dvd_gcd h255 (by decide)
  obtain ⟨r,hr⟩ := hG
  have hmem := possible hr (Nat.gcd_dvd_right ..)
  have cert : ∀ x∈subproducts (rows.map Prod.fst), 512∣255*x+1 → ∃ v∈rows, v.1∣x := by decide
  change 512∣G+1 at hm
  rw [hr] at hm
  obtain ⟨v,hv,hvr⟩ := cert r hmem hm
  have hrn : r∣n := (show r∣G from hr ▸ dvd_mul_left ..).trans (Nat.gcd_dvd_left ..)
  exact ⟨v.2,(row_spec hv).2.2.1,(row_spec hv).2.2.2,
    Finset.insert_subset (small_row hn hv hvr hrn) (low_three hn h255)⟩

private theorem core_dvd {x u : ℕ} (hx : 1<x)
    (hd : orderOf (2:ZMod (x-1))=2^u) (hu : 2^u∣x) (h512 : 512∣x)
    (hc : (periods (x-1)).card≤4) : x-1 ∣ 2^128-1 := by
  by_cases hs : u≤7
  · exact HaslerPartial.predecessor_dvd_mersenne_of_dyadic_order hd hs
  have h3 := HaslerPartial.h2_predecessor_dvd_255 hx (by omega) hd hu
  have hg := HaslerPartial.h2_strong_ladder (s:=7) hx (by decide) (by omega) hd hu h512
  obtain ⟨b,hb,hb',hset⟩ := four_small (by omega : 0<x-1) h3 hg
  obtain ⟨q,hq,hqd,hqo⟩ := HaslerPartial.h2_maximal_prime_witness hx (by omega) hd hu
  have htop : 2^u ∈ periods (x-1) := hqo ▸ mem_periods (by omega : 0<x-1) hq hqd
  have hsub := Finset.insert_subset htop hset
  have hh := Finset.card_le_card hsub
  have hlo : 8 < (2:ℕ)^(b+1) := calc
    8 < (2:ℕ)^4 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hhi : (2:ℕ)^(b+1)<2^u := Nat.pow_lt_pow_right (by decide) (by omega)
  have hcard : (insert (2^u) (insert (2^(b+1)) ({2,4,8}:Finset ℕ))).card=5 := by
    simp [show (2:ℕ)^u≠2^(b+1) by omega,show (2:ℕ)^u≠2 by omega,show (2:ℕ)^u≠4 by omega,
      show (2:ℕ)^u≠8 by omega,show (2:ℕ)^(b+1)≠2 by omega,show (2:ℕ)^(b+1)≠4 by omega,
      show (2:ℕ)^(b+1)≠8 by omega]
  omega

private theorem classify_core {A : ℕ} (hA : 0<A) (ha : A∣2^128-1)
    (hp : 255∣A) (hd : 1024∣A+1) (hc : (periods A).card≤4) :
    A=65535 ∨ A=17156507434233855 := by
  obtain ⟨r,hr⟩ := hp
  have hm := possible hr ha
  have cert : ∀ x∈subproducts (rows.map Prod.fst), 1024∣255*x+1 →
      255*x=65535 ∨ 255*x=17156507434233855 ∨
      ∃ v∈rows, ∃ w∈rows, v.1∣x ∧ w.1∣x ∧ v.2<w.2 := by decide
  rcases cert r hm (hr ▸ hd) with h|h|⟨v,hv,w,hw,hv',hw',hlt⟩
  · exact Or.inl (hr.trans h)
  · exact Or.inr (hr.trans h)
  have hrA : r∣A := hr ▸ dvd_mul_left .. 
  have hsmall := low_three hA (show 255∣A from ⟨r,hr⟩)
  have hsub := Finset.insert_subset (small_row hA hw hw' hrA)
    (Finset.insert_subset (small_row hA hv hv' hrA) hsmall)
  have hh := Finset.card_le_card hsub
  have hlo : 8 < (2:ℕ)^(v.2+1) := calc
    8 < (2:ℕ)^4 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have := (row_spec hv).2.2.1; omega)
  have hhi : (2:ℕ)^(v.2+1)<2^(w.2+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hcard : (insert (2^(w.2+1)) (insert (2^(v.2+1)) ({2,4,8}:Finset ℕ))).card=5 := by
    simp [show (2:ℕ)^(w.2+1)≠2^(v.2+1) by omega,show (2:ℕ)^(w.2+1)≠2 by omega,
      show (2:ℕ)^(w.2+1)≠4 by omega,show (2:ℕ)^(w.2+1)≠8 by omega,
      show (2:ℕ)^(v.2+1)≠2 by omega,show (2:ℕ)^(v.2+1)≠4 by omega,show (2:ℕ)^(v.2+1)≠8 by omega]
  omega

/-- With at most five distinct local periods, every large dyadic predecessor
comes from exactly one of two explicit lower moduli, times one Fermat layer. -/
theorem five_layers {k t : ℕ} (hk : 1<k) (ht : 10≤t)
    (hd : orderOf (2:ZMod (k-1))=2^t) (hdk : 2^t∣k)
    (hc : (periods (k-1)).card≤5) :
    ∃ B : ℕ, 1<B ∧ B∣2^(2^(t-1))+1 ∧
      ((k-1=65535*B ∧ t≤16) ∨ (k-1=17156507434233855*B ∧ t≤12)) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  let A := (k-1).gcd (2^(2^s)-1)
  obtain ⟨B,hab,hB,hf,hx,_,hao,hnode,_⟩ := HaslerLayerDescent.remove_highest_layer hk hd hdk
  have ha : A∣2^(2^s)-1 := Nat.gcd_dvd_right ..
  have hA : 0<A := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left ..) (by omega : 0<k-1)
  have hcnt : (periods A).card≤4 := by have hlt : (periods A).card < (periods (k-1)).card := card_drop hk hab hB hf ha; omega
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hao
  have h1024 : 1024∣A+1 := (pow_dvd_pow 2 ht).trans hx
  have hm := core_dvd (x:=A+1) (u:=u) (by omega) (by simpa using hu) (hu ▸ hnode)
    ((by decide : 512∣1024).trans h1024) (by simpa using hcnt)
  have h255 : 255∣A := Nat.dvd_gcd (HaslerPartial.h2_predecessor_dvd_255 hk (by omega) hd hdk)
    (mersenne_chain (by omega : 3≤s))
  refine ⟨B,hB,hf,?_⟩
  rcases classify_core hA (by simpa using hm) h255 h1024 hcnt with h|h
  · left
    refine ⟨by simpa only [←h] using hab,?_⟩
    by_contra! hh
    have hh' : 2^17∣A+1 := (pow_dvd_pow 2 (by omega)).trans hx
    rw [h] at hh'; exact (by decide : ¬2^17∣65535+1) hh'
  · right
    refine ⟨by simpa only [←h] using hab,?_⟩
    by_contra! hh
    have hh' : 2^13∣A+1 := (pow_dvd_pow 2 (by omega)).trans hx
    rw [h] at hh'; exact (by decide : ¬2^13∣17156507434233855+1) hh'

end HaslerLayerSupport
#print axioms HaslerLayerSupport.five_layers
