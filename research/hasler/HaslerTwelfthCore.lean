import HaslerLayerEleven
import HaslerFourLayers
import HaslerFermatEleven

namespace HaslerFiveLayers
open HaslerLayerSupport
open private subproducts mem_subproducts from HaslerSixCofactor
open private rejected rejected_false from HaslerLayerCheck
open private order_test from HaslerOrderInterface

set_option exponentiation.threshold 65536
private def factors : List ℕ := [319489,974849,167988556341760475137,3560841906445833920513,173462447179147555430258970864309778377421844723664084649347019061363579192879108857591038330408837177983810868451546421940712978306134189864280826014542758708589243873685563973118948869399158545506611147420216132557017260564139394366945793220968665108959685482705388072645828554151936401912464931182546092879815733057795573358504982279280090942872567591518912118622751714319229788100979251036035496917279912663527358783236647193154777091427745377038294584918917590325110939381322486044298573971650711059244462177542540706913047034664643603491382441723306598834177]

private def witnesses : List ℕ := [7,11,13,23,29,31,41,53,59,61,73,79,113,131,
  197,349,383,487,577,821,1753,16069,20129,28201]

private def small (k : ℕ) : Bool := witnesses.any fun q =>
  decide (q∣k^4-1) && !decide (q∣2^(k%(q-1))-1)

private theorem small_false {k : ℕ} (h : k^4-1∣2^k-1) : small k=false := by
  have horders : ∀ q∈witnesses, q∣2^(q-1)-1 := by decide +kernel
  apply Bool.eq_false_iff.mpr
  intro hh
  obtain ⟨q,hq,hv⟩ := List.any_eq_true.mp hh
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hv
  obtain ⟨h1,h2⟩ := hv
  have hqk := (order_test q k).mpr (h1.trans h)
  have hr := (Nat.dvd_mod_iff ((order_test q (q-1)).mpr (horders q hq))).mpr hqk
  have hpass := (order_test q _).mp hr
  simp [hpass] at h2

/-- Neither of the two possible five-layer cores supports a twelfth-stage
attachment. The top divisor may contain any subset of the five primes. -/
theorem no_twelfth {k A B : ℕ} (hA : A=65535 ∨ A=17156507434233855)
    (hB : 1<B) (hd : B∣2^(2^11)+1) (he : k=A*B+1) (hk : 1<k) (h2 : 2∣k) :
    ¬ k^4-1∣2^k-1 := by
  intro h
  have hm := mem_subproducts factors HaslerFermatEleven.primes (show B∣factors.prod by simpa only [show factors.prod=2^(2^11)+1 by decide +kernel] using hd)
  have cert : ∀ b∈subproducts factors, 1<b →
    ((small (65535*b+1) || rejected (65535*b+1))=true ∧
     (small (17156507434233855*b+1) || rejected (17156507434233855*b+1))=true) := by decide +kernel
  have hz : (small k || rejected k)=false := by rw [small_false h,rejected_false hk h2 h]; rfl
  rw [he] at hz
  rcases hA with rfl|rfl
  · rw [(cert B hm hB).1] at hz; contradiction
  · rw [(cert B hm hB).2] at hz; contradiction

end HaslerFiveLayers
#print axioms HaslerFiveLayers.no_twelfth
