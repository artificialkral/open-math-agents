import HaslerScaledDivisors
import HaslerFermatSuccessorData

namespace HaslerFermatLastPlan
open private subproducts mem_subproducts from HaslerSixCofactor

private def pick (I : List ℕ) := I.map fun i => (HaslerFermatSuccessorData.known 16)[i]!
def left : List ℕ := pick [1, 2, 3, 4, 5, 6, 7, 10, 8, 11, 12, 14, 16, 17, 19, 15, 20, 21, 13]
def right : List ℕ := pick [24, 25, 18, 26, 0, 9, 22, 23, 27, 31, 33, 28, 34]
def fixed : List ℕ := pick [29, 30, 32]
def seeds := subproducts fixed
def check (i : ℕ) := HaslerScaledDivisors.check left right (65535*65536) 65537 (2^32768+1) (seeds[i]!)

theorem covers : (fixed++(left++right)).Perm (HaslerFermatSuccessorData.known 16) := by decide +kernel

theorem sound (ok : ∀ i<8, check i=true)
    (hp : ∀ q∈HaslerFermatSuccessorData.known 16, Nat.Prime q) {n : ℕ}
    (hn : n∣(HaslerFermatSuccessorData.known 16).prod) (hm : n≡65537 [MOD 65535*65536]) :
    (n-2).Coprime (2^32768+1) := by
  have hP (q) (hq : q∈fixed++(left++right)) := hp q (covers.mem_iff.mp hq)
  have hL (q) (hq : q∈left) := hP q (List.mem_append_right _ (List.mem_append_left _ hq))
  have hR (q) (hq : q∈right) := hP q (List.mem_append_right _ (List.mem_append_right _ hq))
  have hF (q) (hq : q∈fixed) := hP q (List.mem_append_left _ hq)
  have he := covers.prod_eq
  rw [List.prod_append,List.prod_append] at he
  obtain ⟨a,d,ha,hd,had⟩ := dvd_mul.mp (show n∣fixed.prod*(left.prod*right.prod) from he ▸ hn)
  have has : a∈seeds := mem_subproducts fixed hF ha
  obtain ⟨i,hi,hv⟩ := List.getElem_of_mem has
  have hlen : seeds.length=8 := by decide +kernel
  have hit := ok i (by omega)
  unfold check at hit
  rw [getElem!_pos seeds i hi,hv] at hit
  exact had ▸ HaslerScaledDivisors.sound hL hR hit hd (had ▸ hm)

end HaslerFermatLastPlan
#print axioms HaslerFermatLastPlan.covers
#print axioms HaslerFermatLastPlan.sound
