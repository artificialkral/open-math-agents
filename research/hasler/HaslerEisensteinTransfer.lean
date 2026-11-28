import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Ring

namespace HaslerEisensteinTransfer

variable {R : Type*} [CommRing R]

private def HasRepresentative (x : R) : Prop :=
  ∃ (u : Rˣ) (β : R), x = (u : R) * β ∧ (2 : R) ∣ β - 1 ∧
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧ (3 : R) ∣ β - (n : R)

private theorem of_unit {x : R} (h : IsUnit x) : HasRepresentative x := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u,1,by simp,by simp,1,Or.inl rfl,by simp⟩

private theorem mul_congr {a x y r s : R} (hx : a ∣ x-r) (hy : a ∣ y-s) :
    a ∣ x*y-r*s := by
  convert dvd_add (dvd_mul_of_dvd_left hx y) (dvd_mul_of_dvd_right hy r) using 1
  ring

private theorem closed_mul {x y : R} (hx : HasRepresentative x) (hy : HasRepresentative y) :
    HasRepresentative (x*y) := by
  obtain ⟨u,A,rfl,hA,n,hn,hnA⟩ := hx
  obtain ⟨v,B,rfl,hB,m,hm,hmB⟩ := hy
  refine ⟨u*v,A*B,by simp only [Units.val_mul]; ring,?_,n*m,?_,?_⟩
  · simpa using mul_congr hA hB
  · rcases hn with rfl|rfl <;> rcases hm with rfl|rfl <;> simp
  · simpa only [Int.cast_mul] using mul_congr hnA hmB

private theorem divisor_of_factor {J x : R} (hirr : Irreducible J)
    (h2 : (2:R) ∣ J-1) (h3 : (3:R) ∣ J+1) (hx : x ∣ J) : HasRepresentative x := by
  obtain h | ⟨u,hu⟩ := hirr.dvd_iff.mp hx
  · exact of_unit h
  · exact ⟨u,J,hu.symm.trans (mul_comm _ _),h2,-1,Or.inr rfl,by simpa using h3⟩

/-- If each rational prime factor of a positive natural number splits into
two irreducibles with prescribed residues, every divisor of the number in
the ring inherits the product residues up to a single unit. -/
theorem transfer [DecompositionMonoid R] {N : ℕ} (hN : 0 < N)
    (hsplit : ∀ q : ℕ, q.Prime → q ∣ N → ∃ J L : R,
      (q : R) = J*L ∧ Irreducible J ∧ Irreducible L ∧
      (2:R) ∣ J-1 ∧ (2:R) ∣ L-1 ∧ (3:R) ∣ J+1 ∧ (3:R) ∣ L+1)
    {α : R} (hα : α ∣ (N:R)) :
    ∃ (u : Rˣ) (β : R), α=(u:R)*β ∧ (2:R) ∣ β-1 ∧
      ∃ n : ℤ, (n=1 ∨ n= -1) ∧ (3:R) ∣ β-(n:R) := by
  change HasRepresentative α
  have aux (m : ℕ) (hm : m ∣ N) {x : R} (hx : x ∣ (m : R)) : HasRepresentative x := by
    induction m using Nat.recOnMul generalizing x with
    | zero => exact (hN.ne' (by simpa using hm)).elim
    | one => exact of_unit (isUnit_of_dvd_one (by simpa using hx))
    | prime q hq =>
      obtain ⟨J,L,hqJL,hJ,hL,hJ2,hL2,hJ3,hL3⟩ := hsplit q hq hm
      obtain ⟨a,b,ha,hb,rfl⟩ := dvd_mul.mp (hqJL ▸ hx)
      exact closed_mul (divisor_of_factor hJ hJ2 hJ3 ha) (divisor_of_factor hL hL2 hL3 hb)
    | mul a b ihA ihB =>
      rw [Nat.cast_mul] at hx
      obtain ⟨c,d,hc,hd,rfl⟩ := dvd_mul.mp hx
      exact closed_mul (ihA ((dvd_mul_right a b).trans hm) hc) (ihB ((dvd_mul_left b a).trans hm) hd)
  exact aux N dvd_rfl hα

#print axioms transfer
end HaslerEisensteinTransfer
