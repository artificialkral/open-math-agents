import HaslerGuardedDivisors
import HaslerFermatSuccessorData

namespace HaslerFermatGuardPlan

private def indices : ℕ → List ℕ
  | 14 => [1, 2, 3, 4, 5, 6, 7, 10, 8, 11, 12, 14, 16, 17, 19, 15, 20, 21, 13, 24, 25, 18, 26, 0, 9, 22, 23, 27, 28, 29, 30]
  | 15 => [1, 2, 3, 4, 5, 6, 7, 10, 8, 11, 12, 14, 16, 17, 19, 15, 20, 21, 13, 24, 25, 18, 26, 0, 9, 22, 23, 27, 31, 28, 29, 30]
  | 16 => [1, 2, 3, 4, 5, 6, 7, 10, 8, 11, 12, 14, 16, 17, 19, 15, 20, 21, 13, 24, 25, 18, 26, 0, 9, 22, 23, 27, 31, 33, 28, 34, 29, 30, 32]
  | _ => []

private def cut : ℕ → ℕ | 14 => 18 | 15 => 19 | 16 => 20 | _ => 0
private def rows (t : ℕ) := (indices t).map fun i => (HaslerFermatSuccessorData.known t)[i]!
def left (t : ℕ) := (rows t).take (cut t)
def right (t : ℕ) := (rows t).drop (cut t)
def slices (t : ℕ) : ℕ := if t=16 then 8 else 1
def check (t i : ℕ) := HaslerGuardedDivisors.check (left t) (right t) (65535*2^t) 65537
  (2^(2^(t-1))+1) (slices t) i

theorem covers {t : ℕ} (hl : 14≤t) (hu : t≤16) :
    ((left t)++(right t)).Perm (HaslerFermatSuccessorData.known t) := by
  interval_cases t <;> decide +kernel

end HaslerFermatGuardPlan
#print axioms HaslerFermatGuardPlan.covers
