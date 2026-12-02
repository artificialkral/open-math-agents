import OMAStatements.S_mo_167379

/-!
For a fixed real matrix, elementary row operations produce exactly the
support patterns of matrices with the same row space. Source: MathOverflow
167379, https://mathoverflow.net/questions/167379.
-/

open Matrix

namespace OMA

private noncomputable def splitSurjection {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Surjective f) :
    V ≃ₗ[ℝ] LinearMap.ker f × W := by
  classical
  let sectionExists := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  let s := sectionExists.choose
  have hs (w : W) : f (s w) = w := LinearMap.congr_fun sectionExists.choose_spec w
  exact
    { toFun := fun x => (⟨x - s (f x), by simp [LinearMap.mem_ker, hs]⟩, f x)
      invFun := fun y => y.1 + s y.2
      left_inv := fun x => sub_add_cancel x (s (f x))
      right_inv := by
        rintro ⟨x, y⟩
        have hx : f x = 0 := LinearMap.mem_ker.1 x.property
        apply Prod.ext
        · apply Subtype.ext
          simp [hx, hs]
        · simp [hx, hs]
      map_add' := by
        intro x y
        apply Prod.ext
        · apply Subtype.ext
          change x + y - s (f (x + y)) = (x - s (f x)) + (y - s (f y))
          simp only [map_add]
          abel
        · exact map_add f x y
      map_smul' := by
        intro c x
        apply Prod.ext
        · apply Subtype.ext
          change c • x - s (f (c • x)) = c • (x - s (f x))
          simp [smul_sub]
        · exact map_smul f c x }

private theorem splitSurjection_snd {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Surjective f) (x : V) :
    (splitSurjection f hf x).2 = f x := rfl

private theorem exists_equiv_of_range_eq {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (f g : V →ₗ[ℝ] W) (h : LinearMap.range f = LinearMap.range g) :
    ∃ e : V ≃ₗ[ℝ] V, f ∘ₗ e.toLinearMap = g := by
  let f' := f.rangeRestrict
  let g' := g.codRestrict (LinearMap.range f) (fun x => by
    rw [h]
    exact LinearMap.mem_range_self g x)
  have hf : Function.Surjective f' := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have hg : Function.Surjective g' := by
    rintro ⟨y, hy⟩
    rw [h] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  have hdim : Module.finrank ℝ (LinearMap.ker g') = Module.finrank ℝ (LinearMap.ker f') := by
    rw [LinearMap.ker_rangeRestrict]
    rw [LinearMap.ker_codRestrict]
    have hf_dim := LinearMap.finrank_range_add_finrank_ker f
    have hg_dim := LinearMap.finrank_range_add_finrank_ker g
    rw [h] at hf_dim
    omega
  let k := LinearEquiv.ofFinrankEq (LinearMap.ker g') (LinearMap.ker f') hdim
  let d := k.prodCongr (LinearEquiv.refl ℝ (LinearMap.range f))
  let e := (splitSurjection g' hg).trans (d.trans (splitSurjection f' hf).symm)
  refine ⟨e, LinearMap.ext fun x => ?_⟩
  have hx : (splitSurjection f' hf) (e x) = d (splitSurjection g' hg x) := by
    simp [e]
  have hx' := congrArg Prod.snd hx
  change (splitSurjection f' hf (e x)).2 = (splitSurjection g' hg x).2 at hx'
  rw [splitSurjection_snd, splitSurjection_snd] at hx'
  exact congrArg Subtype.val hx'

private theorem rowSpan_eq_range {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Submodule.span ℝ (Set.range M.row) = LinearMap.range M.toLinearMapRight' :=
  (range_vecMulLinear M).symm

theorem solution : type_of% @OMA.S_mo_167379.main := by
  intro m n M edge
  constructor
  · rintro ⟨P, ⟨u, rfl⟩, hedge⟩
    refine ⟨((u : Matrix (Fin m) (Fin m) ℝ) * M).row, hedge, ?_⟩
    rw [rowSpan_eq_range, rowSpan_eq_range, Matrix.toLinearMapRight'_mul]
    apply LinearMap.range_comp_of_range_eq_top
    apply LinearMap.range_eq_top.2
    intro x
    refine ⟨(↑u⁻¹ : Matrix (Fin m) (Fin m) ℝ).toLinearMapRight' x, ?_⟩
    rw [← Matrix.toLinearMapRight'_mul_apply, Units.inv_mul, Matrix.toLinearMapRight'_one]
    rfl
  · rintro ⟨rows, hedge, hspan⟩
    let R : Matrix (Fin m) (Fin n) ℝ := Matrix.of rows
    have hr : R.row = rows := rfl
    rw [← hr, rowSpan_eq_range, rowSpan_eq_range] at hspan
    obtain ⟨e, he⟩ := exists_equiv_of_range_eq M.toLinearMapRight' R.toLinearMapRight' hspan.symm
    let P := e.toLinearMap.toMatrixRight'
    let Q := e.symm.toLinearMap.toMatrixRight'
    have hPQ : P * Q = 1 := by simp [P, Q, ← LinearMap.toMatrixRight'_comp]
    have hQP : Q * P = 1 := by simp [P, Q, ← LinearMap.toMatrixRight'_comp]
    have hPM : P * M = R := Matrix.toLinearMapRight'.injective (by simpa [P] using he)
    refine ⟨P, ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩, ?_⟩
    rw [hPM]
    exact hedge

end OMA

#print axioms OMA.solution
