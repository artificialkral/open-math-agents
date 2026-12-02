import OMAStatements.S_mo_126897

open Set
open scoped Topology ENNReal

namespace OMA

noncomputable section

private abbrev Ambient := lp (fun _ : ℕ => ℝ) ∞

private def axes : Set Ambient := {x | ∀ i j : ℕ, i ≠ j → x i * x j = 0}

private abbrev X := ↥axes

private def coord (i : ℕ) (x : X) : ℝ := x.val i

private def root : X := ⟨0, by intro i j _; simp⟩

private def axis (i : ℕ) (a : ℝ) : X := ⟨lp.single ∞ i a, by
  intro j k hjk
  by_cases hji : j = i
  · have hki : k ≠ i := fun h => hjk (hji.trans h.symm)
    rw [lp.single_apply_ne _ _ _ hki, mul_zero]
  · rw [lp.single_apply_ne _ _ _ hji, zero_mul]⟩

@[simp] private theorem coord_root (i : ℕ) : coord i root = 0 := rfl

@[simp] private theorem coord_axis_same (i : ℕ) (a : ℝ) : coord i (axis i a) = a :=
  lp.single_apply_self (E := fun _ : ℕ => ℝ) ∞ i a

private theorem coord_axis_ne {i j : ℕ} (h : i ≠ j) (a : ℝ) :
    coord i (axis j a) = 0 := lp.single_apply_ne (E := fun _ : ℕ => ℝ) ∞ j a h

private theorem x_ext {x y : X} (h : ∀ i, coord i x = coord i y) : x = y :=
  Subtype.ext (lp.ext (funext h))

@[simp] private theorem axis_zero (i : ℕ) : axis i 0 = root :=
  Subtype.ext (lp.single_zero ∞ i)

private theorem unique_nonzero {x : X} {i j : ℕ} (hi : coord i x ≠ 0) (hj : coord j x ≠ 0) :
    i = j := by
  by_contra hn
  exact (mul_ne_zero hi hj) (x.property i j hn)

private theorem axis_coord_of_ne_zero {x : X} {i : ℕ} (h : coord i x ≠ 0) :
    axis i (coord i x) = x := by
  apply x_ext
  intro j
  by_cases hj : j = i
  · subst j
    simp
  · rw [coord_axis_ne hj]
    by_contra hzero
    exact hj (unique_nonzero (Ne.symm hzero) h)

private theorem exists_coord_of_ne_root {x : X} (h : x ≠ root) : ∃ i, coord i x ≠ 0 := by
  by_contra! contra
  exact h (x_ext fun i => (contra i).trans (coord_root i).symm)

private theorem exists_axis (x : X) : ∃ i a, axis i a = x := by
  by_cases hx : x = root
  · exact ⟨0, 0, (axis_zero 0).trans hx.symm⟩
  · obtain ⟨i, hi⟩ := exists_coord_of_ne_root hx
    exact ⟨i, coord i x, axis_coord_of_ne_zero hi⟩

private theorem ambient_dist_coord_le (i : ℕ) (x y : Ambient) :
    dist (x i) (y i) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  exact lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) (x - y) i

private theorem continuous_ambient_coord (i : ℕ) : Continuous (fun x : Ambient => x i) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using ambient_dist_coord_le i x y

private theorem continuous_coord (i : ℕ) : Continuous (coord i) :=
  (continuous_ambient_coord i).comp continuous_subtype_val

private theorem isometry_axis (i : ℕ) : Isometry (axis i) := by
  apply Isometry.of_dist_eq
  exact (lp.isometry_single (E := fun _ : ℕ => ℝ) (p := ∞) i).dist_eq

private theorem continuous_axis (i : ℕ) : Continuous (axis i) :=
  (isometry_axis i).continuous

private theorem closed_axes : IsClosed axes := by
  have heq : axes = ⋂ i : ℕ, ⋂ j : ℕ, ⋂ (_ : i ≠ j),
      (fun x : Ambient => x i * x j) ⁻¹' ({0} : Set ℝ) := by
    ext x
    simp [axes]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_singleton.preimage ((continuous_ambient_coord i).mul (continuous_ambient_coord j))

private theorem connected_iUnion_of_mem {f : ℕ → Set X} {x : X} (hx : ∀ i, x ∈ f i)
    (h : ∀ i, IsConnected (f i)) : IsConnected (⋃ i, f i) :=
  ⟨⟨x, mem_iUnion.2 ⟨0, hx 0⟩⟩,
    isPreconnected_iUnion ⟨x, mem_iInter.2 hx⟩ fun i => (h i).2⟩

private theorem connected_univ : IsConnected (univ : Set X) := by
  have heq : (univ : Set X) = ⋃ i, axis i '' (univ : Set ℝ) := by
    ext x
    simp only [mem_univ, mem_iUnion, mem_image, true_and, true_iff]
    exact exists_axis x
  rw [heq]
  exact connected_iUnion_of_mem (x := root)
    (fun i => ⟨0, mem_univ _, axis_zero i⟩)
    (fun i => isConnected_univ.image (axis i) (continuous_axis i).continuousOn)

private theorem isConnected_ball_root {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball root r) := by
  have heq : Metric.ball root r = ⋃ i, axis i '' Metric.ball (0 : ℝ) r := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, a, rfl⟩ := exists_axis x
      refine mem_iUnion.2 ⟨i, a, ?_, rfl⟩
      simpa only [Metric.mem_ball, ← (isometry_axis i).dist_eq a 0, axis_zero] using hx
    · intro hx
      obtain ⟨i, a, ha, rfl⟩ := mem_iUnion.1 hx
      simpa only [Metric.mem_ball, ← (isometry_axis i).dist_eq a 0, axis_zero] using ha
  rw [heq]
  refine connected_iUnion_of_mem (x := root) (fun i => ⟨0, Metric.mem_ball_self hr, axis_zero i⟩)
    (fun i => ?_)
  exact ((convex_ball (0 : ℝ) r).isConnected ⟨0, Metric.mem_ball_self hr⟩).image
    (axis i) (continuous_axis i).continuousOn

private theorem isConnected_ball_axis {x : X} {i : ℕ} {r : ℝ}
    (hr : 0 < r) (hri : r ≤ |coord i x|) : IsConnected (Metric.ball x r) := by
  have hi : coord i x ≠ 0 := by
    intro hx
    simp [hx] at hri
    exact (not_le_of_gt hr) hri
  have heq : Metric.ball x r = axis i '' Metric.ball (coord i x) r := by
    ext y
    constructor
    · intro hy
      have hnyi : coord i y ≠ 0 := by
        intro hz
        have hdist : dist (coord i y) (coord i x) ≤ dist y x :=
          ambient_dist_coord_le i y.val x.val
        rw [hz, dist_zero_left, Real.norm_eq_abs] at hdist
        exact (not_lt_of_ge (hri.trans hdist)) hy
      refine ⟨coord i y, ?_, axis_coord_of_ne_zero hnyi⟩
      simpa only [Metric.mem_ball, ← (isometry_axis i).dist_eq (coord i y) (coord i x),
        axis_coord_of_ne_zero hnyi, axis_coord_of_ne_zero hi] using hy
    · rintro ⟨a, ha, rfl⟩
      simpa only [Metric.mem_ball, ← (isometry_axis i).dist_eq a (coord i x),
        axis_coord_of_ne_zero hi] using ha
  rw [heq]
  exact ((convex_ball (coord i x) r).isConnected ⟨_, Metric.mem_ball_self hr⟩).image
    (axis i) (continuous_axis i).continuousOn

private theorem locallyConnected_base : LocallyConnectedSpace X := by
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.2 fun x U hU => ?_
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hU
  by_cases hx : x = root
  · subst x
    exact ⟨_, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr, isConnected_ball_root hr⟩
  · obtain ⟨i, hi⟩ := exists_coord_of_ne_root hx
    let t := min r |coord i x|
    have ht : 0 < t := lt_min hr (abs_pos.2 hi)
    exact ⟨_, (Metric.ball_subset_ball (min_le_left _ _)).trans hsub, Metric.isOpen_ball,
      Metric.mem_ball_self ht, isConnected_ball_axis (i := i) ht (min_le_right _ _)⟩

private theorem sits_on_axis {s : Set X} (hs : IsConnected s) (hroot : root ∉ s) :
    ∃ i, ∀ x ∈ s, axis i (coord i x) = x := by
  obtain ⟨x, hx⟩ := hs.1
  obtain ⟨i, hi⟩ := exists_coord_of_ne_root (fun h => hroot (h ▸ hx))
  let u := {y : X | coord i y ≠ 0}
  let v := ⋃ j : {n : ℕ // n ≠ i}, {y : X | coord j.val y ≠ 0}
  have hu : IsOpen u := isOpen_compl_singleton.preimage (continuous_coord i)
  have hv : IsOpen v := isOpen_iUnion (fun j =>
    isOpen_compl_singleton.preimage (continuous_coord j.val))
  have hd : Disjoint u v := by
    apply Set.disjoint_left.2
    intro y hyu hyv
    obtain ⟨j, hj⟩ := mem_iUnion.1 hyv
    exact j.property (unique_nonzero hj hyu)
  have hc : s ⊆ u ∪ v := by
    intro y hy
    obtain ⟨j, hj⟩ := exists_coord_of_ne_root (fun h => hroot (h ▸ hy))
    by_cases hji : j = i
    · subst j
      exact Or.inl hj
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
  have hsub := hs.2.subset_left_of_subset_union hu hv hd hc ⟨x, hx, hi⟩
  exact ⟨i, fun y hy => axis_coord_of_ne_zero (hsub hy)⟩

private def rescale (w : ℕ → ℝ) (x : X) : X := by
  classical
  by_cases h : ∃ i, coord i x ≠ 0
  · exact axis h.choose (w h.choose * coord h.choose x)
  · exact root

private theorem coord_rescale (w : ℕ → ℝ) (x : X) (i : ℕ) :
    coord i (rescale w x) = w i * coord i x := by
  classical
  unfold rescale
  split
  next h =>
    by_cases hi : i = h.choose
    · subst i
      simp
    · have hzero : coord i x = 0 := by
        by_contra hn
        exact hi (unique_nonzero hn h.choose_spec)
      simp [coord_axis_ne hi, hzero]
  next h =>
    have hzero : coord i x = 0 := by
      by_contra hn
      exact h ⟨i, hn⟩
    simp [hzero]

@[simp] private theorem rescale_root (w : ℕ → ℝ) : rescale w root = root :=
  x_ext fun i => by simp [coord_rescale]

private theorem rescale_axis (w : ℕ → ℝ) (i : ℕ) (a : ℝ) :
    rescale w (axis i a) = axis i (w i * a) := by
  apply x_ext
  intro j
  by_cases hj : j = i
  · subst j
    simp [coord_rescale]
  · simp [coord_rescale, coord_axis_ne hj]

private theorem isConnected_rescale_image (w : ℕ → ℝ) {s : Set X} (hs : IsConnected s) :
    IsConnected (rescale w '' s) := by
  let sectionImage (i : ℕ) := (fun a : ℝ => axis i (w i * a)) '' (coord i '' s)
  have hsection (i : ℕ) : IsConnected (sectionImage i) :=
    (hs.image (coord i) (continuous_coord i).continuousOn).image _
      ((continuous_axis i).comp (continuous_const.mul continuous_id)).continuousOn
  by_cases hroot : root ∈ s
  · have heq : rescale w '' s = ⋃ i, sectionImage i := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨i, a, rfl⟩ := exists_axis x
        exact mem_iUnion.2 ⟨i, a, ⟨axis i a, hx, coord_axis_same i a⟩,
          (rescale_axis w i a).symm⟩
      · intro hy
        obtain ⟨i, a, ⟨x, hx, rfl⟩, rfl⟩ := mem_iUnion.1 hy
        refine ⟨axis i (coord i x), ?_, rescale_axis w i _⟩
        by_cases hi : coord i x = 0
        · simpa only [hi, axis_zero] using hroot
        · simpa only [axis_coord_of_ne_zero hi] using hx
    rw [heq]
    exact connected_iUnion_of_mem (x := root)
      (fun i => ⟨0, ⟨root, hroot, coord_root i⟩, by simp⟩) hsection
  · obtain ⟨i, hi⟩ := sits_on_axis hs hroot
    have heq : rescale w '' s = sectionImage i := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨coord i x, ⟨x, hx, rfl⟩, (rescale_axis w i _).symm.trans
          (congrArg (rescale w) (hi x hx))⟩
      · rintro ⟨a, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, (congrArg (rescale w) (hi x hx).symm).trans (rescale_axis w i _)⟩
    rw [heq]
    exact hsection i

private def weight (i : ℕ) : ℝ := (i : ℝ) + 1

private theorem weight_pos (i : ℕ) : 0 < weight i := by
  unfold weight
  positivity

private def scaling : X ≃ X where
  toFun := rescale fun i => (weight i)⁻¹
  invFun := rescale weight
  left_inv x := by
    apply x_ext
    intro i
    simp only [coord_rescale]
    rw [← mul_assoc, mul_inv_cancel₀ (weight_pos i).ne', one_mul]
  right_inv x := by
    apply x_ext
    intro i
    simp only [coord_rescale]
    rw [← mul_assoc, inv_mul_cancel₀ (weight_pos i).ne', one_mul]

set_option maxHeartbeats 60000

private abbrev baseMetric : MetricSpace X := inferInstance

private abbrev scaledMetric : MetricSpace X :=
  MetricSpace.induced scaling scaling.injective baseMetric

private abbrev scaledEMetric := scaledMetric.toPseudoMetricSpace.toPseudoEMetricSpace
private abbrev baseEMetric := baseMetric.toPseudoMetricSpace.toPseudoEMetricSpace
private abbrev scaledTopology := scaledMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
private abbrev baseTopology := baseMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private def scalingIsometry : @IsometryEquiv X X scaledEMetric baseEMetric :=
  @IsometryEquiv.mk X X scaledEMetric baseEMetric scaling (fun _ _ => rfl)

private def scalingHomeomorph : @Homeomorph X X scaledTopology baseTopology :=
  @IsometryEquiv.toHomeomorph X X scaledEMetric baseEMetric scalingIsometry

private theorem same_connected (s : Set X) :
    @IsConnected X baseTopology s ↔ @IsConnected X scaledTopology s := by
  have hcompare : IsConnected (scaling '' s) ↔ @IsConnected X scaledTopology s :=
    @Homeomorph.isConnected_image X X scaledTopology baseTopology s scalingHomeomorph
  constructor
  · intro hs
    exact hcompare.mp (isConnected_rescale_image (fun i => (weight i)⁻¹) hs)
  · intro hs
    have h := isConnected_rescale_image weight (hcompare.mpr hs)
    have heq : (fun x => rescale weight (scaling x)) = id := funext scaling.left_inv
    simpa only [Set.image_image, heq, Set.image_id] using h

private theorem different_topologies : baseTopology ≠ scaledTopology := by
  intro heq
  let V : Set X := Metric.ball root 1
  have hopen : @IsOpen X scaledTopology V := heq ▸ Metric.isOpen_ball
  have hroot : root ∈ V := Metric.mem_ball_self zero_lt_one
  obtain ⟨ε, hε, hball⟩ := (@Metric.isOpen_iff X scaledMetric.toPseudoMetricSpace V).1
    hopen root hroot
  obtain ⟨i, hi⟩ := exists_nat_gt ε⁻¹
  have hsmall : (weight i)⁻¹ < ε := by
    rw [← one_div, one_div_lt (weight_pos i) hε]
    simpa only [one_div, weight] using hi.trans (lt_add_one (i : ℝ))
  have ha : axis i 1 ∈ @Metric.ball X scaledMetric.toPseudoMetricSpace root ε := by
    change dist (rescale (fun j => (weight j)⁻¹) (axis i 1))
      (rescale (fun j => (weight j)⁻¹) root) < ε
    rw [rescale_axis, rescale_root, mul_one, ← axis_zero i, (isometry_axis i).dist_eq,
      dist_zero_right, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (weight_pos i))]
    exact hsmall
  have hb : dist (axis i 1) root < 1 := hball ha
  rw [← axis_zero i, (isometry_axis i).dist_eq] at hb
  norm_num [Real.dist_eq] at hb

theorem disproof : ¬ (type_of% @OMA.S_mo_126897.main) := by
  intro proposed
  have hcomplete : @CompleteSpace X baseMetric.toPseudoMetricSpace.toUniformSpace :=
    closed_axes.isComplete.completeSpace_coe
  have hconnected : @ConnectedSpace X baseTopology := connectedSpace_iff_univ.2 connected_univ
  have hlocal : @LocallyConnectedSpace X baseTopology := locallyConnected_base
  have hscaledComplete : @CompleteSpace X scaledMetric.toPseudoMetricSpace.toUniformSpace :=
    (@IsometryEquiv.completeSpace_iff X X scaledEMetric baseEMetric scalingIsometry).2 hcomplete
  let hs := @Homeomorph.symm X X scaledTopology baseTopology scalingHomeomorph
  have hscaledConnected : @ConnectedSpace X scaledTopology :=
    (@Homeomorph.connectedSpace_iff X X baseTopology scaledTopology hs).mp hconnected
  have hco : @Topology.IsCoinducing X X baseTopology scaledTopology (fun x => hs x) :=
    @Topology.IsQuotientMap.isCoinducing X X baseTopology scaledTopology (fun x => hs x)
      (@Homeomorph.isQuotientMap X X baseTopology scaledTopology hs)
  have hscaledLocal : @LocallyConnectedSpace X scaledTopology :=
    @Topology.IsCoinducing.locallyConnectedSpace X X baseTopology hlocal scaledTopology
      (fun x => hs x) hco
  exact different_topologies (proposed X baseMetric scaledMetric hcomplete hconnected hlocal
    hscaledComplete hscaledConnected hscaledLocal same_connected)

end

end OMA

#print axioms OMA.disproof
