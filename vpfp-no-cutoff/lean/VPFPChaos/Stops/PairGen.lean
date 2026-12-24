module

public import VPFPChaos.Stops.FirstDefs
public import VPFPChaos.Setting.Oddness
public import VPFPChaos.Limit.Kernel
public import VPFPChaos.Infra.Torus.Periodize
public import VPFPChaos.Hierarchy.WeakTop
public import VPFPChaos.Infra.Dynkin.Taylor

/-! # The generator of a pair in the relative variables

`K_near_regular`: near the origin the kernel is the Coulomb kernel up to a bounded term. `genK_rel`: the two-particle generator on a
function of the relative variables. Used by `first_approach_pair` and by the bound for the time spent at short distances. -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin VPFPChaos.Torus VPFPChaos.Oddness CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Stops

/-- `K` is the Coulomb kernel up to a bounded term near the origin (`g_singular` near `0`, `K_region_bound` elsewhere; exact on `ℝ³`). -/
theorem K_near_regular (I : Interaction) : ∃ CK : ℝ, 0 ≤ CK ∧ ∀ x : Pos, 0 < ‖x‖ → ‖x‖ ≤ 1 / 8 →
    ‖I.K x - (I.ε * I.c / ‖x‖ ^ 3) • x‖ ≤ CK := by
  have hform : ∀ x : Pos, (I.ε * I.c * ‖x‖⁻¹ ^ 3) • x = (I.ε * I.c / ‖x‖ ^ 3) • x := fun x => by
    rw [inv_pow, div_eq_mul_inv]
  rcases (show I.geom = .whole ∨ I.geom = .torus by cases h : I.geom <;> simp [h]) with hG | hG
  · refine ⟨0, le_rfl, fun x hx _ => ?_⟩
    rw [K_whole_eq I hG (norm_pos_iff.1 hx), hform, sub_self, norm_zero]
  · obtain ⟨r, hr, f, hfd, hf⟩ := I.g_singular hG
    set r0 := min r 1 with hr0
    have hr0p : 0 < r0 := lt_min hr one_pos
    have hsub : Metric.ball (0 : Pos) r0 ⊆ Metric.ball 0 r := Metric.ball_subset_ball (min_le_left _ _)
    have hfd' := hfd.mono hsub
    have hgc : ContinuousOn (fun y => gradient f y) (Metric.ball (0 : Pos) r0) := by
      have h1 : ContinuousOn (fun y => fderiv ℝ f y) (Metric.ball (0 : Pos) r0) :=
        hfd'.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
      exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn h1
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Pos) (r0 / 2)).exists_bound_of_continuousOn
      (hgc.mono (Metric.closedBall_subset_ball (by linarith)))
    obtain ⟨B, hB⟩ := K_region_bound I (show 0 < min (r0 / 2) (1 / 8) by positivity)
    refine ⟨max |M| (|B| + |I.ε * I.c| / (r0 / 2) ^ 2), le_max_of_le_left (abs_nonneg _), fun x hx hx8 => ?_⟩
    have hx0 := norm_pos_iff.1 hx
    rcases le_or_gt ‖x‖ (r0 / 2) with h | h
    · have hmem : x ∈ Metric.ball (0 : Pos) r0 := by rw [mem_ball_zero_iff]; linarith
      have := (K_eventuallyEq_torus I hG (min_le_right _ _) hfd' (fun y hy h0 => hf y (hsub hy) h0) hx0 hmem).eq_of_nhds
      rw [this, hform, sub_sub_cancel_left, norm_neg]
      exact (hM x (mem_closedBall_zero_iff.2 h)).trans ((le_abs_self M).trans (le_max_left _ _))
    · have hd : min (r0 / 2) (1 / 8) ≤ perDist I x := by
        rw [le_perDist_iff]
        intro y hy
        by_cases hy0 : y = 0
        · rw [hy0]; simpa using (min_le_left _ _).trans h.le
        · have hy1 : 1 ≤ ‖y‖ := by
            by_contra hlt
            exact hy0 (lattice_eq_zero_of_norm_lt_one (by rw [hG] at hy; exact hy) (not_le.1 hlt))
          have h3 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
          have : min (r0 / 2) (1 / 8) ≤ 1 / 8 := min_le_right _ _
          linarith
      have h1 := hB x hd
      have h2 : ‖(I.ε * I.c / ‖x‖ ^ 3) • x‖ ≤ |I.ε * I.c| / (r0 / 2) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hx 3)]
        have : |I.ε * I.c| / ‖x‖ ^ 3 * ‖x‖ = |I.ε * I.c| / ‖x‖ ^ 2 := by field_simp
        rw [this]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_left₀ (by positivity) h.le 2)
      exact (norm_sub_le _ _).trans ((add_le_add (h1.trans (le_abs_self B)) h2).trans (le_max_right _ _))

theorem gradient_sub_const (f : Pos → ℝ) (c x : Pos) : gradient (fun y => f (y - c)) x = gradient f (x - c) := by
  unfold gradient; rw [fderiv_comp_sub]

theorem gradient_const_sub (f : Pos → ℝ) (c x : Pos) : gradient (fun y => f (c - y)) x = -gradient f (c - x) := by
  have h1 : fderiv ℝ (fun y => f (c - y)) x = -fderiv ℝ f (c - x) := by
    have e : (fun y => f (c - y)) = (fun z => f z) ∘ (fun y => c - y) := rfl
    by_cases hd : DifferentiableAt ℝ f (c - x)
    · have h2 := hd.hasFDerivAt.comp x ((hasFDerivAt_id x).const_sub c)
      have h3 : fderiv ℝ (fun y => f (c - y)) x = _ := h2.fderiv
      rw [h3]; ext v; simp
    · have hd' : ¬ DifferentiableAt ℝ (fun y => f (c - y)) x := fun h => hd (by
        have h3 : DifferentiableAt ℝ (fun y => f (c - y)) (c - (c - x)) := by simpa using h
        have := h3.comp (c - x) ((differentiableAt_id).const_sub c)
        simpa [Function.comp_def] using this)
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd', neg_zero]
  unfold gradient
  rw [h1, map_neg]

theorem laplacian_const_sub (f : Pos → ℝ) (c x : Pos) :
    Laplacian.laplacian (fun y => f (c - y)) x = Laplacian.laplacian f (c - x) := by
  have h1 : ∀ F : Pos → ℝ, Laplacian.laplacian (fun y => F (-y)) x = Laplacian.laplacian F (-x) := fun F => by
    rw [lap_eq_sum_basis, lap_eq_sum_basis]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := (ContinuousLinearEquiv.neg ℝ (M := Pos)).iteratedFDerivWithin_comp_right F (s := univ) uniqueDiffOn_univ (x := x) (mem_univ _) 2
    rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h2
    have h3 : (F ∘ (ContinuousLinearEquiv.neg ℝ (M := Pos))) = fun y => F (-y) := rfl
    rw [h3] at h2
    rw [h2]
    have h4 : ((ContinuousLinearEquiv.neg ℝ (M := Pos)) x) = -x := rfl
    rw [h4, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have h5 : (fun k => (ContinuousLinearEquiv.neg ℝ (M := Pos) : Pos →L[ℝ] Pos)
        (![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i] k)) =
        fun k => (-1 : ℝ) • (![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i] k) := by
      funext k; simp
    rw [h5, ContinuousMultilinearMap.map_smul_univ]
    simp
  have h6 := h1 (fun y => f (y - (-c)))
  rw [laplacian_translate] at h6
  have e1 : (fun y : Pos => f (-y - -c)) = fun y => f (c - y) := by funext y; congr 1; abel
  rw [e1] at h6
  rw [h6]; congr 1; abel_nf

/-- The two-particle generator on a function of the relative variables. -/
theorem genK_rel (F : Phase → ℝ) (σ : ℝ) (w : Fin 2 → Phase) (β : Fin 2 → Pos) :
    genK σ (fun w => F (relOf w)) w β =
      inner ℝ (relOf w).2 (gradient (fun x => F (x, (relOf w).2)) (relOf w).1)
        + inner ℝ (β 0 - β 1) (gradient (fun u => F ((relOf w).1, u)) (relOf w).2)
        + 2 * σ * Laplacian.laplacian (fun u => F ((relOf w).1, u)) (relOf w).2 := by
  unfold genK
  have e0 : ∀ q : Phase, relOf (Function.update w 0 q) = (q.1 - (w 1).1, q.2 - (w 1).2) := fun q => by simp [relOf]
  have e1 : ∀ q : Phase, relOf (Function.update w 1 q) = ((w 0).1 - q.1, (w 0).2 - q.2) := fun q => by simp [relOf]
  rw [Fin.sum_univ_two]
  simp only [e0, e1]
  rw [gradient_sub_const (fun x => F (x, (w 0).2 - (w 1).2)), gradient_sub_const (fun u => F ((w 0).1 - (w 1).1, u)),
    gradient_const_sub (fun x => F (x, (w 0).2 - (w 1).2)), gradient_const_sub (fun u => F ((w 0).1 - (w 1).1, u)),
    laplacian_translate (fun u => F ((w 0).1 - (w 1).1, u)), laplacian_const_sub (fun u => F ((w 0).1 - (w 1).1, u))]
  simp only [relOf, inner_sub_left, inner_neg_right]
  ring

end VPFPChaos.Stops
