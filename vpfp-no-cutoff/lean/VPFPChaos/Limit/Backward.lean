module

public import VPFPChaos.Limit.Dual
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Group G, part 8: the backward equation for the dual semigroup `P_τ`
(blueprint `LIMIT.md`, section 7; statement `Pfree_backward_full` in `harness/blueprint/lean/LimitM.lean`)

Stage 1 (first-order calculus). For a function `g` in the class `PhaseSmooth` (smooth with all
iterated derivatives bounded) and an integrable kernel `k`, the averaging operator
`phaseAvg k T g z = ∫ q, k q • g (T z + q)` along a continuous linear shear `T` is smooth, and its
derivative is the same averaging applied to `w ↦ (fderiv g w).comp T`.

Main declarations: `PhaseSmooth`, `phaseShear`, `phaseAvg`, `phaseAvg_hasFDerivAt`,
`phaseAvg_contDiff`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- The class of smooth functions with all iterated derivatives bounded (used for `P_τ` on test
functions in the backward equation). -/
def PhaseSmooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : Phase → F) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ k : ℕ, ∃ C : ℝ, ∀ w : Phase, ‖iteratedFDeriv ℝ k g w‖ ≤ C

/-- The shear `(x, v) ↦ (x + τ v, v)` as a continuous linear map on the phase space. -/
noncomputable def phaseShear (τ : ℝ) : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.fst ℝ Pos Pos + τ • ContinuousLinearMap.snd ℝ Pos Pos).prod
    (ContinuousLinearMap.snd ℝ Pos Pos)

theorem phaseShear_apply (τ : ℝ) (z : Phase) : phaseShear τ z = (z.1 + τ • z.2, z.2) := by
  simp [phaseShear]

/-- The averaging operator `g ↦ (z ↦ ∫ k(q) g(T z + q) dq)` for a kernel `k` on the phase space. -/
noncomputable def phaseAvg {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Phase → ℝ) (T : Phase →L[ℝ] Phase) (g : Phase → F) (z : Phase) : F :=
  ∫ q, k q • g (T z + q)

/-- The right composition `L ↦ L ∘ T` as a continuous linear map on `Phase →L[ℝ] F`. -/
noncomputable def phaseRightComp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Phase →L[ℝ] Phase) : (Phase →L[ℝ] F) →L[ℝ] (Phase →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ Phase Phase F).flip T

theorem phaseRightComp_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Phase →L[ℝ] Phase) (L : Phase →L[ℝ] F) : phaseRightComp T L = L.comp T := by
  simp [phaseRightComp]

/-- A bound on a smooth function with bounded derivatives. -/
theorem phaseSmooth_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Phase → F}
    (hg : PhaseSmooth g) : ∃ C0 : ℝ, ∀ w : Phase, ‖g w‖ ≤ C0 := by
  obtain ⟨C0, hC0⟩ := hg.2 0
  exact ⟨C0, fun w => by simpa [norm_iteratedFDeriv_zero] using hC0 w⟩

/-- Derivative of the averaging operator: `D(phaseAvg k T g) z = phaseAvg k T (D g ∘ T)`. -/
theorem phaseAvg_hasFDerivAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : Phase → ℝ} (hk : Integrable k) (T : Phase →L[ℝ] Phase) {g : Phase → F}
    (hg : PhaseSmooth g) (z : Phase) :
    HasFDerivAt (phaseAvg k T g)
      (phaseAvg k T (fun w => phaseRightComp (F := F) T (fderiv ℝ g w)) z) z := by
  obtain ⟨C1, hC1⟩ := hg.2 1
  obtain ⟨C0, hg0⟩ := phaseSmooth_bound hg
  have hgd : Differentiable ℝ g := hg.1.differentiable (by simp)
  have hgc : Continuous g := hg.1.continuous
  have hbound : ∀ w : Phase, ‖fderiv ℝ g w‖ ≤ C1 := fun w => by
    have := hC1 w
    rwa [norm_iteratedFDeriv_one] at this
  set C2 : ℝ := C1 * ‖T‖ with hC2
  have hderiv_bound : ∀ w : Phase, ‖phaseRightComp (F := F) T (fderiv ℝ g w)‖ ≤ C2 := by
    intro w
    rw [phaseRightComp_apply]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (hbound w) (norm_nonneg _)
  have hmeas : ∀ x : Phase, AEStronglyMeasurable (fun q : Phase => k q • g (T x + q)) volume := by
    intro x
    refine hk.aestronglyMeasurable.smul ?_
    exact (hgc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have hdiff : ∀ q : Phase, ∀ x : Phase, HasFDerivAt (fun y => k q • g (T y + q))
      (k q • phaseRightComp (F := F) T (fderiv ℝ g (T x + q))) x := by
    intro q x
    have h1 : HasFDerivAt (fun y => T y + q) T x := (T.hasFDerivAt).add_const q
    have h2 : HasFDerivAt g (fderiv ℝ g (T x + q)) (T x + q) :=
      (hgd (T x + q)).hasFDerivAt
    have h3 : HasFDerivAt (fun y => k q • g (T y + q)) (k q • (fderiv ℝ g (T x + q)).comp T) x :=
      (h2.comp x h1).const_smul (k q)
    rw [phaseRightComp_apply]
    exact h3
  have hcont' : Continuous (fun w => phaseRightComp (F := F) T (fderiv ℝ g w)) :=
    (phaseRightComp T).continuous.comp (hg.1.continuous_fderiv (by simp))
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (x₀ := z)
    (s := univ) (F := fun x q => k q • g (T x + q))
    (F' := fun x q => k q • phaseRightComp (F := F) T (fderiv ℝ g (T x + q)))
    (bound := fun q => ‖k q‖ * C2) univ_mem
    (Eventually.of_forall (fun x => hmeas x))
    ?_ ?_ ?_ ?_ ?_
  · exact key
  · refine Integrable.mono' (hk.norm.mul_const C0) (hmeas z) (ae_of_all _ fun q => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hg0 _) (norm_nonneg _)
  · refine (hk.aestronglyMeasurable.smul ?_)
    exact ((phaseRightComp T).continuous.comp ((hg.1.continuous_fderiv (by simp)).comp
      (continuous_const.add continuous_id))).aestronglyMeasurable
  · exact ae_of_all _ fun q x _ => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hderiv_bound _) (norm_nonneg _)
  · exact hk.norm.mul_const C2
  · exact ae_of_all _ fun q x _ => hdiff q x

/-- The class `PhaseSmooth` is stable under differentiation followed by right composition with
the shear: if `g` is in the class, so is `w ↦ (fderiv g w) ∘ T`. -/
theorem phaseSmooth_fderiv_comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Phase → F}
    (hg : PhaseSmooth g) (T : Phase →L[ℝ] Phase) :
    PhaseSmooth (fun w => phaseRightComp (F := F) T (fderiv ℝ g w)) := by
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hg.1.fderiv_right (by simp)
  refine ⟨(phaseRightComp (F := F) T).contDiff.comp hfd, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hg.2 (k + 1)
  refine ⟨‖phaseRightComp (F := F) T‖ * C, fun w => ?_⟩
  have h1 : iteratedFDeriv ℝ k (fun w => phaseRightComp (F := F) T (fderiv ℝ g w)) w =
      (phaseRightComp (F := F) T).compContinuousMultilinearMap
        (iteratedFDeriv ℝ k (fderiv ℝ g) w) :=
    (phaseRightComp (F := F) T).iteratedFDeriv_comp_left (f := fderiv ℝ g) hfd.contDiffAt (by simp)
  rw [h1]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (by rw [norm_iteratedFDeriv_fderiv]; exact hC w) (norm_nonneg _)

/-- Smoothness of the averaging operator: for `g` in the class `PhaseSmooth` and an integrable
kernel `k`, the map `z ↦ ∫ k(q) g(T z + q) dq` is `C^n` for every `n`. -/
theorem phaseAvg_contDiff (k : Phase → ℝ) (hk : Integrable k) (T : Phase →L[ℝ] Phase) (n : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (g : Phase → F),
      PhaseSmooth g → ContDiff ℝ n (phaseAvg k T g) := by
  induction n with
  | zero =>
    intro F _ _ g hg
    refine contDiff_zero.2 ?_
    obtain ⟨C0, hg0⟩ := phaseSmooth_bound hg
    have hgc : Continuous g := hg.1.continuous
    have hmeas : ∀ x : Phase, AEStronglyMeasurable (fun q : Phase => k q • g (T x + q)) volume :=
      fun x => hk.aestronglyMeasurable.smul
        (hgc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    exact continuous_of_dominated (F := fun x q => k q • g (T x + q)) (bound := fun q => ‖k q‖ * C0)
      hmeas
      (fun x => ae_of_all _ fun q => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hg0 _) (norm_nonneg _))
      (hk.norm.mul_const C0)
      (ae_of_all _ fun q => (hgc.comp (T.continuous.add continuous_const)).const_smul (k q))
  | succ n ih =>
    intro F _ _ g hg
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (phaseAvg_hasFDerivAt hk T hg z).differentiableAt, fun h => absurd h (by simp), ?_⟩
    have hfd : fderiv ℝ (phaseAvg k T g) =
        phaseAvg k T (fun w => phaseRightComp (F := F) T (fderiv ℝ g w)) :=
      funext fun z => (phaseAvg_hasFDerivAt hk T hg z).fderiv
    rw [hfd]
    exact ih (Phase →L[ℝ] F) (fun w => phaseRightComp (F := F) T (fderiv ℝ g w))
      (phaseSmooth_fderiv_comp hg T)

/-- A continuous function whose values are all dominated by values on a compact set is bounded. -/
theorem bounded_of_rep {E : Type} [NormedAddCommGroup E] {h : Phase → E} (hc : Continuous h)
    {K : Set Phase} (hK : IsCompact K) (hrep : ∀ z, ∃ y ∈ K, ‖h z‖ ≤ ‖h y‖) :
    ∃ C : ℝ, ∀ z, ‖h z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun z => ?_⟩
  obtain ⟨y, hy, hle⟩ := hrep z
  exact hle.trans (hC y hy)

/-- The wrapped position on the torus has norm at most `2`. -/
theorem norm_wrap_le (x : Pos) :
    ‖(Geometry.wrap .torus x : Pos)‖ ≤ 2 := by
  simp only [Geometry.wrap]
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  simp only [Fin.sum_univ_three, Real.norm_eq_abs]
  have h1 : ∀ r : ℝ, |Int.fract r| ^ 2 ≤ 1 := by
    intro r
    have h0 : 0 ≤ Int.fract r := Int.fract_nonneg r
    have h1' : Int.fract r < 1 := Int.fract_lt_one r
    rw [abs_of_nonneg h0]
    nlinarith
  nlinarith [h1 (x 0), h1 (x 1), h1 (x 2)]

/-- The lattice vector `x - wrap x` on the torus: the integer part of each coordinate. -/
theorem sub_wrap_mem_periods (x : Pos) :
    x - (Geometry.wrap .torus x : Pos) ∈ Geometry.periods .torus := by
  intro i
  refine ⟨⌊x i⌋, ?_⟩
  simp only [Geometry.wrap, PiLp.sub_apply, Int.fract]
  ring

/-- A test function in `IsPhaseTest` is in the class `PhaseSmooth`: its iterated derivatives are
bounded, by vanishing for large velocity, compact support in position on the whole space, and
lattice periodicity on the torus. -/
theorem phaseSmooth_of_test {G : Geometry} {φ : Phase → ℝ} (hφ : IsPhaseTest G φ) :
    PhaseSmooth φ := by
  refine ⟨hφ.1, fun k => ?_⟩
  obtain ⟨R, hR⟩ := hφ.2.2.1
  have hc : Continuous (iteratedFDeriv ℝ k φ) := hφ.1.continuous_iteratedFDeriv (by simp)
  have hvanv : ∀ z : Phase, R < ‖z.2‖ → iteratedFDeriv ℝ k φ z = 0 := by
    intro z hz
    have hev : φ =ᶠ[𝓝 z] (0 : Phase → ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hz] with w hw
      exact hR w hw
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds]
    simp
  have hper : ∀ a : Phase, (∀ w : Phase, φ (w + a) = φ w) →
      ∀ x : Phase, iteratedFDeriv ℝ k φ (x + a) = iteratedFDeriv ℝ k φ x := by
    intro a ha x
    have hfun : (fun w : Phase => φ (w + a)) = φ := funext ha
    have := iteratedFDeriv_comp_add_right' (𝕜 := ℝ) (f := φ) k a
    rw [hfun] at this
    exact (congrFun this x).symm
  cases G with
  | whole =>
    obtain ⟨Rx, hRx⟩ := hφ.2.2.2 rfl
    have hvanx : ∀ z : Phase, Rx < ‖z.1‖ → iteratedFDeriv ℝ k φ z = 0 := by
      intro z hz
      have hev : φ =ᶠ[𝓝 z] (0 : Phase → ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds hz] with w hw
        exact hRx w hw
      rw [(hev.iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds]
      simp
    have hK : IsCompact (Metric.closedBall (0 : Pos) (max Rx 0) ×ˢ
        Metric.closedBall (0 : Pos) (max R 0)) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    obtain ⟨C, hC⟩ := bounded_of_rep hc hK (fun z => by
      by_cases hz : ‖z.1‖ ≤ max Rx 0 ∧ ‖z.2‖ ≤ max R 0
      · exact ⟨z, ⟨mem_closedBall_zero_iff.2 hz.1, mem_closedBall_zero_iff.2 hz.2⟩,
          le_rfl⟩
      · have h0 : iteratedFDeriv ℝ k φ z = 0 := by
          by_cases h1 : ‖z.1‖ ≤ max Rx 0
          · have h2 : ¬ ‖z.2‖ ≤ max R 0 := fun h => hz ⟨h1, h⟩
            exact hvanv z (lt_of_le_of_lt (le_max_left R 0) (not_le.1 h2))
          · exact hvanx z (lt_of_le_of_lt (le_max_left Rx 0) (not_le.1 h1))
        refine ⟨0, ⟨Metric.mem_closedBall_self (le_max_right _ _),
          Metric.mem_closedBall_self (le_max_right _ _)⟩, ?_⟩
        rw [h0, norm_zero]
        exact norm_nonneg _)
    exact ⟨C, hC⟩
  | torus =>
    have hK : IsCompact (Metric.closedBall (0 : Pos) 2 ×ˢ Metric.closedBall (0 : Pos) (max R 0)) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    obtain ⟨C, hC⟩ := bounded_of_rep hc hK (fun z => by
      by_cases hz : ‖z.2‖ ≤ max R 0
      · have hpa : ∀ w : Phase, φ (w + (z.1 - Geometry.wrap .torus z.1, (0 : Pos))) = φ w := by
          intro w
          have := hφ.2.1 w (z.1 - Geometry.wrap .torus z.1) (sub_wrap_mem_periods z.1)
          rw [show w + (z.1 - Geometry.wrap .torus z.1, (0 : Pos)) =
            (w.1 + (z.1 - Geometry.wrap .torus z.1), w.2) from Prod.ext (by simp) (by simp)]
          exact this
        have e : (Geometry.wrap .torus z.1, z.2) + (z.1 - Geometry.wrap .torus z.1, (0 : Pos)) = z := by
          exact Prod.ext (by simp) (by simp)
        have hy := hper _ hpa (Geometry.wrap .torus z.1, z.2)
        rw [e] at hy
        refine ⟨(Geometry.wrap .torus z.1, z.2), ⟨mem_closedBall_zero_iff.2
          (norm_wrap_le _), mem_closedBall_zero_iff.2 hz⟩, ?_⟩
        rw [hy]
      · have h0 : iteratedFDeriv ℝ k φ z = 0 :=
          hvanv z (lt_of_le_of_lt (le_max_left R 0) (not_le.1 hz))
        refine ⟨0, ⟨Metric.mem_closedBall_self (by norm_num),
          Metric.mem_closedBall_self (le_max_right _ _)⟩, ?_⟩
        rw [h0, norm_zero]
        exact norm_nonneg _)
    exact ⟨C, hC⟩

/-- For `τ > 0`, `P_τ` is the averaging operator with the Gaussian kernel along the shear. -/
theorem Pfree_eq_phaseAvg {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (g : Phase → ℝ) :
    Pfree σ τ g = phaseAvg (gam σ τ) (phaseShear τ) g := by
  funext z
  simp only [Pfree, phaseAvg, if_pos hτ, phaseShear_apply, smul_eq_mul]
  congr 1

/-- `P_0` is the identity. -/
theorem Pfree_zero (σ : ℝ) (g : Phase → ℝ) : Pfree σ 0 g = g := by
  funext z
  simp [Pfree]

/-- Smoothness in `z` of `P_τ φ` for a test function `φ` and `τ ∈ [0, 1]`. -/
theorem Pfree_contDiff {G : Geometry} {φ : Phase → ℝ} (hφ : IsPhaseTest G φ) {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : τ ∈ Icc (0 : ℝ) 1) : ContDiff ℝ (⊤ : ℕ∞) (Pfree σ τ φ) := by
  rcases hτ.1.lt_or_eq with hτ0 | hτ0
  · rw [Pfree_eq_phaseAvg hσ hτ0]
    refine contDiff_infty.2 fun n => ?_
    exact phaseAvg_contDiff (gam σ τ) (gam_integrable_gen hσ hτ0) (phaseShear τ) n ℝ φ
      (phaseSmooth_of_test hφ)
  · rw [← hτ0, Pfree_zero]
    exact hφ.1

/-- `P_τ φ` is invariant under the periods of the position (conjunct (2) of the backward
equation). -/
theorem Pfree_periodic {G : Geometry} {φ : Phase → ℝ} (hφ : IsPhaseTest G φ) (σ τ : ℝ)
    (hτ : 0 ≤ τ) : IsPeriodicPhase G (Pfree σ τ φ) := by
  intro z y hy
  rcases hτ.lt_or_eq with hτ0 | hτ0
  · have hpt : ∀ q : Pos × Pos, φ (z.1 + y + τ • z.2 + q.1, z.2 + q.2) =
        φ (z.1 + τ • z.2 + q.1, z.2 + q.2) := by
      intro q
      have key := hφ.2.1 (z.1 + τ • z.2 + q.1, z.2 + q.2) y hy
      rw [← key]
      congr 1
      exact Prod.ext (by simp only [add_assoc, add_comm, add_left_comm]) rfl
    simp only [Pfree, if_pos hτ0]
    congr 1
    funext q
    rw [hpt q]
  · obtain rfl : τ = 0 := hτ0.symm
    rw [Pfree_zero]
    exact hφ.2.1 z y hy

/-- Integrability of `k q • h q` for integrable `k` and bounded continuous `h`. -/
theorem integrable_smul_of_bdd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : Phase → ℝ}
    (hk : Integrable k) {h : Phase → F} (hc : Continuous h) {C : ℝ} (hC : ∀ w, ‖h w‖ ≤ C) :
    Integrable (fun q => k q • h q) := by
  refine Integrable.mono' (hk.norm.mul_const C) (hk.aestronglyMeasurable.smul hc.aestronglyMeasurable)
    (ae_of_all _ fun q => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC q) (norm_nonneg _)

/-- Post-composition with a continuous linear map preserves the class `PhaseSmooth`. -/
theorem phaseSmooth_clm_comp {G E : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Phase → G} (L : G →L[ℝ] E)
    (hg : PhaseSmooth g) : PhaseSmooth (fun w => L (g w)) := by
  refine ⟨L.contDiff.comp hg.1, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hg.2 k
  refine ⟨‖L‖ * C, fun w => ?_⟩
  have h1 : iteratedFDeriv ℝ k (fun w => L (g w)) w =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ k g w) :=
    L.iteratedFDeriv_comp_left (f := g) hg.1.contDiffAt (by simp)
  rw [h1]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_left (hC w) (norm_nonneg _))

/-- The derivative of a `PhaseSmooth` function is `PhaseSmooth`. -/
theorem phaseSmooth_fderiv {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : Phase → G}
    (hg : PhaseSmooth g) : PhaseSmooth (fderiv ℝ g) := by
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hg.1.fderiv_right (by simp)
  refine ⟨hfd, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hg.2 (k + 1)
  exact ⟨C, fun w => by rw [norm_iteratedFDeriv_fderiv]; exact hC w⟩

/-- The directional derivative `w ↦ Dg(w) c` of a `PhaseSmooth` function is `PhaseSmooth`. -/
theorem phaseSmooth_fderiv_apply {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Phase → G} (hg : PhaseSmooth g) (c : Phase) :
    PhaseSmooth (fun w => fderiv ℝ g w c) :=
  phaseSmooth_clm_comp (ContinuousLinearMap.apply ℝ G c) (phaseSmooth_fderiv hg)

/-- A uniform bound on the derivative of a `PhaseSmooth` function. -/
theorem phaseSmooth_fderiv_bound {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Phase → G} (hg : PhaseSmooth g) : ∃ C : ℝ, ∀ w, ‖fderiv ℝ g w‖ ≤ C := by
  obtain ⟨C, hC⟩ := hg.2 1
  exact ⟨C, fun w => by have := hC w; rwa [norm_iteratedFDeriv_one] at this⟩

/-- First-order directional formula: `∂_u (P g)(z) = P (∂_{T u} g)(z)`. -/
theorem phaseAvg_fderiv_apply {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : Phase → ℝ} (hk : Integrable k) (T : Phase →L[ℝ] Phase) {g : Phase → G}
    (hg : PhaseSmooth g) (z u : Phase) :
    fderiv ℝ (phaseAvg k T g) z u = phaseAvg k T (fun w => fderiv ℝ g w (T u)) z := by
  rw [(phaseAvg_hasFDerivAt hk T hg z).fderiv]
  obtain ⟨C1, hC1⟩ := phaseSmooth_fderiv_bound hg
  have hcont : Continuous (fun w => phaseRightComp (F := G) T (fderiv ℝ g w)) :=
    (phaseRightComp T).continuous.comp (phaseSmooth_fderiv hg).1.continuous
  have hbd : ∀ w, ‖phaseRightComp (F := G) T (fderiv ℝ g w)‖ ≤ ‖phaseRightComp (F := G) T‖ * C1 :=
    fun w => ((phaseRightComp (F := G) T).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC1 w) (norm_nonneg _))
  have hint := integrable_smul_of_bdd (h := fun q => phaseRightComp (F := G) T (fderiv ℝ g (T z + q)))
    hk (hcont.comp (continuous_const.add continuous_id)) (C := ‖phaseRightComp (F := G) T‖ * C1)
    (fun q => hbd _)
  unfold phaseAvg
  rw [ContinuousLinearMap.integral_apply hint]
  congr 1

/-- Second-order directional formula for `P_τ g` in the direction `u'` and then `u` (used
through the diagonal of the Laplacian). -/
theorem phaseAvg_fderiv_fderiv_apply {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : Phase → ℝ} (hk : Integrable k) (T : Phase →L[ℝ] Phase) {g : Phase → G}
    (hg : PhaseSmooth g) (z u u' : Phase) :
    fderiv ℝ (fun y => fderiv ℝ (phaseAvg k T g) y u) z u' =
      phaseAvg k T (fun w => fderiv ℝ (fun w' => fderiv ℝ g w' (T u)) w (T u')) z := by
  have hfun : (fun y => fderiv ℝ (phaseAvg k T g) y u) =
      phaseAvg k T (fun w => fderiv ℝ g w (T u)) :=
    funext fun y => phaseAvg_fderiv_apply hk T hg y u
  rw [hfun]
  exact phaseAvg_fderiv_apply hk T (phaseSmooth_fderiv_apply hg (T u)) z u'

/-- The embedding `v ↦ (x0, v)` of the position slice into the phase space. -/
theorem slice_hasFDerivAt (x0 v : Pos) :
    HasFDerivAt (fun w : Pos => ((x0, w) : Phase)) (ContinuousLinearMap.inr ℝ Pos Pos) v := by
  have h := ((ContinuousLinearMap.inr ℝ Pos Pos).hasFDerivAt (x := v)).const_add
    ((x0, (0 : Pos)) : Phase)
  have hfun : (fun w : Pos => ((x0, (0 : Pos)) : Phase) + ContinuousLinearMap.inr ℝ Pos Pos w) =
      fun w : Pos => ((x0, w) : Phase) := by
    funext w
    exact Prod.ext (by simp) (by simp)
  rw [hfun] at h
  exact h

/-- First derivative of a slice: `∂_u [F(x0, ·)](v) = DF(x0, v)(0, u)`. -/
theorem slice_fderiv (F : Phase → ℝ) (hF : Differentiable ℝ F) (x0 v u : Pos) :
    fderiv ℝ (fun w : Pos => F (x0, w)) v u = fderiv ℝ F (x0, v) (ContinuousLinearMap.inr ℝ Pos Pos u) := by
  have h : HasFDerivAt (fun w : Pos => F (x0, w))
      ((fderiv ℝ F (x0, v)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) v :=
    (hF (x0, v)).hasFDerivAt.comp v (slice_hasFDerivAt x0 v)
  rw [h.fderiv]
  rfl

/-- Diagonal second derivative of a slice: `∂²_{u} [F(x0, ·)](v) = D²F(x0, v)(0,u)(0,u)`. -/
theorem slice_second (F : Phase → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x0 v b : Pos) :
    fderiv ℝ (fun w' : Pos => fderiv ℝ (fun w : Pos => F (x0, w)) w' b) v b =
      fderiv ℝ (fderiv ℝ F) (x0, v) (ContinuousLinearMap.inr ℝ Pos Pos b)
        (ContinuousLinearMap.inr ℝ Pos Pos b) := by
  have hfun : (fun w' : Pos => fderiv ℝ (fun w : Pos => F (x0, w)) w' b) =
      fun w' : Pos => fderiv ℝ F (x0, w') (ContinuousLinearMap.inr ℝ Pos Pos b) :=
    funext fun w' => slice_fderiv F (hF.differentiable (by simp)) x0 w' b
  rw [hfun]
  have hD : Differentiable ℝ (fderiv ℝ F) := (hF.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have hG := (ContinuousLinearMap.apply ℝ ℝ (ContinuousLinearMap.inr ℝ Pos Pos b)).hasFDerivAt.comp
    (x0, v) (hD (x0, v)).hasFDerivAt
  have h2 : HasFDerivAt (fun w' : Pos => fderiv ℝ F (x0, w') (ContinuousLinearMap.inr ℝ Pos Pos b))
      ((ContinuousLinearMap.apply ℝ ℝ (ContinuousLinearMap.inr ℝ Pos Pos b)).comp
        ((fderiv ℝ (fderiv ℝ F) (x0, v)).comp (ContinuousLinearMap.inr ℝ Pos Pos))) v :=
    hG.comp v (slice_hasFDerivAt x0 v)
  rw [h2.fderiv]
  rfl

/-- Basis form of the Laplacian on `Pos`, with the diagonal second derivative. -/
theorem laplacian_eq_fderiv_diag (f : Pos → ℝ) (x : Pos) :
    Laplacian.laplacian f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (stdOrthonormalBasis ℝ Pos i)
      (stdOrthonormalBasis ℝ Pos i) := by
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis (f := f)) x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  rfl

/-- Derivative of a function of `(x, v)` in the first variable along a fixed `u`. -/
theorem fderiv_clm_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → (E →L[ℝ] ℝ)) (hG : Differentiable ℝ G) (x u u' : E) :
    fderiv ℝ (fun y => G y u) x u' = fderiv ℝ G x u' u := by
  have h := (hG x).hasFDerivAt.clm_apply (hasFDerivAt_const u x)
  rw [h.fderiv]
  simp

/-- The embedding `x ↦ (x, v)` of the position in the phase space. -/
theorem slice_x_hasFDerivAt (x0 v : Pos) :
    HasFDerivAt (fun w : Pos => ((w, v) : Phase)) (ContinuousLinearMap.inl ℝ Pos Pos) x0 := by
  have h := ((ContinuousLinearMap.inl ℝ Pos Pos).hasFDerivAt (x := x0)).const_add
    (((0 : Pos), v) : Phase)
  have hfun : (fun w : Pos => (((0 : Pos), v) : Phase) + ContinuousLinearMap.inl ℝ Pos Pos w) =
      fun w : Pos => ((w, v) : Phase) := by
    funext w
    exact Prod.ext (by simp) (by simp)
  rw [hfun] at h
  exact h

/-- Partial derivative in `x` of a differentiable function on the phase space. -/
theorem slice_x_fderiv (F : Phase → ℝ) (hF : Differentiable ℝ F) (x0 v u : Pos) :
    fderiv ℝ (fun w : Pos => F (w, v)) x0 u = fderiv ℝ F (x0, v) (ContinuousLinearMap.inl ℝ Pos Pos u) := by
  have h : HasFDerivAt (fun w : Pos => F (w, v))
      ((fderiv ℝ F (x0, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) x0 :=
    (hF (x0, v)).hasFDerivAt.comp x0 (slice_x_hasFDerivAt x0 v)
  rw [h.fderiv]
  rfl

/-- The `x`-gradient of `P_τ g`: `∂_x P_τ g(x, v) = P_τ(∂_x g)(x, v)` (in the direction `u`). -/
theorem Pfree_fderiv_x {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {φ : Phase → ℝ} (hφ : PhaseSmooth φ)
    (x0 v u : Pos) :
    fderiv ℝ (fun w : Pos => Pfree σ τ φ (w, v)) x0 u =
      phaseAvg (gam σ τ) (phaseShear τ) (fun w => fderiv ℝ φ w (ContinuousLinearMap.inl ℝ Pos Pos u))
        (x0, v) := by
  have hdiff : Differentiable ℝ (Pfree σ τ φ) := by
    rw [Pfree_eq_phaseAvg hσ hτ φ]
    exact (phaseAvg_contDiff (gam σ τ) (gam_integrable_gen hσ hτ) (phaseShear τ) 1 ℝ φ hφ).differentiable
      (by simp)
  rw [slice_x_fderiv _ hdiff, Pfree_eq_phaseAvg hσ hτ φ,
    phaseAvg_fderiv_apply (gam_integrable_gen hσ hτ) (phaseShear τ) hφ]
  have hT : phaseShear τ (ContinuousLinearMap.inl ℝ Pos Pos u) = ContinuousLinearMap.inl ℝ Pos Pos u := by
    rw [phaseShear_apply]
    exact Prod.ext (by simp) (by simp)
  rw [hT]

/-- The `v`-derivative of `P_τ g`: `∂_v P_τ g(x, v) u = P_τ(∂_{T(0,u)} g)(x, v)`. -/
theorem Pfree_fderiv_v {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {φ : Phase → ℝ} (hφ : PhaseSmooth φ)
    (x0 v u : Pos) :
    fderiv ℝ (fun w : Pos => Pfree σ τ φ (x0, w)) v u =
      phaseAvg (gam σ τ) (phaseShear τ) (fun w => fderiv ℝ φ w (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos u)))
        (x0, v) := by
  have hdiff : Differentiable ℝ (Pfree σ τ φ) := by
    rw [Pfree_eq_phaseAvg hσ hτ φ]
    exact (phaseAvg_contDiff (gam σ τ) (gam_integrable_gen hσ hτ) (phaseShear τ) 1 ℝ φ hφ).differentiable
      (by simp)
  rw [slice_fderiv _ hdiff, Pfree_eq_phaseAvg hσ hτ φ,
    phaseAvg_fderiv_apply (gam_integrable_gen hσ hτ) (phaseShear τ) hφ]

/-- The `v`-Laplacian of `P_τ g` is a finite sum of averages of bounded smooth functions:
`Δ_v P_τ g(x, v) = ∑_i P_τ(D²g(·)(T e_i', T e_i'))(x, v)` with `e_i'` the lifted basis of
the velocity space. -/
theorem Pfree_laplacian_v {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {φ : Phase → ℝ} (hφ : PhaseSmooth φ)
    (x0 v0 : Pos) :
    Laplacian.laplacian (fun w : Pos => Pfree σ τ φ (x0, w)) v0 =
      ∑ i, phaseAvg (gam σ τ) (phaseShear τ)
        (fun w => fderiv ℝ (fun w' => fderiv ℝ φ w' (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos
          (stdOrthonormalBasis ℝ Pos i)))) w
          (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))))
        (x0, v0) := by
  have hk := gam_integrable_gen hσ hτ
  rw [Pfree_eq_phaseAvg hσ hτ φ]
  have hF : ContDiff ℝ (⊤ : ℕ∞) (phaseAvg (gam σ τ) (phaseShear τ) φ) :=
    contDiff_infty.2 fun n => phaseAvg_contDiff (gam σ τ) hk (phaseShear τ) n ℝ φ hφ
  have hSc : ContDiff ℝ (⊤ : ℕ∞) (fun w : Pos => phaseAvg (gam σ τ) (phaseShear τ) φ (x0, w)) :=
    hF.comp (contDiff_const.prodMk contDiff_id)
  have hSd : Differentiable ℝ (fderiv ℝ (fun w : Pos => phaseAvg (gam σ τ) (phaseShear τ) φ (x0, w))) :=
    (hSc.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have hFd : Differentiable ℝ (fderiv ℝ (phaseAvg (gam σ τ) (phaseShear τ) φ)) :=
    (hF.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  rw [laplacian_eq_fderiv_diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← fderiv_clm_const _ hSd v0 (stdOrthonormalBasis ℝ Pos i) (stdOrthonormalBasis ℝ Pos i),
    slice_second _ hF x0 v0 (stdOrthonormalBasis ℝ Pos i),
    ← fderiv_clm_const _ hFd (x0, v0) (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
      (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))]
  exact phaseAvg_fderiv_fderiv_apply hk (phaseShear τ) hφ (x0, v0) _ _

/-- Pointwise Chernoff bound: `exp(|y|²/(8σ)) gamB_{σ,τ}(y) ≤ 2^{3/2} gamB_{2σ,τ}(y)` for `τ ≤ 1`. -/
theorem gamB_exp_le {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (y : Pos) :
    Real.exp (1 / (8 * σ) * ‖y‖ ^ 2) * gamB σ τ y ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * gamB (2 * σ) τ y := by
  unfold gamB
  have hX : 0 < 4 * Real.pi * σ * τ := by positivity
  have h3 : (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  have hP : (4 * Real.pi * (2 * σ) * τ) ^ (-(3 : ℝ) / 2) * (2 : ℝ) ^ (3 / 2 : ℝ) =
      (4 * Real.pi * σ * τ) ^ (-(3 : ℝ) / 2) := by
    have h2 : 4 * Real.pi * (2 * σ) * τ = 2 * (4 * Real.pi * σ * τ) := by ring
    rw [h2, Real.mul_rpow (by norm_num) hX.le]
    calc (2 ^ (-(3 : ℝ) / 2) * (4 * Real.pi * σ * τ) ^ (-(3 : ℝ) / 2)) * (2 : ℝ) ^ (3 / 2 : ℝ)
        = ((2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(3 : ℝ) / 2)) * (4 * Real.pi * σ * τ) ^ (-(3 : ℝ) / 2) := by
          ring
      _ = (4 * Real.pi * σ * τ) ^ (-(3 : ℝ) / 2) := by rw [h3, one_mul]
  have hP0 : 0 ≤ (4 * Real.pi * σ * τ) ^ (-(3 : ℝ) / 2) := by positivity
  have hexp : Real.exp (1 / (8 * σ) * ‖y‖ ^ 2) * Real.exp (-(‖y‖ ^ 2 / (4 * σ * τ))) ≤
      Real.exp (-(‖y‖ ^ 2 / (4 * (2 * σ) * τ))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hinv : 1 / (8 * σ) ≤ 1 / (8 * σ * τ) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hA : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
    have e1 : ‖y‖ ^ 2 / (4 * σ * τ) = ‖y‖ ^ 2 * (1 / (4 * σ * τ)) := by ring
    have e2 : ‖y‖ ^ 2 / (4 * (2 * σ) * τ) = ‖y‖ ^ 2 * (1 / (8 * σ * τ)) := by
      field_simp
      ring
    have e3 : 1 / (4 * σ * τ) = 1 / (8 * σ * τ) + 1 / (8 * σ * τ) := by
      field_simp
      ring
    rw [e1, e2, e3]
    nlinarith [mul_le_mul_of_nonneg_left hinv hA]
  calc Real.exp (1 / (8 * σ) * ‖y‖ ^ 2) * ((4 * Real.pi * σ * τ) ^ (-(3 : ℝ) / 2) *
        Real.exp (-(‖y‖ ^ 2 / (4 * σ * τ))))
      = (4 * Real.pi * σ * τ) ^ (-(3 : ℝ) / 2) *
        (Real.exp (1 / (8 * σ) * ‖y‖ ^ 2) * Real.exp (-(‖y‖ ^ 2 / (4 * σ * τ)))) := by ring
    _ ≤ (4 * Real.pi * σ * τ) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖y‖ ^ 2 / (4 * (2 * σ) * τ))) :=
        mul_le_mul_of_nonneg_left hexp hP0
    _ = (2 : ℝ) ^ (3 / 2 : ℝ) * ((4 * Real.pi * (2 * σ) * τ) ^ (-(3 : ℝ) / 2) *
        Real.exp (-(‖y‖ ^ 2 / (4 * (2 * σ) * τ)))) := by
        rw [← hP]
        ring

/-- Chernoff integral bound: `∫ exp(|q₂|²/(8σ)) gam_{σ,τ}(q) dq ≤ 2^{3/2}` for `τ ∈ (0, 1]`,
and the integrand is integrable. -/
theorem gam_exp_integrable {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    Integrable (fun q : Phase => Real.exp (1 / (8 * σ) * ‖q.2‖ ^ 2) * gam σ τ q) ∧
      ∫ q : Phase, Real.exp (1 / (8 * σ) * ‖q.2‖ ^ 2) * gam σ τ q ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
  set f2 : Pos → ℝ := fun y => Real.exp (1 / (8 * σ) * ‖y‖ ^ 2) * gamB σ τ y with hf2
  have hf2m : Measurable f2 := by
    rw [hf2]
    unfold gamB
    fun_prop
  have hσ2 : (0 : ℝ) < 2 * σ := by positivity
  have hdom : ∀ y, ‖f2 y‖ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * gamB (2 * σ) τ y := by
    intro y
    have hnn : 0 ≤ f2 y := by
      rw [hf2]
      exact mul_nonneg (Real.exp_nonneg _) (gamB_nonneg hσ hτ y)
    rw [Real.norm_of_nonneg hnn]
    exact gamB_exp_le hσ hτ hτ1 y
  have hf2int : Integrable f2 :=
    Integrable.mono' ((integrable_gamB hσ2 hτ).const_mul ((2 : ℝ) ^ (3 / 2 : ℝ))) hf2m.aestronglyMeasurable
      (ae_of_all _ hdom)
  have hfac : (fun q : Phase => Real.exp (1 / (8 * σ) * ‖q.2‖ ^ 2) * gam σ τ q) =
      fun q : Phase => gamA σ τ (q.1 - (τ / 2) • q.2) * f2 q.2 := by
    funext q
    rw [gam_eq, hf2]
    ring
  have hmeasA : Measurable (gamA σ τ) := by
    unfold gamA
    fun_prop
  have hs : Measurable (fun y : Pos => (τ / 2) • y) := by fun_prop
  have hint := integrable_shift_prod (integrable_gamA hσ hτ) hmeasA hf2int hf2m (fun y => (τ / 2) • y) hs
  rw [hfac]
  refine ⟨hint, ?_⟩
  rw [integral_shift_prod (integrable_gamA hσ hτ) hmeasA hf2int hf2m (fun y => (τ / 2) • y) hs]
  rw [gamA_integral hσ hτ, one_mul]
  have hmono : ∫ y, f2 y ≤ ∫ y, (2 : ℝ) ^ (3 / 2 : ℝ) * gamB (2 * σ) τ y :=
    integral_mono hf2int ((integrable_gamB hσ2 hτ).const_mul _)
      (fun y => (Real.le_norm_self _).trans (hdom y))
  rw [integral_const_mul, gamB_integral hσ2 hτ, mul_one] at hmono
  exact hmono

/-- Trivial bound: `‖P_τ h z‖ ≤ C0` when `‖h‖ ≤ C0`. -/
theorem phaseAvg_gam_bound {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : Phase → E} {C0 : ℝ} (hC0 : ∀ w, ‖h w‖ ≤ C0) (z : Phase) :
    ‖phaseAvg (gam σ τ) (phaseShear τ) h z‖ ≤ C0 := by
  have hg := gam_integrable_gen hσ hτ
  have key : ‖phaseAvg (gam σ τ) (phaseShear τ) h z‖ ≤ ∫ q, C0 * gam σ τ q :=
    norm_integral_le_of_norm_le (hg.const_mul C0) (ae_of_all _ fun q => by
      rw [norm_smul, Real.norm_of_nonneg (gam_nonneg σ τ hσ hτ q)]
      have := hC0 ((phaseShear τ) z + q)
      nlinarith [gam_nonneg σ τ hσ hτ q])
  rw [integral_const_mul, gam_integral σ τ hσ hτ, mul_one] at key
  exact key

/-- Gaussian decay of the averaging operator for `h` vanishing for large velocity, uniform in
`τ ∈ (0, 1]`: `‖P_τ h z‖ ≤ C0 2^{3/2} exp(-(|v| - R)²/(8σ))` for `|v| ≥ R`. -/
theorem phaseAvg_decay {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {h : Phase → E} {C0 R : ℝ} (hC0nn : 0 ≤ C0)
    (hC0 : ∀ w, ‖h w‖ ≤ C0) (hR : ∀ w : Phase, R < ‖w.2‖ → h w = 0) (z : Phase)
    (hz : R ≤ ‖z.2‖) :
    ‖phaseAvg (gam σ τ) (phaseShear τ) h z‖ ≤
      C0 * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(1 / (8 * σ) * (‖z.2‖ - R) ^ 2)) := by
  obtain ⟨hint, hbound⟩ := gam_exp_integrable hσ hτ hτ1
  have hr : 0 ≤ ‖z.2‖ - R := by linarith
  set c : ℝ := Real.exp (-(1 / (8 * σ) * (‖z.2‖ - R) ^ 2)) with hc
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hgE : ∀ q : Phase, 0 ≤ Real.exp (1 / (8 * σ) * ‖q.2‖ ^ 2) * gam σ τ q := fun q =>
    mul_nonneg (Real.exp_nonneg _) (gam_nonneg σ τ hσ hτ q)
  have key : ‖phaseAvg (gam σ τ) (phaseShear τ) h z‖ ≤
      ∫ q, C0 * (Real.exp (1 / (8 * σ) * ‖q.2‖ ^ 2) * gam σ τ q) * c :=
    norm_integral_le_of_norm_le ((hint.const_mul C0).mul_const c) (ae_of_all _ fun q => by
      rw [norm_smul, Real.norm_of_nonneg (gam_nonneg σ τ hσ hτ q)]
      have hsum : (phaseShear τ z + q).2 = z.2 + q.2 := by
        rw [phaseShear_apply]
        rfl
      by_cases hin : R < ‖z.2 + q.2‖
      · have h0 : h (phaseShear τ z + q) = 0 := hR _ (by rw [hsum]; exact hin)
        rw [h0, norm_zero, mul_zero]
        exact mul_nonneg (mul_nonneg hC0nn (hgE q)) hc0
      · push_neg at hin
        have hq : ‖z.2‖ - R ≤ ‖q.2‖ := by
          have : ‖z.2‖ ≤ ‖z.2 + q.2‖ + ‖q.2‖ := by
            calc ‖z.2‖ = ‖(z.2 + q.2) - q.2‖ := by congr 1; abel
              _ ≤ ‖z.2 + q.2‖ + ‖q.2‖ := norm_sub_le _ _
          linarith
        have hone : 1 ≤ Real.exp (1 / (8 * σ) * ‖q.2‖ ^ 2) * c := by
          rw [hc, ← Real.exp_add]
          apply Real.one_le_exp
          have hsq : (‖z.2‖ - R) ^ 2 ≤ ‖q.2‖ ^ 2 := by nlinarith [norm_nonneg q.2]
          have hpos : 0 ≤ 1 / (8 * σ) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hsq hpos]
        have hb := hC0 (phaseShear τ z + q)
        have hgam := gam_nonneg σ τ hσ hτ q
        calc gam σ τ q * ‖h (phaseShear τ z + q)‖ ≤ gam σ τ q * C0 :=
              mul_le_mul_of_nonneg_left hb hgam
          _ ≤ gam σ τ q * C0 * (Real.exp (1 / (8 * σ) * ‖q.2‖ ^ 2) * c) := by
              have := mul_le_mul_of_nonneg_left hone (mul_nonneg hgam hC0nn)
              linarith
          _ = C0 * (Real.exp (1 / (8 * σ) * ‖q.2‖ ^ 2) * gam σ τ q) * c := by ring)
  have hint2 : ∫ q, C0 * (Real.exp (1 / (8 * σ) * ‖q.2‖ ^ 2) * gam σ τ q) * c ≤
      C0 * (2 : ℝ) ^ (3 / 2 : ℝ) * c := by
    rw [integral_mul_const, integral_const_mul]
    have := mul_le_mul_of_nonneg_left hbound hC0nn
    have hc' := mul_le_mul_of_nonneg_right this hc0
    linarith
  exact key.trans (hint2.trans (le_of_eq (by ring)))

/-- Uniform Gaussian decay: `‖P_τ h z‖ ≤ K exp(-|v|²/(32σ))` with `K` independent of `τ ∈ (0,1]`. -/
theorem phaseAvg_decay_uniform {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {h : Phase → E} {C0 R : ℝ} (hC0nn : 0 ≤ C0)
    (hR0 : 0 ≤ R) (hC0 : ∀ w, ‖h w‖ ≤ C0) (hR : ∀ w : Phase, R < ‖w.2‖ → h w = 0) (z : Phase) :
    ‖phaseAvg (gam σ τ) (phaseShear τ) h z‖ ≤
      C0 * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.exp (1 / (8 * σ) * R ^ 2) *
        Real.exp (-(1 / (32 * σ) * ‖z.2‖ ^ 2)) := by
  have hcpos : 0 < 1 / (32 * σ) := by positivity
  have hμ : 1 / (8 * σ) = 4 * (1 / (32 * σ)) := by
    field_simp
    ring
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  rcases le_total R ‖z.2‖ with hz | hz
  · have h1 := phaseAvg_decay hσ hτ hτ1 hC0nn hC0 hR z hz
    have hexp : Real.exp (-(1 / (8 * σ) * (‖z.2‖ - R) ^ 2)) ≤
        Real.exp (1 / (8 * σ) * R ^ 2) * Real.exp (-(1 / (32 * σ) * ‖z.2‖ ^ 2)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      rw [hμ]
      nlinarith [mul_nonneg hcpos.le (sq_nonneg (3 * ‖z.2‖ - 4 * R)), mul_nonneg hcpos.le (sq_nonneg R)]
    calc _ ≤ C0 * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(1 / (8 * σ) * (‖z.2‖ - R) ^ 2)) := h1
      _ ≤ C0 * (2 : ℝ) ^ (3 / 2 : ℝ) * (Real.exp (1 / (8 * σ) * R ^ 2) *
          Real.exp (-(1 / (32 * σ) * ‖z.2‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hC0nn (by positivity))
      _ = _ := by ring
  · have h0 := phaseAvg_gam_bound hσ hτ hC0 z
    have hA : 1 ≤ Real.exp (1 / (8 * σ) * R ^ 2) * Real.exp (-(1 / (32 * σ) * ‖z.2‖ ^ 2)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have hsq : ‖z.2‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg z.2]
      rw [hμ]
      nlinarith [mul_le_mul_of_nonneg_left hsq hcpos.le, mul_nonneg hcpos.le (sq_nonneg R)]
    have h3 := mul_le_mul h2 hA zero_le_one (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 hC0nn
    calc _ ≤ C0 := h0
      _ = C0 * (1 * 1) := by ring
      _ ≤ C0 * ((2 : ℝ) ^ (3 / 2 : ℝ) * (Real.exp (1 / (8 * σ) * R ^ 2) *
          Real.exp (-(1 / (32 * σ) * ‖z.2‖ ^ 2)))) := h4
      _ = _ := by ring

/-- A function that vanishes on an open set has zero derivative there. -/
theorem fderiv_eq_zero_of_eventually_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {ψ : E → G} {x : E}
    (h : ∀ᶠ y in 𝓝 x, ψ y = 0) : fderiv ℝ ψ x = 0 := by
  have : ψ =ᶠ[𝓝 x] fun _ => (0 : G) := h
  rw [this.fderiv_eq]
  simp

/-- The shear `τ ↦ A_τ` has operator norm at most `2` for `τ ∈ [0, 1]`. -/
theorem phaseShear_norm_le {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : ‖phaseShear τ‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
  rw [phaseShear_apply]
  have h1 : ‖z.1 + τ • z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
    nlinarith [hτ.2, norm_nonneg z.2]
  rw [Prod.norm_def]
  have hz : ‖z‖ = max ‖z.1‖ ‖z.2‖ := Prod.norm_def z
  apply max_le
  · nlinarith [le_max_left ‖z.1‖ ‖z.2‖, le_max_right ‖z.1‖ ‖z.2‖, norm_nonneg z.1, norm_nonneg z.2]
  · nlinarith [le_max_right ‖z.1‖ ‖z.2‖, norm_nonneg z.1, norm_nonneg z.2]

/-- Right composition `M ↦ M ∘ L` from `Phase →L F` to `E →L F` for a linear map `L : E → Phase`. -/
noncomputable def rightCompL {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] Phase) :
    (Phase →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ E Phase F).flip L

theorem rightCompL_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] Phase) (M : Phase →L[ℝ] F) :
    rightCompL L M = M.comp L := by
  simp [rightCompL]

theorem rightCompL_norm_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] Phase) (M : Phase →L[ℝ] F) :
    ‖rightCompL L M‖ ≤ ‖M‖ * ‖L‖ := by
  rw [rightCompL_apply]
  exact ContinuousLinearMap.opNorm_comp_le M L

/-- The averaging operator on CLM-valued functions, applied to a vector. -/
theorem phaseAvg_apply_clm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : Phase → ℝ} (hk : Integrable k) (T : Phase →L[ℝ] Phase) {H : Phase → (E →L[ℝ] ℝ)}
    (hc : Continuous H) {C : ℝ} (hC : ∀ w, ‖H w‖ ≤ C) (z : Phase) (u : E) :
    phaseAvg k T H z u = phaseAvg k T (fun w => H w u) z := by
  unfold phaseAvg
  have hint := integrable_smul_of_bdd hk (h := fun q => H (T z + q))
    (hc.comp (continuous_const.add continuous_id)) (C := C) (fun q => hC _)
  rw [ContinuousLinearMap.integral_apply hint]
  congr 1

/-- Smoothness data for a derivative: for `PhaseSmooth ψ` vanishing for large velocity, the map
`w ↦ Dψ(w) c` is continuous, bounded and vanishes for large velocity. -/
theorem vanish_bundle {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {ψ : Phase → G}
    (hψ : PhaseSmooth ψ) {R : ℝ} (hR : ∀ w : Phase, R < ‖w.2‖ → ψ w = 0) (c : Phase) :
    Continuous (fun w => fderiv ℝ ψ w c) ∧ (∃ C : ℝ, ∀ w, ‖fderiv ℝ ψ w c‖ ≤ C) ∧
      ∀ w : Phase, R < ‖w.2‖ → fderiv ℝ ψ w c = 0 := by
  have hcont : Continuous (fderiv ℝ ψ) := (phaseSmooth_fderiv hψ).1.continuous
  refine ⟨hcont.clm_apply continuous_const, ?_, fun w hw => ?_⟩
  · obtain ⟨C1, hC1⟩ := phaseSmooth_fderiv_bound hψ
    exact ⟨C1 * ‖c‖, fun w => (((fderiv ℝ ψ w).le_opNorm c).trans
      (mul_le_mul_of_nonneg_right (hC1 w) (norm_nonneg _)))⟩
  · have hev : ∀ᶠ y in 𝓝 w, ψ y = 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_snd.norm).mem_nhds hw)
        fun y hy => hR y hy
    rw [fderiv_eq_zero_of_eventually_zero hev]
    simp

/-- The `x`-coefficient map `w ↦ ∂φ(w) ∘ inl` is continuous and bounded. -/
theorem Hx_props {φ : Phase → ℝ} (hφ : PhaseSmooth φ) :
    Continuous (fun w : Phase => rightCompL (ContinuousLinearMap.inl ℝ Pos Pos)
        (fderiv ℝ φ w)) ∧
      ∃ C : ℝ, ∀ w : Phase, ‖rightCompL (ContinuousLinearMap.inl ℝ Pos Pos) (fderiv ℝ φ w)‖ ≤ C := by
  obtain ⟨C1, hC1⟩ := phaseSmooth_fderiv_bound hφ
  refine ⟨(rightCompL (ContinuousLinearMap.inl ℝ Pos Pos)).continuous.comp
      (phaseSmooth_fderiv hφ).1.continuous, ⟨C1 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖, fun w => ?_⟩⟩
  exact (rightCompL_norm_le _ _).trans (mul_le_mul_of_nonneg_right (hC1 w) (norm_nonneg _))

/-- The `v`-coefficient map `w ↦ ∂φ(w) ∘ (T_τ ∘ inr)` is continuous and bounded for `τ ∈ [0,1]`. -/
theorem Hv_props {φ : Phase → ℝ} (hφ : PhaseSmooth φ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Continuous (fun w : Phase => rightCompL
        ((phaseShear τ).comp (ContinuousLinearMap.inr ℝ Pos Pos)) (fderiv ℝ φ w)) ∧
      ∃ C : ℝ, ∀ w : Phase, ‖rightCompL ((phaseShear τ).comp (ContinuousLinearMap.inr ℝ Pos Pos))
        (fderiv ℝ φ w)‖ ≤ C := by
  obtain ⟨C1, hC1⟩ := phaseSmooth_fderiv_bound hφ
  refine ⟨(rightCompL _).continuous.comp (phaseSmooth_fderiv hφ).1.continuous,
    ⟨C1 * (2 * ‖ContinuousLinearMap.inr ℝ Pos Pos‖), fun w => ?_⟩⟩
  refine (rightCompL_norm_le _ _).trans ?_
  have hL : ‖(phaseShear τ).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖ ≤
      2 * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (phaseShear_norm_le hτ) (norm_nonneg _))
  exact mul_le_mul (hC1 w) hL (norm_nonneg _) ((norm_nonneg _).trans (hC1 w))

/-- The `x`-gradient of `P_τ φ` as a continuous linear map, for `τ > 0`. -/
theorem Pfree_fderiv_x_eq {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {φ : Phase → ℝ}
    (hφ : PhaseSmooth φ) (x0 v : Pos) :
    fderiv ℝ (fun w : Pos => Pfree σ τ φ (w, v)) x0 =
      phaseAvg (gam σ τ) (phaseShear τ)
        (fun w => rightCompL (ContinuousLinearMap.inl ℝ Pos Pos) (fderiv ℝ φ w)) (x0, v) := by
  obtain ⟨hc, C, hC⟩ := Hx_props hφ
  ext u
  rw [phaseAvg_apply_clm (gam_integrable_gen hσ hτ) (phaseShear τ) hc hC, Pfree_fderiv_x hσ hτ hφ]
  rfl

/-- The `v`-gradient of `P_τ φ` as a continuous linear map, for `τ ∈ (0, 1]`. -/
theorem Pfree_fderiv_v_eq {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) {φ : Phase → ℝ}
    (hφ : PhaseSmooth φ) (x0 v : Pos) :
    fderiv ℝ (fun w : Pos => Pfree σ τ φ (x0, w)) v =
      phaseAvg (gam σ τ) (phaseShear τ)
        (fun w => rightCompL ((phaseShear τ).comp (ContinuousLinearMap.inr ℝ Pos Pos))
          (fderiv ℝ φ w)) (x0, v) := by
  obtain ⟨hc, C, hC⟩ := Hv_props hφ ⟨hτ.le, hτ1⟩
  ext u
  rw [phaseAvg_apply_clm (gam_integrable_gen hσ hτ) (phaseShear τ) hc hC, Pfree_fderiv_v hσ hτ hφ]
  rfl

/-- The norm of the gradient is the norm of the derivative. -/
theorem norm_gradient_eq (f : Pos → ℝ) (x : Pos) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ :=
  (InnerProductSpace.toDual ℝ Pos).symm.norm_map _

/-- The diagonal second-derivative coefficient `D_c (D_c φ)` as a function of the base point. -/
noncomputable def lapFam (φ : Phase → ℝ) (c : Phase) (w : Phase) : ℝ :=
  fderiv ℝ (fun w' => fderiv ℝ φ w' c) w c

theorem lapFam_eq {φ : Phase → ℝ} (hd : Differentiable ℝ (fderiv ℝ φ)) (c w : Phase) :
    lapFam φ c w = fderiv ℝ (fderiv ℝ φ) w c c :=
  fderiv_clm_const (fderiv ℝ φ) hd w c c

/-- Bounds on `lapFam`: uniform in the base point, quadratic in the direction. -/
theorem lapFam_bound {φ : Phase → ℝ} (hφ : PhaseSmooth φ) :
    ∃ C2 : ℝ, ∀ (c w : Phase), ‖lapFam φ c w‖ ≤ C2 * ‖c‖ * ‖c‖ := by
  obtain ⟨C2, hC2⟩ := phaseSmooth_fderiv_bound (phaseSmooth_fderiv hφ)
  refine ⟨C2, fun c w => ?_⟩
  rw [lapFam_eq ((phaseSmooth_fderiv hφ).1.differentiable (by simp)) c w]
  have h1 : ‖fderiv ℝ (fderiv ℝ φ) w c c‖ ≤ ‖fderiv ℝ (fderiv ℝ φ) w c‖ * ‖c‖ :=
    (fderiv ℝ (fderiv ℝ φ) w c).le_opNorm c
  have h2 : ‖fderiv ℝ (fderiv ℝ φ) w c‖ ≤ ‖fderiv ℝ (fderiv ℝ φ) w‖ * ‖c‖ :=
    (fderiv ℝ (fderiv ℝ φ) w).le_opNorm c
  calc _ ≤ _ := h1
    _ ≤ (‖fderiv ℝ (fderiv ℝ φ) w‖ * ‖c‖) * ‖c‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ ≤ (C2 * ‖c‖) * ‖c‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC2 w) (norm_nonneg _)) (norm_nonneg _)

/-- Pointwise Gaussian bound for a bounded function vanishing for large velocity (no `τ`). -/
theorem decay_zero_pt {σ : ℝ} (hσ : 0 < σ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : Phase → E} {B R : ℝ} (hB0 : 0 ≤ B) (hR0 : 0 ≤ R) (hb : ∀ w, ‖h w‖ ≤ B)
    (hv : ∀ w : Phase, R < ‖w.2‖ → h w = 0) (z : Phase) :
    ‖h z‖ ≤ B * Real.exp (1 / (32 * σ) * R ^ 2) * Real.exp (-(1 / (32 * σ) * ‖z.2‖ ^ 2)) := by
  by_cases hz : R < ‖z.2‖
  · rw [hv z hz, norm_zero]
    positivity
  · push_neg at hz
    have hc : 0 ≤ 1 / (32 * σ) := by positivity
    have hA : 1 ≤ Real.exp (1 / (32 * σ) * R ^ 2) * Real.exp (-(1 / (32 * σ) * ‖z.2‖ ^ 2)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have hsq : ‖z.2‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg z.2]
      nlinarith [mul_le_mul_of_nonneg_left hsq hc]
    calc ‖h z‖ ≤ B := hb z
      _ = B * 1 := by ring
      _ ≤ B * (Real.exp (1 / (32 * σ) * R ^ 2) * Real.exp (-(1 / (32 * σ) * ‖z.2‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hA hB0
      _ = _ := by ring

/-- Sum of `card` terms each bounded by `B` is bounded by `card * B` in absolute value. -/
theorem abs_sum_fin_bound {ι : Type} [Fintype ι] (f : ι → ℝ) (B : ℝ) (h : ∀ i, |f i| ≤ B) :
    |∑ i, f i| ≤ (Fintype.card ι : ℝ) * B := by
  calc |∑ i, f i| ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => h i
    _ = (Fintype.card ι : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The Hessian-type vanishing: `∂φ` vanishes where `φ` vanishes on the open velocity region. -/
theorem fderiv_vanish_of {φ : Phase → ℝ} {R : ℝ} (hR : ∀ w : Phase, R < ‖w.2‖ → φ w = 0) :
    ∀ w : Phase, R < ‖w.2‖ → fderiv ℝ φ w = 0 := by
  intro w hw
  have hev : φ =ᶠ[𝓝 w] (0 : Phase → ℝ) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_snd.norm).mem_nhds hw)
      fun y hy => hR y hy
  exact fderiv_eq_zero_of_eventually_zero (hev.mono fun y hy => hy)

/-- Vanishing of `lapFam` where `φ` vanishes on the velocity region. -/
theorem lapFam_vanish {φ : Phase → ℝ} {R : ℝ} (hR : ∀ w : Phase, R < ‖w.2‖ → φ w = 0)
    (c : Phase) : ∀ w : Phase, R < ‖w.2‖ → lapFam φ c w = 0 := by
  intro w hw
  have hev : ∀ᶠ y in 𝓝 w, fderiv ℝ φ y c = 0 :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_snd.norm).mem_nhds hw)
      fun y hy => by rw [fderiv_vanish_of hR y hy]; simp
  unfold lapFam
  rw [fderiv_eq_zero_of_eventually_zero hev]
  simp

/-- Scaled bound for the coefficient maps when `c` is a shear image of a basis vector. -/
theorem shear_inr_norm_le {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (b : Pos) (hb : ‖b‖ = 1) :
    ‖phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos b)‖ ≤ 2 * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ := by
  calc ‖phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos b)‖
      ≤ ‖phaseShear τ‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos b‖ := (phaseShear τ).le_opNorm _
    _ ≤ 2 * (‖ContinuousLinearMap.inr ℝ Pos Pos‖ * ‖b‖) :=
        mul_le_mul (phaseShear_norm_le hτ) ((ContinuousLinearMap.inr ℝ Pos Pos).le_opNorm _)
          (norm_nonneg _) (by norm_num)
    _ = 2 * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ := by rw [hb, mul_one]

/-- Nonnegative uniform bound for `lapFam`. -/
theorem lapFam_bound' {φ : Phase → ℝ} (hφ : PhaseSmooth φ) :
    ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ (c w : Phase), ‖lapFam φ c w‖ ≤ C2 * ‖c‖ * ‖c‖ := by
  obtain ⟨C2, hC2⟩ := lapFam_bound hφ
  refine ⟨max C2 0, le_max_right _ _, fun c w => (hC2 c w).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    (norm_nonneg _)

/-- The uniform bound on the `v`-coefficient map over `τ ∈ [0, 1]`. -/
theorem Hv_unif {φ : Phase → ℝ} (hφ : PhaseSmooth φ) :
    ∃ C : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ w : Phase,
      ‖rightCompL ((phaseShear τ).comp (ContinuousLinearMap.inr ℝ Pos Pos)) (fderiv ℝ φ w)‖ ≤ C := by
  obtain ⟨C1, hC1⟩ := phaseSmooth_fderiv_bound hφ
  refine ⟨C1 * (2 * ‖ContinuousLinearMap.inr ℝ Pos Pos‖), fun τ hτ w => ?_⟩
  refine (rightCompL_norm_le _ _).trans ?_
  have hL : ‖(phaseShear τ).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖ ≤
      2 * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (phaseShear_norm_le hτ) (norm_nonneg _))
  exact mul_le_mul (hC1 w) hL (norm_nonneg _) ((norm_nonneg _).trans (hC1 w))

/-- The test-function facts used for the decay: a nonnegative radius outside which `φ` vanishes. -/
theorem test_radius {G : Geometry} {φ : Phase → ℝ} (hφ : IsPhaseTest G φ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ w : Phase, R < ‖w.2‖ → φ w = 0 := by
  obtain ⟨R, hR⟩ := hφ.2.2.1
  exact ⟨max R 0, le_max_right _ _, fun w hw => hR w (lt_of_le_of_lt (le_max_left _ _) hw)⟩

/-- The shear is the identity on velocity-direction vectors at `τ = 0`. -/
theorem phaseShear_zero_inr (u : Pos) :
    phaseShear 0 (ContinuousLinearMap.inr ℝ Pos Pos u) = ContinuousLinearMap.inr ℝ Pos Pos u := by
  rw [phaseShear_apply]
  simp

/-- `∂_x [φ(·, v)]` in terms of the right composition with `inl`. -/
theorem zero_fderiv_x {φ : Phase → ℝ} (hφ : PhaseSmooth φ) {σ : ℝ} (z : Phase) :
    fderiv ℝ (fun w : Pos => Pfree σ 0 φ (w, z.2)) z.1 =
      rightCompL (ContinuousLinearMap.inl ℝ Pos Pos) (fderiv ℝ φ z) := by
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  rw [Pfree_zero]
  ext u
  rw [slice_x_fderiv φ hd z.1 z.2 u, rightCompL_apply]
  rfl

/-- `∂_v [φ(x, ·)]` in terms of the right composition with `T_0 ∘ inr = inr`. -/
theorem zero_fderiv_v {φ : Phase → ℝ} (hφ : PhaseSmooth φ) {σ : ℝ} (z : Phase) :
    fderiv ℝ (fun w : Pos => Pfree σ 0 φ (z.1, w)) z.2 =
      rightCompL ((phaseShear 0).comp (ContinuousLinearMap.inr ℝ Pos Pos)) (fderiv ℝ φ z) := by
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  rw [Pfree_zero]
  ext u
  rw [slice_fderiv φ hd z.1 z.2 u, rightCompL_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, phaseShear_zero_inr]

/-- The `v`-Laplacian of `φ` at `τ = 0`. -/
theorem zero_laplacian {φ : Phase → ℝ} (hφ : PhaseSmooth φ) {σ : ℝ} (x0 v0 : Pos) :
    Laplacian.laplacian (fun w : Pos => Pfree σ 0 φ (x0, w)) v0 =
      ∑ i, lapFam φ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)) (x0, v0) := by
  rw [Pfree_zero, laplacian_eq_fderiv_diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hSc : ContDiff ℝ (⊤ : ℕ∞) (fun w : Pos => φ (x0, w)) :=
    hφ.1.comp (contDiff_const.prodMk contDiff_id)
  have hSd : Differentiable ℝ (fderiv ℝ (fun w : Pos => φ (x0, w))) :=
    (hSc.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have hd : Differentiable ℝ (fderiv ℝ φ) := (phaseSmooth_fderiv hφ).1.differentiable (by simp)
  rw [← fderiv_clm_const _ hSd v0 (stdOrthonormalBasis ℝ Pos i) (stdOrthonormalBasis ℝ Pos i),
    slice_second φ hφ.1 x0 v0 (stdOrthonormalBasis ℝ Pos i), lapFam_eq hd]

/-- Decay of `P_τ φ` for `τ ∈ (0, 1]`. -/
theorem pos_value {σ : ℝ} (hσ : 0 < σ) {G : Geometry} {φ : Phase → ℝ} (hφ : IsPhaseTest G φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ z : Phase,
      ‖Pfree σ τ φ z‖ ≤ K * Real.exp (-(1 / (32 * σ) * ‖z.2‖ ^ 2)) := by
  have hφS := phaseSmooth_of_test hφ
  obtain ⟨R, hR0, hR⟩ := test_radius hφ
  obtain ⟨B, hB⟩ := phaseSmooth_bound hφS
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨B * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.exp (1 / (8 * σ) * R ^ 2),
    mul_nonneg (mul_nonneg hB0 (by positivity)) (Real.exp_pos _).le, fun τ hτ z => ?_⟩
  rw [Pfree_eq_phaseAvg hσ hτ.1]
  have := phaseAvg_decay_uniform hσ hτ.1 hτ.2 hB0 hR0 hB hR z
  exact this.trans (le_of_eq (by ring))

/-- Decay of the `x`-gradient of `P_τ φ` for `τ ∈ (0, 1]`. -/
theorem pos_gx {σ : ℝ} (hσ : 0 < σ) {G : Geometry} {φ : Phase → ℝ} (hφ : IsPhaseTest G φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ z : Phase,
      ‖fderiv ℝ (fun w : Pos => Pfree σ τ φ (w, z.2)) z.1‖ ≤ K * Real.exp (-(1 / (32 * σ) * ‖z.2‖ ^ 2)) := by
  have hφS := phaseSmooth_of_test hφ
  obtain ⟨R, hR0, hR⟩ := test_radius hφ
  obtain ⟨B, hB⟩ := (Hx_props hφS).2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hvan : ∀ w : Phase, R < ‖w.2‖ →
      rightCompL (ContinuousLinearMap.inl ℝ Pos Pos) (fderiv ℝ φ w) = 0 := fun w hw => by
    rw [fderiv_vanish_of hR w hw, map_zero]
  refine ⟨B * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.exp (1 / (8 * σ) * R ^ 2),
    mul_nonneg (mul_nonneg hB0 (by positivity)) (Real.exp_pos _).le, fun τ hτ z => ?_⟩
  rw [Pfree_fderiv_x_eq hσ hτ.1 hφS z.1 z.2]
  have := phaseAvg_decay_uniform hσ hτ.1 hτ.2 hB0 hR0 hB hvan z
  exact this.trans (le_of_eq (by ring))

/-- Decay of the `v`-gradient of `P_τ φ` for `τ ∈ (0, 1]`. -/
theorem pos_gv {σ : ℝ} (hσ : 0 < σ) {G : Geometry} {φ : Phase → ℝ} (hφ : IsPhaseTest G φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ z : Phase,
      ‖fderiv ℝ (fun w : Pos => Pfree σ τ φ (z.1, w)) z.2‖ ≤
        K * Real.exp (-(1 / (32 * σ) * ‖z.2‖ ^ 2)) := by
  have hφS := phaseSmooth_of_test hφ
  obtain ⟨R, hR0, hR⟩ := test_radius hφ
  obtain ⟨B, hB⟩ := Hv_unif hφS
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 ⟨zero_le_one, le_rfl⟩ 0)
  have hvan : ∀ w : Phase, R < ‖w.2‖ →
      rightCompL ((phaseShear 1).comp (ContinuousLinearMap.inr ℝ Pos Pos)) (fderiv ℝ φ w) = 0 :=
    fun w hw => by rw [fderiv_vanish_of hR w hw, map_zero]
  refine ⟨B * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.exp (1 / (8 * σ) * R ^ 2),
    mul_nonneg (mul_nonneg hB0 (by positivity)) (Real.exp_pos _).le, fun τ hτ z => ?_⟩
  rw [Pfree_fderiv_v_eq hσ hτ.1 hτ.2 hφS z.1 z.2]
  have hvan' : ∀ w : Phase, R < ‖w.2‖ →
      rightCompL ((phaseShear τ).comp (ContinuousLinearMap.inr ℝ Pos Pos)) (fderiv ℝ φ w) = 0 :=
    fun w hw => by rw [fderiv_vanish_of hR w hw, map_zero]
  have := phaseAvg_decay_uniform hσ hτ.1 hτ.2 hB0 hR0 (fun w => hB τ ⟨hτ.1.le, hτ.2⟩ w) hvan' z
  exact this.trans (le_of_eq (by ring))

/-- The basis vectors of the velocity space have norm one. -/
theorem std_norm_one (i : Fin (Module.finrank ℝ Pos)) : ‖stdOrthonormalBasis ℝ Pos i‖ = 1 :=
  (stdOrthonormalBasis ℝ Pos).orthonormal.1 i

/-- Decay of the `v`-Laplacian of `P_τ φ` for `τ ∈ (0, 1]`. -/
theorem pos_lap {σ : ℝ} (hσ : 0 < σ) {G : Geometry} {φ : Phase → ℝ} (hφ : IsPhaseTest G φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ z : Phase,
      |Laplacian.laplacian (fun w : Pos => Pfree σ τ φ (z.1, w)) z.2| ≤
        K * Real.exp (-(1 / (32 * σ) * ‖z.2‖ ^ 2)) := by
  have hφS := phaseSmooth_of_test hφ
  obtain ⟨R, hR0, hR⟩ := test_radius hφ
  obtain ⟨C2, hC20, hC2⟩ := lapFam_bound' hφS
  set M : ℝ := 2 * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hCM : 0 ≤ C2 * M * M := mul_nonneg (mul_nonneg hC20 hM0) hM0
  refine ⟨(Fintype.card (Fin (Module.finrank ℝ Pos)) : ℝ) *
      (C2 * M * M * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.exp (1 / (8 * σ) * R ^ 2)),
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg hCM (by positivity)) (Real.exp_pos _).le), fun τ hτ z => ?_⟩
  rw [Pfree_laplacian_v hσ hτ.1 hφS z.1 z.2]
  calc |∑ i, phaseAvg (gam σ τ) (phaseShear τ)
        (fun w => fderiv ℝ (fun w' => fderiv ℝ φ w' (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos
          (stdOrthonormalBasis ℝ Pos i)))) w
          (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))))
        (z.1, z.2)|
      ≤ (Fintype.card (Fin (Module.finrank ℝ Pos)) : ℝ) *
          ((C2 * M * M * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.exp (1 / (8 * σ) * R ^ 2)) *
            Real.exp (-(1 / (32 * σ) * ‖z.2‖ ^ 2))) := by
        refine abs_sum_fin_bound _ _ fun i => ?_
        rw [← Real.norm_eq_abs]
        have hc := shear_inr_norm_le ⟨hτ.1.le, hτ.2⟩ (stdOrthonormalBasis ℝ Pos i) (std_norm_one i)
        have hb : ∀ w : Phase, ‖lapFam φ (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos
            (stdOrthonormalBasis ℝ Pos i))) w‖ ≤ C2 * M * M := fun w => by
          have h1 := hC2 (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos
            (stdOrthonormalBasis ℝ Pos i))) w
          refine h1.trans ?_
          gcongr
        have := phaseAvg_decay_uniform hσ hτ.1 hτ.2 hCM hR0 hb
          (fun w => lapFam_vanish hR _ w) z
        exact this.trans (le_of_eq (by ring))
    _ = _ := by ring

/-- Decay of `φ` (the value at `τ = 0`). -/
theorem zero_value {σ : ℝ} (hσ : 0 < σ) {G : Geometry} {φ : Phase → ℝ} (hφ : IsPhaseTest G φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Phase, ‖Pfree σ 0 φ z‖ ≤ K * Real.exp (-(1 / (32 * σ) * ‖z.2‖ ^ 2)) := by
  have hφS := phaseSmooth_of_test hφ
  obtain ⟨R, hR0, hR⟩ := test_radius hφ
  obtain ⟨B, hB⟩ := phaseSmooth_bound hφS
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨B * Real.exp (1 / (32 * σ) * R ^ 2), mul_nonneg hB0 (Real.exp_pos _).le, fun z => ?_⟩
  rw [Pfree_zero]
  exact decay_zero_pt hσ hB0 hR0 hB hR z

/-- Decay of the `x`-gradient of `P_0 φ = φ`. -/
theorem zero_gx {σ : ℝ} (hσ : 0 < σ) {G : Geometry} {φ : Phase → ℝ} (hφ : IsPhaseTest G φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Phase,
      ‖fderiv ℝ (fun w : Pos => Pfree σ 0 φ (w, z.2)) z.1‖ ≤
        K * Real.exp (-(1 / (32 * σ) * ‖z.2‖ ^ 2)) := by
  have hφS := phaseSmooth_of_test hφ
  obtain ⟨R, hR0, hR⟩ := test_radius hφ
  obtain ⟨B, hB⟩ := (Hx_props hφS).2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hvan : ∀ w : Phase, R < ‖w.2‖ →
      rightCompL (ContinuousLinearMap.inl ℝ Pos Pos) (fderiv ℝ φ w) = 0 := fun w hw => by
    rw [fderiv_vanish_of hR w hw, map_zero]
  refine ⟨B * Real.exp (1 / (32 * σ) * R ^ 2), mul_nonneg hB0 (Real.exp_pos _).le, fun z => ?_⟩
  rw [zero_fderiv_x hφS z]
  exact decay_zero_pt hσ hB0 hR0 hB hvan z

/-- Decay of the `v`-gradient of `P_0 φ = φ`. -/
theorem zero_gv {σ : ℝ} (hσ : 0 < σ) {G : Geometry} {φ : Phase → ℝ} (hφ : IsPhaseTest G φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Phase,
      ‖fderiv ℝ (fun w : Pos => Pfree σ 0 φ (z.1, w)) z.2‖ ≤
        K * Real.exp (-(1 / (32 * σ) * ‖z.2‖ ^ 2)) := by
  have hφS := phaseSmooth_of_test hφ
  obtain ⟨R, hR0, hR⟩ := test_radius hφ
  obtain ⟨B, hB⟩ := Hv_unif hφS
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩ 0)
  have hvan : ∀ w : Phase, R < ‖w.2‖ →
      rightCompL ((phaseShear 0).comp (ContinuousLinearMap.inr ℝ Pos Pos)) (fderiv ℝ φ w) = 0 :=
    fun w hw => by rw [fderiv_vanish_of hR w hw, map_zero]
  refine ⟨B * Real.exp (1 / (32 * σ) * R ^ 2), mul_nonneg hB0 (Real.exp_pos _).le, fun z => ?_⟩
  rw [zero_fderiv_v hφS z]
  exact decay_zero_pt hσ hB0 hR0 (fun w => hB 0 ⟨le_rfl, zero_le_one⟩ w) hvan z

/-- Decay of the `v`-Laplacian of `P_0 φ = φ`. -/
theorem zero_lap {σ : ℝ} (hσ : 0 < σ) {G : Geometry} {φ : Phase → ℝ} (hφ : IsPhaseTest G φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Phase,
      |Laplacian.laplacian (fun w : Pos => Pfree σ 0 φ (z.1, w)) z.2| ≤
        K * Real.exp (-(1 / (32 * σ) * ‖z.2‖ ^ 2)) := by
  have hφS := phaseSmooth_of_test hφ
  obtain ⟨R, hR0, hR⟩ := test_radius hφ
  obtain ⟨C2, hC20, hC2⟩ := lapFam_bound' hφS
  set M : ℝ := ‖ContinuousLinearMap.inr ℝ Pos Pos‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  have hCM : 0 ≤ C2 * M * M := mul_nonneg (mul_nonneg hC20 hM0) hM0
  refine ⟨(Fintype.card (Fin (Module.finrank ℝ Pos)) : ℝ) *
      (C2 * M * M * Real.exp (1 / (32 * σ) * R ^ 2)),
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCM (Real.exp_pos _).le), fun z => ?_⟩
  rw [zero_laplacian hφS z.1 z.2]
  calc |∑ i, lapFam φ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)) (z.1, z.2)|
      ≤ (Fintype.card (Fin (Module.finrank ℝ Pos)) : ℝ) *
          ((C2 * M * M * Real.exp (1 / (32 * σ) * R ^ 2)) *
            Real.exp (-(1 / (32 * σ) * ‖z.2‖ ^ 2))) := by
        refine abs_sum_fin_bound _ _ fun i => ?_
        rw [← Real.norm_eq_abs]
        have hb : ∀ w : Phase, ‖lapFam φ (ContinuousLinearMap.inr ℝ Pos Pos
            (stdOrthonormalBasis ℝ Pos i)) w‖ ≤ C2 * M * M := fun w => by
          have h1 := hC2 (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)) w
          have hb1 : ‖ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)‖ ≤ M := by
            refine ((ContinuousLinearMap.inr ℝ Pos Pos).le_opNorm _).trans ?_
            rw [std_norm_one i, mul_one]
          exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hb1 hC20) hb1 (norm_nonneg _)
            (mul_nonneg hC20 hM0))
        exact decay_zero_pt hσ hCM hR0 hb (fun w hw => lapFam_vanish hR _ w hw) (z.1, z.2) |>.trans
          (le_of_eq (by ring))
    _ = _ := by ring

/-- Conjunct (3) of `Pfree_backward_full`: the uniform Gaussian bound on the value, both
gradients and the `v`-Laplacian, for all `τ ∈ [0, 1]`. -/
theorem pfree_gauss_bound (I : Interaction) {φ : Phase → ℝ} (hφ : IsPhaseTest I.geom φ) :
    ∃ C c : ℝ, 0 < c ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : Phase,
      |Pfree I.σ τ φ z| + ‖gradient (fun x => Pfree I.σ τ φ (x, z.2)) z.1‖
        + ‖gradient (fun v => Pfree I.σ τ φ (z.1, v)) z.2‖
        + |Laplacian.laplacian (fun v => Pfree I.σ τ φ (z.1, v)) z.2|
        ≤ C * Real.exp (-c * ‖z.2‖ ^ 2) := by
  have hσ : 0 < I.σ := I.σ_pos
  obtain ⟨K1, hK1, h1⟩ := pos_value hσ hφ
  obtain ⟨K2, hK2, h2⟩ := pos_gx hσ hφ
  obtain ⟨K3, hK3, h3⟩ := pos_gv hσ hφ
  obtain ⟨K4, hK4, h4⟩ := pos_lap hσ hφ
  obtain ⟨L1, hL1, g1⟩ := zero_value hσ hφ
  obtain ⟨L2, hL2, g2⟩ := zero_gx hσ hφ
  obtain ⟨L3, hL3, g3⟩ := zero_gv hσ hφ
  obtain ⟨L4, hL4, g4⟩ := zero_lap hσ hφ
  refine ⟨K1 + K2 + K3 + K4 + L1 + L2 + L3 + L4, 1 / (32 * I.σ), by positivity, fun τ hτ z => ?_⟩
  simp only [norm_gradient_eq]
  have hE : Real.exp (-(1 / (32 * I.σ)) * ‖z.2‖ ^ 2) =
      Real.exp (-(1 / (32 * I.σ) * ‖z.2‖ ^ 2)) := by congr 1; ring
  rw [hE]
  have hE0 : 0 ≤ Real.exp (-(1 / (32 * I.σ) * ‖z.2‖ ^ 2)) := (Real.exp_pos _).le
  rcases hτ.1.eq_or_lt with h0 | hpos
  · subst h0
    have b1 : |Pfree I.σ 0 φ z| ≤ L1 * Real.exp (-(1 / (32 * I.σ) * ‖z.2‖ ^ 2)) := by
      rw [← Real.norm_eq_abs]; exact g1 z
    have b2 : ‖fderiv ℝ (fun w : Pos => Pfree I.σ 0 φ (w, z.2)) z.1‖ ≤
        L2 * Real.exp (-(1 / (32 * I.σ) * ‖z.2‖ ^ 2)) := g2 z
    have b3 : ‖fderiv ℝ (fun w : Pos => Pfree I.σ 0 φ (z.1, w)) z.2‖ ≤
        L3 * Real.exp (-(1 / (32 * I.σ) * ‖z.2‖ ^ 2)) := g3 z
    have b4 : |Laplacian.laplacian (fun w : Pos => Pfree I.σ 0 φ (z.1, w)) z.2| ≤
        L4 * Real.exp (-(1 / (32 * I.σ) * ‖z.2‖ ^ 2)) := g4 z
    have k1 : 0 ≤ (K1 + K2 + K3 + K4) * Real.exp (-(1 / (32 * I.σ) * ‖z.2‖ ^ 2)) :=
      mul_nonneg (by linarith) hE0
    have k2 : 0 ≤ L1 * Real.exp (-(1 / (32 * I.σ) * ‖z.2‖ ^ 2)) := mul_nonneg hL1 hE0
    nlinarith
  · have b1 : |Pfree I.σ τ φ z| ≤ K1 * Real.exp (-(1 / (32 * I.σ) * ‖z.2‖ ^ 2)) := by
      rw [← Real.norm_eq_abs]; exact h1 τ ⟨hpos, hτ.2⟩ z
    have b2 : ‖fderiv ℝ (fun w : Pos => Pfree I.σ τ φ (w, z.2)) z.1‖ ≤
        K2 * Real.exp (-(1 / (32 * I.σ) * ‖z.2‖ ^ 2)) := h2 τ ⟨hpos, hτ.2⟩ z
    have b3 : ‖fderiv ℝ (fun w : Pos => Pfree I.σ τ φ (z.1, w)) z.2‖ ≤
        K3 * Real.exp (-(1 / (32 * I.σ) * ‖z.2‖ ^ 2)) := h3 τ ⟨hpos, hτ.2⟩ z
    have b4 : |Laplacian.laplacian (fun w : Pos => Pfree I.σ τ φ (z.1, w)) z.2| ≤
        K4 * Real.exp (-(1 / (32 * I.σ) * ‖z.2‖ ^ 2)) := h4 τ ⟨hpos, hτ.2⟩ z
    have k1 : 0 ≤ (L1 + L2 + L3 + L4) * Real.exp (-(1 / (32 * I.σ) * ‖z.2‖ ^ 2)) :=
      mul_nonneg (by linarith) hE0
    have k2 : 0 ≤ K1 * Real.exp (-(1 / (32 * I.σ) * ‖z.2‖ ^ 2)) := mul_nonneg hK1 hE0
    nlinarith


/-- The norm square of the vector `c₁ u + c₂ b` in the kernel gradient. -/
theorem wv_norm_sq_expand {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (a b : Pos) :
    ‖(3 / (σ * s ^ 2)) • (a - (s / 2) • b) + (1 / (2 * σ * s)) • b‖ ^ 2 =
      9 / (σ ^ 2 * s ^ 4) * ‖a - (s / 2) • b‖ ^ 2 + 3 / (σ ^ 2 * s ^ 3) * inner ℝ (a - (s / 2) • b) b
        + 1 / (4 * σ ^ 2 * s ^ 2) * ‖b‖ ^ 2 := by
  have hσ' : σ ≠ 0 := hσ.ne'
  have hs' : s ≠ 0 := hs.ne'
  rw [norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right]
  field_simp
  ring

/-- Pointwise τ-derivative of the kernel `Γ_τ(a,b)`. -/
theorem gam_deriv_tau {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (a b : Pos) :
    HasDerivAt (fun s => gam σ s (a, b))
      (σ * gam σ τ (a, b) * (‖(3 / (σ * τ ^ 2)) • (a - (τ / 2) • b) + (1 / (2 * σ * τ)) • b‖ ^ 2
        - 6 / (σ * τ))) τ := by
  have hτ' : τ ≠ 0 := hτ.ne'
  have hσ' : σ ≠ 0 := hσ.ne'
  have hu : HasDerivAt (fun s : ℝ => a - (s / 2) • b) (-((1 / 2 : ℝ) • b)) τ := by
    have h := (((hasDerivAt_id τ).div_const 2).smul_const b).const_sub a
    convert h using 1 <;> simp
  have hN := hu.norm_sq
  have hXA : HasDerivAt (fun s : ℝ => 2 * Real.pi * (σ * s ^ 3 / 6))
      (2 * Real.pi * (σ * (3 * τ ^ 2) / 6)) τ := by
    have h := (((hasDerivAt_pow 3 τ).const_mul σ).div_const 6).const_mul (2 * Real.pi)
    convert h using 1 <;> simp
  have hXB : HasDerivAt (fun s : ℝ => 4 * Real.pi * σ * s) (4 * Real.pi * σ) τ := by
    have h := ((hasDerivAt_id τ).const_mul (4 * Real.pi * σ))
    convert h using 1 <;> simp
  have hXApos : 0 < 2 * Real.pi * (σ * τ ^ 3 / 6) := by positivity
  have hXBpos : 0 < 4 * Real.pi * σ * τ := by positivity
  have hD : HasDerivAt (fun s : ℝ => σ * s ^ 3) (σ * (3 * τ ^ 2)) τ := by
    have h := (hasDerivAt_pow 3 τ).const_mul σ
    convert h using 1 <;> simp
  have hDne : σ * τ ^ 3 ≠ 0 := by positivity
  have hFA := ((hN.const_mul 3).div hD hDne).neg
  have hD4 : HasDerivAt (fun s : ℝ => 4 * σ * s) (4 * σ) τ := by
    have h := ((hasDerivAt_id τ).const_mul (4 * σ))
    convert h using 1 <;> simp
  have hD4ne : 4 * σ * τ ≠ 0 := by positivity
  have hFB := (((hasDerivAt_const τ (‖b‖ ^ 2)).div hD4 hD4ne)).neg
  have hPA := hXA.rpow_const (p := -(3 : ℝ) / 2) (Or.inl hXApos.ne')
  have hPB := hXB.rpow_const (p := -(3 : ℝ) / 2) (Or.inl hXBpos.ne')
  have H := ((hPA.mul hFA.exp).mul (hPB.mul hFB.exp))
  have hfun : (fun s => gam σ s (a, b)) = fun s : ℝ =>
      (2 * Real.pi * (σ * s ^ 3 / 6)) ^ (-(3 : ℝ) / 2) *
          Real.exp (-(3 * ‖a - (s / 2) • b‖ ^ 2 / (σ * s ^ 3))) *
        ((4 * Real.pi * σ * s) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖b‖ ^ 2 / (4 * σ * s)))) := rfl
  rw [hfun]
  convert H using 1
  simp only [Pi.mul_apply, Pi.div_apply, Pi.neg_apply, Real.rpow_sub_one hXApos.ne',
    Real.rpow_sub_one hXBpos.ne', inner_neg_right, real_inner_smul_right]
  rw [wv_norm_sq_expand hσ hτ a b]
  unfold gam
  field_simp
  ring

/-- Exponent inequality: positive-definite bound uniform for `s ∈ [s1, s2]`. -/
theorem gam_exp_key {σ s1 s2 s : ℝ} (hσ : 0 < σ) (hs1 : 0 < s1) (hs12 : s1 ≤ s2)
    (hs : s ∈ Icc s1 s2) (a b : Pos) :
    -(3 * ‖a - (s / 2) • b‖ ^ 2 / (σ * s ^ 3)) - ‖b‖ ^ 2 / (4 * σ * s) ≤
      -(3 / (11 * σ * s2 ^ 3)) * ‖a‖ ^ 2 - (7 / (40 * σ * s2)) * ‖b‖ ^ 2 := by
  have hs0 : 0 < s := lt_of_lt_of_le hs1 hs.1
  have hs2 : 0 < s2 := lt_of_lt_of_le hs1 hs12
  have hsS : s ≤ s2 := hs.2
  have hsl : s1 ≤ s := hs.1
  set X := ‖a - (s / 2) • b‖ with hX
  set Y := (s / 2) * ‖b‖ with hY
  have hnaY : ‖a‖ ≤ X + Y := by
    have h1 : a = (a - (s / 2) • b) + (s / 2) • b := by abel
    calc ‖a‖ = ‖(a - (s / 2) • b) + (s / 2) • b‖ := by rw [← h1]
      _ ≤ ‖a - (s / 2) • b‖ + ‖(s / 2) • b‖ := norm_add_le _ _
      _ = X + Y := by
        rw [hX, hY, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ s / 2)]
  have hYpos : 0 ≤ Y := by rw [hY]; positivity
  have hXpos : 0 ≤ X := norm_nonneg _
  have hNa : ‖a‖ ^ 2 ≤ (X + Y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnaY 2
  -- Young: (X+Y)^2 ≤ 11 X^2 + 1.1 Y^2
  have hYoung : ‖a‖ ^ 2 ≤ 11 * X ^ 2 + (11 / 10) * Y ^ 2 := by
    nlinarith [sq_nonneg (10 * X - Y)]
  have hY2 : Y ^ 2 = (s / 2) ^ 2 * ‖b‖ ^ 2 := by rw [hY]; ring
  rw [hY2] at hYoung
  set Na := ‖a‖ ^ 2 with hNa'
  set Nb := ‖b‖ ^ 2 with hNb'
  set Nu := X ^ 2 with hNu'
  have hNa0 : 0 ≤ Na := by positivity
  have hNb0 : 0 ≤ Nb := by positivity
  set α := 1 / (σ * s ^ 3) with hα
  set β := 1 / (σ * s) with hβ
  have hαs : α * s ^ 2 = β := by rw [hα, hβ]; field_simp
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hαS : 1 / (σ * s2 ^ 3) ≤ α := by
    rw [hα]; apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hsS 3) hσ.le
  have hβS : 1 / (σ * s2) ≤ β := by
    rw [hβ]; apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left hsS hσ.le
  have e1 : -(3 * Nu / (σ * s ^ 3)) = -(3 * α * Nu) := by rw [hα]; ring
  have e2 : ‖b‖ ^ 2 / (4 * σ * s) = (1 / 4) * β * Nb := by rw [hβ, hNb']; field_simp
  have e3 : 3 / (11 * σ * s2 ^ 3) = (3 / 11) * (1 / (σ * s2 ^ 3)) := by field_simp
  have e4 : 7 / (40 * σ * s2) = (7 / 40) * (1 / (σ * s2)) := by field_simp
  rw [e1, e2, e3, e4]
  have hu : 11 * Nu ≥ Na - (11 / 10) * ((s / 2) ^ 2 * Nb) := by nlinarith
  have hkey : -(3 * α * Nu) ≤ -(3 / 11) * α * Na + (3 / 40) * β * Nb := by
    have h := mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 3 * α / 11)
    have hαs2 : α * (s / 2) ^ 2 = β / 4 := by nlinarith [hαs]
    nlinarith [hαs2]
  have hβNb : 0 ≤ β * Nb := mul_nonneg hβ0 hNb0
  have hαNa : 0 ≤ α * Na := mul_nonneg hα0 hNa0
  nlinarith [mul_le_mul_of_nonneg_right hαS hNa0, mul_le_mul_of_nonneg_right hβS hNb0]

/-- Uniform Gaussian domination of the kernel for `s ∈ [s1, s2]`. -/
theorem gam_unif_dom {σ s1 s2 : ℝ} (hσ : 0 < σ) (hs1 : 0 < s1) (hs12 : s1 ≤ s2) :
    ∃ K lam : ℝ, 0 < lam ∧ 0 ≤ K ∧ ∀ s ∈ Icc s1 s2, ∀ a b : Pos,
      gam σ s (a, b) ≤ K * Real.exp (-lam * (‖a‖ ^ 2 + ‖b‖ ^ 2)) := by
  have hs2 : 0 < s2 := lt_of_lt_of_le hs1 hs12
  have hlamA : 0 < 3 / (11 * σ * s2 ^ 3) := by positivity
  have hlamB : 0 < 7 / (40 * σ * s2) := by positivity
  set lam := min (3 / (11 * σ * s2 ^ 3)) (7 / (40 * σ * s2)) with hlam
  have hlam0 : 0 < lam := lt_min hlamA hlamB
  have hlA : lam ≤ 3 / (11 * σ * s2 ^ 3) := min_le_left _ _
  have hlB : lam ≤ 7 / (40 * σ * s2) := min_le_right _ _
  have hXA1 : 0 < 2 * Real.pi * (σ * s1 ^ 3 / 6) := by positivity
  have hXB1 : 0 < 4 * Real.pi * σ * s1 := by positivity
  refine ⟨(2 * Real.pi * (σ * s1 ^ 3 / 6)) ^ (-(3 : ℝ) / 2) *
      (4 * Real.pi * σ * s1) ^ (-(3 : ℝ) / 2), lam, hlam0, by positivity, fun s hs a b => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le hs1 hs.1
  have hXA0 : 0 < 2 * Real.pi * (σ * s ^ 3 / 6) := by positivity
  have hXB0 : 0 < 4 * Real.pi * σ * s := by positivity
  have hleA : 2 * Real.pi * (σ * s1 ^ 3 / 6) ≤ 2 * Real.pi * (σ * s ^ 3 / 6) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h3 : s1 ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hs1.le hs.1 3
    have := mul_le_mul_of_nonneg_left h3 hσ.le
    linarith
  have hleB : 4 * Real.pi * σ * s1 ≤ 4 * Real.pi * σ * s := by
    apply mul_le_mul_of_nonneg_left hs.1 (by positivity)
  have hXA : (2 * Real.pi * (σ * s ^ 3 / 6)) ^ (-(3 : ℝ) / 2) ≤
      (2 * Real.pi * (σ * s1 ^ 3 / 6)) ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hXA1 hleA (by norm_num)
  have hXB : (4 * Real.pi * σ * s) ^ (-(3 : ℝ) / 2) ≤
      (4 * Real.pi * σ * s1) ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hXB1 hleB (by norm_num)
  have hXA' : 0 ≤ (2 * Real.pi * (σ * s ^ 3 / 6)) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg hXA0.le _
  have hXB' : 0 ≤ (4 * Real.pi * σ * s) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg hXB0.le _
  have hCA0 : 0 ≤ (2 * Real.pi * (σ * s1 ^ 3 / 6)) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg hXA1.le _
  have hCB0 : 0 ≤ (4 * Real.pi * σ * s1) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg hXB1.le _
  have hNa0 : 0 ≤ ‖a‖ ^ 2 := by positivity
  have hNb0 : 0 ≤ ‖b‖ ^ 2 := by positivity
  have hexp : Real.exp (-(3 * ‖a - (s / 2) • b‖ ^ 2 / (σ * s ^ 3))) *
      Real.exp (-(‖b‖ ^ 2 / (4 * σ * s))) ≤ Real.exp (-lam * (‖a‖ ^ 2 + ‖b‖ ^ 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hk := gam_exp_key hσ hs1 hs12 hs a b
    nlinarith [mul_le_mul_of_nonneg_right hlA hNa0, mul_le_mul_of_nonneg_right hlB hNb0]
  have hE0 : 0 ≤ Real.exp (-(3 * ‖a - (s / 2) • b‖ ^ 2 / (σ * s ^ 3))) *
      Real.exp (-(‖b‖ ^ 2 / (4 * σ * s))) := by positivity
  have hK0 : 0 ≤ (2 * Real.pi * (σ * s1 ^ 3 / 6)) ^ (-(3 : ℝ) / 2) *
      (4 * Real.pi * σ * s1) ^ (-(3 : ℝ) / 2) := mul_nonneg hCA0 hCB0
  calc gam σ s (a, b)
      = ((2 * Real.pi * (σ * s ^ 3 / 6)) ^ (-(3 : ℝ) / 2) *
          (4 * Real.pi * σ * s) ^ (-(3 : ℝ) / 2)) *
        (Real.exp (-(3 * ‖a - (s / 2) • b‖ ^ 2 / (σ * s ^ 3))) *
          Real.exp (-(‖b‖ ^ 2 / (4 * σ * s)))) := by unfold gam; ring
    _ ≤ ((2 * Real.pi * (σ * s1 ^ 3 / 6)) ^ (-(3 : ℝ) / 2) *
          (4 * Real.pi * σ * s1) ^ (-(3 : ℝ) / 2)) * Real.exp (-lam * (‖a‖ ^ 2 + ‖b‖ ^ 2)) :=
        mul_le_mul (mul_le_mul hXA hXB hXB' hCA0) hexp hE0 hK0


/-- Directional derivative of the kernel at `(a, b)` along `(ξ, η)`. -/
theorem gam_hasDerivAt_dir {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (a b ξ η : Pos) :
    HasDerivAt (fun t : ℝ => gam σ τ (a + t • ξ, b + t • η))
      (gam σ τ (a, b) * (-(6 / (σ * τ ^ 3)) * inner ℝ (a - (τ / 2) • b) (ξ - (τ / 2) • η)
        - (1 / (2 * σ * τ)) * inner ℝ b η)) 0 := by
  set Kc : ℝ := (2 * Real.pi * (σ * τ ^ 3 / 6)) ^ (-(3 : ℝ) / 2) *
    (4 * Real.pi * σ * τ) ^ (-(3 : ℝ) / 2) with hKc
  set G : ℝ → ℝ := fun t => -(3 * ‖(a + t • ξ) - (τ / 2) • (b + t • η)‖ ^ 2 / (σ * τ ^ 3))
    + -(‖b + t • η‖ ^ 2 / (4 * σ * τ)) with hG
  have hfun : (fun t : ℝ => gam σ τ (a + t • ξ, b + t • η)) = fun t => Kc * Real.exp (G t) := by
    funext t
    unfold gam
    simp only [hKc, hG]
    rw [Real.exp_add]
    ring
  have hU : HasDerivAt (fun t : ℝ => (a + t • ξ) - (τ / 2) • (b + t • η))
      (ξ - (τ / 2) • η) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => a + t • ξ) ξ 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add a
      convert h using 1 <;> simp
    have h2 : HasDerivAt (fun t : ℝ => b + t • η) η 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add b
      convert h using 1 <;> simp
    have h3 := h1.sub (h2.const_smul (τ / 2))
    convert h3 using 1
  have hB : HasDerivAt (fun t : ℝ => b + t • η) η 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add b
    convert h using 1 <;> simp
  have hNU := hU.norm_sq
  have hNB := hB.norm_sq
  have hGd : HasDerivAt G
      (-(3 / (σ * τ ^ 3)) * (2 * inner ℝ ((a + (0:ℝ) • ξ) - (τ / 2) • (b + (0:ℝ) • η))
          (ξ - (τ / 2) • η))
        - (1 / (4 * σ * τ)) * (2 * inner ℝ (b + (0:ℝ) • η) η)) 0 := by
    have hA := (hNU.const_mul 3).div_const (σ * τ ^ 3) |>.neg
    have hBB := (hNB.div_const (4 * σ * τ)).neg
    have := hA.add hBB
    convert this using 1
    ring
  have h0 : gam σ τ (a, b) = Kc * Real.exp (G 0) := by
    have := congrFun hfun 0
    simpa using this
  have hfin := (hGd.exp).const_mul Kc
  rw [hfun, h0]
  convert hfin using 1
  simp only [zero_smul, add_zero]
  ring


theorem gam_differentiable (σ τ : ℝ) : Differentiable ℝ (gam σ τ) := by
  unfold gam
  have h1 : Differentiable ℝ (fun q : Phase => ‖q.1 - (τ / 2) • q.2‖ ^ 2) :=
    ((differentiable_fst.sub (differentiable_snd.const_smul (τ / 2))).norm_sq ℝ)
  have h2 : Differentiable ℝ (fun q : Phase => ‖q.2‖ ^ 2) := differentiable_snd.norm_sq ℝ
  have e1 : Differentiable ℝ (fun q : Phase =>
      Real.exp (-(3 * ‖q.1 - (τ / 2) • q.2‖ ^ 2 / (σ * τ ^ 3)))) := by
    simp only [div_eq_mul_inv]
    exact (((h1.const_mul 3).mul_const _).neg).exp
  have e2 : Differentiable ℝ (fun q : Phase => Real.exp (-(‖q.2‖ ^ 2 / (4 * σ * τ)))) := by
    simp only [div_eq_mul_inv]
    exact ((h2.mul_const _).neg).exp
  exact ((differentiable_const _).mul e1).mul ((differentiable_const _).mul e2)

/-- Directional derivative of the kernel along `phaseShear τ (inr b)`, i.e. `(τ b, b)`. -/
theorem gam_fderiv_dir {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (q : Phase) (b : Pos) :
    fderiv ℝ (gam σ τ) q (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos b)) =
      -(gam σ τ q) * inner ℝ (Wv σ τ q.1 q.2) b := by
  set D : Phase := phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos b) with hD
  have hDv : D = (τ • b, b) := by
    rw [hD, phaseShear_apply]; simp
  have hd := (gam_differentiable σ τ q).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => q + t • D) D 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add q
    convert h using 1 <;> simp
  have hd' : HasFDerivAt (gam σ τ) (fderiv ℝ (gam σ τ) q) ((fun t : ℝ => q + t • D) 0) := by
    simpa using hd
  have hcomp := hd'.comp_hasDerivAt (0 : ℝ) hline
  have hfun : (fun t : ℝ => q + t • D) = fun t : ℝ => (q.1 + t • (τ • b), q.2 + t • b) := by
    funext t
    rw [hDv]
    ext <;> simp
  have hdir := gam_hasDerivAt_dir hσ hτ q.1 q.2 (τ • b) b
  have hcomp' : HasDerivAt (fun t : ℝ => gam σ τ (q.1 + t • (τ • b), q.2 + t • b))
      (fderiv ℝ (gam σ τ) q D) 0 := by
    convert hcomp using 1
    funext t
    simp only [Function.comp]
    rw [hDv]
    congr 1
  have hu := hcomp'.unique hdir
  have hsub : τ • b - (τ / 2) • b = (τ / 2) • b := by
    rw [← sub_smul]; congr 1; ring
  rw [hu, hsub]
  simp only [Prod.mk.eta, Wv, real_inner_smul_right, inner_add_left, real_inner_smul_left]
  field_simp
  ring

/-- Elementary bound `(1 + t) ≤ (1 + 2/c) e^{ct/2}` for `t ≥ 0`. -/
theorem one_add_le_exp_mul {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    1 + t ≤ (1 + 2 / c) * Real.exp (c / 2 * t) := by
  have h1 : c / 2 * t + 1 ≤ Real.exp (c / 2 * t) := by
    have := Real.add_one_le_exp (c / 2 * t)
    linarith
  have h2 : t ≤ 2 / c * Real.exp (c / 2 * t) := by
    have e : t = 2 / c * (c / 2 * t) := by field_simp
    have h5 : c / 2 * t ≤ Real.exp (c / 2 * t) := by linarith
    calc t = 2 / c * (c / 2 * t) := e
      _ ≤ 2 / c * Real.exp (c / 2 * t) := mul_le_mul_of_nonneg_left h5 (by positivity)
  have h3 : 1 ≤ Real.exp (c / 2 * t) := Real.one_le_exp (by positivity)
  have h4 : 0 ≤ 2 / c := by positivity
  nlinarith [mul_nonneg h4 (Real.exp_pos (c / 2 * t)).le]

/-- Integrability of `(1 + E) e^{-cE}` on the phase space, with `E = ‖a‖² + ‖b‖²`. -/
theorem integrable_one_add_gauss {c : ℝ} (hc : 0 < c) :
    Integrable (fun w : Phase => (1 + (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) *
      Real.exp (-c * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2))) := by
  have hg := gauss_phase_integrable (lam := c / 2) (by positivity)
  have hbound := hg.const_mul (1 + 2 / c)
  refine hbound.mono' ?_ ?_
  · exact (by fun_prop : Continuous fun w : Phase =>
      (1 + (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) * Real.exp (-c * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2))).aestronglyMeasurable
  · refine Eventually.of_forall fun w => ?_
    have ht0 : 0 ≤ ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by positivity
    have hup := one_add_le_exp_mul (c := c) hc ht0
    have hpos : 0 ≤ (1 + (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) *
        Real.exp (-c * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    calc (1 + (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) * Real.exp (-c * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2))
        ≤ ((1 + 2 / c) * Real.exp (c / 2 * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2))) *
            Real.exp (-c * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hup (Real.exp_pos _).le
      _ = (1 + 2 / c) * Real.exp (-(c / 2) * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ = (1 + 2 / c) * Real.exp (-(c / 2) * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) := rfl


/-- The kernel times a function of linear growth is integrable. -/
theorem gam_mul_integrable {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {g : Phase → ℝ} (hg : Continuous g)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ q : Phase, |g q| ≤ C * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) :
    Integrable (fun q : Phase => gam σ τ q * g q) := by
  obtain ⟨K, lam, hlam, hK, hdom⟩ := gam_unif_dom hσ hτ (le_refl τ)
  refine ((integrable_one_add_gauss hlam).const_mul (K * C)).mono' ?_ ?_
  · exact ((gam_differentiable σ τ).continuous.mul hg).aestronglyMeasurable
  · refine Eventually.of_forall fun q => ?_
    have hγ := hdom τ ⟨le_rfl, le_rfl⟩ q.1 q.2
    simp only [Prod.mk.eta] at hγ
    have hγ0 := gam_nonneg σ τ hσ hτ q
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ0]
    calc gam σ τ q * |g q| ≤ gam σ τ q * (C * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left (hC q) hγ0
      _ ≤ (K * Real.exp (-lam * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) * (C * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) :=
          mul_le_mul_of_nonneg_right hγ (by positivity)
      _ = (K * C) * ((1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) * Real.exp (-lam * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) := by
          ring

/-- Uniform linear bound on the coefficient `Wv` for `s` in `[τ/2, 2τ]`. -/
theorem Wv_norm_le {σ τ s : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hs : s ∈ Icc (τ / 2) (2 * τ))
    (a b : Pos) :
    ‖Wv σ s a b‖ ≤ (12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ)) * (‖a‖ + ‖b‖) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by linarith) hs.1
  have hsl : τ / 2 ≤ s := hs.1
  have hsu : s ≤ 2 * τ := hs.2
  set A := 12 / (σ * τ ^ 2) with hA
  set B := 1 / (σ * τ) with hB
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hτ0 : 0 ≤ τ := hτ.le
  have hc1 : 3 / (σ * s ^ 2) ≤ A := by
    rw [hA, div_le_div_iff₀ (by positivity) (by positivity)]
    have : τ ^ 2 ≤ 4 * s ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hσ.le]
  have hc2 : 1 / (2 * σ * s) ≤ B := by
    rw [hB, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hu : ‖a - (s / 2) • b‖ ≤ ‖a‖ + τ * ‖b‖ := by
    calc ‖a - (s / 2) • b‖ ≤ ‖a‖ + ‖(s / 2) • b‖ := norm_sub_le _ _
      _ = ‖a‖ + (s / 2) * ‖b‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      _ ≤ ‖a‖ + τ * ‖b‖ := by
        have : s / 2 ≤ τ := by linarith
        nlinarith [norm_nonneg b]
  unfold Wv
  calc ‖(3 / (σ * s ^ 2)) • (a - (s / 2) • b) + (1 / (2 * σ * s)) • b‖
      ≤ ‖(3 / (σ * s ^ 2)) • (a - (s / 2) • b)‖ + ‖(1 / (2 * σ * s)) • b‖ := norm_add_le _ _
    _ = (3 / (σ * s ^ 2)) * ‖a - (s / 2) • b‖ + (1 / (2 * σ * s)) * ‖b‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0:ℝ) ≤ 3 / (σ * s ^ 2)),
          abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (2 * σ * s))]
    _ ≤ A * (‖a‖ + τ * ‖b‖) + B * ‖b‖ := by
        apply add_le_add
        · exact mul_le_mul hc1 hu (norm_nonneg _) hA0
        · exact mul_le_mul_of_nonneg_right hc2 (norm_nonneg _)
    _ ≤ (A + A * τ + B) * (‖a‖ + ‖b‖) := by
        nlinarith [norm_nonneg a, norm_nonneg b, mul_nonneg hA0 hτ0, mul_nonneg hA0 (norm_nonneg a),
          mul_nonneg hB0 (norm_nonneg a)]

theorem Wv_inner_differentiable (σ τ : ℝ) (b : Pos) :
    Differentiable ℝ (fun w : Phase => inner ℝ (Wv σ τ w.1 w.2) b) := by
  have hX : Differentiable ℝ (fun w : Phase => Wv σ τ w.1 w.2) := by
    unfold Wv
    fun_prop
  exact hX.inner ℝ (differentiable_const b)

/-- Directional derivative of `⟨Wv(q), b⟩` along `(τ b, b)`: `2/(στ) ‖b‖²`. -/
theorem Wv_inner_fderiv_dir {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (q : Phase) (b : Pos) :
    fderiv ℝ (fun w : Phase => inner ℝ (Wv σ τ w.1 w.2) b) q
      (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos b)) = 2 / (σ * τ) * ‖b‖ ^ 2 := by
  set D : Phase := phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos b) with hD
  have hDv : D = (τ • b, b) := by
    rw [hD, phaseShear_apply]; simp
  set f : Phase → ℝ := fun w => inner ℝ (Wv σ τ w.1 w.2) b with hf
  have hval : ∀ t : ℝ, f (q + t • D) = f q + t * (2 / (σ * τ) * ‖b‖ ^ 2) := by
    intro t
    rw [hf]
    simp only [hDv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Wv]
    have hσ' : σ ≠ 0 := hσ.ne'
    have hτ' : τ ≠ 0 := hτ.ne'
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hline : HasDerivAt (fun t : ℝ => f (q + t • D)) (2 / (σ * τ) * ‖b‖ ^ 2) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).mul_const (2 / (σ * τ) * ‖b‖ ^ 2)).const_add (f q))
    convert h using 1
    · funext t; rw [hval t]; simp
    · simp
  have hfd := (Wv_inner_differentiable σ τ b q).hasFDerivAt
  have hd' : HasFDerivAt f (fderiv ℝ f q) ((fun t : ℝ => q + t • D) 0) := by
    simpa using hfd
  have hline0 : HasDerivAt (fun t : ℝ => q + t • D) D 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add q
    convert h using 1 <;> simp
  have hcomp := hd'.comp_hasDerivAt (0 : ℝ) hline0
  exact hcomp.unique hline

theorem sum_le_one_add_sq (x y : ℝ) : x + y ≤ 1 + (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - 1), sq_nonneg (y - 1)]

/-- `(1 + E)² e^{-cE}` is integrable, `E = ‖a‖² + ‖b‖²`. -/
theorem integrable_one_add_sq_gauss {c : ℝ} (hc : 0 < c) :
    Integrable (fun w : Phase => (1 + (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) ^ 2 *
      Real.exp (-c * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2))) := by
  have hg := gauss_phase_integrable (lam := c / 2) (by positivity)
  have hbound := hg.const_mul ((1 + 4 / c) ^ 2)
  refine hbound.mono' ?_ ?_
  · exact (by fun_prop : Continuous fun w : Phase =>
      (1 + (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) ^ 2 * Real.exp (-c * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2))).aestronglyMeasurable
  · refine Eventually.of_forall fun w => ?_
    have ht0 : 0 ≤ ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by positivity
    have hup := one_add_le_exp_mul (c := c / 2) (by positivity) ht0
    have hup2 : (1 + (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) ^ 2 ≤
        ((1 + 2 / (c / 2)) * Real.exp (c / 2 / 2 * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hup 2
    have hpos : 0 ≤ (1 + (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) ^ 2 *
        Real.exp (-c * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    have hk : (1 + 2 / (c / 2)) = (1 + 4 / c) := by field_simp; ring
    have hsq : Real.exp (c / 2 / 2 * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) ^ 2 =
        Real.exp (c / 2 * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc (1 + (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) ^ 2 * Real.exp (-c * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2))
        ≤ ((1 + 2 / (c / 2)) * Real.exp (c / 2 / 2 * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2))) ^ 2 *
            Real.exp (-c * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hup2 (Real.exp_pos _).le
      _ = (1 + 4 / c) ^ 2 * Real.exp (c / 2 * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) *
            Real.exp (-c * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) := by
          rw [mul_pow, hk, hsq]
      _ = (1 + 4 / c) ^ 2 * Real.exp (-(c / 2) * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

/-- The kernel times a continuous function of quadratic growth is integrable. -/
theorem gam_mul_integrable_sq {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {g : Phase → ℝ}
    (hg : Continuous g) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ q : Phase, |g q| ≤ C * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2) :
    Integrable (fun q : Phase => gam σ τ q * g q) := by
  obtain ⟨K, lam, hlam, hK, hdom⟩ := gam_unif_dom hσ hτ (le_refl τ)
  refine ((integrable_one_add_sq_gauss hlam).const_mul (K * C)).mono' ?_ ?_
  · exact ((gam_differentiable σ τ).continuous.mul hg).aestronglyMeasurable
  · refine Eventually.of_forall fun q => ?_
    have hγ := hdom τ ⟨le_rfl, le_rfl⟩ q.1 q.2
    simp only [Prod.mk.eta] at hγ
    have hγ0 := gam_nonneg σ τ hσ hτ q
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ0]
    calc gam σ τ q * |g q| ≤ gam σ τ q * (C * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left (hC q) hγ0
      _ ≤ (K * Real.exp (-lam * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) * (C * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2) :=
          mul_le_mul_of_nonneg_right hγ (by positivity)
      _ = (K * C) * ((1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 * Real.exp (-lam * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) := by
          ring

/-- Linear-growth bound of `⟨Wv(q), b⟩` at `s = τ`. -/
theorem Wv_inner_bound {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (b : Pos) (q : Phase) :
    |inner ℝ (Wv σ τ q.1 q.2) b| ≤
      (12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ)) * ‖b‖ * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) := by
  have hW := Wv_norm_le (σ := σ) (τ := τ) (s := τ) hσ hτ ⟨by linarith, by linarith⟩ q.1 q.2
  have h1 := abs_real_inner_le_norm (Wv σ τ q.1 q.2) b
  have hK0 : 0 ≤ (12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ)) := by positivity
  have h2 : ‖Wv σ τ q.1 q.2‖ * ‖b‖ ≤
      (12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ)) * (‖q.1‖ + ‖q.2‖) * ‖b‖ :=
    mul_le_mul_of_nonneg_right hW (norm_nonneg _)
  have h3 : (‖q.1‖ + ‖q.2‖) ≤ 1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := sum_le_one_add_sq _ _
  have h4 : (12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ)) * (‖q.1‖ + ‖q.2‖) * ‖b‖ ≤
      (12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ)) * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) * ‖b‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left h3 hK0
  calc |inner ℝ (Wv σ τ q.1 q.2) b| ≤ ‖Wv σ τ q.1 q.2‖ * ‖b‖ := h1
    _ ≤ _ := h2.trans h4
    _ = _ := by ring


theorem phase_haar : (MeasureTheory.volume : Measure Phase).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- Per-direction identity: the second derivative in direction `D = (τ b, b)` of `φ(c + ·)` against
the kernel equals the weighted integral with weight `⟨Wv, b⟩² - 2‖b‖²/(στ)`. -/
theorem ibp_dir {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {φ : Phase → ℝ} (hφ : PhaseSmooth φ)
    (c : Phase) (b : Pos) :
    ∫ q : Phase, gam σ τ q * fderiv ℝ (fun w => fderiv ℝ φ w (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos b)))
        (c + q) (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos b))
      = ∫ q : Phase, gam σ τ q * ((inner ℝ (Wv σ τ q.1 q.2) b) ^ 2 - 2 / (σ * τ) * ‖b‖ ^ 2) * φ (c + q) := by
  set D : Phase := phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos b) with hD
  set G : Phase → ℝ := fun w => fderiv ℝ φ w D with hGdef
  have hG : PhaseSmooth G := phaseSmooth_fderiv_apply hφ D
  have hφd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hGd : Differentiable ℝ G := hG.1.differentiable (by simp)
  have hGc : Continuous G := hGd.continuous
  have hGDc : Continuous (fun w => fderiv ℝ G w D) :=
    (hG.1.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨Bφ, hBφ⟩ := phaseSmooth_bound hφ
  obtain ⟨BG, hBG⟩ := phaseSmooth_bound hG
  obtain ⟨CG, hCG⟩ := phaseSmooth_fderiv_bound hG
  set W : Phase → ℝ := fun q => inner ℝ (Wv σ τ q.1 q.2) b with hWdef
  set KW : ℝ := 12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ) with hKW
  have hWc : Continuous W := (Wv_inner_differentiable σ τ b).continuous
  have hWd : ∀ x, HasFDerivAt W (fderiv ℝ W x) x := fun x =>
    (Wv_inner_differentiable σ τ b x).hasFDerivAt
  have hγd : ∀ x, HasFDerivAt (gam σ τ) (fderiv ℝ (gam σ τ) x) x := fun x =>
    (gam_differentiable σ τ x).hasFDerivAt
  have hWbd : ∀ q : Phase, |W q| ≤ (KW * ‖b‖) * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) := fun q => by
    have := Wv_inner_bound hσ hτ b q
    rw [hKW]
    linarith [this]
  set ψ : Phase → ℝ := fun q => φ (c + q) with hψdef
  set g : Phase → ℝ := fun q => G (c + q) with hgdef
  have hψc : Continuous ψ := hφd.continuous.comp (continuous_const.add continuous_id)
  have hgc : Continuous g := hGc.comp (continuous_const.add continuous_id)
  have hgdc : Continuous (fun q => fderiv ℝ G (c + q) D) :=
    hGDc.comp (continuous_const.add continuous_id)
  have hgd : Differentiable ℝ g := fun q =>
    (hGd (c + q)).comp q ((differentiableAt_id).const_add c)
  have hψd : Differentiable ℝ ψ := fun q =>
    (hφd (c + q)).comp q ((differentiableAt_id).const_add c)
  have hF1 : ∀ q, fderiv ℝ ψ q D = g q := by
    intro q
    have h := (hφd (c + q)).hasFDerivAt.comp q ((hasFDerivAt_id q).const_add c)
    have h' : fderiv ℝ ψ q = fderiv ℝ φ (c + q) := by
      rw [show ψ = φ ∘ (fun q => c + q) from rfl, h.fderiv]
      simp
    rw [h']
  have hF2 : ∀ q, fderiv ℝ g q D = fderiv ℝ G (c + q) D := by
    intro q
    have h := (hGd (c + q)).hasFDerivAt.comp q ((hasFDerivAt_id q).const_add c)
    have h' : fderiv ℝ g q = fderiv ℝ G (c + q) := by
      rw [show g = G ∘ (fun q => c + q) from rfl, h.fderiv]
      simp
    rw [h']
  -- bounds
  have hBG0 : 0 ≤ BG := (norm_nonneg _).trans (hBG 0)
  have hBφ0 : 0 ≤ Bφ := (norm_nonneg _).trans (hBφ 0)
  have hCG0 : 0 ≤ CG := (norm_nonneg _).trans (hCG 0)
  have hKW0 : 0 ≤ KW := by rw [hKW]; positivity
  have hE1 : ∀ q : Phase, 1 ≤ (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) := fun q => by
    have : 0 ≤ ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by positivity
    linarith
  have hE2 : ∀ q : Phase, (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ≤ (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 :=
    fun q => by nlinarith [hE1 q]
  have hgb : ∀ q : Phase, |g q| ≤ BG := fun q => by
    have := hBG (c + q)
    rw [Real.norm_eq_abs] at this
    exact this
  have hψb : ∀ q : Phase, |ψ q| ≤ Bφ := fun q => by
    have := hBφ (c + q)
    rw [Real.norm_eq_abs] at this
    exact this
  have hgdb : ∀ q : Phase, |fderiv ℝ G (c + q) D| ≤ (CG * ‖D‖) * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 := by
    intro q
    have h1 : |fderiv ℝ G (c + q) D| ≤ CG * ‖D‖ := by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ G (c + q) D‖ ≤ ‖fderiv ℝ G (c + q)‖ * ‖D‖ := (fderiv ℝ G (c + q)).le_opNorm D
        _ ≤ CG * ‖D‖ := mul_le_mul_of_nonneg_right (hCG _) (norm_nonneg _)
    exact h1.trans (le_mul_of_one_le_right (by positivity) (by nlinarith [hE1 q]))
  -- integrability
  have hWg : ∀ q : Phase, |W q * g q| ≤ (KW * ‖b‖ * BG) * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 := by
    intro q
    have hb0 : 0 ≤ ‖b‖ := norm_nonneg _
    calc |W q * g q| = |W q| * |g q| := abs_mul _ _
      _ ≤ (KW * ‖b‖ * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) * BG :=
          mul_le_mul (hWbd q) (hgb q) (abs_nonneg _) (by positivity)
      _ = (KW * ‖b‖ * BG) * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) := by ring
      _ ≤ (KW * ‖b‖ * BG) * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left (hE2 q) (by positivity)
  have hWψ : ∀ q : Phase, |W q * ψ q| ≤ (KW * ‖b‖ * Bφ) * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 := by
    intro q
    have hb0 : 0 ≤ ‖b‖ := norm_nonneg _
    calc |W q * ψ q| = |W q| * |ψ q| := abs_mul _ _
      _ ≤ (KW * ‖b‖ * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) * Bφ :=
          mul_le_mul (hWbd q) (hψb q) (abs_nonneg _) (by positivity)
      _ = (KW * ‖b‖ * Bφ) * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) := by ring
      _ ≤ (KW * ‖b‖ * Bφ) * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left (hE2 q) (by positivity)
  have hgg : ∀ q : Phase, |g q| ≤ BG * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 := fun q =>
    (hgb q).trans (le_mul_of_one_le_right hBG0 (by nlinarith [hE1 q]))
  have hψψ : ∀ q : Phase, |ψ q| ≤ Bφ * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 := fun q =>
    (hψb q).trans (le_mul_of_one_le_right hBφ0 (by nlinarith [hE1 q]))
  have hgdint : Continuous (fun q => fderiv ℝ G (c + q) D) := hgdc
  -- first integration by parts
  have hf1 : Integrable (fun x => fderiv ℝ (gam σ τ) x D * g x) := by
    have e : (fun x => fderiv ℝ (gam σ τ) x D * g x) = fun x => gam σ τ x * (-(W x * g x)) := by
      funext x
      rw [gam_fderiv_dir hσ hτ x b]
      ring
    rw [e]
    refine gam_mul_integrable_sq hσ hτ (hWc.mul hgc).neg (C := KW * ‖b‖ * BG)
      (by positivity) ?_
    intro q
    rw [abs_neg]
    exact hWg q
  have hfg1 : Integrable (fun x => gam σ τ x * g x) :=
    gam_mul_integrable_sq hσ hτ hgc (C := BG) hBG0 hgg
  have e2 : (fun x => gam σ τ x * fderiv ℝ g x D) = fun x => gam σ τ x * fderiv ℝ G (c + x) D := by
    funext x
    rw [hF2 x]
  have hfg'1 : Integrable (fun x => gam σ τ x * fderiv ℝ g x D) := by
    rw [e2]
    exact gam_mul_integrable_sq hσ hτ hgdint (C := CG * ‖D‖) (by positivity) hgdb
  haveI := phase_haar
  have hI1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := MeasureTheory.volume)
    (f := gam σ τ) (g := g) (v := D) hf1 hfg'1 hfg1
    (fun x _ => (hγd x).differentiableAt) (fun x _ => (hgd x))
  have step1 : ∫ x, gam σ τ x * fderiv ℝ G (c + x) D = ∫ x, gam σ τ x * (W x * g x) := by
    rw [← e2, hI1, ← integral_neg]
    congr 1
    funext x
    rw [gam_fderiv_dir hσ hτ x b]
    ring
  -- product rule for γ·W in direction D
  have hfd2 : ∀ x, fderiv ℝ (fun y => gam σ τ y * W y) x D =
      gam σ τ x * (2 / (σ * τ) * ‖b‖ ^ 2) + W x * (-(gam σ τ x * W x)) := by
    intro x
    have h : fderiv ℝ (fun y => gam σ τ y * W y) x =
        gam σ τ x • fderiv ℝ W x + W x • fderiv ℝ (gam σ τ) x :=
      ((hγd x).mul (hWd x)).fderiv
    rw [h]
    have hWfd : fderiv ℝ W x D = 2 / (σ * τ) * ‖b‖ ^ 2 := Wv_inner_fderiv_dir hσ hτ x b
    have hγfd : fderiv ℝ (gam σ τ) x D = -(gam σ τ x) * W x := gam_fderiv_dir hσ hτ x b
    simp [hWfd, hγfd, smul_eq_mul] <;> ring
  have hA0 : 0 ≤ 2 / (σ * τ) * ‖b‖ ^ 2 := by positivity
  have hI2int : Integrable (fun x => fderiv ℝ (fun y => gam σ τ y * W y) x D * ψ x) := by
    have e3 : (fun x => fderiv ℝ (fun y => gam σ τ y * W y) x D * ψ x) =
        fun x => gam σ τ x * ((2 / (σ * τ) * ‖b‖ ^ 2 - W x ^ 2) * ψ x) := by
      funext x
      rw [hfd2 x]
      ring
    rw [e3]
    refine gam_mul_integrable_sq hσ hτ ((continuous_const.sub (hWc.pow 2)).mul hψc)
      (C := (2 / (σ * τ) * ‖b‖ ^ 2 + (KW * ‖b‖) ^ 2) * Bφ) (by positivity) ?_
    intro q
    have hWq : |W q| ≤ (KW * ‖b‖) * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) := hWbd q
    have hW2 : W q ^ 2 ≤ (KW * ‖b‖) ^ 2 * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 := by
      have h1 : W q ^ 2 = |W q| ^ 2 := (sq_abs _).symm
      rw [h1]
      calc |W q| ^ 2 ≤ ((KW * ‖b‖) * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hWq 2
        _ = (KW * ‖b‖) ^ 2 * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 := by ring
    have hψq : |ψ q| ≤ Bφ := hψb q
    have hAbs : |2 / (σ * τ) * ‖b‖ ^ 2 - W q ^ 2| ≤
        2 / (σ * τ) * ‖b‖ ^ 2 + (KW * ‖b‖) ^ 2 * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 := by
      rw [abs_le]
      constructor
      · nlinarith [sq_nonneg (W q)]
      · nlinarith [sq_nonneg (W q)]
    have hEq : (1 : ℝ) ≤ (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 := by nlinarith [hE1 q]
    calc |(2 / (σ * τ) * ‖b‖ ^ 2 - W q ^ 2) * ψ q|
        = |2 / (σ * τ) * ‖b‖ ^ 2 - W q ^ 2| * |ψ q| := abs_mul _ _
      _ ≤ (2 / (σ * τ) * ‖b‖ ^ 2 + (KW * ‖b‖) ^ 2 * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2) * Bφ :=
          mul_le_mul hAbs hψq (abs_nonneg _) (by positivity)
      _ ≤ ((2 / (σ * τ) * ‖b‖ ^ 2 + (KW * ‖b‖) ^ 2) * Bφ) * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 := by
          have hK2 : 0 ≤ (KW * ‖b‖) ^ 2 := by positivity
          nlinarith [mul_nonneg hA0 hBφ0, mul_nonneg hK2 hBφ0, mul_le_mul_of_nonneg_left hEq (mul_nonneg hA0 hBφ0),
            mul_nonneg (mul_nonneg hK2 hBφ0) (sub_nonneg.2 hEq)]
  have hWψint : Integrable (fun x => gam σ τ x * (W x * ψ x)) :=
    gam_mul_integrable_sq hσ hτ (hWc.mul hψc) (C := KW * ‖b‖ * Bφ) (by positivity) hWψ
  have hWgint : Integrable (fun x => gam σ τ x * (W x * g x)) :=
    gam_mul_integrable_sq hσ hτ (hWc.mul hgc) (C := KW * ‖b‖ * BG) (by positivity) hWg
  have hfg2 : Integrable (fun x => (gam σ τ x * W x) * ψ x) := by
    have e4 : (fun x => (gam σ τ x * W x) * ψ x) = fun x => gam σ τ x * (W x * ψ x) := by
      funext x; ring
    rw [e4]; exact hWψint
  have hfg'2 : Integrable (fun x => (gam σ τ x * W x) * fderiv ℝ ψ x D) := by
    have e5 : (fun x => (gam σ τ x * W x) * fderiv ℝ ψ x D) = fun x => gam σ τ x * (W x * g x) := by
      funext x; rw [hF1 x]; ring
    rw [e5]; exact hWgint
  have hI2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := MeasureTheory.volume)
    (f := fun y => gam σ τ y * W y) (g := ψ) (v := D) hI2int hfg'2 hfg2
    (fun x _ => ((hγd x).mul (hWd x)).differentiableAt) (fun x _ => hψd x)
  calc ∫ q : Phase, gam σ τ q * fderiv ℝ G (c + q) D
      = ∫ x, gam σ τ x * (W x * g x) := step1
    _ = ∫ x, (gam σ τ x * W x) * fderiv ℝ ψ x D := by
        congr 1; funext x; rw [hF1 x]; ring
    _ = -∫ x, fderiv ℝ (fun y => gam σ τ y * W y) x D * ψ x := hI2
    _ = ∫ x, gam σ τ x * ((W x ^ 2 - 2 / (σ * τ) * ‖b‖ ^ 2) * ψ x) := by
        rw [← integral_neg]
        congr 1
        funext x
        rw [hfd2 x]
        ring
    _ = ∫ q : Phase, gam σ τ q * ((inner ℝ (Wv σ τ q.1 q.2) b) ^ 2 - 2 / (σ * τ) * ‖b‖ ^ 2) * φ (c + q) := by
        congr 1
        funext q
        simp only [hψdef, hWdef]
        ring


theorem finrank_pos : Module.finrank ℝ Pos = 3 := by
  simp

theorem std_basis_norm_sq (i : Fin (Module.finrank ℝ Pos)) :
    ‖stdOrthonormalBasis ℝ Pos i‖ ^ 2 = 1 := by
  rw [(stdOrthonormalBasis ℝ Pos).orthonormal.1 i]; norm_num

theorem wv_parseval (σ τ : ℝ) (q : Phase) :
    ∑ i, (inner ℝ (Wv σ τ q.1 q.2) (stdOrthonormalBasis ℝ Pos i)) ^ 2 =
      ‖Wv σ τ q.1 q.2‖ ^ 2 := by
  have h := (stdOrthonormalBasis ℝ Pos).sum_inner_mul_inner (Wv σ τ q.1 q.2) (Wv σ τ q.1 q.2)
  have e : ∀ i, inner ℝ (Wv σ τ q.1 q.2) (stdOrthonormalBasis ℝ Pos i) *
      inner ℝ (stdOrthonormalBasis ℝ Pos i) (Wv σ τ q.1 q.2) =
      (inner ℝ (Wv σ τ q.1 q.2) (stdOrthonormalBasis ℝ Pos i)) ^ 2 := fun i => by
    rw [real_inner_comm]; ring
  simp only [e] at h
  rw [h, real_inner_self_eq_norm_sq]

/-- Integrability of the second derivative of `φ` against the kernel. -/
theorem second_integrable {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {φ : Phase → ℝ} (hφ : PhaseSmooth φ)
    (c D : Phase) :
    Integrable (fun q : Phase => gam σ τ q * fderiv ℝ (fun w => fderiv ℝ φ w D) (c + q) D) := by
  have hG : PhaseSmooth (fun w => fderiv ℝ φ w D) := phaseSmooth_fderiv_apply hφ D
  obtain ⟨CG, hCG⟩ := phaseSmooth_fderiv_bound hG
  have hGDc : Continuous (fun w => fderiv ℝ (fun w => fderiv ℝ φ w D) w D) :=
    (hG.1.continuous_fderiv (by simp)).clm_apply continuous_const
  refine gam_mul_integrable_sq hσ hτ (hGDc.comp (continuous_const.add continuous_id))
    (C := CG * ‖D‖) (mul_nonneg ((norm_nonneg _).trans (hCG 0)) (norm_nonneg _)) ?_
  intro q
  have h1 : |fderiv ℝ (fun w => fderiv ℝ φ w D) (c + q) D| ≤ CG * ‖D‖ := by
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ (fun w => fderiv ℝ φ w D) (c + q) D‖
        ≤ ‖fderiv ℝ (fun w => fderiv ℝ φ w D) (c + q)‖ * ‖D‖ :=
          (fderiv ℝ (fun w => fderiv ℝ φ w D) (c + q)).le_opNorm D
      _ ≤ CG * ‖D‖ := mul_le_mul_of_nonneg_right (hCG _) (norm_nonneg _)
  have h2 : (1 : ℝ) ≤ (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 := by
    have : 0 ≤ ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by positivity
    nlinarith
  exact h1.trans (le_mul_of_one_le_right (mul_nonneg ((norm_nonneg _).trans (hCG 0)) (norm_nonneg _)) h2)

set_option linter.unusedVariables false in
/-- Integrability of the weight `(⟨Wv,b⟩² - 2‖b‖²/(στ)) φ(c + ·)` against the kernel. -/
theorem weight_integrable {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {φ : Phase → ℝ} (hφ : PhaseSmooth φ)
    (c : Phase) (b : Pos) :
    Integrable (fun q : Phase => gam σ τ q *
      ((inner ℝ (Wv σ τ q.1 q.2) b) ^ 2 - 2 / (σ * τ) * ‖b‖ ^ 2) * φ (c + q)) := by
  obtain ⟨Bφ, hBφ⟩ := phaseSmooth_bound hφ
  have hBφ0 : 0 ≤ Bφ := (norm_nonneg _).trans (hBφ 0)
  have hφc : Continuous (fun q : Phase => φ (c + q)) :=
    (hφ.1.continuous).comp (continuous_const.add continuous_id)
  have hWc : Continuous (fun q : Phase => inner ℝ (Wv σ τ q.1 q.2) b) :=
    (Wv_inner_differentiable σ τ b).continuous
  have hA0 : 0 ≤ 2 / (σ * τ) * ‖b‖ ^ 2 := by positivity
  have e : (fun q : Phase => gam σ τ q *
      ((inner ℝ (Wv σ τ q.1 q.2) b) ^ 2 - 2 / (σ * τ) * ‖b‖ ^ 2) * φ (c + q)) =
      fun q => gam σ τ q * (((inner ℝ (Wv σ τ q.1 q.2) b) ^ 2 - 2 / (σ * τ) * ‖b‖ ^ 2) * φ (c + q)) := by
    funext q; ring
  rw [e]
  refine gam_mul_integrable_sq hσ hτ (((hWc.pow 2).sub continuous_const).mul hφc)
    (C := (((12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ)) * ‖b‖) ^ 2 + 2 / (σ * τ) * ‖b‖ ^ 2) * Bφ) (by positivity) ?_
  intro q
  have hWq : |inner ℝ (Wv σ τ q.1 q.2) b| ≤ ((12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ)) * ‖b‖) * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) :=
    Wv_inner_bound hσ hτ b q
  have hW2 : (inner ℝ (Wv σ τ q.1 q.2) b) ^ 2 ≤ ((12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ)) * ‖b‖) ^ 2 * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 := by
    have h1 : (inner ℝ (Wv σ τ q.1 q.2) b) ^ 2 = |inner ℝ (Wv σ τ q.1 q.2) b| ^ 2 := (sq_abs _).symm
    rw [h1]
    calc |inner ℝ (Wv σ τ q.1 q.2) b| ^ 2 ≤ (((12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ)) * ‖b‖) * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hWq 2
      _ = ((12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ)) * ‖b‖) ^ 2 * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 := by ring
  have hψq : |φ (c + q)| ≤ Bφ := by
    have := hBφ (c + q); rw [Real.norm_eq_abs] at this; exact this
  have hEq : (1 : ℝ) ≤ (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 := by
    have : 0 ≤ ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by positivity
    nlinarith
  have hK2 : 0 ≤ ((12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ)) * ‖b‖) ^ 2 := by positivity
  have hAbs : |(inner ℝ (Wv σ τ q.1 q.2) b) ^ 2 - 2 / (σ * τ) * ‖b‖ ^ 2| ≤
      ((12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ)) * ‖b‖) ^ 2 * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 + 2 / (σ * τ) * ‖b‖ ^ 2 := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (inner ℝ (Wv σ τ q.1 q.2) b)]
    · nlinarith [sq_nonneg (inner ℝ (Wv σ τ q.1 q.2) b)]
  calc |((inner ℝ (Wv σ τ q.1 q.2) b) ^ 2 - 2 / (σ * τ) * ‖b‖ ^ 2) * φ (c + q)|
      = |(inner ℝ (Wv σ τ q.1 q.2) b) ^ 2 - 2 / (σ * τ) * ‖b‖ ^ 2| * |φ (c + q)| := abs_mul _ _
    _ ≤ (((12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ)) * ‖b‖) ^ 2 * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 + 2 / (σ * τ) * ‖b‖ ^ 2) * Bφ :=
        mul_le_mul hAbs hψq (abs_nonneg _) (by positivity)
    _ ≤ ((((12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ)) * ‖b‖) ^ 2 + 2 / (σ * τ) * ‖b‖ ^ 2) * Bφ) * (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 := by
        nlinarith [mul_nonneg hA0 hBφ0, mul_nonneg hK2 hBφ0, mul_le_mul_of_nonneg_left hEq (mul_nonneg hA0 hBφ0),
          mul_nonneg (mul_nonneg hK2 hBφ0) (sub_nonneg.2 hEq)]

/-- Summing the per-direction identities over the orthonormal basis gives the Laplacian identity. -/
theorem lap_sum_identity {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {φ : Phase → ℝ} (hφ : PhaseSmooth φ)
    (c : Phase) :
    ∑ i : Fin (Module.finrank ℝ Pos), ∫ q : Phase, gam σ τ q *
        fderiv ℝ (fun w => fderiv ℝ φ w (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos
          (stdOrthonormalBasis ℝ Pos i)))) (c + q)
        (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)))
      = ∫ q : Phase, gam σ τ q * (‖Wv σ τ q.1 q.2‖ ^ 2 - 6 / (σ * τ)) * φ (c + q) := by
  have h1 : ∀ i : Fin (Module.finrank ℝ Pos), ∫ q : Phase, gam σ τ q *
        fderiv ℝ (fun w => fderiv ℝ φ w (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos
          (stdOrthonormalBasis ℝ Pos i)))) (c + q)
        (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)))
      = ∫ q : Phase, gam σ τ q * ((inner ℝ (Wv σ τ q.1 q.2) (stdOrthonormalBasis ℝ Pos i)) ^ 2 -
          2 / (σ * τ) * ‖stdOrthonormalBasis ℝ Pos i‖ ^ 2) * φ (c + q) :=
    fun i => ibp_dir hσ hτ hφ c (stdOrthonormalBasis ℝ Pos i)
  rw [Finset.sum_congr rfl (fun i _ => h1 i)]
  rw [← integral_finsetSum _ (fun i _ => weight_integrable hσ hτ hφ c (stdOrthonormalBasis ℝ Pos i))]
  congr 1
  funext q
  have hA : ∑ i : Fin (Module.finrank ℝ Pos), 2 / (σ * τ) * ‖stdOrthonormalBasis ℝ Pos i‖ ^ 2
      = 6 / (σ * τ) := by
    simp only [std_basis_norm_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      finrank_pos, nsmul_eq_mul]
    push_cast
    ring
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, wv_parseval, hA]


set_option maxHeartbeats 1000000 in
/-- Uniform domination of the τ-derivative integrand for `s ∈ [τ/2, 2τ]`. -/
theorem Fd_bound {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {φ : Phase → ℝ} (hφS : PhaseSmooth φ)
    (z : Phase) :
    ∃ (K lam Cc : ℝ), 0 < lam ∧ ∀ s ∈ Icc (τ / 2) (2 * τ), ∀ q : Phase,
      ‖(σ * gam σ s q * ((‖(3 / (σ * s ^ 2)) • (q.1 - (s / 2) • q.2) +
          (1 / (2 * σ * s)) • q.2‖ ^ 2) - 6 / (σ * s))) * φ ((z.1 + s • z.2, z.2) + q) +
        gam σ s q * fderiv ℝ φ ((z.1 + s • z.2, z.2) + q) (ContinuousLinearMap.inl ℝ Pos Pos z.2)‖
        ≤ Cc * ((1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 * Real.exp (-lam * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) := by
  have hτ2 : 0 < τ / 2 := by positivity
  obtain ⟨K, lam, hlam, hK0, hdom⟩ := gam_unif_dom hσ hτ2 (show τ / 2 ≤ 2 * τ by linarith)
  obtain ⟨Bφ, hBφ⟩ := phaseSmooth_bound hφS
  obtain ⟨C1, hC1⟩ := phaseSmooth_fderiv_bound hφS
  have hBφ0 : 0 ≤ Bφ := (norm_nonneg _).trans (hBφ 0)
  have hC10 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  set KW : ℝ := 12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ) with hKW
  have hKW0 : 0 ≤ KW := by rw [hKW]; positivity
  set Ms : ℝ := 2 * KW ^ 2 + 12 / (σ * τ) with hMs
  have hMs0 : 0 ≤ Ms := by rw [hMs]; positivity
  set Cinl : ℝ := ‖ContinuousLinearMap.inl ℝ Pos Pos‖ with hCinl
  have hCinl0 : 0 ≤ Cinl := norm_nonneg _
  refine ⟨K, lam, K * (σ * Ms * Bφ + C1 * Cinl * ‖z.2‖), hlam, fun s hs q => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le hτ2 hs.1
  set E : ℝ := ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have hE1 : (1 : ℝ) ≤ (1 + E) ^ 2 := by nlinarith
  have hγ : gam σ s q ≤ K * Real.exp (-lam * E) := by
    have h := hdom s hs q.1 q.2
    simpa only [Prod.mk.eta] using h
  have hγ0 : 0 ≤ gam σ s q := gam_nonneg σ s hσ hs0 q
  have he0 : 0 ≤ Real.exp (-lam * E) := (Real.exp_pos _).le
  -- bound on the Wv square
  have hWv : ‖(3 / (σ * s ^ 2)) • (q.1 - (s / 2) • q.2) + (1 / (2 * σ * s)) • q.2‖ ^ 2
      ≤ 2 * KW ^ 2 * (1 + E) ^ 2 := by
    have h := Wv_norm_le (σ := σ) (τ := τ) (s := s) hσ hτ hs q.1 q.2
    have hW : ‖Wv σ s q.1 q.2‖ ≤ KW * (‖q.1‖ + ‖q.2‖) := by rw [hKW]; exact h
    have hW2 : ‖Wv σ s q.1 q.2‖ ^ 2 ≤ (KW * (‖q.1‖ + ‖q.2‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hW 2
    have hsq : (‖q.1‖ + ‖q.2‖) ^ 2 ≤ 2 * E := by nlinarith [sq_nonneg (‖q.1‖ - ‖q.2‖)]
    have hE1' : E ≤ (1 + E) ^ 2 := by nlinarith
    have hfin : (KW * (‖q.1‖ + ‖q.2‖)) ^ 2 ≤ 2 * KW ^ 2 * (1 + E) ^ 2 := by
      calc (KW * (‖q.1‖ + ‖q.2‖)) ^ 2 = KW ^ 2 * (‖q.1‖ + ‖q.2‖) ^ 2 := by ring
        _ ≤ KW ^ 2 * (2 * E) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ KW ^ 2 * (2 * (1 + E) ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * KW ^ 2 * (1 + E) ^ 2 := by ring
    exact (hW2.trans hfin)
  -- the weight `|‖Wv‖² - 6/(σ s)|`
  have hsτ : τ ≤ 2 * s := by linarith [hs.1]
  have hW6 : 6 / (σ * s) ≤ 12 / (σ * τ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsτ hσ.le]
  have hwt : |(‖(3 / (σ * s ^ 2)) • (q.1 - (s / 2) • q.2) + (1 / (2 * σ * s)) • q.2‖ ^ 2) - 6 / (σ * s)|
      ≤ Ms * (1 + E) ^ 2 := by
    have h6 : 0 ≤ 6 / (σ * s) := by positivity
    have hA : 0 ≤ 12 / (σ * τ) := by positivity
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (‖(3 / (σ * s ^ 2)) • (q.1 - (s / 2) • q.2) + (1 / (2 * σ * s)) • q.2‖)]
    · nlinarith [sq_nonneg (‖(3 / (σ * s ^ 2)) • (q.1 - (s / 2) • q.2) + (1 / (2 * σ * s)) • q.2‖)]
  -- the value factor
  have hφb : |φ ((z.1 + s • z.2, z.2) + q)| ≤ Bφ := by
    have := hBφ ((z.1 + s • z.2, z.2) + q); rw [Real.norm_eq_abs] at this; exact this
  have hfd : ‖fderiv ℝ φ ((z.1 + s • z.2, z.2) + q) (ContinuousLinearMap.inl ℝ Pos Pos z.2)‖
      ≤ C1 * Cinl * ‖z.2‖ := by
    calc ‖fderiv ℝ φ ((z.1 + s • z.2, z.2) + q) (ContinuousLinearMap.inl ℝ Pos Pos z.2)‖
        ≤ ‖fderiv ℝ φ ((z.1 + s • z.2, z.2) + q)‖ *
            ‖ContinuousLinearMap.inl ℝ Pos Pos z.2‖ :=
          (fderiv ℝ φ _).le_opNorm _
      _ ≤ C1 * (Cinl * ‖z.2‖) := by
          apply mul_le_mul (hC1 _) _ (norm_nonneg _) hC10
          exact (ContinuousLinearMap.inl ℝ Pos Pos).le_opNorm z.2
      _ = C1 * Cinl * ‖z.2‖ := by ring
  set γ := gam σ s q with hγdef
  set X := (‖(3 / (σ * s ^ 2)) • (q.1 - (s / 2) • q.2) + (1 / (2 * σ * s)) • q.2‖ ^ 2) - 6 / (σ * s)
    with hXdef
  set P := φ ((z.1 + s • z.2, z.2) + q) with hPdef
  set D := fderiv ℝ φ ((z.1 + s • z.2, z.2) + q) (ContinuousLinearMap.inl ℝ Pos Pos z.2) with hDdef
  have hterm1 : ‖σ * γ * X * P‖ ≤ K * Real.exp (-lam * E) * (σ * Ms * Bφ * (1 + E) ^ 2) := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hσ.le, abs_of_nonneg hγ0]
    have hXa : |X| ≤ Ms * (1 + E) ^ 2 := hwt
    have hγ' : γ ≤ K * Real.exp (-lam * E) := hγ
    calc σ * γ * |X| * |P| ≤ σ * (K * Real.exp (-lam * E)) * (Ms * (1 + E) ^ 2) * Bφ := by
          apply mul_le_mul _ hφb (abs_nonneg _) (by positivity)
          apply mul_le_mul _ hXa (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hγ' hσ.le
      _ = K * Real.exp (-lam * E) * (σ * Ms * Bφ * (1 + E) ^ 2) := by ring
  have hterm2 : ‖γ * D‖ ≤ K * Real.exp (-lam * E) * (C1 * Cinl * ‖z.2‖) := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hγ0]
    exact mul_le_mul (hγ) hfd (norm_nonneg _) (by positivity)
  calc ‖σ * γ * X * P + γ * D‖ ≤ ‖σ * γ * X * P‖ + ‖γ * D‖ := norm_add_le _ _
    _ ≤ K * Real.exp (-lam * E) * (σ * Ms * Bφ * (1 + E) ^ 2) +
          K * Real.exp (-lam * E) * (C1 * Cinl * ‖z.2‖) := add_le_add hterm1 hterm2
    _ ≤ K * Real.exp (-lam * E) * (σ * Ms * Bφ * (1 + E) ^ 2 + C1 * Cinl * ‖z.2‖ * (1 + E) ^ 2) := by
        have hK : 0 ≤ K * Real.exp (-lam * E) := mul_nonneg hK0 he0
        have hpos : 0 ≤ C1 * Cinl * ‖z.2‖ := by positivity
        nlinarith [mul_nonneg hK (sub_nonneg.2 hE1), mul_nonneg (mul_nonneg hK hpos) (sub_nonneg.2 hE1)]
    _ = K * (σ * Ms * Bφ + C1 * Cinl * ‖z.2‖) * ((1 + E) ^ 2 * Real.exp (-lam * E)) := by ring

/-- The shifted path `s ↦ (x + s v, v) + q` and its derivative `(v, 0) = inl v`. -/
theorem path_hasDerivAt (z q : Phase) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (z.1 + t • z.2, z.2) + q) (ContinuousLinearMap.inl ℝ Pos Pos z.2) s := by
  have h1 : HasDerivAt (fun t : ℝ => z.1 + t • z.2) z.2 s := by
    simpa using ((hasDerivAt_id s).smul_const z.2).const_add z.1
  have h2 : HasDerivAt (fun t : ℝ => (z.1 + t • z.2, z.2)) (z.2, (0 : Pos)) s :=
    h1.prodMk (hasDerivAt_const s z.2)
  have h3 := h2.add_const q
  convert h3 using 1
  simp

/-- Differentiation of the shifted kernel integral in the time parameter. -/
theorem F_hasDerivAt {σ : ℝ} (hσ : 0 < σ) {φ : Phase → ℝ} (hφS : PhaseSmooth φ) {τ : ℝ} (hτ : 0 < τ)
    (z : Phase) :
    HasDerivAt (fun s : ℝ => ∫ q : Phase, gam σ s q * φ ((z.1 + s • z.2, z.2) + q))
      (∫ q : Phase, (σ * gam σ τ q * ((‖(3 / (σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2) +
          (1 / (2 * σ * τ)) • q.2‖ ^ 2) - 6 / (σ * τ))) * φ ((z.1 + τ • z.2, z.2) + q) +
        gam σ τ q * fderiv ℝ φ ((z.1 + τ • z.2, z.2) + q) (ContinuousLinearMap.inl ℝ Pos Pos z.2)) τ := by
  obtain ⟨K, lam, Cc, hlam, hdomF⟩ := Fd_bound (τ := τ) hσ hτ hφS z
  obtain ⟨Bφ, hBφ⟩ := phaseSmooth_bound hφS
  have hBφ0 : 0 ≤ Bφ := (norm_nonneg _).trans (hBφ 0)
  have hfdc : Continuous (fderiv ℝ φ) := hφS.1.continuous_fderiv (by simp)
  have hs : Ioo (τ / 2) (3 * τ / 2) ∈ 𝓝 τ := Ioo_mem_nhds (by linarith) (by linarith)
  have hsI : ∀ s ∈ Ioo (τ / 2) (3 * τ / 2), s ∈ Icc (τ / 2) (2 * τ) :=
    fun s hs' => ⟨hs'.1.le, by linarith [hs'.2]⟩
  have hφc : ∀ s : ℝ, Continuous (fun q : Phase => φ ((z.1 + s • z.2, z.2) + q)) :=
    fun s => hφS.1.continuous.comp (continuous_const.add continuous_id)
  have hgc : ∀ s : ℝ, Continuous (fun q : Phase => gam σ s q) := fun s => (gam_differentiable σ s).continuous
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s q =>
      gam σ s q * φ ((z.1 + s • z.2, z.2) + q))
      (F' := fun s q => (σ * gam σ s q * ((‖(3 / (σ * s ^ 2)) • (q.1 - (s / 2) • q.2) +
          (1 / (2 * σ * s)) • q.2‖ ^ 2) - 6 / (σ * s))) * φ ((z.1 + s • z.2, z.2) + q) +
        gam σ s q * fderiv ℝ φ ((z.1 + s • z.2, z.2) + q) (ContinuousLinearMap.inl ℝ Pos Pos z.2))
      (bound := fun q : Phase => Cc * ((1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 *
        Real.exp (-lam * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))))
      (μ := MeasureTheory.volume) hs ?_ ?_ ?_ ?_ ?_ ?_).2
  · refine Eventually.of_forall fun s => ?_
    exact ((hgc s).mul (hφc s)).aestronglyMeasurable
  · exact gam_mul_integrable_sq hσ hτ (hφc τ) (C := Bφ) hBφ0 fun q => by
      have := hBφ ((z.1 + τ • z.2, z.2) + q)
      rw [Real.norm_eq_abs] at this
      have hE1 : (1 : ℝ) ≤ (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 := by
        have : 0 ≤ ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by positivity
        nlinarith
      exact this.trans (le_mul_of_one_le_right hBφ0 hE1)
  · have hWc : Continuous fun q : Phase => ‖(3 / (σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2) +
        (1 / (2 * σ * τ)) • q.2‖ ^ 2 - 6 / (σ * τ) := by
      have hl : Continuous fun q : Phase => (3 / (σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2) +
          (1 / (2 * σ * τ)) • q.2 := by fun_prop
      exact (hl.norm.pow 2).sub continuous_const
    have hpc : Continuous fun q : Phase => (z.1 + τ • z.2, z.2) + q := continuous_const.add continuous_id
    have hfdq : Continuous fun q : Phase => fderiv ℝ φ ((z.1 + τ • z.2, z.2) + q) := hfdc.comp hpc
    have hD : Continuous fun q : Phase => fderiv ℝ φ ((z.1 + τ • z.2, z.2) + q)
        (ContinuousLinearMap.inl ℝ Pos Pos z.2) := hfdq.clm_apply continuous_const
    exact ((((continuous_const.mul (hgc τ)).mul hWc).mul (hφc τ)).add ((hgc τ).mul hD)).aestronglyMeasurable
  · exact Eventually.of_forall fun q s hs' => hdomF s (hsI s hs') q
  · exact (integrable_one_add_sq_gauss hlam).const_mul Cc
  · refine Eventually.of_forall fun q s hs' => ?_
    have hs0 : 0 < s := by linarith [hs'.1]
    have hγd := gam_deriv_tau hσ hs0 q.1 q.2
    simp only [Prod.mk.eta] at hγd
    have hφd : HasDerivAt (fun t : ℝ => φ ((z.1 + t • z.2, z.2) + q))
        (fderiv ℝ φ ((z.1 + s • z.2, z.2) + q) (ContinuousLinearMap.inl ℝ Pos Pos z.2)) s :=
      ((hφS.1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s (path_hasDerivAt z q s)
    exact hγd.mul hφd


/-- The kernel's `Wv` weight is bounded by a linear function of the phase variables at `s = τ`. -/
theorem X_bound {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (q : Phase) :
    |‖(3 / (σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2) + (1 / (2 * σ * τ)) • q.2‖ ^ 2 - 6 / (σ * τ)|
      ≤ (2 * (12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ)) ^ 2 + 6 / (σ * τ)) *
        (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 := by
  set KW : ℝ := 12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ) with hKW
  have hKW0 : 0 ≤ KW := by rw [hKW]; positivity
  have h := Wv_norm_le (σ := σ) (τ := τ) (s := τ) hσ hτ ⟨by linarith, by linarith⟩ q.1 q.2
  have hW : ‖Wv σ τ q.1 q.2‖ ≤ KW * (‖q.1‖ + ‖q.2‖) := by rw [hKW]; exact h
  have hWe : ‖(3 / (σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2) + (1 / (2 * σ * τ)) • q.2‖ = ‖Wv σ τ q.1 q.2‖ := rfl
  rw [hWe]
  set E : ℝ := ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have hE1 : (1 : ℝ) ≤ (1 + E) ^ 2 := by nlinarith
  have hW2 : ‖Wv σ τ q.1 q.2‖ ^ 2 ≤ (KW * (‖q.1‖ + ‖q.2‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hW 2
  have hsq : (‖q.1‖ + ‖q.2‖) ^ 2 ≤ 2 * E := by nlinarith [sq_nonneg (‖q.1‖ - ‖q.2‖)]
  have hfin : ‖Wv σ τ q.1 q.2‖ ^ 2 ≤ 2 * KW ^ 2 * (1 + E) ^ 2 := by
    calc ‖Wv σ τ q.1 q.2‖ ^ 2 ≤ (KW * (‖q.1‖ + ‖q.2‖)) ^ 2 := hW2
      _ = KW ^ 2 * (‖q.1‖ + ‖q.2‖) ^ 2 := by ring
      _ ≤ KW ^ 2 * (2 * E) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ KW ^ 2 * (2 * (1 + E) ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = 2 * KW ^ 2 * (1 + E) ^ 2 := by ring
  have h6 : 0 ≤ 6 / (σ * τ) := by positivity
  have hB : 0 ≤ 2 * KW ^ 2 * (1 + E) ^ 2 := by positivity
  have hmain : 2 * KW ^ 2 * (1 + E) ^ 2 + 6 / (σ * τ) ≤ (2 * KW ^ 2 + 6 / (σ * τ)) * (1 + E) ^ 2 := by
    nlinarith
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (‖Wv σ τ q.1 q.2‖), mul_le_mul_of_nonneg_left hE1 (by positivity : (0:ℝ) ≤ 6 / (σ * τ))]
  · nlinarith [sq_nonneg (‖Wv σ τ q.1 q.2‖)]

/-- Linear bound on the x-direction of the test-function derivative along `inl v`. -/
theorem fderiv_inl_bound {φ : Phase → ℝ} (hφS : PhaseSmooth φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Phase) (v : Pos),
      ‖fderiv ℝ φ w (ContinuousLinearMap.inl ℝ Pos Pos v)‖ ≤ C * ‖v‖ := by
  obtain ⟨C1, hC1⟩ := phaseSmooth_fderiv_bound hφS
  have hC10 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  refine ⟨C1 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖, by positivity, fun w v => ?_⟩
  calc ‖fderiv ℝ φ w (ContinuousLinearMap.inl ℝ Pos Pos v)‖
      ≤ ‖fderiv ℝ φ w‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos v‖ := (fderiv ℝ φ w).le_opNorm _
    _ ≤ C1 * (‖ContinuousLinearMap.inl ℝ Pos Pos‖ * ‖v‖) := by
        apply mul_le_mul (hC1 w) _ (norm_nonneg _) hC10
        exact (ContinuousLinearMap.inl ℝ Pos Pos).le_opNorm v
    _ = C1 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ * ‖v‖ := by ring

/-- Integrability of the x-direction piece `γ · ∂φ(c+q)[inl v]`. -/
theorem piece_x_integrable {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {φ : Phase → ℝ} (hφS : PhaseSmooth φ)
    (c : Phase) (v : Pos) :
    Integrable (fun q : Phase => gam σ τ q * fderiv ℝ φ (c + q) (ContinuousLinearMap.inl ℝ Pos Pos v)) := by
  obtain ⟨C, hC0, hC⟩ := fderiv_inl_bound hφS
  have hfdc : Continuous (fderiv ℝ φ) := hφS.1.continuous_fderiv (by simp)
  have hcont : Continuous (fun q : Phase => fderiv ℝ φ (c + q) (ContinuousLinearMap.inl ℝ Pos Pos v)) :=
    (hfdc.comp (continuous_const.add continuous_id)).clm_apply continuous_const
  exact (gam_integrable_gen hσ hτ).mul_bdd hcont.aestronglyMeasurable
    (Eventually.of_forall fun q => hC (c + q) v)

/-- The Laplacian-side integrand is integrable against the kernel. -/
theorem piece_lap_integrable {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {φ : Phase → ℝ} (hφS : PhaseSmooth φ)
    (c : Phase) :
    Integrable (fun q : Phase => gam σ τ q * (‖Wv σ τ q.1 q.2‖ ^ 2 - 6 / (σ * τ)) * φ (c + q)) := by
  obtain ⟨Bφ, hBφ⟩ := phaseSmooth_bound hφS
  have hBφ0 : 0 ≤ Bφ := (norm_nonneg _).trans (hBφ 0)
  have hφc : Continuous (fun q : Phase => φ (c + q)) :=
    hφS.1.continuous.comp (continuous_const.add continuous_id)
  have hX : Continuous (fun q : Phase => ‖(3 / (σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2) +
      (1 / (2 * σ * τ)) • q.2‖ ^ 2 - 6 / (σ * τ)) := by
    have hl : Continuous fun q : Phase => (3 / (σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2) +
        (1 / (2 * σ * τ)) • q.2 := by fun_prop
    exact (hl.norm.pow 2).sub continuous_const
  have hg : Continuous (fun q : Phase => (‖(3 / (σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2) +
      (1 / (2 * σ * τ)) • q.2‖ ^ 2 - 6 / (σ * τ)) * φ (c + q)) := hX.mul hφc
  have hC : ∀ q : Phase, |(‖(3 / (σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2) +
      (1 / (2 * σ * τ)) • q.2‖ ^ 2 - 6 / (σ * τ)) * φ (c + q)| ≤
      ((2 * (12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ)) ^ 2 + 6 / (σ * τ)) * Bφ) *
        (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 := by
    intro q
    rw [abs_mul]
    have hφq : |φ (c + q)| ≤ Bφ := by
      have := hBφ (c + q); rw [Real.norm_eq_abs] at this; exact this
    have hXq := X_bound hσ hτ q
    have hE0 : 0 ≤ (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2 := by positivity
    calc |(‖(3 / (σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2) + (1 / (2 * σ * τ)) • q.2‖ ^ 2 - 6 / (σ * τ))| *
          |φ (c + q)|
        ≤ ((2 * (12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ)) ^ 2 + 6 / (σ * τ)) *
            (1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) ^ 2) * Bφ :=
          mul_le_mul hXq hφq (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hgi := gam_mul_integrable_sq hσ hτ hg (C := (2 * (12 / (σ * τ ^ 2) + 12 / (σ * τ ^ 2) * τ + 1 / (σ * τ)) ^ 2 + 6 / (σ * τ)) * Bφ) (by positivity) hC
  refine hgi.congr (Eventually.of_forall fun q => ?_)
  simp only [Wv]
  ring

/-- For `s > 0`, the phase average equals the shifted kernel integral. -/
theorem Pfree_time_eq {σ s : ℝ} {φ : Phase → ℝ} (hs : 0 < s) (z : Phase) :
    Pfree σ s φ z = ∫ q : Phase, gam σ s q * φ ((z.1 + s • z.2, z.2) + q) := by
  unfold Pfree
  rw [if_pos hs]
  rfl

/-- The x-gradient term of `pdeOp` in terms of the kernel integral. -/
theorem value_x {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {φ : Phase → ℝ} (hφS : PhaseSmooth φ)
    (z : Phase) :
    inner ℝ z.2 (gradient (fun x => Pfree σ τ φ (x, z.2)) z.1) =
      ∫ q : Phase, gam σ τ q * fderiv ℝ φ ((z.1 + τ • z.2, z.2) + q)
        (ContinuousLinearMap.inl ℝ Pos Pos z.2) := by
  obtain ⟨C, hC⟩ := (Hx_props hφS).2
  rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply,
    Pfree_fderiv_x_eq hσ hτ hφS z.1 z.2,
    phaseAvg_apply_clm (gam_integrable_gen hσ hτ) (phaseShear τ) (Hx_props hφS).1 hC (z.1, z.2) z.2]
  simp only [phaseAvg, rightCompL_apply, smul_eq_mul, phaseShear_apply]
  rfl

/-- The Laplacian term of `pdeOp` in terms of the kernel integral. -/
theorem value_lap {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {φ : Phase → ℝ} (hφS : PhaseSmooth φ)
    (z : Phase) :
    Laplacian.laplacian (fun v => Pfree σ τ φ (z.1, v)) z.2 =
      ∫ q : Phase, gam σ τ q * (‖Wv σ τ q.1 q.2‖ ^ 2 - 6 / (σ * τ)) *
        φ (phaseShear τ z + q) := by
  rw [Pfree_laplacian_v hσ hτ hφS z.1 z.2]
  simp only [phaseAvg, smul_eq_mul]
  exact lap_sum_identity hσ hτ hφS (phaseShear τ z)

/-- Conjunct (1): the τ-derivative of the free transport at `τ > 0` is `pdeOp` with zero field. -/
theorem pfree_hasDerivAt_time (I : Interaction) {φ : Phase → ℝ} (hφS : PhaseSmooth φ) {τ : ℝ}
    (hτ : 0 < τ) (z : Phase) :
    HasDerivAt (fun s => Pfree I.σ s φ z) (pdeOp I (fun _ => 0) (Pfree I.σ τ φ) z) τ := by
  have hσ := I.σ_pos
  have hF := F_hasDerivAt hσ hφS hτ z
  have hEv : (fun s => Pfree I.σ s φ z) =ᶠ[𝓝 τ]
      (fun s => ∫ q : Phase, gam I.σ s q * φ ((z.1 + s • z.2, z.2) + q)) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hτ) (fun s hs => Pfree_time_eq hs z)
  refine (hF.congr_of_eventuallyEq hEv).congr_deriv ?_
  have hI2 := piece_x_integrable hσ hτ hφS (z.1 + τ • z.2, z.2) z.2
  have hI1 : Integrable (fun q : Phase => I.σ * gam I.σ τ q *
      (‖(3 / (I.σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2) + (1 / (2 * I.σ * τ)) • q.2‖ ^ 2 -
        6 / (I.σ * τ)) * φ ((z.1 + τ • z.2, z.2) + q)) := by
    refine (piece_lap_integrable hσ hτ hφS (z.1 + τ • z.2, z.2)).const_mul I.σ |>.congr
      (Eventually.of_forall fun q => ?_)
    simp only [Wv]
    ring
  have hx := value_x hσ hτ hφS z
  have hl := value_lap hσ hτ hφS z
  unfold pdeOp
  simp only [inner_zero_left]
  rw [hx, hl, ← integral_const_mul, integral_add hI1 hI2, add_comm]
  congr 1
  · simp
  · congr 1
    funext q
    simp only [Wv, phaseShear_apply]
    ring


/-- A Lipschitz bound for a phase function with bounded derivative. -/
theorem lip_of_ps {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : Phase → G}
    (hg : PhaseSmooth g) : ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : Phase, ‖g a - g b‖ ≤ L * ‖a - b‖ := by
  obtain ⟨C, hC⟩ := phaseSmooth_fderiv_bound hg
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hd : Differentiable ℝ g := hg.1.differentiable (by simp)
  exact ⟨C, hC0, fun a b => Convex.norm_image_sub_le_of_norm_fderiv_le (f := g) (s := univ)
    (fun x _ => hd x) (fun x _ => hC x) convex_univ (mem_univ _) (mem_univ _)⟩

/-- The shear displacement is controlled by the shift and the kernel variables. -/
theorem shear_sub_norm {τ : ℝ} (hτ0 : 0 ≤ τ) (z q : Phase) :
    ‖phaseShear τ z + q - z‖ ≤ τ * ‖z.2‖ + (‖q.1‖ + ‖q.2‖) := by
  have e : phaseShear τ z + q - z = (τ • z.2 + q.1, q.2) := by
    rw [phaseShear_apply]
    ext <;> simp <;> abel
  rw [e, Prod.norm_def]
  apply max_le
  · calc ‖τ • z.2 + q.1‖ ≤ ‖τ • z.2‖ + ‖q.1‖ := norm_add_le _ _
      _ = τ * ‖z.2‖ + ‖q.1‖ := by rw [norm_smul, Real.norm_of_nonneg hτ0]
      _ ≤ _ := by linarith [norm_nonneg q.2]
  · linarith [mul_nonneg hτ0 (norm_nonneg z.2), norm_nonneg q.1]

/-- First moment of the kernel, uniformly for `τ ∈ (0, 1]`, with the square-root rate. -/
theorem first_moment {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Ioc (0:ℝ) 1,
      Integrable (fun q : Phase => gam σ τ q * (‖q.1‖ + ‖q.2‖)) ∧
      ∫ q : Phase, gam σ τ q * (‖q.1‖ + ‖q.2‖) ≤ C * Real.sqrt τ := by
  obtain ⟨C0, hC0, h1⟩ := gam_moments σ hσ 1 0
  obtain ⟨C1, hC1, h2⟩ := gam_moments σ hσ 0 1
  refine ⟨2 * C0 + 2 * C1, by positivity, fun τ hτ => ?_⟩
  have hτ0 : 0 < τ := hτ.1
  have hτ1 : τ ≤ 1 := hτ.2
  obtain ⟨i1, e1⟩ := h1 τ hτ
  obtain ⟨i2, e2⟩ := h2 τ hτ
  simp only [pow_one, pow_zero, mul_one, one_mul] at i1 e1 i2 e2
  have hs0 : 0 < τ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hτ0 _
  have ht0 : 0 < τ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hτ0 _
  have hst : τ ^ (3 / 2 : ℝ) ≤ τ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (by norm_num)
  rw [Real.sqrt_eq_rpow]
  set s : ℝ := τ ^ (3 / 2 : ℝ) with hs
  set t : ℝ := τ ^ (1 / 2 : ℝ) with ht
  have hJ : ∀ q : Phase, 1 ≤ jb q.2 ^ 4 := by
    intro q
    rw [jb_pow_four]
    nlinarith [sq_nonneg ‖q.2‖]
  have hH : Integrable (fun q : Phase => s * (‖q.1 - (τ / 2) • q.2‖ / s * jb q.2 ^ 4 * gam σ τ q) +
      2 * t * (‖q.2‖ / t * jb q.2 ^ 4 * gam σ τ q)) :=
    (i1.const_mul s).add (i2.const_mul (2 * t))
  have hpt : ∀ q : Phase, gam σ τ q * (‖q.1‖ + ‖q.2‖) ≤ s * (‖q.1 - (τ / 2) • q.2‖ / s * jb q.2 ^ 4 * gam σ τ q) +
      2 * t * (‖q.2‖ / t * jb q.2 ^ 4 * gam σ τ q) := by
    intro q
    have hg := gam_nonneg σ τ hσ hτ0 q
    have ha : 0 ≤ ‖q.1 - (τ / 2) • q.2‖ := norm_nonneg _
    have hb : 0 ≤ ‖q.2‖ := norm_nonneg _
    have e3 : s * (‖q.1 - (τ / 2) • q.2‖ / s * jb q.2 ^ 4 * gam σ τ q) =
        ‖q.1 - (τ / 2) • q.2‖ * jb q.2 ^ 4 * gam σ τ q := by
      field_simp
    have e4 : 2 * t * (‖q.2‖ / t * jb q.2 ^ 4 * gam σ τ q) = 2 * (‖q.2‖ * jb q.2 ^ 4 * gam σ τ q) := by
      field_simp
    rw [e3, e4]
    have h1' : ‖q.1‖ ≤ ‖q.1 - (τ / 2) • q.2‖ + ‖q.2‖ := by
      have := norm_sub_norm_le q.1 ((τ / 2) • q.2)
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ τ / 2)] at this
      nlinarith [norm_nonneg q.2]
    have hJ' := hJ q
    nlinarith [mul_nonneg hg ha, mul_nonneg hg hb, mul_le_mul_of_nonneg_left hJ' (mul_nonneg hg ha),
      mul_le_mul_of_nonneg_left hJ' (mul_nonneg hg hb), mul_le_mul_of_nonneg_left h1' hg]
  have hmeas : Continuous (fun q : Phase => gam σ τ q * (‖q.1‖ + ‖q.2‖)) :=
    (gam_differentiable σ τ).continuous.mul (by fun_prop)
  have hint : Integrable (fun q : Phase => gam σ τ q * (‖q.1‖ + ‖q.2‖)) := by
    refine Integrable.mono' hH hmeas.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gam_nonneg σ τ hσ hτ0 q) (by positivity))]
    exact hpt q
  refine ⟨hint, ?_⟩
  have hle : ∫ q : Phase, gam σ τ q * (‖q.1‖ + ‖q.2‖) ≤ ∫ q : Phase, (s * (‖q.1 - (τ / 2) • q.2‖ / s * jb q.2 ^ 4 * gam σ τ q) +
      2 * t * (‖q.2‖ / t * jb q.2 ^ 4 * gam σ τ q)) :=
    integral_mono_of_nonneg (Eventually.of_forall fun q =>
      mul_nonneg (gam_nonneg σ τ hσ hτ0 q) (by positivity)) hH (Eventually.of_forall hpt)
  rw [integral_add (i1.const_mul s) (i2.const_mul (2 * t)), integral_const_mul, integral_const_mul] at hle
  have hA := mul_le_mul_of_nonneg_left e1 hs0.le
  have hB := mul_le_mul_of_nonneg_left e2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht0.le)
  have hC := mul_le_mul_of_nonneg_right hst hC0
  nlinarith [mul_nonneg ht0.le hC0, mul_nonneg ht0.le hC1]

/-- Pointwise approximation bound for the kernel average at `τ ∈ [0, 1]`. -/
theorem ai_bound_all {σ : ℝ} (hσ : 0 < σ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ψ : ℝ × Phase → F} (hΨc : Continuous Ψ) {B L ε C : ℝ}
    (hB : ∀ τ ∈ Icc (0:ℝ) 2, ∀ w : Phase, ‖Ψ (τ, w)‖ ≤ B)
    (hL0 : 0 ≤ L) (hL : ∀ a b : Phase, ‖Ψ (0, a) - Ψ (0, b)‖ ≤ L * ‖a - b‖)
    (hε0 : 0 ≤ ε) (hε : ∀ τ ∈ Icc (0:ℝ) 1, ∀ w : Phase, ‖Ψ (τ, w) - Ψ (0, w)‖ ≤ ε * τ)
    (hC0 : 0 ≤ C) (hM : ∀ τ ∈ Ioc (0:ℝ) 1, Integrable (fun q : Phase => gam σ τ q * (‖q.1‖ + ‖q.2‖)) ∧
        ∫ q : Phase, gam σ τ q * (‖q.1‖ + ‖q.2‖) ≤ C * Real.sqrt τ)
    {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) (z : Phase) :
    ‖(if 0 < τ then ∫ q : Phase, gam σ τ q • Ψ (τ, phaseShear τ z + q) else Ψ (0, z)) - Ψ (0, z)‖
      ≤ ε * τ + L * τ * ‖z.2‖ + L * (C * Real.sqrt τ) := by
  obtain ⟨hτ0, hτ1⟩ := hτ
  rcases hτ0.lt_or_eq with hpos | hzero
  · rw [if_pos hpos]
    have hc : Continuous (fun q : Phase => Ψ (τ, phaseShear τ z + q)) :=
      hΨc.comp (continuous_const.prodMk (continuous_const.add continuous_id))
    have hint1 : Integrable (fun q : Phase => gam σ τ q • Ψ (τ, phaseShear τ z + q)) :=
      integrable_smul_of_bdd (gam_integrable_gen hσ hpos) hc
        (fun q => hB τ ⟨hτ0, by linarith⟩ _)
    have hint0 : Integrable (fun q : Phase => gam σ τ q • Ψ (0, z)) :=
      (gam_integrable_gen hσ hpos).smul_const _
    have hsmul : ∫ q : Phase, gam σ τ q • Ψ (0, z) = Ψ (0, z) := by
      rw [integral_smul_const, gam_integral σ τ hσ hpos, one_smul]
    have hdiff : (∫ q : Phase, gam σ τ q • Ψ (τ, phaseShear τ z + q)) - Ψ (0, z) =
        ∫ q : Phase, (gam σ τ q • Ψ (τ, phaseShear τ z + q) - gam σ τ q • Ψ (0, z)) := by
      rw [integral_sub hint1 hint0, hsmul]
    have hpt : ∀ q : Phase, ‖gam σ τ q • Ψ (τ, phaseShear τ z + q) - gam σ τ q • Ψ (0, z)‖ ≤
        gam σ τ q * (ε * τ + L * τ * ‖z.2‖) + L * (gam σ τ q * (‖q.1‖ + ‖q.2‖)) := by
      intro q
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (gam_nonneg σ τ hσ hpos q)]
      have h1 := hε τ ⟨hτ0, hτ1⟩ (phaseShear τ z + q)
      have h2 := hL (phaseShear τ z + q) z
      have h3 := mul_le_mul_of_nonneg_left (shear_sub_norm hτ0 z q) hL0
      have h4 : ‖Ψ (τ, phaseShear τ z + q) - Ψ (0, z)‖ ≤
          ‖Ψ (τ, phaseShear τ z + q) - Ψ (0, phaseShear τ z + q)‖ +
            ‖Ψ (0, phaseShear τ z + q) - Ψ (0, z)‖ := by
        have := norm_add_le (Ψ (τ, phaseShear τ z + q) - Ψ (0, phaseShear τ z + q))
          (Ψ (0, phaseShear τ z + q) - Ψ (0, z))
        rwa [sub_add_sub_cancel] at this
      have e5 : L * (τ * ‖z.2‖ + (‖q.1‖ + ‖q.2‖)) = L * τ * ‖z.2‖ + L * (‖q.1‖ + ‖q.2‖) := by ring
      have hX : ‖Ψ (τ, phaseShear τ z + q) - Ψ (0, z)‖ ≤
          ε * τ + L * τ * ‖z.2‖ + L * (‖q.1‖ + ‖q.2‖) := by
        linarith
      calc gam σ τ q * ‖Ψ (τ, phaseShear τ z + q) - Ψ (0, z)‖
          ≤ gam σ τ q * (ε * τ + L * τ * ‖z.2‖ + L * (‖q.1‖ + ‖q.2‖)) :=
            mul_le_mul_of_nonneg_left hX (gam_nonneg σ τ hσ hpos q)
        _ = gam σ τ q * (ε * τ + L * τ * ‖z.2‖) + L * (gam σ τ q * (‖q.1‖ + ‖q.2‖)) := by ring
    have hgint : Integrable (fun q : Phase => gam σ τ q * (ε * τ + L * τ * ‖z.2‖) +
        L * (gam σ τ q * (‖q.1‖ + ‖q.2‖))) :=
      ((gam_integrable_gen hσ hpos).mul_const _).add ((hM τ ⟨hpos, hτ1⟩).1.const_mul L)
    rw [hdiff]
    calc ‖∫ q : Phase, (gam σ τ q • Ψ (τ, phaseShear τ z + q) - gam σ τ q • Ψ (0, z))‖
        ≤ ∫ q : Phase, (gam σ τ q * (ε * τ + L * τ * ‖z.2‖) +
            L * (gam σ τ q * (‖q.1‖ + ‖q.2‖))) :=
          norm_integral_le_of_norm_le hgint (Eventually.of_forall hpt)
      _ = (ε * τ + L * τ * ‖z.2‖) + L * ∫ q : Phase, gam σ τ q * (‖q.1‖ + ‖q.2‖) := by
          rw [integral_add ((gam_integrable_gen hσ hpos).mul_const _)
            ((hM τ ⟨hpos, hτ1⟩).1.const_mul L), integral_mul_const, integral_const_mul,
            gam_integral σ τ hσ hpos, one_mul]
      _ ≤ (ε * τ + L * τ * ‖z.2‖) + L * (C * Real.sqrt τ) := by
          have := (hM τ ⟨hpos, hτ1⟩).2
          linarith [mul_le_mul_of_nonneg_left this hL0]
      _ = ε * τ + L * τ * ‖z.2‖ + L * (C * Real.sqrt τ) := by ring
  · rw [← hzero]
    simp

/-- Joint continuity on `[0,1] × Phase` of the kernel averages of a bounded function `Ψ`. -/
theorem ai_continuousOn {σ : ℝ} (hσ : 0 < σ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ψ : ℝ × Phase → F} (hΨc : Continuous Ψ) {B L ε : ℝ}
    (hB : ∀ τ ∈ Icc (0:ℝ) 2, ∀ w : Phase, ‖Ψ (τ, w)‖ ≤ B)
    (hL0 : 0 ≤ L) (hL : ∀ a b : Phase, ‖Ψ (0, a) - Ψ (0, b)‖ ≤ L * ‖a - b‖)
    (hε0 : 0 ≤ ε) (hε : ∀ τ ∈ Icc (0:ℝ) 1, ∀ w : Phase, ‖Ψ (τ, w) - Ψ (0, w)‖ ≤ ε * τ) :
    ContinuousOn (fun p : ℝ × Phase => if 0 < p.1 then
      ∫ q : Phase, gam σ p.1 q • Ψ (p.1, phaseShear p.1 p.2 + q) else Ψ (0, p.2))
      (Icc 0 1 ×ˢ univ) := by
  obtain ⟨C, hC0, hM⟩ := first_moment hσ
  intro p0 hp0
  obtain ⟨hp0τ, -⟩ := hp0
  rcases hp0τ.1.lt_or_eq with hpos | hzero
  · have hτ1 : p0.1 ≤ 1 := hp0τ.2
    obtain ⟨K, lam, hlam, hK0, hdom⟩ := gam_unif_dom hσ (show 0 < p0.1 / 2 by linarith)
      (show p0.1 / 2 ≤ 2 * p0.1 by linarith)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, by norm_num⟩ 0)
    have hcont : ContinuousAt (fun p : ℝ × Phase => ∫ q : Phase, gam σ p.1 q • Ψ (p.1, phaseShear p.1 p.2 + q)) p0 := by
      refine continuousAt_of_dominated (bound := fun q : Phase => (K * B) *
        ((1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) * Real.exp (-lam * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)))) ?_ ?_
        ((integrable_one_add_gauss hlam).const_mul (K * B)) ?_
      · refine Eventually.of_forall fun p => ?_
        have hc : Continuous (fun q : Phase => gam σ p.1 q • Ψ (p.1, phaseShear p.1 p.2 + q)) :=
          (gam_differentiable σ p.1).continuous.smul
            (hΨc.comp (continuous_const.prodMk (continuous_const.add continuous_id)))
        exact hc.aestronglyMeasurable
      · have hN : ∀ᶠ p in 𝓝 p0, p.1 ∈ Ioo (p0.1 / 2) (2 * p0.1) :=
          (continuous_fst.tendsto p0).eventually (Ioo_mem_nhds (by linarith) (by linarith))
        filter_upwards [hN] with p hp
        refine Eventually.of_forall fun q => ?_
        have hp1 : p.1 ∈ Icc (p0.1 / 2) (2 * p0.1) := ⟨hp.1.le, hp.2.le⟩
        have hg : gam σ p.1 q ≤ K * Real.exp (-lam * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) := by
          simpa only [Prod.mk.eta] using hdom p.1 hp1 q.1 q.2
        have hgn : 0 ≤ gam σ p.1 q := gam_nonneg σ p.1 hσ (by linarith [hp.1]) q
        have hΨb : ‖Ψ (p.1, phaseShear p.1 p.2 + q)‖ ≤ B :=
          hB p.1 ⟨by linarith [hp.1], by linarith [hp.2]⟩ _
        have hex : 0 ≤ Real.exp (-lam * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) := (Real.exp_pos _).le
        have h1E : (1 : ℝ) ≤ 1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := by
          nlinarith [sq_nonneg ‖q.1‖, sq_nonneg ‖q.2‖]
        rw [norm_smul, Real.norm_of_nonneg hgn]
        have hKB : 0 ≤ K * B := mul_nonneg hK0 hB0
        calc gam σ p.1 q * ‖Ψ (p.1, phaseShear p.1 p.2 + q)‖
            ≤ (K * Real.exp (-lam * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) * B :=
              mul_le_mul hg hΨb (norm_nonneg _) (mul_nonneg hK0 hex)
          _ ≤ (K * B) * ((1 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) *
                Real.exp (-lam * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) := by
              have := mul_le_mul_of_nonneg_right h1E hex
              nlinarith [mul_le_mul_of_nonneg_left this hKB]
      · refine Eventually.of_forall fun q => ?_
        have hgd : ContinuousAt (fun s : ℝ => gam σ s q) p0.1 := by
          have := (gam_deriv_tau hσ hpos q.1 q.2).continuousAt
          simpa only [Prod.mk.eta] using this
        have hg' : ContinuousAt (fun p : ℝ × Phase => gam σ p.1 q) p0 :=
          hgd.comp continuous_fst.continuousAt
        have hsh : Continuous (fun p : ℝ × Phase => phaseShear p.1 p.2) := by
          simp only [phaseShear_apply]
          fun_prop
        have hT : Continuous (fun p : ℝ × Phase => (p.1, phaseShear p.1 p.2 + q)) :=
          continuous_fst.prodMk (hsh.add continuous_const)
        have hΨ' : ContinuousAt (fun p : ℝ × Phase => Ψ (p.1, phaseShear p.1 p.2 + q)) p0 :=
          (hΨc.comp hT).continuousAt
        exact hg'.smul hΨ'
    have hev : ∀ᶠ p in 𝓝 p0, 0 < p.1 := (continuous_fst.tendsto p0).eventually (lt_mem_nhds hpos)
    have hev2 : (fun p : ℝ × Phase => if 0 < p.1 then
        ∫ q : Phase, gam σ p.1 q • Ψ (p.1, phaseShear p.1 p.2 + q) else Ψ (0, p.2)) =ᶠ[𝓝 p0]
        (fun p : ℝ × Phase => ∫ q : Phase, gam σ p.1 q • Ψ (p.1, phaseShear p.1 p.2 + q)) :=
      hev.mono fun p hp => if_pos hp
    exact (hcont.congr_of_eventuallyEq hev2).continuousWithinAt
  · have hnot : ¬ (0 < p0.1) := by rw [← hzero]; exact lt_irrefl 0
    unfold ContinuousWithinAt
    refine tendsto_sub_nhds_zero_iff.1 ?_
    dsimp only
    rw [if_neg hnot]
    apply squeeze_zero_norm' (a := fun p : ℝ × Phase => ε * p.1 + L * p.1 * ‖p.2.2‖ +
      L * (C * Real.sqrt p.1) + L * ‖p.2 - p0.2‖)
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have hp1 : p.1 ∈ Icc (0:ℝ) 1 := hp.1
      have h1 := ai_bound_all hσ hΨc hB hL0 hL hε0 hε hC0 (fun τ hτ => hM τ hτ) hp1 p.2
      have h2 := hL p.2 p0.2
      have h3 : ‖(if 0 < p.1 then ∫ q : Phase, gam σ p.1 q • Ψ (p.1, phaseShear p.1 p.2 + q)
          else Ψ (0, p.2)) - Ψ (0, p0.2)‖ ≤
          ‖(if 0 < p.1 then ∫ q : Phase, gam σ p.1 q • Ψ (p.1, phaseShear p.1 p.2 + q)
          else Ψ (0, p.2)) - Ψ (0, p.2)‖ + ‖Ψ (0, p.2) - Ψ (0, p0.2)‖ := by
        have := norm_add_le ((if 0 < p.1 then ∫ q : Phase, gam σ p.1 q • Ψ (p.1, phaseShear p.1 p.2 + q)
          else Ψ (0, p.2)) - Ψ (0, p.2)) (Ψ (0, p.2) - Ψ (0, p0.2))
        rwa [sub_add_sub_cancel] at this
      linarith
    · have hgc : Continuous (fun p : ℝ × Phase => ε * p.1 + L * p.1 * ‖p.2.2‖ +
          L * (C * Real.sqrt p.1) + L * ‖p.2 - p0.2‖) := by
        have hs : Continuous (fun p : ℝ × Phase => Real.sqrt p.1) :=
          Real.continuous_sqrt.comp continuous_fst
        fun_prop
      have := (hgc.tendsto p0).mono_left (nhdsWithin_le_nhds (s := Icc (0:ℝ) 1 ×ˢ univ))
      have hg0 : (ε * p0.1 + L * p0.1 * ‖p0.2.2‖ + L * (C * Real.sqrt p0.1) + L * ‖p0.2 - p0.2‖) = 0 := by
        rw [← hzero]
        simp
      rwa [hg0] at this


/-- The free transport equals the piecewise kernel average, written as an `if`. -/
theorem Pfree_eq_ite_fun {σ : ℝ} (φ : Phase → ℝ) (p : ℝ × Phase) :
    Pfree σ p.1 φ p.2 = if 0 < p.1 then
      ∫ q : Phase, gam σ p.1 q • φ (phaseShear p.1 p.2 + q) else φ p.2 := by
  unfold Pfree
  by_cases h : 0 < p.1
  · rw [if_pos h, if_pos h]
    congr 1
  · rw [if_neg h, if_neg h]

/-- Shear matrix as an affine function of the time parameter. -/
theorem phaseShear_eq_affine (τ : ℝ) :
    phaseShear τ = ContinuousLinearMap.id ℝ Phase +
      τ • ((ContinuousLinearMap.inl ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ Pos Pos)) := by
  refine ContinuousLinearMap.ext fun z => Prod.ext ?_ ?_ <;> simp [phaseShear_apply]

theorem phaseShear_zero_comp_inr :
    (phaseShear 0).comp (ContinuousLinearMap.inr ℝ Pos Pos) = ContinuousLinearMap.inr ℝ Pos Pos :=
  ContinuousLinearMap.ext fun b => phaseShear_zero_inr b

/-- The difference of shears applied to `inr b` is `τ` times `inl b`. -/
theorem phaseShear_inr_sub (τ : ℝ) (b : Pos) :
    phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos b) -
      phaseShear 0 (ContinuousLinearMap.inr ℝ Pos Pos b) =
      τ • ContinuousLinearMap.inl ℝ Pos Pos b := by
  rw [phaseShear_apply, phaseShear_apply]
  ext <;> simp

/-- The bound on the difference of the composed shears. -/
theorem shear_comp_sub_norm (τ : ℝ) (hτ0 : 0 ≤ τ) :
    ‖(phaseShear τ).comp (ContinuousLinearMap.inr ℝ Pos Pos) -
      (phaseShear 0).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖ ≤
        τ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro b
  have h := phaseShear_inr_sub τ b
  change ‖phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos b) -
    phaseShear 0 (ContinuousLinearMap.inr ℝ Pos Pos b)‖ ≤ _
  rw [h, norm_smul, Real.norm_of_nonneg hτ0]
  have := (ContinuousLinearMap.inl ℝ Pos Pos).le_opNorm b
  nlinarith [norm_nonneg b]

/-- Pointwise derivative of the test function in the x direction at fixed `v`. -/
theorem fderiv_slice_x {φ : Phase → ℝ} (hS : PhaseSmooth φ) (x v : Pos) :
    fderiv ℝ (fun w : Pos => φ (w, v)) x = rightCompL (ContinuousLinearMap.inl ℝ Pos Pos)
      (fderiv ℝ φ (x, v)) := by
  have h1 : HasFDerivAt (fun w : Pos => ((w, v) : Phase)) (ContinuousLinearMap.inl ℝ Pos Pos) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)
  have h2 : HasFDerivAt φ (fderiv ℝ φ (x, v)) (x, v) :=
    ((hS.1.differentiable (by simp)) (x, v)).hasFDerivAt
  have h3 := h2.comp x h1
  rw [show (fun w : Pos => φ (w, v)) = φ ∘ (fun w : Pos => ((w, v) : Phase)) from rfl, h3.fderiv,
    rightCompL_apply]

/-- Pointwise derivative of the test function in the v direction at fixed `x`. -/
theorem fderiv_slice_v {φ : Phase → ℝ} (hS : PhaseSmooth φ) (x v : Pos) :
    fderiv ℝ (fun w : Pos => φ (x, w)) v = rightCompL (ContinuousLinearMap.inr ℝ Pos Pos)
      (fderiv ℝ φ (x, v)) := by
  have h1 : HasFDerivAt (fun w : Pos => ((x, w) : Phase)) (ContinuousLinearMap.inr ℝ Pos Pos) v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  have h2 : HasFDerivAt φ (fderiv ℝ φ (x, v)) (x, v) :=
    ((hS.1.differentiable (by simp)) (x, v)).hasFDerivAt
  have h3 := h2.comp v h1
  rw [show (fun w : Pos => φ (x, w)) = φ ∘ (fun w : Pos => ((x, w) : Phase)) from rfl, h3.fderiv,
    rightCompL_apply]

/-- Lipschitz bound for the composition of a fixed CLM with the derivative of a phase function. -/
theorem rcl_lip {φ : Phase → ℝ} (hS : PhaseSmooth φ) (L : Pos →L[ℝ] Phase) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : Phase,
      ‖rightCompL L (fderiv ℝ φ a) - rightCompL L (fderiv ℝ φ b)‖ ≤ K * ‖a - b‖ := by
  obtain ⟨Lf, hLf0, hLf⟩ := lip_of_ps (phaseSmooth_fderiv hS)
  let R : (Phase →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] ℝ) := rightCompL L
  refine ⟨‖R‖ * Lf, mul_nonneg (norm_nonneg R) hLf0, fun a b => ?_⟩
  rw [← map_sub]
  calc ‖R (fderiv ℝ φ a - fderiv ℝ φ b)‖
      ≤ ‖R‖ * ‖fderiv ℝ φ a - fderiv ℝ φ b‖ := R.le_opNorm _
    _ ≤ ‖R‖ * (Lf * ‖a - b‖) := mul_le_mul_of_nonneg_left (hLf a b) (norm_nonneg R)
    _ = _ := by ring

/-- Uniform bound for the x- or v-slice derivative operator. -/
theorem rcl_bound {φ : Phase → ℝ} (hS : PhaseSmooth φ) (L : Pos →L[ℝ] Phase) :
    ∃ C : ℝ, ∀ w : Phase, ‖rightCompL L (fderiv ℝ φ w)‖ ≤ C := by
  obtain ⟨Cf, hCf⟩ := phaseSmooth_fderiv_bound hS
  let R : (Phase →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] ℝ) := rightCompL L
  exact ⟨‖R‖ * Cf, fun w => (R.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hCf w) (norm_nonneg R))⟩

/-- Norm of the composed shear, uniformly for `τ ≥ 0`. -/
theorem N_norm_le {τ : ℝ} (hτ0 : 0 ≤ τ) :
    ‖(phaseShear τ).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖ ≤
      ‖ContinuousLinearMap.inr ℝ Pos Pos‖ + τ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ := by
  have h := shear_comp_sub_norm τ hτ0
  rw [phaseShear_zero_comp_inr] at h
  have := norm_sub_norm_le ((phaseShear τ).comp (ContinuousLinearMap.inr ℝ Pos Pos))
    (ContinuousLinearMap.inr ℝ Pos Pos)
  linarith

/-- Continuity of the v-direction composed-shear slice in `(τ, w)`. -/
theorem psi_v_continuous {φ : Phase → ℝ} (hS : PhaseSmooth φ) :
    Continuous (fun p : ℝ × Phase => (fderiv ℝ φ p.2).comp
      ((phaseShear p.1).comp (ContinuousLinearMap.inr ℝ Pos Pos))) := by
  have hτ : Continuous (fun τ : ℝ => phaseShear τ) := by
    simp_rw [phaseShear_eq_affine]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hN : Continuous (fun p : ℝ × Phase => (phaseShear p.1).comp (ContinuousLinearMap.inr ℝ Pos Pos)) :=
    (hτ.comp continuous_fst).clm_comp continuous_const
  exact ((phaseSmooth_fderiv hS).1.continuous.comp continuous_snd).clm_comp hN

theorem conj4 (I : Interaction) {φ : Phase → ℝ} (hφ : IsPhaseTest I.geom φ) :
    ContinuousOn (fun p : ℝ × Phase => Pfree I.σ p.1 φ p.2) (Icc 0 1 ×ˢ univ) := by
  have hS := phaseSmooth_of_test hφ
  obtain ⟨Lφ, hL0, hLφ⟩ := lip_of_ps hS
  obtain ⟨Bφ, hBφ⟩ := phaseSmooth_bound hS
  have hΨc : Continuous (fun p : ℝ × Phase => φ p.2) := hS.1.continuous.comp continuous_snd
  have hc := ai_continuousOn I.σ_pos (F := ℝ) hΨc (B := Bφ) (fun _ _ w => hBφ w) hL0 hLφ
    (ε := 0) le_rfl (fun _ _ w => by simp)
  exact hc.congr fun p _ => Pfree_eq_ite_fun φ p

theorem conj5 (I : Interaction) {φ : Phase → ℝ} (hφ : IsPhaseTest I.geom φ) :
    ContinuousOn (fun p : ℝ × Phase => gradient (fun x => Pfree I.σ p.1 φ (x, p.2.2)) p.2.1)
      (Icc 0 1 ×ˢ univ) := by
  have hS := phaseSmooth_of_test hφ
  have hΨc : Continuous (fun p : ℝ × Phase =>
      rightCompL (ContinuousLinearMap.inl ℝ Pos Pos) (fderiv ℝ φ p.2)) :=
    (rightCompL (ContinuousLinearMap.inl ℝ Pos Pos) :
      (Phase →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] ℝ)).continuous.comp
        ((phaseSmooth_fderiv hS).1.continuous.comp continuous_snd)
  obtain ⟨Cx, hCx⟩ := rcl_bound hS (ContinuousLinearMap.inl ℝ Pos Pos)
  obtain ⟨K, hK0, hK⟩ := rcl_lip hS (ContinuousLinearMap.inl ℝ Pos Pos)
  have hc := ai_continuousOn I.σ_pos (F := Pos →L[ℝ] ℝ) hΨc (B := Cx) (fun _ _ w => hCx w) hK0
    (fun a b => hK a b) (ε := 0) le_rfl (fun _ _ w => by simp)
  have hcomp := (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn hc
  refine hcomp.congr fun p hp => ?_
  simp only [Function.comp_apply]
  by_cases hpos : 0 < p.1
  · rw [if_pos hpos]
    unfold gradient
    rw [Pfree_fderiv_x_eq I.σ_pos hpos hS p.2.1 p.2.2]
    rfl
  · have h0 : p.1 = 0 := le_antisymm (not_lt.1 hpos) hp.1.1
    rw [if_neg hpos]
    unfold gradient
    congr 1
    have hPf : ∀ x v : Pos, Pfree I.σ p.1 φ (x, v) = φ (x, v) := by
      intro x v
      unfold Pfree
      rw [if_neg (by rw [h0]; exact lt_irrefl 0)]
    simp only [hPf]
    exact fderiv_slice_x hS p.2.1 p.2.2

theorem conj6 (I : Interaction) {φ : Phase → ℝ} (hφ : IsPhaseTest I.geom φ) :
    ContinuousOn (fun p : ℝ × Phase => gradient (fun v => Pfree I.σ p.1 φ (p.2.1, v)) p.2.2)
      (Icc 0 1 ×ˢ univ) := by
  have hS := phaseSmooth_of_test hφ
  have hΨc := psi_v_continuous hS
  obtain ⟨Cf, hCf⟩ := phaseSmooth_fderiv_bound hS
  have hCf0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf 0)
  obtain ⟨K, hK0, hK⟩ := rcl_lip hS (ContinuousLinearMap.inr ℝ Pos Pos)
  have hB : ∀ τ ∈ Icc (0:ℝ) 2, ∀ w : Phase,
      ‖(fderiv ℝ φ w).comp ((phaseShear τ).comp (ContinuousLinearMap.inr ℝ Pos Pos))‖ ≤
        Cf * (‖ContinuousLinearMap.inr ℝ Pos Pos‖ + 2 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖) := by
    intro τ hτ w
    calc ‖(fderiv ℝ φ w).comp ((phaseShear τ).comp (ContinuousLinearMap.inr ℝ Pos Pos))‖
        ≤ ‖fderiv ℝ φ w‖ * ‖(phaseShear τ).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Cf * (‖ContinuousLinearMap.inr ℝ Pos Pos‖ + 2 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖) := by
          apply mul_le_mul (hCf w) _ (norm_nonneg _) hCf0
          refine (N_norm_le hτ.1).trans ?_
          have : τ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ ≤ 2 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ :=
            mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)
          linarith
  have hL : ∀ a b : Phase, ‖(fderiv ℝ φ a).comp ((phaseShear 0).comp (ContinuousLinearMap.inr ℝ Pos Pos)) -
      (fderiv ℝ φ b).comp ((phaseShear 0).comp (ContinuousLinearMap.inr ℝ Pos Pos))‖ ≤
        K * ‖a - b‖ := by
    intro a b
    rw [phaseShear_zero_comp_inr]
    simpa only [rightCompL_apply] using hK a b
  have hε : ∀ τ ∈ Icc (0:ℝ) 1, ∀ w : Phase,
      ‖(fderiv ℝ φ w).comp ((phaseShear τ).comp (ContinuousLinearMap.inr ℝ Pos Pos)) -
        (fderiv ℝ φ w).comp ((phaseShear 0).comp (ContinuousLinearMap.inr ℝ Pos Pos))‖ ≤
          (Cf * ‖ContinuousLinearMap.inl ℝ Pos Pos‖) * τ := by
    intro τ hτ w
    rw [← ContinuousLinearMap.comp_sub]
    calc ‖(fderiv ℝ φ w).comp ((phaseShear τ).comp (ContinuousLinearMap.inr ℝ Pos Pos) -
          (phaseShear 0).comp (ContinuousLinearMap.inr ℝ Pos Pos))‖
        ≤ ‖fderiv ℝ φ w‖ * ‖(phaseShear τ).comp (ContinuousLinearMap.inr ℝ Pos Pos) -
            (phaseShear 0).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Cf * (τ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖) :=
          mul_le_mul (hCf w) (shear_comp_sub_norm τ hτ.1) (norm_nonneg _) hCf0
      _ = (Cf * ‖ContinuousLinearMap.inl ℝ Pos Pos‖) * τ := by ring
  have hc := ai_continuousOn I.σ_pos (F := Pos →L[ℝ] ℝ) hΨc (B := Cf * (‖ContinuousLinearMap.inr ℝ Pos Pos‖ + 2 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖))
    hB hK0 hL (ε := Cf * ‖ContinuousLinearMap.inl ℝ Pos Pos‖) (mul_nonneg hCf0 (norm_nonneg _)) hε
  have hcomp := (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn hc
  refine hcomp.congr fun p hp => ?_
  simp only [Function.comp_apply]
  by_cases hpos : 0 < p.1
  · rw [if_pos hpos]
    unfold gradient
    rw [Pfree_fderiv_v_eq I.σ_pos hpos (hp.1.2) hS p.2.1 p.2.2]
    rfl
  · have h0 : p.1 = 0 := le_antisymm (not_lt.1 hpos) hp.1.1
    rw [if_neg hpos]
    unfold gradient
    congr 1
    have hPf : ∀ x v : Pos, Pfree I.σ p.1 φ (x, v) = φ (x, v) := by
      intro x v
      unfold Pfree
      rw [if_neg (by rw [h0]; exact lt_irrefl 0)]
    simp only [hPf]
    rw [fderiv_slice_v hS p.2.1 p.2.2, phaseShear_zero_comp_inr]
    simp only [rightCompL_apply]


/-- Derivative of the evaluation of a vector-valued function at a fixed vector. -/
theorem fderiv_apply_const' {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → (F →L[ℝ] ℝ)} (hG : Differentiable ℝ G)
    (u : F) (w v : E) :
    fderiv ℝ (fun w' => G w' u) w v = fderiv ℝ G w v u := by
  have h := fderiv_clm_apply (hG w) (differentiableAt_const u)
  have e : (fun w' => G w' u) = fun y => (G y) ((fun _ : E => u) y) := rfl
  rw [e, h]
  simp

/-- Norm bound for a bilinear evaluation of a CLM-valued map. -/
theorem hess_norm (M : Phase →L[ℝ] (Phase →L[ℝ] ℝ)) (u v : Phase) :
    ‖M u v‖ ≤ ‖M‖ * ‖u‖ * ‖v‖ :=
  ((M u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (M.le_opNorm u) (norm_nonneg v))

/-- Difference of bilinear diagonal evaluations. -/
theorem hess_diag_diff (M : Phase →L[ℝ] (Phase →L[ℝ] ℝ)) (u v : Phase) :
    ‖M u u - M v v‖ ≤ ‖M‖ * (‖u - v‖ * ‖u‖ + ‖v‖ * ‖u - v‖) := by
  have e : M u u - M v v = M (u - v) u + M v (u - v) := by
    have h1 : (M (u - v)) u = M u u - M v u := by rw [map_sub]; rfl
    have h2 : M v (u - v) = M v u - M v v := by rw [map_sub]
    rw [h1, h2]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := hess_norm M (u - v) u
  have h2 := hess_norm M v (u - v)
  nlinarith [norm_nonneg M]

/-- The distributional Laplacian of a slice of the test function at `τ = 0`. -/
theorem lap_slice_zero {φ : Phase → ℝ} (hS : PhaseSmooth φ) (x v : Pos) :
    Laplacian.laplacian (fun v' : Pos => φ (x, v')) v =
      ∑ i : Fin (Module.finrank ℝ Pos), fderiv ℝ (fderiv ℝ φ) (x, v)
        (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
        (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)) := by
  have hfun : fderiv ℝ (fun v' : Pos => φ (x, v')) =
      fun v' => rightCompL (ContinuousLinearMap.inr ℝ Pos Pos) (fderiv ℝ φ (x, v')) :=
    funext fun v' => fderiv_slice_v hS x v'
  have hd1 : Differentiable ℝ (fun v' : Pos => fderiv ℝ φ (x, v')) :=
    ((phaseSmooth_fderiv hS).1.differentiable (by simp)).comp
      ((differentiable_const x).prodMk differentiable_id)
  have hG : Differentiable ℝ (fderiv ℝ (fun v' : Pos => φ (x, v'))) := by
    rw [hfun]
    exact (rightCompL (ContinuousLinearMap.inr ℝ Pos Pos) :
      (Phase →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] ℝ)).differentiable.comp hd1
  have hdφ : Differentiable ℝ (fderiv ℝ φ) := (phaseSmooth_fderiv hS).1.differentiable (by simp)
  rw [laplacian_eq_fderiv_diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  set b := stdOrthonormalBasis ℝ Pos i with hb
  rw [← fderiv_apply_const' hG b v b]
  have hfun2 : (fun v' : Pos => fderiv ℝ (fun w : Pos => φ (x, w)) v' b) =
      fun v' => fderiv ℝ φ (x, v') (ContinuousLinearMap.inr ℝ Pos Pos b) := by
    funext v'
    rw [hfun]
    simp only [rightCompL_apply]
    rfl
  rw [hfun2]
  have hj : HasFDerivAt (fun v' : Pos => ((x, v') : Phase)) (ContinuousLinearMap.inr ℝ Pos Pos) v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  have hGd : HasFDerivAt (fun w : Phase => fderiv ℝ φ w (ContinuousLinearMap.inr ℝ Pos Pos b))
      (fderiv ℝ (fun w : Phase => fderiv ℝ φ w (ContinuousLinearMap.inr ℝ Pos Pos b)) (x, v)) (x, v) :=
    (((hdφ.clm_apply (differentiable_const _)) (x, v))).hasFDerivAt
  have hcomp := (hGd.comp v hj).fderiv
  rw [show (fun v' : Pos => fderiv ℝ φ (x, v') (ContinuousLinearMap.inr ℝ Pos Pos b)) =
      (fun w : Phase => fderiv ℝ φ w (ContinuousLinearMap.inr ℝ Pos Pos b)) ∘
        (fun v' : Pos => ((x, v') : Phase)) from rfl, hcomp]
  rw [ContinuousLinearMap.comp_apply, fderiv_apply_const' hdφ (ContinuousLinearMap.inr ℝ Pos Pos b) (x, v)
    (ContinuousLinearMap.inr ℝ Pos Pos b)]

/-- The Hessian-diagonal kernel function appearing in the Laplacian formula. -/
noncomputable def lapFun (φ : Phase → ℝ) (τ : ℝ) (w : Phase) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ Pos), fderiv ℝ (fderiv ℝ φ) w
    (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)))
    (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)))

theorem lapFun_zero (φ : Phase → ℝ) (w : Phase) :
    lapFun φ 0 w = ∑ i : Fin (Module.finrank ℝ Pos), fderiv ℝ (fderiv ℝ φ) w
      (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
      (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)) := by
  unfold lapFun
  simp only [phaseShear_zero_inr]

/-- The Laplacian in `v` of the shifted kernel average, for positive time. -/
theorem lap_pos_eq {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {φ : Phase → ℝ} (hS : PhaseSmooth φ)
    (z : Phase) :
    Laplacian.laplacian (fun v => Pfree σ τ φ (z.1, v)) z.2 =
      ∫ q : Phase, gam σ τ q • lapFun φ τ (phaseShear τ z + q) := by
  have hdφ : Differentiable ℝ (fderiv ℝ φ) := (phaseSmooth_fderiv hS).1.differentiable (by simp)
  have hQ : Continuous (fun w : Phase => fderiv ℝ (fderiv ℝ φ) w) :=
    (phaseSmooth_fderiv (phaseSmooth_fderiv hS)).1.continuous
  obtain ⟨C2, hC2⟩ := phaseSmooth_fderiv_bound (phaseSmooth_fderiv hS)
  have hC20 : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0)
  rw [Pfree_laplacian_v hσ hτ hS z.1 z.2]
  simp only [phaseAvg, lapFun, Finset.smul_sum]
  have hint : ∀ i : Fin (Module.finrank ℝ Pos), Integrable (fun q : Phase => gam σ τ q •
      fderiv ℝ (fderiv ℝ φ) (phaseShear τ z + q)
        (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)))
        (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)))) := by
    intro i
    set u := phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
    have hc : Continuous (fun q : Phase => fderiv ℝ (fderiv ℝ φ) (phaseShear τ z + q) u u) :=
      (((hQ.comp (continuous_const.add continuous_id)).clm_apply continuous_const).clm_apply
        continuous_const)
    exact integrable_smul_of_bdd (gam_integrable_gen hσ hτ) hc
      (C := C2 * ‖u‖ * ‖u‖) (fun q => (hess_norm _ _ _).trans
        (mul_le_mul (mul_le_mul (hC2 _) le_rfl (norm_nonneg _) hC20) le_rfl (norm_nonneg _)
          (mul_nonneg hC20 (norm_nonneg _))))
  rw [integral_finsetSum _ (fun i _ => hint i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  funext q
  rw [fderiv_apply_const' hdφ]

theorem phaseShear_cont : Continuous (fun p : ℝ × Phase => phaseShear p.1 p.2) := by
  simp only [phaseShear_apply]
  fun_prop

/-- The shear image of a unit vector is bounded uniformly for `τ ∈ [0, 2]`. -/
theorem shear_basis_norm {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ2 : τ ≤ 2) (b : Pos) (hb : ‖b‖ = 1) :
    ‖phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos b)‖ ≤
      ‖ContinuousLinearMap.inr ℝ Pos Pos‖ + 2 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ := by
  have h1 := ((phaseShear τ).comp (ContinuousLinearMap.inr ℝ Pos Pos)).le_opNorm b
  have h2 := N_norm_le hτ0
  have h3 : ‖phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos b)‖ =
      ‖((phaseShear τ).comp (ContinuousLinearMap.inr ℝ Pos Pos)) b‖ := rfl
  rw [h3]
  rw [hb, mul_one] at h1
  have : τ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ ≤ 2 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ :=
    mul_le_mul_of_nonneg_right hτ2 (norm_nonneg _)
  linarith

/-- The Hessian-diagonal kernel function is jointly continuous. -/
theorem lapFun_cont {φ : Phase → ℝ} (hS : PhaseSmooth φ) :
    Continuous (fun p : ℝ × Phase => lapFun φ p.1 p.2) := by
  have hQ : Continuous (fun w : Phase => fderiv ℝ (fderiv ℝ φ) w) :=
    (phaseSmooth_fderiv (phaseSmooth_fderiv hS)).1.continuous
  unfold lapFun
  refine continuous_finsetSum _ fun i _ => ?_
  have hU : Continuous (fun p : ℝ × Phase =>
      phaseShear p.1 (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))) :=
    phaseShear_cont.comp (continuous_fst.prodMk continuous_const)
  exact ((hQ.comp continuous_snd).clm_apply hU).clm_apply hU

/-- Uniform bound for the Hessian-diagonal kernel function on `τ ∈ [0, 2]`. -/
theorem lapFun_bound {φ : Phase → ℝ} (hS : PhaseSmooth φ) :
    ∃ B : ℝ, ∀ τ ∈ Icc (0:ℝ) 2, ∀ w : Phase, ‖lapFun φ τ w‖ ≤ B := by
  obtain ⟨C2, hC2⟩ := phaseSmooth_fderiv_bound (phaseSmooth_fderiv hS)
  have hC20 : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0)
  have hMu0 : 0 ≤ ‖ContinuousLinearMap.inr ℝ Pos Pos‖ + 2 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ := by
    positivity
  refine ⟨∑ _i : Fin (Module.finrank ℝ Pos), C2 *
    (‖ContinuousLinearMap.inr ℝ Pos Pos‖ + 2 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖) *
    (‖ContinuousLinearMap.inr ℝ Pos Pos‖ + 2 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖), fun τ hτ w => ?_⟩
  unfold lapFun
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hb : ‖stdOrthonormalBasis ℝ Pos i‖ = 1 := std_norm_one i
  have hu := shear_basis_norm hτ.1 hτ.2 (stdOrthonormalBasis ℝ Pos i) hb
  have hM := hC2 w
  exact (hess_norm _ _ _).trans (mul_le_mul (mul_le_mul hM hu (norm_nonneg _) hC20) hu
    (norm_nonneg _) (mul_nonneg hC20 hMu0))

/-- Lipschitz bound of the Hessian-diagonal kernel function at `τ = 0`. -/
theorem lapFun_lip {φ : Phase → ℝ} (hS : PhaseSmooth φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : Phase, ‖lapFun φ 0 a - lapFun φ 0 b‖ ≤ K * ‖a - b‖ := by
  let Lsum : (Phase →L[ℝ] (Phase →L[ℝ] ℝ)) →L[ℝ] ℝ :=
    ∑ i : Fin (Module.finrank ℝ Pos),
      (ContinuousLinearMap.apply ℝ ℝ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))).comp
        (ContinuousLinearMap.apply ℝ (Phase →L[ℝ] ℝ)
          (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)))
  have hPS : PhaseSmooth (fun w => Lsum (fderiv ℝ (fderiv ℝ φ) w)) :=
    phaseSmooth_clm_comp Lsum (phaseSmooth_fderiv (phaseSmooth_fderiv hS))
  have e : ∀ w, lapFun φ 0 w = Lsum (fderiv ℝ (fderiv ℝ φ) w) := by
    intro w
    rw [lapFun_zero]
    simp [Lsum]
  obtain ⟨K, hK0, hK⟩ := lip_of_ps hPS
  refine ⟨K, hK0, fun a b => ?_⟩
  rw [e a, e b]
  exact hK a b

/-- The difference of shears applied to a unit vector is controlled by `τ`. -/
theorem shear_basis_sub {τ : ℝ} (hτ0 : 0 ≤ τ) (b : Pos) (hb : ‖b‖ = 1) :
    ‖phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos b) - phaseShear 0 (ContinuousLinearMap.inr ℝ Pos Pos b)‖ ≤
      τ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ := by
  rw [phaseShear_inr_sub, norm_smul, Real.norm_of_nonneg hτ0]
  have := (ContinuousLinearMap.inl ℝ Pos Pos).le_opNorm b
  rw [hb, mul_one] at this
  exact mul_le_mul_of_nonneg_left this hτ0

/-- Linear-in-time bound for the Hessian-diagonal kernel function near `τ = 0`. -/
theorem lapFun_eps {φ : Phase → ℝ} (hS : PhaseSmooth φ) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ∀ τ ∈ Icc (0:ℝ) 1, ∀ w : Phase,
      ‖lapFun φ τ w - lapFun φ 0 w‖ ≤ ε * τ := by
  obtain ⟨C2, hC2⟩ := phaseSmooth_fderiv_bound (phaseSmooth_fderiv hS)
  have hC20 : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0)
  have hMu0 : 0 ≤ ‖ContinuousLinearMap.inr ℝ Pos Pos‖ + 2 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ := by
    positivity
  have hK1 : 0 ≤ C2 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ *
      ((‖ContinuousLinearMap.inr ℝ Pos Pos‖ + 2 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖) +
        ‖ContinuousLinearMap.inr ℝ Pos Pos‖) := by
    positivity
  refine ⟨∑ _i : Fin (Module.finrank ℝ Pos), C2 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ *
      ((‖ContinuousLinearMap.inr ℝ Pos Pos‖ + 2 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖) +
        ‖ContinuousLinearMap.inr ℝ Pos Pos‖), Finset.sum_nonneg fun _ _ => hK1, fun τ hτ w => ?_⟩
  rw [lapFun_zero]
  unfold lapFun
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hb : ‖stdOrthonormalBasis ℝ Pos i‖ = 1 := std_norm_one i
  have hd := hess_diag_diff (fderiv ℝ (fderiv ℝ φ) w)
    (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)))
    (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
  have hu := shear_basis_norm hτ.1 (by linarith [hτ.2]) (stdOrthonormalBasis ℝ Pos i) hb
  have huv : ‖phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)) -
      ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)‖ ≤
        τ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ := by
    have := shear_basis_sub hτ.1 (stdOrthonormalBasis ℝ Pos i) hb
    rwa [phaseShear_zero_inr] at this
  have hv : ‖ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)‖ ≤
      ‖ContinuousLinearMap.inr ℝ Pos Pos‖ := by
    have := (ContinuousLinearMap.inr ℝ Pos Pos).le_opNorm (stdOrthonormalBasis ℝ Pos i)
    rwa [hb, mul_one] at this
  have hτi : 0 ≤ τ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ := mul_nonneg hτ.1 (norm_nonneg _)
  have hA : ‖phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)) -
      ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)‖ *
        ‖phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))‖ +
      ‖ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)‖ *
        ‖phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)) -
          ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)‖ ≤
      τ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ *
        (‖ContinuousLinearMap.inr ℝ Pos Pos‖ + 2 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖) +
      ‖ContinuousLinearMap.inr ℝ Pos Pos‖ * (τ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖) := by
    apply add_le_add
    · exact mul_le_mul huv hu (norm_nonneg _) hτi
    · exact mul_le_mul hv huv (norm_nonneg _) (norm_nonneg _)
  calc ‖fderiv ℝ (fderiv ℝ φ) w
          (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)))
          (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))) -
        fderiv ℝ (fderiv ℝ φ) w (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
          (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))‖
      ≤ ‖fderiv ℝ (fderiv ℝ φ) w‖ * (‖phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)) -
          ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)‖ *
            ‖phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))‖ +
          ‖ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)‖ *
            ‖phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)) -
              ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)‖) := hd
    _ ≤ C2 * (τ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ *
          (‖ContinuousLinearMap.inr ℝ Pos Pos‖ + 2 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖) +
        ‖ContinuousLinearMap.inr ℝ Pos Pos‖ * (τ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖)) :=
        mul_le_mul (hC2 w) hA (by positivity) hC20
    _ = C2 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ *
          ((‖ContinuousLinearMap.inr ℝ Pos Pos‖ + 2 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖) +
            ‖ContinuousLinearMap.inr ℝ Pos Pos‖) * τ := by ring

/-- Conjunct (7): the v-Laplacian of the free transport is continuous on `[0,1] × Phase`. -/
theorem conj7 (I : Interaction) {φ : Phase → ℝ} (hφ : IsPhaseTest I.geom φ) :
    ContinuousOn (fun p : ℝ × Phase => Laplacian.laplacian (fun v => Pfree I.σ p.1 φ (p.2.1, v)) p.2.2)
      (Icc 0 1 ×ˢ univ) := by
  have hS := phaseSmooth_of_test hφ
  obtain ⟨B, hB⟩ := lapFun_bound hS
  obtain ⟨K, hK0, hK⟩ := lapFun_lip hS
  obtain ⟨ε, hε0, hε⟩ := lapFun_eps hS
  have hc := ai_continuousOn I.σ_pos (F := ℝ) (lapFun_cont hS) (B := B) hB hK0 hK hε0 hε
  refine hc.congr fun p hp => ?_
  dsimp only
  by_cases hpos : 0 < p.1
  · rw [if_pos hpos]
    exact lap_pos_eq I.σ_pos hpos hS p.2
  · have h0 : p.1 = 0 := le_antisymm (not_lt.1 hpos) hp.1.1
    rw [if_neg hpos]
    have hPf : ∀ x v : Pos, Pfree I.σ p.1 φ (x, v) = φ (x, v) := by
      intro x v
      unfold Pfree
      rw [if_neg (by rw [h0]; exact lt_irrefl 0)]
    simp only [hPf]
    rw [lap_slice_zero hS p.2.1 p.2.2, lapFun_zero]

/-- The backward free equation for a test function, with everything needed to insert `P_{t-s} φ`
in the weak form: time derivative, smoothness and periodicity, the Gaussian bound, and the
continuity of `Pfree` and of its first and second `x`/`v` derivatives on `[0,1] × Phase`. -/
theorem Pfree_backward_full (I : Interaction) {φ : Phase → ℝ} (hφ : IsPhaseTest I.geom φ) :
    (∀ τ > 0, ∀ z : Phase, HasDerivAt (fun s => Pfree I.σ s φ z) (pdeOp I (fun _ => 0) (Pfree I.σ τ φ) z) τ) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, ContDiff ℝ (⊤ : ℕ∞) (Pfree I.σ τ φ) ∧ IsPeriodicPhase I.geom (Pfree I.σ τ φ)) ∧
    (∃ C c : ℝ, 0 < c ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : Phase,
      |Pfree I.σ τ φ z| + ‖gradient (fun x => Pfree I.σ τ φ (x, z.2)) z.1‖ + ‖gradient (fun v => Pfree I.σ τ φ (z.1, v)) z.2‖
        + |Laplacian.laplacian (fun v => Pfree I.σ τ φ (z.1, v)) z.2| ≤ C * Real.exp (-c * ‖z.2‖ ^ 2)) ∧
    ContinuousOn (fun p : ℝ × Phase => Pfree I.σ p.1 φ p.2) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × Phase => gradient (fun x => Pfree I.σ p.1 φ (x, p.2.2)) p.2.1) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × Phase => gradient (fun v => Pfree I.σ p.1 φ (p.2.1, v)) p.2.2) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × Phase => Laplacian.laplacian (fun v => Pfree I.σ p.1 φ (p.2.1, v)) p.2.2) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  refine ⟨fun τ hτ z => pfree_hasDerivAt_time I (phaseSmooth_of_test hφ) hτ z,
    fun τ hτ => ⟨Pfree_contDiff hφ I.σ_pos hτ, Pfree_periodic hφ I.σ τ hτ.1⟩,
    pfree_gauss_bound I hφ, conj4 I hφ, conj5 I hφ, conj6 I hφ, conj7 I hφ⟩

/-- Corollary of `Pfree_backward_full`: the time derivative on `(0,∞)` and the Gaussian
bound on `(0,1]`. -/
theorem Pfree_backward (I : Interaction) {φ : Phase → ℝ} (hφ : IsPhaseTest I.geom φ) :
    (∀ τ > 0, ∀ z : Phase, HasDerivAt (fun s => Pfree I.σ s φ z)
      (pdeOp I (fun _ => 0) (Pfree I.σ τ φ) z) τ) ∧
    (∃ C c : ℝ, 0 < c ∧ ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ z : Phase,
      |Pfree I.σ τ φ z| ≤ C * Real.exp (-c * ‖z.2‖ ^ 2)) := by
  obtain ⟨h1, -, h3, -⟩ := Pfree_backward_full I hφ
  refine ⟨h1, ?_⟩
  obtain ⟨C, c, hc, hb⟩ := h3
  refine ⟨C, c, hc, fun τ hτ z => ?_⟩
  have h := hb τ ⟨hτ.1.le, hτ.2⟩ z
  have g1 := norm_nonneg (gradient (fun x => Pfree I.σ τ φ (x, z.2)) z.1)
  have g2 := norm_nonneg (gradient (fun v => Pfree I.σ τ φ (z.1, v)) z.2)
  have g3 := abs_nonneg (Laplacian.laplacian (fun v => Pfree I.σ τ φ (z.1, v)) z.2)
  linarith

end VPFPChaos
