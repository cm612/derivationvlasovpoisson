module

public import VPFPChaos.Limit.Dual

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
theorem integrable_smul_bdd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : Phase → ℝ}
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
  have hint := integrable_smul_bdd (h := fun q => phaseRightComp (F := G) T (fderiv ℝ g (T z + q)))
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

end VPFPChaos
