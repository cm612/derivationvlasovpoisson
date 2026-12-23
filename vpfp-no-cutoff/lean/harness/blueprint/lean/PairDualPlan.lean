module
public import VPFPChaos.Stops.FirstDefs
public import VPFPChaos.Stops.ExitTools
public import VPFPChaos.Stops.ExitClock
public import VPFPChaos.Hierarchy.YnormLemmas
public import VPFPChaos.Hierarchy.FluxKernel
/-! # Decomposition of `pair_dual_integral` -/
@[expose] public section
namespace VPFPChaos.Stops
open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical
variable {I : Interaction}

/-- The integrand of the relative variables on the right side. -/
noncomputable def relKer (lam a : ℝ) (h : Phase → ℝ≥0∞) (q : Phase) : ℝ≥0∞ :=
  h q ^ (256 / 255 : ℝ) * ENNReal.ofReal (Real.exp ((lam * a / ‖q.1‖ - lam * ‖q.2‖ ^ 2 / 2) / 255))

/-- The constant of `pair_position`. -/
noncomputable def latC : ℝ≥0∞ := (∫⁻ x : Pos, omegaWt x) * (ENNReal.ofReal (Real.exp (2 / 255)) *
        ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)))

theorem latC_ne_top : latC ≠ ⊤ := by sorry

theorem measurable_relKer (lam a : ℝ) {h : Phase → ℝ≥0∞} (hm : Measurable h) : Measurable (relKer lam a h) := by sorry

/-- (1) At most one term: if the sum is not zero there is a period with `|z - n| ≤ 1/8`, it is the nearest one, and the sum is `h (z - n, u)`. -/
theorem perSum_cases (G : Geometry) {h : Phase → ℝ≥0∞} (hs : ∀ z u, 1 / 8 < ‖z‖ → h (z, u) = 0) (z u : Pos) :
    perSum G h (z, u) = 0 ∨ ∃ n ∈ G.periods, Metric.infDist z G.periods = ‖z - n‖ ∧ perSum G h (z, u) = h (z - n, u) := by sorry

/-- (2) `|v_0|² + |v_1|² = |u|²/2 + 2|v_1 + u/2|²`. -/
theorem vel_split (v0 v1 : Pos) : ‖v0‖ ^ 2 + ‖v1‖ ^ 2 = ‖v0 - v1‖ ^ 2 / 2 + 2 * ‖v1 + (1 / 2 : ℝ) • (v0 - v1)‖ ^ 2 := by sorry

/-- (3) Upper bound of the weight. `omegaFac_rpow_eq`, `Hk` for `k = 2` (`Fin.sum_univ_two`), `g_lower_attr`. -/
theorem wk_inv_le {Cg : ℝ} (hCg : 0 ≤ Cg) (hg : ∀ x : Pos, 0 < Metric.infDist x I.geom.periods → -(I.c / Metric.infDist x I.geom.periods) - Cg ≤ I.g x)
    {N : ℕ} (hN : 1 ≤ N) {l0 κ t : ℝ} (hl0 : 0 < l0) (hlam : lam l0 κ t ∈ Set.Icc (l0 / 2) l0) (w : Fin 2 → Phase)
    (hr : 0 < rd I.geom (w 0).1 (w 1).1) :
    ENNReal.ofReal (wk I N (k := 2) (by norm_num) l0 κ t w) ^ (-(1 / 255 : ℝ)) ≤
      ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * (pairWeight I.geom (w 0).1 (w 1).1 *
        (ENNReal.ofReal (Real.exp ((lam l0 κ t * (2 * I.c / N) / rd I.geom (w 0).1 (w 1).1 - lam l0 κ t * ‖(relOf w).2‖ ^ 2 / 2) / 255)) *
          qv (2 * l0) ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2))) := by sorry

/-- (4) The integrand, pointwise: (1), (3) and `ENNReal.le_tsum`. -/
theorem pair_integrand_le {Cg : ℝ} (hCg : 0 ≤ Cg) (hg : ∀ x : Pos, 0 < Metric.infDist x I.geom.periods → -(I.c / Metric.infDist x I.geom.periods) - Cg ≤ I.g x)
    {N : ℕ} (hN : 1 ≤ N) {l0 κ t : ℝ} (hl0 : 0 < l0) (hlam : lam l0 κ t ∈ Set.Icc (l0 / 2) l0) {h : Phase → ℝ≥0∞}
    (hs : ∀ z u, 1 / 8 < ‖z‖ → h (z, u) = 0) (w : Fin 2 → Phase) (hr : 0 < rd I.geom (w 0).1 (w 1).1) :
    perSum I.geom h (relOf w) ^ (256 / 255 : ℝ) * ENNReal.ofReal (wk I N (k := 2) (by norm_num) l0 κ t w) ^ (-(1 / 255 : ℝ)) ≤
      ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * ((pairWeight I.geom (w 0).1 (w 1).1 *
        ∑' n : I.geom.periods, relKer (lam l0 κ t) (2 * I.c / N) h ((relOf w).1 - (n : Pos), (relOf w).2)) *
          qv (2 * l0) ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2)) := by sorry

/-- (5) Velocities: `v_0 = v_1 + u`, then translate `v_1` by `u/2`. -/
theorem velocity_pair_integral {F Q : Pos → ℝ≥0∞} (hF : Measurable F) (hQ : Measurable Q) :
    ∫⁻ v : Pos × Pos, F (v.1 - v.2) * Q (v.2 + (1 / 2 : ℝ) • (v.1 - v.2)) = (∫⁻ u, F u) * ∫⁻ y, Q y := by sorry

/-- (6) Positions: as `pair_position` and `torus_one_particle`, with `F(z - n)` in place of `φ(‖z - n‖)`
(on `ℝ³` the only period is `0`). -/
theorem position_pair_integral (G : Geometry) {F : Pos → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x : Pos × Pos, pairWeight G x.1 x.2 * ∑' n : G.periods, F (x.1 - x.2 - (n : Pos)) ≤ latC * ∫⁻ z, F z := by sorry

/-- (7) Both: split positions and velocities as in `pair_free_integral` (`measurePreserving_arrowProdEquivProdArrow`, `measurePreserving_finTwoArrow`),
Tonelli, (6) for fixed velocities with `F = k(·, v_0 - v_1)`, then (5) with `F u = ∫ k(z, u) dz`. -/
theorem pair_split_integral (G : Geometry) {k : Phase → ℝ≥0∞} (hk : Measurable k) {Q : Pos → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ w : Fin 2 → Phase, (pairWeight G (w 0).1 (w 1).1 * ∑' n : G.periods, k ((relOf w).1 - (n : Pos), (relOf w).2)) *
        Q ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2) ≤ latC * (∫⁻ y, Q y) * ∫⁻ q : Phase, k q := by sorry

theorem lam_mem (D : ExitData I) {t : ℝ≥0} (ht : t ≤ D.T) : lam D.l0 D.κ t ∈ Set.Icc (D.l0 / 2) D.l0 := by sorry

theorem pair_dual_integral (hε : I.ε = -1) (l0 : ℝ) (hl0 : 0 < l0) : ∃ Cd : ℝ≥0∞, Cd ≠ ⊤ ∧ ∀ (D : ExitData I), D.l0 = l0 →
    ∀ t : ℝ≥0, t ≤ D.T → ∀ h : Phase → ℝ≥0∞, Measurable h → (∀ z u, 1 / 8 < ‖z‖ → h (z, u) = 0) →
      ∫⁻ w in Aset I.ε I.geom D.N D.A 2, perSum I.geom h (relOf w) ^ (256 / 255 : ℝ) *
          ENNReal.ofReal (wk I D.N (k := 2) (by norm_num) D.l0 D.κ t w) ^ (-(1 / 255 : ℝ)) ≤
        Cd * ∫⁻ q : Phase, h q ^ (256 / 255 : ℝ) * ENNReal.ofReal (Real.exp
          ((lam D.l0 D.κ t * (2 * I.c / D.N) / ‖q.1‖ - lam D.l0 D.κ t * ‖q.2‖ ^ 2 / 2) / 255)) := by
  obtain ⟨Cg, hCg, hg⟩ := g_lower_attr I hε
  refine ⟨ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * (latC * ∫⁻ y, qv (2 * l0) y),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top latC_ne_top (qv_lintegral_lt_top (by positivity)).ne), ?_⟩
  intro D hD t ht h hm hs
  have hN : 1 ≤ D.N := Nat.one_le_iff_ne_zero.2 D.hN.out
  have hl := lam_mem D ht
  have hA : MeasurableSet (Aset I.ε I.geom D.N D.A 2) := measurableSet_Aset _ _ _ _ _
  have hr0 : 0 ≤ rStarE D.N I.ε := rStarE_nonneg _ _
  calc _ ≤ ∫⁻ w in Aset I.ε I.geom D.N D.A 2, ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * ((pairWeight I.geom (w 0).1 (w 1).1 *
        ∑' n : I.geom.periods, relKer (lam D.l0 D.κ t) (2 * I.c / D.N) h ((relOf w).1 - (n : Pos), (relOf w).2)) *
          qv (2 * l0) ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2)) := by
        refine setLIntegral_mono' hA fun w hw => ?_
        have := pair_integrand_le hCg hg hN D.hl0 hl hs w (hr0.trans_lt (hw.1 0 1 (by decide)))
        rwa [hD] at this ⊢
    _ ≤ ∫⁻ w, ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * ((pairWeight I.geom (w 0).1 (w 1).1 *
        ∑' n : I.geom.periods, relKer (lam D.l0 D.κ t) (2 * I.c / D.N) h ((relOf w).1 - (n : Pos), (relOf w).2)) *
          qv (2 * l0) ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2)) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * ∫⁻ w, ((pairWeight I.geom (w 0).1 (w 1).1 *
        ∑' n : I.geom.periods, relKer (lam D.l0 D.κ t) (2 * I.c / D.N) h ((relOf w).1 - (n : Pos), (relOf w).2)) *
          qv (2 * l0) ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2)) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * (latC * (∫⁻ y, qv (2 * l0) y) * ∫⁻ q : Phase, relKer (lam D.l0 D.κ t) (2 * I.c / D.N) h q) :=
        mul_le_mul_right (pair_split_integral I.geom (measurable_relKer _ _ hm) (measurable_qv _)) _
    _ = _ := by rw [← mul_assoc]; rfl

end VPFPChaos.Stops
