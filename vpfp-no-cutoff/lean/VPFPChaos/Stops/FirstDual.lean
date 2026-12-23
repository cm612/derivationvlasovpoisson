module
public import VPFPChaos.Stops.FirstDefs
public import VPFPChaos.Stops.ExitTools
public import VPFPChaos.Stops.ExitClock
public import VPFPChaos.Hierarchy.YnormLemmas
public import VPFPChaos.Hierarchy.FluxKernel
public import VPFPChaos.Stops.FirstTest
/-! # Dual-norm estimates for the pair majorants (section D of `first_approach_pair`)

Decomposed from `scratch/audit/PairDualPlan.lean` (plan for `pair_dual_integral`), with `pair_mu_bound`
and `pair_flux_bound` appended; statements verbatim. -/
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

theorem latC_ne_top : latC ≠ ⊤ := by
  unfold latC
  exact ENNReal.mul_ne_top omegaWt_lintegral_lt_top.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top lattice_exp_tsum_lt_top.ne)

theorem measurable_relKer (lam a : ℝ) {h : Phase → ℝ≥0∞} (hm : Measurable h) : Measurable (relKer lam a h) := by
  unfold relKer
  exact (hm.pow_const _).mul (ENNReal.measurable_ofReal.comp (by fun_prop))

/-- (1) At most one term: if the sum is not zero there is a period with `|z - n| ≤ 1/8`, it is the nearest one, and the sum is `h (z - n, u)`. -/
theorem perSum_cases (G : Geometry) {h : Phase → ℝ≥0∞} (hs : ∀ z u, 1 / 8 < ‖z‖ → h (z, u) = 0) (z u : Pos) :
    perSum G h (z, u) = 0 ∨ ∃ n ∈ G.periods, Metric.infDist z G.periods = ‖z - n‖ ∧ perSum G h (z, u) = h (z - n, u) := by
  by_cases hd : 1 / 8 < Metric.infDist z G.periods
  · exact Or.inl (perSum_eq_zero G hs (z := z) (u := u) hd)
  · push_neg at hd
    obtain ⟨n, hn, hnd⟩ := (isClosed_periods G).exists_infDist_eq_dist ⟨0, Geometry.zero_mem_periods G⟩ z
    have hdn : Metric.infDist z G.periods = ‖z - n‖ := by rw [hnd, dist_eq_norm]
    have hlt : ‖z - n‖ < 1 / 2 := by
      rw [← hdn]
      linarith
    exact Or.inr ⟨n, hn, hdn, perSum_eq G hs hn (u := u) hlt⟩

/-- (2) `|v_0|² + |v_1|² = |u|²/2 + 2|v_1 + u/2|²`. -/
theorem vel_split (v0 v1 : Pos) : ‖v0‖ ^ 2 + ‖v1‖ ^ 2 = ‖v0 - v1‖ ^ 2 / 2 + 2 * ‖v1 + (1 / 2 : ℝ) • (v0 - v1)‖ ^ 2 := by
  have e : v1 + (1 / 2 : ℝ) • (v0 - v1) = (1 / 2 : ℝ) • (v0 + v1) := by
    module
  rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_add_sq_real, norm_sub_sq_real]
  ring

/-- (3) Upper bound of the weight. `omegaFac_rpow_eq`, `Hk` for `k = 2` (`Fin.sum_univ_two`), `g_lower_attr`. -/
theorem wk_inv_le {Cg : ℝ} (hCg : 0 ≤ Cg) (hg : ∀ x : Pos, 0 < Metric.infDist x I.geom.periods → -(I.c / Metric.infDist x I.geom.periods) - Cg ≤ I.g x)
    {N : ℕ} (hN : 1 ≤ N) {l0 κ t : ℝ} (hl0 : 0 < l0) (hlam : lam l0 κ t ∈ Set.Icc (l0 / 2) l0) (w : Fin 2 → Phase)
    (hr : 0 < rd I.geom (w 0).1 (w 1).1) :
    ENNReal.ofReal (wk I N (k := 2) (by norm_num) l0 κ t w) ^ (-(1 / 255 : ℝ)) ≤
      ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * (pairWeight I.geom (w 0).1 (w 1).1 *
        (ENNReal.ofReal (Real.exp ((lam l0 κ t * (2 * I.c / N) / rd I.geom (w 0).1 (w 1).1 - lam l0 κ t * ‖(relOf w).2‖ ^ 2 / 2) / 255)) *
          qv (2 * l0) ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2))) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨hl_lo, hl_hi⟩ := hlam
  have hlam0 : 0 ≤ lam l0 κ t := by linarith
  have hω : 0 < omegaFac I.geom (by norm_num : 0 < 2) w := omegaFac_pos I.geom (by norm_num) w
  have hgl : -(I.c / rd I.geom (w 0).1 (w 1).1) - Cg ≤ I.g ((w 0).1 - (w 1).1) := hg _ hr
  have h2N : 0 ≤ 2 / (N : ℝ) := by positivity
  have h2N' : 2 / (N : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hN0]
    linarith
  have hrel : (relOf w).2 = (w 0).2 - (w 1).2 := rfl
  rw [hrel]
  have hHk : Hk I N w = ‖(w 0).2‖ ^ 2 + ‖(w 1).2‖ ^ 2 + 2 / (N : ℝ) * I.g ((w 0).1 - (w 1).1) := by
    unfold Hk
    simp [Fin.sum_univ_two]
  have hHkl : lam l0 κ t * (‖(w 0).2‖ ^ 2 + ‖(w 1).2‖ ^ 2) + lam l0 κ t * (2 / (N : ℝ)) *
      (-(I.c / rd I.geom (w 0).1 (w 1).1) - Cg) ≤ lam l0 κ t * Hk I N w := by
    rw [hHk]
    have := mul_le_mul_of_nonneg_left hgl (mul_nonneg hlam0 h2N)
    linarith
  have hvs : lam l0 κ t * (‖(w 0).2‖ ^ 2 + ‖(w 1).2‖ ^ 2) =
      lam l0 κ t * (‖(w 0).2 - (w 1).2‖ ^ 2 / 2) +
        lam l0 κ t * (2 * ‖(w 1).2 + (1 / 2 : ℝ) • ((w 0).2 - (w 1).2)‖ ^ 2) := by
    rw [vel_split (w 0).2 (w 1).2]
    ring
  have hs0 : 0 ≤ ‖(w 1).2 + (1 / 2 : ℝ) • ((w 0).2 - (w 1).2)‖ ^ 2 := by positivity
  have f1 : 0 ≤ (2 * lam l0 κ t - l0) * ‖(w 1).2 + (1 / 2 : ℝ) • ((w 0).2 - (w 1).2)‖ ^ 2 :=
    mul_nonneg (by linarith) hs0
  have f2 : 0 ≤ lam l0 κ t * (2 - 2 / (N : ℝ)) * Cg :=
    mul_nonneg (mul_nonneg hlam0 (by linarith)) hCg
  have f3 : 0 ≤ (l0 - lam l0 κ t) * Cg := mul_nonneg (by linarith) hCg
  have hwk : wk I N (k := 2) (by norm_num) l0 κ t w =
      omegaFac I.geom (by norm_num : 0 < 2) w * Real.exp (lam l0 κ t * Hk I N w) := rfl
  rw [hwk, ENNReal.ofReal_rpow_of_pos (mul_pos hω (Real.exp_pos _)),
    Real.mul_rpow hω.le (Real.exp_pos _).le, ← Real.exp_mul,
    ← omegaFac_rpow_eq I.geom (by norm_num) w]
  unfold qv
  have hE1 : 0 ≤ Real.exp (2 * l0 * Cg / 255) := (Real.exp_pos _).le
  have hP : 0 ≤ omegaFac I.geom (by norm_num : 0 < 2) w ^ (-(1 / 255 : ℝ)) :=
    Real.rpow_nonneg hω.le _
  have hE2 : 0 ≤ Real.exp ((lam l0 κ t * (2 * I.c / N) / rd I.geom (w 0).1 (w 1).1 -
      lam l0 κ t * ‖(w 0).2 - (w 1).2‖ ^ 2 / 2) / 255) := (Real.exp_pos _).le
  have hexp : Real.exp (lam l0 κ t * Hk I N w * (-(1 / 255 : ℝ))) ≤
      Real.exp (2 * l0 * Cg / 255) * (Real.exp ((lam l0 κ t * (2 * I.c / N) / rd I.geom (w 0).1 (w 1).1 -
        lam l0 κ t * ‖(w 0).2 - (w 1).2‖ ^ 2 / 2) / 255) *
        Real.exp (-(2 * l0 / 510) * ‖(w 1).2 + (1 / 2 : ℝ) • ((w 0).2 - (w 1).2)‖ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    simp only [div_eq_mul_inv] at hHkl hvs f1 f2 f3 ⊢
    linarith [hHkl, hvs, f1, f2, f3]
  have hreal : omegaFac I.geom (by norm_num : 0 < 2) w ^ (-(1 / 255 : ℝ)) *
      Real.exp (lam l0 κ t * Hk I N w * (-(1 / 255 : ℝ))) ≤
      Real.exp (2 * l0 * Cg / 255) * (omegaFac I.geom (by norm_num : 0 < 2) w ^ (-(1 / 255 : ℝ)) *
      (Real.exp ((lam l0 κ t * (2 * I.c / N) / rd I.geom (w 0).1 (w 1).1 -
        lam l0 κ t * ‖(w 0).2 - (w 1).2‖ ^ 2 / 2) / 255) *
        Real.exp (-(2 * l0 / 510) * ‖(w 1).2 + (1 / 2 : ℝ) • ((w 0).2 - (w 1).2)‖ ^ 2))) := by
    calc _ ≤ omegaFac I.geom (by norm_num : 0 < 2) w ^ (-(1 / 255 : ℝ)) *
          (Real.exp (2 * l0 * Cg / 255) * (Real.exp ((lam l0 κ t * (2 * I.c / N) / rd I.geom (w 0).1 (w 1).1 -
          lam l0 κ t * ‖(w 0).2 - (w 1).2‖ ^ 2 / 2) / 255) *
          Real.exp (-(2 * l0 / 510) * ‖(w 1).2 + (1 / 2 : ℝ) • ((w 0).2 - (w 1).2)‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left hexp hP
      _ = _ := by ring
  refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hE1, ENNReal.ofReal_mul hP, ENNReal.ofReal_mul hE2]

/-- (4) The integrand, pointwise: (1), (3) and `ENNReal.le_tsum`. -/
theorem pair_integrand_le {Cg : ℝ} (hCg : 0 ≤ Cg) (hg : ∀ x : Pos, 0 < Metric.infDist x I.geom.periods → -(I.c / Metric.infDist x I.geom.periods) - Cg ≤ I.g x)
    {N : ℕ} (hN : 1 ≤ N) {l0 κ t : ℝ} (hl0 : 0 < l0) (hlam : lam l0 κ t ∈ Set.Icc (l0 / 2) l0) {h : Phase → ℝ≥0∞}
    (hs : ∀ z u, 1 / 8 < ‖z‖ → h (z, u) = 0) (w : Fin 2 → Phase) (hr : 0 < rd I.geom (w 0).1 (w 1).1) :
    perSum I.geom h (relOf w) ^ (256 / 255 : ℝ) * ENNReal.ofReal (wk I N (k := 2) (by norm_num) l0 κ t w) ^ (-(1 / 255 : ℝ)) ≤
      ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * ((pairWeight I.geom (w 0).1 (w 1).1 *
        ∑' n : I.geom.periods, relKer (lam l0 κ t) (2 * I.c / N) h ((relOf w).1 - (n : Pos), (relOf w).2)) *
          qv (2 * l0) ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2)) := by
  have hw := wk_inv_le hCg hg hN hl0 hlam w hr
  rcases perSum_cases I.geom hs (relOf w).1 (relOf w).2 with h0 | ⟨n, hn, hdn, hpn⟩
  · have hz : perSum I.geom h (relOf w) = 0 := h0
    rw [hz, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 256 / 255), zero_mul]
    exact zero_le
  · have hpn' : perSum I.geom h (relOf w) = h ((relOf w).1 - n, (relOf w).2) := hpn
    have hrd : rd I.geom (w 0).1 (w 1).1 = ‖(relOf w).1 - n‖ := hdn
    rw [hpn']
    rw [hrd] at hw
    have hT : relKer (lam l0 κ t) (2 * I.c / N) h ((relOf w).1 - (n : Pos), (relOf w).2) ≤
        ∑' m : I.geom.periods, relKer (lam l0 κ t) (2 * I.c / N) h ((relOf w).1 - (m : Pos), (relOf w).2) :=
      ENNReal.le_tsum (f := fun m : I.geom.periods =>
        relKer (lam l0 κ t) (2 * I.c / N) h ((relOf w).1 - (m : Pos), (relOf w).2)) (⟨n, hn⟩ : I.geom.periods)
    calc _ ≤ h ((relOf w).1 - n, (relOf w).2) ^ (256 / 255 : ℝ) *
          (ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * (pairWeight I.geom (w 0).1 (w 1).1 *
          (ENNReal.ofReal (Real.exp ((lam l0 κ t * (2 * I.c / N) / ‖(relOf w).1 - n‖ -
            lam l0 κ t * ‖(relOf w).2‖ ^ 2 / 2) / 255)) * qv (2 * l0) ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2)))) :=
          by gcongr
      _ = ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * ((pairWeight I.geom (w 0).1 (w 1).1 *
          relKer (lam l0 κ t) (2 * I.c / N) h ((relOf w).1 - (n : Pos), (relOf w).2)) *
          qv (2 * l0) ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2)) := by
          dsimp only [relKer]
          ring
      _ ≤ ENNReal.ofReal (Real.exp (2 * l0 * Cg / 255)) * ((pairWeight I.geom (w 0).1 (w 1).1 *
          ∑' m : I.geom.periods, relKer (lam l0 κ t) (2 * I.c / N) h ((relOf w).1 - (m : Pos), (relOf w).2)) *
          qv (2 * l0) ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2)) := by
          gcongr

/-- (5) Velocities: `v_0 = v_1 + u`, then translate `v_1` by `u/2`. -/
theorem velocity_pair_integral {F Q : Pos → ℝ≥0∞} (hF : Measurable F) (hQ : Measurable Q) :
    ∫⁻ v : Pos × Pos, F (v.1 - v.2) * Q (v.2 + (1 / 2 : ℝ) • (v.1 - v.2)) = (∫⁻ u, F u) * ∫⁻ y, Q y := by
  have hmeas : Measurable (fun v : Pos × Pos => F (v.1 - v.2) * Q (v.2 + (1 / 2 : ℝ) • (v.1 - v.2))) := by
    fun_prop
  have step1 : ∀ v1 : Pos, ∫⁻ v0 : Pos, F (v0 - v1) * Q (v1 + (1 / 2 : ℝ) • (v0 - v1)) =
      ∫⁻ u : Pos, F u * Q (v1 + (1 / 2 : ℝ) • u) := fun v1 =>
    lintegral_sub_right_eq_self (fun u : Pos => F u * Q (v1 + (1 / 2 : ℝ) • u)) v1
  have step2 : ∀ u : Pos, ∫⁻ v1 : Pos, F u * Q (v1 + (1 / 2 : ℝ) • u) = F u * ∫⁻ y : Pos, Q y := fun u => by
    have hm : Measurable fun v1 : Pos => Q (v1 + (1 / 2 : ℝ) • u) := by fun_prop
    rw [show (∫⁻ v1 : Pos, F u * Q (v1 + (1 / 2 : ℝ) • u)) = F u * ∫⁻ v1 : Pos, Q (v1 + (1 / 2 : ℝ) • u)
      from lintegral_const_mul (F u) hm]
    rw [lintegral_add_right_eq_self Q ((1 / 2 : ℝ) • u)]
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hmeas.aemeasurable]
  simp only [step1]
  have hsw : AEMeasurable (Function.uncurry fun (v1 u : Pos) => F u * Q (v1 + (1 / 2 : ℝ) • u))
      (volume.prod volume) :=
    (by fun_prop : Measurable fun p : Pos × Pos => F p.2 * Q (p.1 + (1 / 2 : ℝ) • p.2)).aemeasurable
  rw [lintegral_lintegral_swap hsw]
  simp only [step2]
  exact lintegral_mul_const _ hF

/-- (6) Positions: as `pair_position` and `torus_one_particle`, with `F(z - n)` in place of `φ(‖z - n‖)`
(on `ℝ³` the only period is `0`). -/
theorem position_pair_integral (G : Geometry) {F : Pos → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x : Pos × Pos, pairWeight G x.1 x.2 * ∑' n : G.periods, F (x.1 - x.2 - (n : Pos)) ≤ latC * ∫⁻ z, F z := by
  have hF0 : Measurable F := hF
  have hωm : Measurable omegaWt := measurable_omegaWt
  cases G with
  | whole =>
    have hsum : ∀ x : Pos × Pos, ∑' n : Geometry.whole.periods, F (x.1 - x.2 - (n : Pos)) = F (x.1 - x.2) := by
      intro x
      rw [tsum_eq_single (⟨0, rfl⟩ : Geometry.whole.periods)]
      · simp
      · intro b hb
        exact absurd (Subtype.ext (show (b : Pos) = 0 from b.2)) hb
    simp_rw [hsum]
    have hmeas : Measurable (fun x : Pos × Pos => pairWeight Geometry.whole x.1 x.2 * F (x.1 - x.2)) :=
      (measurable_pairWeight Geometry.whole).mul (hF0.comp (measurable_fst.sub measurable_snd))
    calc ∫⁻ x : Pos × Pos, pairWeight Geometry.whole x.1 x.2 * F (x.1 - x.2)
        = ∫⁻ x0 : Pos, omegaWt x0 * ∫⁻ z : Pos, F z := by
          rw [Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
          apply lintegral_congr
          intro x0
          simp only [pairWeight]
          rw [lintegral_const_mul' _ _ (omegaWt_ne_top x0)]
          rw [lintegral_sub_left_eq_self F x0]
      _ = (∫⁻ x : Pos, omegaWt x) * ∫⁻ z : Pos, F z := lintegral_mul_const _ hωm
      _ ≤ (∫⁻ x : Pos, omegaWt x) * ((ENNReal.ofReal (Real.exp (2 / 255)) *
            (∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)))) * ∫⁻ z : Pos, F z) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left zero_le one_le_latticeC) zero_le
      _ = latC * ∫⁻ z : Pos, F z := by
          unfold latC
          ring
  | torus =>
    haveI : Countable (Geometry.torus.periods : Set Pos) := (inferInstance : Countable latticeSub)
    have hts : Measurable (fun x : Pos × Pos => ∑' n : Geometry.torus.periods, F (x.1 - x.2 - (n : Pos))) := by
      simp only [ENNReal.tsum_eq_iSup_sum]
      refine Measurable.iSup fun s => ?_
      exact Finset.measurable_sum _ fun n _ =>
        hF0.comp ((measurable_fst.sub measurable_snd).sub measurable_const)
    have hmeas : Measurable (fun x : Pos × Pos => pairWeight Geometry.torus x.1 x.2 *
        ∑' n : Geometry.torus.periods, F (x.1 - x.2 - (n : Pos))) :=
      (measurable_pairWeight Geometry.torus).mul hts
    have aux : ∀ x0 : Pos, ∫⁻ x1 : Pos, omegaWt x1 * ∑' n : Geometry.torus.periods, F (x0 - x1 - (n : Pos)) ≤
        (ENNReal.ofReal (Real.exp (2 / 255)) * (∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)))) *
          ∫⁻ z : Pos, F z := by
      intro x0
      have hper : ∀ x1 : Pos, omegaWt x1 * ∑' n : Geometry.torus.periods, F (x0 - x1 - (n : Pos)) =
          ∑' n : Geometry.torus.periods, omegaWt x1 * F (x0 - x1 - (n : Pos)) :=
        fun x1 => ENNReal.tsum_mul_left.symm
      simp_rw [hper]
      have hnm : ∀ n : Geometry.torus.periods, Measurable (fun x1 : Pos => omegaWt x1 * F (x0 - x1 - (n : Pos))) :=
        fun n => measurable_omegaWt.mul (hF0.comp ((measurable_const (a := x0)).sub measurable_id |>.sub measurable_const))
      rw [lintegral_tsum fun n => (hnm n).aemeasurable]
      have hn : ∀ n : Geometry.torus.periods, ∫⁻ x1 : Pos, omegaWt x1 * F (x0 - x1 - (n : Pos)) =
          ∫⁻ z : Pos, F z * omegaWt (x0 - (n : Pos) - z) := by
        intro n
        have hsub := lintegral_sub_left_eq_self (μ := (volume : Measure Pos))
          (fun y : Pos => omegaWt y * F (x0 - y - (n : Pos))) (x0 - (n : Pos))
        rw [← hsub]
        apply lintegral_congr
        intro z
        rw [show x0 - (x0 - (n : Pos) - z) - (n : Pos) = z by abel, mul_comm]
      simp_rw [hn]
      have hmz : ∀ n : Geometry.torus.periods, Measurable (fun z : Pos => F z * omegaWt (x0 - (n : Pos) - z)) :=
        fun n => hF.mul (measurable_omegaWt.comp ((measurable_const (a := x0 - (n : Pos))).sub measurable_id))
      calc ∑' n : Geometry.torus.periods, ∫⁻ z : Pos, F z * omegaWt (x0 - (n : Pos) - z)
          = ∫⁻ z : Pos, ∑' n : Geometry.torus.periods, F z * omegaWt (x0 - (n : Pos) - z) :=
            (lintegral_tsum fun n => (hmz n).aemeasurable).symm
        _ ≤ ∫⁻ z : Pos, F z * (ENNReal.ofReal (Real.exp (2 / 255)) *
              (∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)))) := by
            apply lintegral_mono
            intro z
            have hlat : ∑' n : Geometry.torus.periods, omegaWt (x0 - (n : Pos) - z) ≤
                ENNReal.ofReal (Real.exp (2 / 255)) * ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)) := by
              calc ∑' n : Geometry.torus.periods, omegaWt (x0 - (n : Pos) - z)
                  ≤ ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(x0 - z) - (n : Pos)‖ / 255)) := by
                    apply ENNReal.tsum_le_tsum
                    intro n
                    rw [show x0 - (n : Pos) - z = (x0 - z) - (n : Pos) by abel]
                    exact omegaWt_le _
                _ ≤ ENNReal.ofReal (Real.exp (2 / 255)) *
                      ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)) :=
                    lattice_weight_sum_le (x0 - z)
            calc ∑' n : Geometry.torus.periods, F z * omegaWt (x0 - (n : Pos) - z)
                = F z * ∑' n : Geometry.torus.periods, omegaWt (x0 - (n : Pos) - z) := ENNReal.tsum_mul_left
              _ ≤ F z * (ENNReal.ofReal (Real.exp (2 / 255)) *
                    ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255))) :=
                    mul_le_mul_of_nonneg_left hlat zero_le
        _ = (ENNReal.ofReal (Real.exp (2 / 255)) * (∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)))) *
              ∫⁻ z : Pos, F z := by
            rw [lintegral_mul_const' _ _ ?_]
            · ring
            · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lattice_exp_tsum_lt_top).ne
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
    calc ∫⁻ x0 : Pos, ∫⁻ x1 : Pos, pairWeight Geometry.torus x0 x1 * ∑' n : Geometry.torus.periods, F (x0 - x1 - (n : Pos))
        = ∫⁻ x0 : Pos, omegaWt x0 * ∫⁻ x1 : Pos, omegaWt x1 * ∑' n : Geometry.torus.periods, F (x0 - x1 - (n : Pos)) := by
          apply lintegral_congr
          intro x0
          rw [← lintegral_const_mul' _ _ (omegaWt_ne_top x0)]
          apply lintegral_congr
          intro x1
          simp only [pairWeight]
          ring
      _ ≤ ∫⁻ x0 : Pos, omegaWt x0 * ((ENNReal.ofReal (Real.exp (2 / 255)) *
            (∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)))) * ∫⁻ z : Pos, F z) :=
          lintegral_mono fun x0 => mul_le_mul_of_nonneg_left (aux x0) zero_le
      _ = (∫⁻ x : Pos, omegaWt x) * ((ENNReal.ofReal (Real.exp (2 / 255)) *
            (∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)))) * ∫⁻ z : Pos, F z) :=
          lintegral_mul_const _ hωm
      _ = latC * ∫⁻ z : Pos, F z := by
          unfold latC
          ring

/-- The periods of a geometry form a countable set. -/
theorem countable_periods_split (G : Geometry) : Countable G.periods := by
  cases G
  · exact (Set.countable_singleton (0 : Pos)).to_subtype
  · exact (inferInstance : Countable latticeSub)

/-- A countable periodic sum of measurable functions is measurable. -/
theorem measurable_tsum_periods (G : Geometry) {α : Type*} [MeasurableSpace α]
    (f : G.periods → α → ℝ≥0∞) (hf : ∀ n, Measurable (f n)) :
    Measurable (fun a => ∑' n : G.periods, f n a) := by
  haveI := countable_periods_split G
  simp only [ENNReal.tsum_eq_iSup_sum]
  refine Measurable.iSup fun s => ?_
  exact Finset.measurable_sum _ fun n _ => hf n

/-- (7) Both: split positions and velocities as in `pair_free_integral` (`measurePreserving_arrowProdEquivProdArrow`, `measurePreserving_finTwoArrow`),
Tonelli, (6) for fixed velocities with `F = k(·, v_0 - v_1)`, then (5) with `F u = ∫ k(z, u) dz`. -/
theorem pair_split_integral (G : Geometry) {k : Phase → ℝ≥0∞} (hk : Measurable k) {Q : Pos → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ w : Fin 2 → Phase, (pairWeight G (w 0).1 (w 1).1 * ∑' n : G.periods, k ((relOf w).1 - (n : Pos), (relOf w).2)) *
        Q ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2) ≤ latC * (∫⁻ y, Q y) * ∫⁻ q : Phase, k q := by
  haveI := countable_periods_split G
  have hx0 : Measurable (fun q : (Fin 2 → Pos) × (Fin 2 → Pos) => q.1 0) :=
    (measurable_pi_apply 0).comp measurable_fst
  have hx1 : Measurable (fun q : (Fin 2 → Pos) × (Fin 2 → Pos) => q.1 1) :=
    (measurable_pi_apply 1).comp measurable_fst
  have hv0 : Measurable (fun q : (Fin 2 → Pos) × (Fin 2 → Pos) => q.2 0) :=
    (measurable_pi_apply 0).comp measurable_snd
  have hv1 : Measurable (fun q : (Fin 2 → Pos) × (Fin 2 → Pos) => q.2 1) :=
    (measurable_pi_apply 1).comp measurable_snd
  have hpw : Measurable (fun q : (Fin 2 → Pos) × (Fin 2 → Pos) => pairWeight G (q.1 0) (q.1 1)) :=
    (measurable_pairWeight G).comp (hx0.prodMk hx1)
  have hT : Measurable (fun q : (Fin 2 → Pos) × (Fin 2 → Pos) =>
      ∑' n : G.periods, k ((q.1 0 - q.1 1 - (n : Pos)), q.2 0 - q.2 1)) :=
    measurable_tsum_periods G (fun n (q : (Fin 2 → Pos) × (Fin 2 → Pos)) => k ((q.1 0 - q.1 1 - (n : Pos)), q.2 0 - q.2 1))
      (fun n => hk.comp (((hx0.sub hx1).sub measurable_const).prodMk (hv0.sub hv1)))
  have hQv : Measurable (fun q : (Fin 2 → Pos) × (Fin 2 → Pos) => Q (q.2 1 + (1 / 2 : ℝ) • (q.2 0 - q.2 1))) :=
    hQ.comp (by fun_prop)
  have hgm : Measurable (fun q : (Fin 2 → Pos) × (Fin 2 → Pos) => (pairWeight G (q.1 0) (q.1 1) *
      ∑' n : G.periods, k ((q.1 0 - q.1 1 - (n : Pos)), q.2 0 - q.2 1)) *
      Q (q.2 1 + (1 / 2 : ℝ) • (q.2 0 - q.2 1))) := (hpw.mul hT).mul hQv
  have hmp := measurePreserving_arrowProdEquivProdArrow Pos Pos (Fin 2)
    (fun _ => (volume : Measure Pos)) (fun _ => (volume : Measure Pos))
  have hconv : ∫⁻ w : Fin 2 → Phase, (pairWeight G (w 0).1 (w 1).1 *
      ∑' n : G.periods, k ((relOf w).1 - (n : Pos), (relOf w).2)) * Q ((w 1).2 + (1 / 2 : ℝ) • (relOf w).2) =
      ∫⁻ q : (Fin 2 → Pos) × (Fin 2 → Pos), (pairWeight G (q.1 0) (q.1 1) * ∑' n : G.periods, k ((q.1 0 - q.1 1 - (n : Pos)), q.2 0 - q.2 1)) *
        Q (q.2 1 + (1 / 2 : ℝ) • (q.2 0 - q.2 1))
        ∂((Measure.pi fun _ => (volume : Measure Pos)).prod (Measure.pi fun _ => (volume : Measure Pos))) := by
    rw [← hmp.lintegral_comp hgm]
    rfl
  rw [hconv, lintegral_prod_symm _ hgm.aemeasurable]
  have hstep : ∀ v : Fin 2 → Pos,
      ∫⁻ x : Fin 2 → Pos, (pairWeight G (x 0) (x 1) * ∑' n : G.periods, k ((x 0 - x 1 - (n : Pos)), v 0 - v 1)) *
        Q (v 1 + (1 / 2 : ℝ) • (v 0 - v 1)) ∂(Measure.pi fun _ => (volume : Measure Pos)) ≤
      latC * ((∫⁻ z : Pos, k (z, v 0 - v 1)) * Q (v 1 + (1 / 2 : ℝ) • (v 0 - v 1))) := by
    intro v
    have hx0' : Measurable (fun x : Fin 2 → Pos => x 0) := measurable_pi_apply 0
    have hx1' : Measurable (fun x : Fin 2 → Pos => x 1) := measurable_pi_apply 1
    have hmeasx : Measurable (fun x : Fin 2 → Pos => pairWeight G (x 0) (x 1) *
        ∑' n : G.periods, k ((x 0 - x 1 - (n : Pos)), v 0 - v 1)) :=
      ((measurable_pairWeight G).comp (hx0'.prodMk hx1')).mul
        (measurable_tsum_periods G (fun n (x : Fin 2 → Pos) => k ((x 0 - x 1 - (n : Pos)), v 0 - v 1))
          (fun n => hk.comp (((hx0'.sub hx1').sub measurable_const).prodMk measurable_const)))
    rw [lintegral_mul_const'' _ hmeasx.aemeasurable]
    have hmeasP : Measurable (fun p : Pos × Pos => pairWeight G p.1 p.2 *
        ∑' n : G.periods, k ((p.1 - p.2 - (n : Pos)), v 0 - v 1)) :=
      ((measurable_pairWeight G).mul
        (measurable_tsum_periods G (fun n (p : Pos × Pos) => k ((p.1 - p.2 - (n : Pos)), v 0 - v 1))
          (fun n => hk.comp ((((measurable_fst.sub measurable_snd).sub measurable_const)).prodMk measurable_const))))
    have hfin : ∫⁻ x : Fin 2 → Pos, (pairWeight G (x 0) (x 1) *
        ∑' n : G.periods, k ((x 0 - x 1 - (n : Pos)), v 0 - v 1)) ∂(Measure.pi fun _ => (volume : Measure Pos)) =
        ∫⁻ p : Pos × Pos, pairWeight G p.1 p.2 * ∑' n : G.periods, k ((p.1 - p.2 - (n : Pos)), v 0 - v 1) :=
      (measurePreserving_finTwoArrow (volume : Measure Pos)).lintegral_comp hmeasP
    rw [hfin]
    have hpos := position_pair_integral G (F := fun z => k (z, v 0 - v 1))
      (hk.comp (measurable_id.prodMk measurable_const))
    calc (∫⁻ p : Pos × Pos, pairWeight G p.1 p.2 * ∑' n : G.periods, k ((p.1 - p.2 - (n : Pos)), v 0 - v 1)) *
          Q (v 1 + (1 / 2 : ℝ) • (v 0 - v 1))
        ≤ (latC * ∫⁻ z : Pos, k (z, v 0 - v 1)) * Q (v 1 + (1 / 2 : ℝ) • (v 0 - v 1)) :=
          mul_le_mul_of_nonneg_right hpos zero_le
      _ = latC * ((∫⁻ z : Pos, k (z, v 0 - v 1)) * Q (v 1 + (1 / 2 : ℝ) • (v 0 - v 1))) := by ring
  have hGm : Measurable (fun u : Pos => ∫⁻ z : Pos, k (z, u)) :=
    Measurable.lintegral_prod_left' hk
  have hmeasF : Measurable (fun p : Pos × Pos => latC * ((∫⁻ z : Pos, k (z, p.1 - p.2)) *
      Q (p.2 + (1 / 2 : ℝ) • (p.1 - p.2)))) :=
    measurable_const.mul ((hGm.comp (measurable_fst.sub measurable_snd)).mul
      (hQ.comp (measurable_snd.add (by fun_prop))))
  have hk_eq : ∫⁻ q : Pos × Pos, k q = ∫⁻ u : Pos, ∫⁻ z : Pos, k (z, u) := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod_symm k hk.aemeasurable
  calc ∫⁻ v : Fin 2 → Pos, ∫⁻ x : Fin 2 → Pos, (pairWeight G (x 0) (x 1) *
          ∑' n : G.periods, k ((x 0 - x 1 - (n : Pos)), v 0 - v 1)) *
          Q (v 1 + (1 / 2 : ℝ) • (v 0 - v 1)) ∂(Measure.pi fun _ => (volume : Measure Pos))
          ∂(Measure.pi fun _ => (volume : Measure Pos))
      ≤ ∫⁻ v : Fin 2 → Pos, latC * ((∫⁻ z : Pos, k (z, v 0 - v 1)) * Q (v 1 + (1 / 2 : ℝ) • (v 0 - v 1)))
          ∂(Measure.pi fun _ => (volume : Measure Pos)) := lintegral_mono fun v => hstep v
    _ = ∫⁻ p : Pos × Pos, latC * ((∫⁻ z : Pos, k (z, p.1 - p.2)) * Q (p.2 + (1 / 2 : ℝ) • (p.1 - p.2)))
          := (measurePreserving_finTwoArrow (volume : Measure Pos)).lintegral_comp hmeasF
    _ = latC * ∫⁻ p : Pos × Pos, (∫⁻ z : Pos, k (z, p.1 - p.2)) * Q (p.2 + (1 / 2 : ℝ) • (p.1 - p.2))
          := lintegral_const_mul' _ _ latC_ne_top
    _ = latC * ((∫⁻ u : Pos, ∫⁻ z : Pos, k (z, u)) * ∫⁻ y : Pos, Q y) := by
          rw [velocity_pair_integral hGm hQ]
    _ = latC * (∫⁻ y : Pos, Q y) * ∫⁻ q : Pos × Pos, k q := by
          rw [hk_eq]
          ring

theorem lam_mem (D : ExitData I) {t : ℝ≥0} (ht : t ≤ D.T) : lam D.l0 D.κ t ∈ Set.Icc (D.l0 / 2) D.l0 := by
  have htR : (t : ℝ) ≤ D.T := NNReal.coe_le_coe.2 ht
  have ht0 : 0 ≤ (t : ℝ) := t.coe_nonneg
  have hkT : D.κ * (t : ℝ) ≤ Real.log 2 := by
    have := mul_le_mul_of_nonneg_left htR D.hκ
    linarith [D.hT]
  refine ⟨?_, lam_le_l0 D.l0 D.κ (t : ℝ) D.hl0.le D.hκ ht0⟩
  unfold lam
  have h1 : Real.exp (-Real.log 2) ≤ Real.exp (-D.κ * (t : ℝ)) :=
    Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have h3 : D.l0 * (1 / 2) ≤ D.l0 * Real.exp (-D.κ * (t : ℝ)) :=
    mul_le_mul_of_nonneg_left (h2 ▸ h1) D.hl0.le
  linarith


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

/-- The measure `μ^{(k)}_t` of the hierarchy is absolutely continuous (copy of the density step of `dual_prefix`). -/
theorem mu_ac_first (D : ExitData I) {k : ℕ} (hkN : k ≤ D.N) {t : ℝ≥0} (ht : t ≤ D.T) :
    D.mu hkN t ≪ volume := by
  classical
  haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (initialMeasure D.fIn) := initialMeasure_isProb D.fIn D.hf.2.2.2.2.1
  have hΛ : 0 ≤ D.Λ := le_trans (D.hf.2.1 0) (D.hf.2.2.1 0)
  have hμN := pi_initial_le D.N D.fIn D.hf.1 D.hf.2.2.1 hΛ
  obtain ⟨_, _, _, hden⟩ := muK_density D.N I D.A0 D.A D.M D.Cs D.hCs D.hK D.hW D.hZ hμN rfl hkN D.T
  exact (hden t ht).1

/-- The exponent bookkeeping: `(C·(B^{256/255}))^{255/256} = C^{255/256} B` after the outer factor. -/
theorem ennreal_chain (a B : ℝ) (Cd : ℝ≥0∞) (hCd : Cd ≠ ⊤) (ha : 0 ≤ a) (hB : 0 ≤ B) :
    ENNReal.ofReal a ^ (1 / 256 : ℝ) * (Cd * ENNReal.ofReal (B ^ (256 / 255 : ℝ))) ^ (255 / 256 : ℝ) =
      ENNReal.ofReal (a ^ (1 / 256 : ℝ) * Cd.toReal ^ (255 / 256 : ℝ) * B) := by
  obtain ⟨c, hc0, rfl⟩ : ∃ c : ℝ, 0 ≤ c ∧ Cd = ENNReal.ofReal c :=
    ⟨Cd.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hCd).symm⟩
  rw [ENNReal.toReal_ofReal hc0, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg ha (by norm_num), ENNReal.ofReal_rpow_of_nonneg hc0 (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hB _) (by norm_num), ← Real.rpow_mul hB]
  norm_num
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc0 _), ← ENNReal.ofReal_mul (Real.rpow_nonneg ha _),
    mul_assoc]

/-- Integral of a majorant against `μ^{(2)}_t`: `dual_estimate` (the measure is carried by `𝒜_2`: apply it to `h·1_{𝒜_2}`), `hY`, `pair_dual_integral`. -/
theorem pair_mu_bound (hε : I.ε = -1) (l0 C0 : ℝ) (hl0 : 0 < l0) : ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ (D : ExitData I) (h2 : 2 ≤ D.N), D.l0 = l0 → D.C0 = C0 →
    ∀ t : ℝ≥0, t ≤ D.T → ∀ (B : ℝ) (h : Phase → ℝ≥0∞), 0 ≤ B → IsMaj I D.N l0 B h →
      ∫⁻ w, perSum I.geom h (relOf w) ∂(D.mu h2 t) ≤ ENNReal.ofReal (Cm * B) := by
  obtain ⟨Cd, hCd, hpd⟩ := pair_dual_integral hε l0 hl0
  refine ⟨(C0 ^ 2) ^ (1 / 256 : ℝ) * Cd.toReal ^ (255 / 256 : ℝ), ?_, ?_⟩
  · exact mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  intro D h2 hD hC0 t ht B h hB hmaj
  have hl : D.l0 = l0 := hD
  have hac : D.mu h2 t ≪ volume := mu_ac_first D h2 ht
  haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  haveI : SFinite (D.mu h2 t) := muK_sfinite I D.N D.A0 D.A D.M D.Cs h2 D.ν (W := D.W) (Zr := D.Zr) t
  have hA : MeasurableSet (Aset I.ε I.geom D.N D.A 2) := measurableSet_Aset _ _ _ _ _
  have hm : Measurable h := hmaj.meas
  have hrel : Measurable (relOf : (Fin 2 → Phase) → Phase) := by
    unfold relOf
    fun_prop
  have hHm : Measurable (fun w : Fin 2 → Phase => perSum I.geom h (relOf w)) := by
    unfold perSum
    exact measurable_tsum_periods I.geom
      (fun n (w : Fin 2 → Phase) => h ((relOf w).1 - (n : Pos), (relOf w).2))
      (fun n => hm.comp (((measurable_fst.comp hrel).sub measurable_const).prodMk (measurable_snd.comp hrel)))
  have hsupp := mu_supported D h2 ht
  have hae : ∀ᵐ w ∂(D.mu h2 t), w ∈ Aset I.ε I.geom D.N D.A 2 := by
    rw [ae_iff]
    exact hsupp
  set S := Aset I.ε I.geom D.N D.A 2 with hS
  set h' : (Fin 2 → Phase) → ℝ≥0∞ := S.indicator (fun w => perSum I.geom h (relOf w)) with hh'
  have hm' : Measurable h' := hHm.indicator hA
  have heq : ∫⁻ w, perSum I.geom h (relOf w) ∂(D.mu h2 t) = ∫⁻ w, h' w ∂(D.mu h2 t) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with w hw
    rw [hh', Set.indicator_of_mem hw]
  have hp : (0 : ℝ) < 256 / 255 := by norm_num
  have hpt : ∀ w : Fin 2 → Phase, h' w ^ (256 / 255 : ℝ) *
      ENNReal.ofReal (wk I D.N (k := 2) (by norm_num) D.l0 D.κ t w) ^ (-(1 / 255 : ℝ)) =
      S.indicator (fun w => perSum I.geom h (relOf w) ^ (256 / 255 : ℝ) *
        ENNReal.ofReal (wk I D.N (k := 2) (by norm_num) D.l0 D.κ t w) ^ (-(1 / 255 : ℝ))) w := by
    intro w
    by_cases hw : w ∈ S
    · rw [hh', Set.indicator_of_mem hw, Set.indicator_of_mem hw]
    · rw [hh', Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, ENNReal.zero_rpow_of_pos hp, zero_mul]
  have hint : ∫⁻ w, h' w ^ (256 / 255 : ℝ) *
      ENNReal.ofReal (wk I D.N (k := 2) (by norm_num) D.l0 D.κ t w) ^ (-(1 / 255 : ℝ)) =
      ∫⁻ w in S, perSum I.geom h (relOf w) ^ (256 / 255 : ℝ) *
        ENNReal.ofReal (wk I D.N (k := 2) (by norm_num) D.l0 D.κ t w) ^ (-(1 / 255 : ℝ)) := by
    rw [lintegral_congr hpt, lintegral_indicator hA]
  have hdual := dual_estimate I D.N (by norm_num : 0 < 2) D.l0 D.κ t (D.mu h2 t) hac hm'
  have hD2 := hpd D hl t ht h hm hmaj.supp
  have hlam : lam D.l0 D.κ t ∈ Set.Icc (l0 / 2) l0 := hl ▸ lam_mem D ht
  have hJ := hmaj.bound (lam D.l0 D.κ t) hlam
  have hin : ∫⁻ w, h' w ^ (256 / 255 : ℝ) *
      ENNReal.ofReal (wk I D.N (k := 2) (by norm_num) D.l0 D.κ t w) ^ (-(1 / 255 : ℝ)) ≤
      Cd * ENNReal.ofReal (B ^ (256 / 255 : ℝ)) := by
    rw [hint]
    exact hD2.trans (mul_le_mul_of_nonneg_left hJ zero_le)
  have hYle : Ynorm I D.N (by norm_num : 0 < 2) D.l0 D.κ t (D.mu h2 t) ≤ ENNReal.ofReal (C0 ^ 2) := by
    have := D.hY t ht 2 (by norm_num) h2
    rw [hC0] at this
    exact this
  rw [heq]
  refine hdual.trans ?_
  calc Ynorm I D.N (by norm_num : 0 < 2) D.l0 D.κ t (D.mu h2 t) ^ (1 / (256 : ℝ)) *
        (∫⁻ w, h' w ^ (256 / 255 : ℝ) * ENNReal.ofReal (wk I D.N (k := 2) (by norm_num) D.l0 D.κ t w) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ)
      ≤ ENNReal.ofReal (C0 ^ 2) ^ (1 / 256 : ℝ) * (Cd * ENNReal.ofReal (B ^ (256 / 255 : ℝ))) ^ (255 / 256 : ℝ) := by
        gcongr
    _ = ENNReal.ofReal ((C0 ^ 2) ^ (1 / 256 : ℝ) * Cd.toReal ^ (255 / 256 : ℝ) * B) :=
        ennreal_chain _ _ Cd hCd (sq_nonneg _) hB

/-- The external flux `Jflux` is measurable in its `k`-particle argument, so `‖Jflux‖ₑ` is measurable. -/
theorem measurable_Jflux_enorm_st (I : Interaction) (N k : ℕ) (i : Fin k) (μ1 : Measure (Fin (k + 1) → Phase)) :
    Measurable (fun z : Fin k → Phase => ‖Jflux I N k i μ1 z‖ₑ) := by
  have hr : Measurable (fun p : (Fin k → Phase) × Phase =>
      (μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) p.1 p.2)).toReal) :=
    ((Measure.measurable_rnDeriv μ1 volume).comp (measurable_snoc_pair k)).ennreal_toReal
  have hk : Measurable (fun p : (Fin k → Phase) × Phase => I.K ((p.1 i).1 - p.2.1)) :=
    (measurable_interaction_K I).comp (by fun_prop)
  have hF : Measurable (fun p : (Fin k → Phase) × Phase =>
      (μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) p.1 p.2)).toReal • I.K ((p.1 i).1 - p.2.1)) :=
    hr.smul hk
  have hint : Measurable (fun z : Fin k → Phase =>
      ∫ yu : Phase, (μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) z yu)).toReal • I.K ((z i).1 - yu.1)) :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hJm : Measurable (fun z : Fin k → Phase => Jflux I N k i μ1 z) := by
    unfold Jflux
    exact (measurable_const (a := ((N : ℝ) - k) / N)).smul hint
  exact hJm.eNorm

/-- A `256`-th root step: `X ^ 256 ≤ Z * D ^ 255` gives `X ≤ Z ^ (1/256) * D ^ (255/256)`. -/
theorem flux_holder_root (X Z D : ℝ≥0∞) (h : X ^ (256 : ℝ) ≤ Z * D ^ (255 : ℝ)) :
    X ≤ Z ^ (1 / 256 : ℝ) * D ^ (255 / 256 : ℝ) := by
  have h1 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 256)
  rw [← ENNReal.rpow_mul, show (256 : ℝ) * (1 / 256) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 256), ← ENNReal.rpow_mul,
    show (255 : ℝ) * (1 / 256) = 255 / 256 by norm_num] at h1
  exact h1

/-- The same against the flux (`hJ` with `k = 2`; Hölder with exponents `256`, `256/255` and `w = w^{1/256} w^{-1/256}`). -/
theorem pair_flux_bound (hε : I.ε = -1) (l0 C0 CA : ℝ) (hl0 : 0 < l0) : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ (D : ExitData I) (h3 : 3 ≤ D.N), D.l0 = l0 → D.C0 = C0 →
    D.CA = CA → ∀ t : ℝ≥0, t ≤ D.T → ∀ (B : ℝ) (h : Phase → ℝ≥0∞), 0 ≤ B → IsMaj I D.N l0 B h → ∀ i : Fin 2,
      ∫⁻ w in Aset I.ε I.geom D.N D.A 2, ‖Jflux I D.N 2 i (D.mu h3 t) w‖ₑ * perSum I.geom h (relOf w) ≤ ENNReal.ofReal (Cf * B) := by
  obtain ⟨Cd, hCd, hpd⟩ := pair_dual_integral hε l0 hl0
  refine ⟨(max (CA * C0 ^ (2 + 1)) 0) ^ (1 / 256 : ℝ) * Cd.toReal ^ (255 / 256 : ℝ),
    mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (Real.rpow_nonneg ENNReal.toReal_nonneg _), ?_⟩
  intro D h3 hl hC0 hCA t ht B h hB hmaj i
  set S := Aset I.ε I.geom D.N D.A 2 with hS
  have hm : Measurable h := hmaj.meas
  have hrel : Measurable (relOf : (Fin 2 → Phase) → Phase) := by
    unfold relOf
    fun_prop
  have hHm : Measurable (fun w : Fin 2 → Phase => perSum I.geom h (relOf w)) := by
    unfold perSum
    exact measurable_tsum_periods I.geom
      (fun n (w : Fin 2 → Phase) => h ((relOf w).1 - (n : Pos), (relOf w).2))
      (fun n => hm.comp (((measurable_fst.comp hrel).sub measurable_const).prodMk (measurable_snd.comp hrel)))
  have hlam : lam D.l0 D.κ t ∈ Set.Icc (l0 / 2) l0 := hl ▸ lam_mem D ht
  have hD2 := hpd D hl t ht h hm hmaj.supp
  have hJb := hmaj.bound (lam D.l0 D.κ t) hlam
  have hin : ∫⁻ w in S, perSum I.geom h (relOf w) ^ (256 / 255 : ℝ) *
      ENNReal.ofReal (wk I D.N (k := 2) (by norm_num) D.l0 D.κ t w) ^ (-(1 / 255 : ℝ)) ≤
      Cd * ENNReal.ofReal (B ^ (256 / 255 : ℝ)) :=
    hD2.trans (mul_le_mul_of_nonneg_left hJb zero_le)
  have hLp : ∫⁻ a in S, ‖Jflux I D.N 2 i (D.mu h3 t) a‖ₑ ^ (256 : ℝ) *
      ENNReal.ofReal (wk I D.N (k := 2) (by norm_num) D.l0 D.κ t a) ≤ ENNReal.ofReal (CA * C0 ^ (2 + 1)) := by
    have hb := D.hJ t ht 2 (by norm_num) (by omega) i
    rw [hCA, hC0] at hb
    refine le_trans ?_ hb
    unfold LpW
    exact setLIntegral_le_lintegral _ _
  have hA : ∫⁻ a in S, ‖Jflux I D.N 2 i (D.mu h3 t) a‖ₑ ^ (256 : ℝ) *
      ENNReal.ofReal (wk I D.N (k := 2) (by norm_num) D.l0 D.κ t a) ≤
      ENNReal.ofReal (max (CA * C0 ^ (2 + 1)) 0) :=
    hLp.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hBw : ∫⁻ a in S, perSum I.geom h (relOf a) ^ (256 / 255 : ℝ) *
      (1 / ENNReal.ofReal (wk I D.N (k := 2) (by norm_num) D.l0 D.κ t a)) ^ (1 / 255 : ℝ) =
      ∫⁻ a in S, perSum I.geom h (relOf a) ^ (256 / 255 : ℝ) *
        ENNReal.ofReal (wk I D.N (k := 2) (by norm_num) D.l0 D.κ t a) ^ (-(1 / 255 : ℝ)) :=
    lintegral_congr fun a => by rw [one_div, ENNReal.inv_rpow, ENNReal.rpow_neg]
  have hBle : ∫⁻ a in S, perSum I.geom h (relOf a) ^ (256 / 255 : ℝ) *
      (1 / ENNReal.ofReal (wk I D.N (k := 2) (by norm_num) D.l0 D.κ t a)) ^ (1 / 255 : ℝ) ≤
      Cd * ENNReal.ofReal (B ^ (256 / 255 : ℝ)) := by
    rw [hBw]
    exact hin
  have hB255 := ENNReal.rpow_le_rpow hBle (by norm_num : (0 : ℝ) ≤ 255)
  have hH := holder_weighted ((volume : Measure (Fin 2 → Phase)).restrict S)
    (fun a => perSum I.geom h (relOf a)) (fun a => ‖Jflux I D.N 2 i (D.mu h3 t) a‖ₑ)
    (fun a => ENNReal.ofReal (wk I D.N (k := 2) (by norm_num) D.l0 D.κ t a)) 1
    hHm.aemeasurable (measurable_Jflux_enorm_st I D.N 2 i (D.mu h3 t)).aemeasurable
    ((measurable_wk I D.N (by norm_num : 0 < 2) D.l0 D.κ t).ennreal_ofReal.aemeasurable)
    (fun a => (ENNReal.ofReal_pos.2 (wk_pos I D.N (by norm_num) D.l0 D.κ t a)).ne')
    (fun a => ENNReal.ofReal_ne_top) one_ne_zero ENNReal.one_ne_top
  simp only [mul_one] at hH
  have hX := hH.trans (mul_le_mul' hA hB255)
  calc ∫⁻ w in S, ‖Jflux I D.N 2 i (D.mu h3 t) w‖ₑ * perSum I.geom h (relOf w)
      = ∫⁻ w in S, perSum I.geom h (relOf w) * ‖Jflux I D.N 2 i (D.mu h3 t) w‖ₑ :=
        lintegral_congr fun w => mul_comm _ _
    _ ≤ ENNReal.ofReal (max (CA * C0 ^ (2 + 1)) 0) ^ (1 / 256 : ℝ) *
          (Cd * ENNReal.ofReal (B ^ (256 / 255 : ℝ))) ^ (255 / 256 : ℝ) :=
        flux_holder_root _ _ _ hX
    _ = ENNReal.ofReal ((max (CA * C0 ^ (2 + 1)) 0) ^ (1 / 256 : ℝ) * Cd.toReal ^ (255 / 256 : ℝ) * B) :=
        ennreal_chain _ _ Cd hCd (le_max_right _ _) hB

end VPFPChaos.Stops
