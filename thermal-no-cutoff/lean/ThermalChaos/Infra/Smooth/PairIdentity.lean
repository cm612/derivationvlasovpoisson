module

public import ThermalChaos.Infra.Smooth.Mfun
public import ThermalChaos.Infra.Torus.SplitPoisson
public import ThermalChaos.Infra.Torus.SplitSmooth
public import ThermalChaos.Infra.Torus.SplitLaplacian

/-!
# GF3a part 1: the potential `V = green ⋆ eta` and the pair identities

`gfV g a = geConv (green g) (eta a)` is the potential of the mollifier.  We prove: continuity and boundedness of
`gfV`, the formula `smoothGreen = (eta ⋆ V)` (Fubini over `ℝ³`), and the two pair identities

* A: `∫_D green(x-y) u_q(y) dy = V(x-q)`,
* B: `∫_D u_p(x) V(x-q) dx = smoothGreen(p-q)`,

where `D = gfD g` is the cell (torus) or `ℝ³` (trap) and `u_p = periodised g (eta a) (· - p)`.
-/

@[expose] public section

namespace ThermalChaos.GreenProofs

open ThermalChaos MeasureTheory Set
open scoped ENNReal ContDiff

/-- The potential `V(x) = ∫ green(x - z) eta(z) dz` (geConv form). -/
noncomputable def gfV (g : Geometry) (a : ℝ) : Pos → ℝ := geConv (green g) (eta a)

/-- The integration domain of the form: the cell (torus) or `ℝ³` (trap). -/
noncomputable def gfD : Geometry → Measure Pos
  | .torus => volume.restrict cell
  | .trap _ => volume

theorem gfq_green_meas (g : Geometry) : Measurable (green g) := by
  cases g with
  | torus => exact gb_torusGreen_spec.measurable
  | trap om => exact measurable_norm.inv

theorem gfq_neg_lattice {k : Pos} (hk : k ∈ lattice) : -k ∈ lattice := by
  intro i
  obtain ⟨n, hn⟩ := hk i
  exact ⟨-n, by simp [hn]⟩

/-- The kernel `|green(x - ·)|` is integrable on every ball centred at `0`. -/
theorem gfq_green_norm_int (g : Geometry) (x : Pos) (r : ℝ) :
    Integrable ((Metric.closedBall (0 : Pos) r).indicator (fun y => ‖green g (x - y)‖)) := by
  have hloc : IntegrableOn (green g) (Metric.closedBall x r) :=
    (ge_green_locallyIntegrable g).integrableOn_isCompact (isCompact_closedBall x r)
  have hind : Integrable ((Metric.closedBall x r).indicator (fun z => ‖green g z‖)) :=
    IntegrableOn.integrable_indicator hloc.norm measurableSet_closedBall
  convert hind.comp_sub_left x using 1
  funext y
  have hiff : y ∈ Metric.closedBall (0 : Pos) r ↔ x - y ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right, dist_eq_norm,
      sub_sub_cancel_left, norm_neg]
  by_cases hy : y ∈ Metric.closedBall (0 : Pos) r
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hiff.mp hy)]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun h => hy (hiff.mpr h))]

theorem gfq_V_cont (g : Geometry) (a : ℝ) (ha : 0 < a) : Continuous (gfV g a) := by
  have hη := gd_eta_facts a ha
  unfold gfV geConv
  exact hη.2.2.2.2.1.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (ge_green_locallyIntegrable g) hη.1.continuous

theorem gfq_V_flip (g : Geometry) (a : ℝ) (x : Pos) :
    gfV g a x = ∫ y, eta a y * green g (x - y) := ge_conv_flip_integral (green g) (eta a) x

theorem gfq_V_periodic (a : ℝ) (x k : Pos) (hk : k ∈ lattice) :
    gfV .torus a (x + k) = gfV .torus a x := by
  rw [gfq_V_flip, gfq_V_flip]
  congr 1
  funext y
  have hG : green .torus (x + k - y) = green .torus (x - y) := by
    show torusGreen (x + k - y) = torusGreen (x - y)
    rw [show x + k - y = (x - y) + k by abel]
    exact gb_torusGreen_spec.periodic (x - y) k hk
  rw [hG]

/-- A continuous periodic function is bounded. -/
theorem gfq_bdd_cont_periodic {F : Pos → ℝ} (hc : Continuous F) (hp : Periodic F) :
    ∃ B, ∀ x, ‖F x‖ ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Pos) 2).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun x => ?_⟩
  set y := wrapVec x with hy_def
  have hy : y ∈ cell := wrapVec_mem_cell x
  have hlat : x - y ∈ lattice := by
    intro i
    refine ⟨⌊x i⌋, ?_⟩
    simp [hy_def, wrapVec]
  have hxy : F x = F y := by
    have h := hp y (x - y) hlat
    rwa [show y + (x - y) = x by abel] at h
  rw [hxy]
  have hyb : ‖y‖ ≤ 2 := gfp_cell_norm_le hy
  exact hC y (by simpa [Metric.mem_closedBall, dist_zero_right] using hyb)

/-- The potential is bounded (torus: periodic and continuous; trap: `0 ≤ V ≤ 1` outside a ball). -/
theorem gfq_V_bdd (g : Geometry) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) :
    ∃ B, ∀ x, ‖gfV g a x‖ ≤ B := by
  cases g with
  | torus =>
    exact gfq_bdd_cont_periodic (gfq_V_cont .torus a ha) (fun x k hk => gfq_V_periodic a x k hk)
  | trap om =>
    have hη := gd_eta_facts a ha
    have hnn : ∀ x, 0 ≤ gfV (.trap om) a x := fun x => by
      rw [gfq_V_flip]
      refine integral_nonneg fun y => mul_nonneg (hη.2.1 y) ?_
      show (0 : ℝ) ≤ ‖x - y‖⁻¹
      positivity
    have hint1 : Integrable (eta a) := hη.1.continuous.integrable_of_hasCompactSupport hη.2.2.2.2.1
    have le1 : ∀ x : Pos, 2 ≤ ‖x‖ → gfV (.trap om) a x ≤ 1 := by
      intro x hx
      rw [gfq_V_flip]
      have hpt : ∀ y : Pos, eta a y * green (.trap om) (x - y) ≤ eta a y := by
        intro y
        by_cases hy : a ≤ ‖y‖
        · rw [hη.2.2.2.1 y hy]
          simp
        · push_neg at hy
          have h1 : 1 ≤ ‖x - y‖ := by
            have := norm_sub_norm_le x y
            linarith
          have hG : green (.trap om) (x - y) ≤ 1 := by
            show ‖x - y‖⁻¹ ≤ 1
            exact inv_le_one_of_one_le₀ h1
          calc eta a y * green (.trap om) (x - y) ≤ eta a y * 1 :=
                mul_le_mul_of_nonneg_left hG (hη.2.1 y)
            _ = eta a y := mul_one _
      calc ∫ y, eta a y * green (.trap om) (x - y) ≤ ∫ y, eta a y :=
            integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (hη.2.1 y)
              (by show (0 : ℝ) ≤ ‖x - y‖⁻¹; positivity)) hint1 (ae_of_all _ hpt)
        _ = 1 := hη.2.2.2.2.2
    have hc := gfq_V_cont (.trap om) a ha
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Pos) 2).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max C 1, fun x => ?_⟩
    by_cases hx : ‖x‖ ≤ 2
    · have := hC x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
      exact this.trans (le_max_left _ _)
    · push_neg at hx
      rw [Real.norm_of_nonneg (hnn x)]
      exact (le1 x hx.le).trans (le_max_right _ _)

/-- Smoothed kernel as a convolution: `smoothGreen = eta ⋆ V` (Fubini over `ℝ³`). -/
theorem gfq_smooth_formula (g : Geometry) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (x : Pos) :
    smoothGreen g a x = ∫ w, eta a w * gfV g a (x - w) := by
  obtain ⟨hη, hη0, -, hz, hcs, -⟩ := gd_eta_facts a ha
  obtain ⟨C0, hC0⟩ := gfp_bdd_compact hη hcs 0
  have hC0' : ∀ y, ‖eta a y‖ ≤ C0 := fun y => by simpa [norm_iteratedFDeriv_zero] using hC0 y
  have hC0nn : 0 ≤ C0 := (norm_nonneg _).trans (hC0' 0)
  have hηc : Continuous (eta a) := hη.continuous
  have hI : Integrable (eta a) := hηc.integrable_of_hasCompactSupport hcs
  have hmeas : Measurable (fun p : Pos × Pos => green g (x - p.1) * (eta a (p.1 - p.2) * eta a p.2)) :=
    ((gfq_green_meas g).comp (measurable_const.sub measurable_fst)).mul
      ((hηc.measurable.comp (measurable_fst.sub measurable_snd)).mul (hηc.measurable.comp measurable_snd))
  have hbound : Integrable (fun p : Pos × Pos =>
      (Metric.closedBall (0 : Pos) (2 * a)).indicator (fun y => ‖green g (x - y)‖) p.1 * (C0 * eta a p.2))
      (volume.prod volume) :=
    Integrable.mul_prod (gfq_green_norm_int g x (2 * a)) (hI.const_mul C0)
  have hpt : ∀ p : Pos × Pos, ‖green g (x - p.1) * (eta a (p.1 - p.2) * eta a p.2)‖ ≤
      (Metric.closedBall (0 : Pos) (2 * a)).indicator (fun y => ‖green g (x - y)‖) p.1 * (C0 * eta a p.2) := by
    intro p
    by_cases h0 : eta a (p.1 - p.2) * eta a p.2 = 0
    · rw [h0, mul_zero, norm_zero]
      exact mul_nonneg (Set.indicator_nonneg (fun y _ => norm_nonneg _) p.1) (mul_nonneg hC0nn (hη0 _))
    · have hη2 : eta a p.2 ≠ 0 := right_ne_zero_of_mul h0
      have hη1 : eta a (p.1 - p.2) ≠ 0 := left_ne_zero_of_mul h0
      have hn2 : ‖p.2‖ < a := lt_of_not_ge fun h => hη2 (hz _ h)
      have hn1 : ‖p.1 - p.2‖ < a := lt_of_not_ge fun h => hη1 (hz _ h)
      have hmem : p.1 ∈ Metric.closedBall (0 : Pos) (2 * a) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h3 := norm_add_le (p.1 - p.2) p.2
        rw [sub_add_cancel] at h3
        linarith
      rw [Set.indicator_of_mem hmem, norm_mul, norm_mul, Real.norm_of_nonneg (hη0 (p.1 - p.2)),
        Real.norm_of_nonneg (hη0 p.2)]
      have h1 : eta a (p.1 - p.2) ≤ C0 := by
        have := hC0' (p.1 - p.2)
        rwa [Real.norm_of_nonneg (hη0 _)] at this
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (hη0 _)) (norm_nonneg _)
  have hint : Integrable (fun p : Pos × Pos => green g (x - p.1) * (eta a (p.1 - p.2) * eta a p.2))
      (volume.prod volume) :=
    Integrable.mono' hbound hmeas.aestronglyMeasurable (ae_of_all _ hpt)
  have inner : ∀ w : Pos, ∫ y, green g (x - y) * eta a (y - w) = gfV g a (x - w) := by
    intro w
    rw [gfq_V_flip]
    calc ∫ y, green g (x - y) * eta a (y - w)
        = ∫ y, green g (x - (w + y)) * eta a (w + y - w) :=
          (integral_add_left_eq_self (fun y => green g (x - y) * eta a (y - w)) w).symm
      _ = ∫ y, eta a y * green g (x - w - y) := by
          congr 1
          funext z
          rw [add_sub_cancel_left, show x - (w + z) = x - w - z by abel]
          ring
  have e1 : ∀ y : Pos, green g (x - y) * ∫ w, eta a (y - w) * eta a w
      = ∫ w, green g (x - y) * (eta a (y - w) * eta a w) := fun y => (integral_const_mul _ _).symm
  have e2 : ∀ w : Pos, ∫ y, green g (x - y) * (eta a (y - w) * eta a w)
      = eta a w * ∫ y, green g (x - y) * eta a (y - w) := by
    intro w
    rw [← integral_const_mul]
    congr 1
    funext y
    ring
  unfold smoothGreen nu
  simp only [e1]
  refine (integral_integral_swap (f := fun y w => green g (x - y) * (eta a (y - w) * eta a w)) hint).trans ?_
  congr 1
  funext w
  rw [e2, inner]

/-- The tail identity: `∫ eta(w) V(z + w) dw = smoothGreen(z)` (`eta` is even). -/
theorem gfq_tail (g : Geometry) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (z : Pos) :
    ∫ w, eta a w * gfV g a (z + w) = smoothGreen g a z := by
  rw [gfq_smooth_formula g a ha ha' z]
  have hev : ∀ w : Pos, eta a (-w) = eta a w := fun w => (gd_eta_facts a ha).2.2.1 (-w) w (norm_neg w)
  calc ∫ w, eta a w * gfV g a (z + w) = ∫ w, eta a (-w) * gfV g a (z - -w) := by
        congr 1
        funext w
        rw [hev, sub_neg_eq_add]
    _ = ∫ w, eta a w * gfV g a (z - w) :=
        integral_neg_eq_self (fun w => eta a w * gfV g a (z - w)) volume

/-- Pair identity A: `∫_D green(x - y) u_q(y) dy = V(x - q)`. -/
theorem gfq_pairA (g : Geometry) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (x q : Pos) :
    ∫ y, green g (x - y) * periodised g (eta a) (y - q) ∂(gfD g) = gfV g a (x - q) := by
  cases g with
  | torus =>
    show ∫ y in cell, green .torus (x - y) * per (eta a) (y - q) = gfV .torus a (x - q)
    have hGp : ∀ y k : Pos, k ∈ lattice → green .torus (x - (y + k)) = green .torus (x - y) := by
      intro y k hk
      show torusGreen (x - (y + k)) = torusGreen (x - y)
      rw [show x - (y + k) = (x - y) + -k by abel]
      exact gb_torusGreen_spec.periodic (x - y) (-k) (gfq_neg_lattice hk)
    have hP : Periodic (fun y => green .torus (x - y) * per (eta a) (y - q)) := by
      intro y k hk
      show green .torus (x - (y + k)) * per (eta a) (y + k - q)
        = green .torus (x - y) * per (eta a) (y - q)
      rw [hGp y k hk, show y + k - q = (y - q) + k by abel, gfp_per_periodic (eta a) (y - q) k hk]
    have hf : ∀ y : Pos, 1/4 < ‖y‖ → eta a y = 0 := fun y hy => (gd_eta_facts a ha).2.2.2.1 y (by linarith)
    have hφ : Periodic (fun w => green .torus (x - (q + w))) := by
      intro w k hk
      show green .torus (x - (q + (w + k))) = green .torus (x - (q + w))
      rw [← add_assoc]
      exact hGp (q + w) k hk
    calc ∫ y in cell, green .torus (x - y) * per (eta a) (y - q)
        = ∫ w in cell, green .torus (x - (q + w)) * per (eta a) (q + w - q) := (gc_cell_add hP q).symm
      _ = ∫ w in cell, ThermalChaos.Torus.periodize (eta a) w * green .torus (x - (q + w)) := by
          congr 1
          funext w
          rw [add_sub_cancel_left, gbu_per_eq_periodize]
          ring
      _ = ∫ w, eta a w * green .torus (x - (q + w)) := ge_per_unfold_general hf hφ
      _ = gfV .torus a (x - q) := by
          rw [gfq_V_flip]
          congr 1
          funext w
          rw [show x - (q + w) = x - q - w by abel]
  | trap om =>
    show ∫ y, green (.trap om) (x - y) * eta a (y - q) = gfV (.trap om) a (x - q)
    calc ∫ y, green (.trap om) (x - y) * eta a (y - q)
        = ∫ w, green (.trap om) (x - (q + w)) * eta a (q + w - q) :=
          (integral_add_left_eq_self (fun y => green (.trap om) (x - y) * eta a (y - q)) q).symm
      _ = ∫ w, eta a w * green (.trap om) (x - q - w) := by
          congr 1
          funext w
          rw [add_sub_cancel_left, show x - (q + w) = x - q - w by abel]
          ring
      _ = gfV (.trap om) a (x - q) := by rw [gfq_V_flip]

/-- Pair identity B: `∫_D u_p(x) V(x - q) dx = smoothGreen(p - q)`. -/
theorem gfq_pairB (g : Geometry) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (p q : Pos) :
    ∫ x, periodised g (eta a) (x - p) * gfV g a (x - q) ∂(gfD g) = smoothGreen g a (p - q) := by
  cases g with
  | torus =>
    show ∫ x in cell, per (eta a) (x - p) * gfV .torus a (x - q) = smoothGreen .torus a (p - q)
    have hF : Periodic (fun x => per (eta a) (x - p) * gfV .torus a (x - q)) := by
      intro x k hk
      show per (eta a) (x + k - p) * gfV .torus a (x + k - q)
        = per (eta a) (x - p) * gfV .torus a (x - q)
      rw [show x + k - p = (x - p) + k by abel, show x + k - q = (x - q) + k by abel,
        gfp_per_periodic (eta a) (x - p) k hk, gfq_V_periodic a (x - q) k hk]
    have hf : ∀ y : Pos, 1/4 < ‖y‖ → eta a y = 0 := fun y hy => (gd_eta_facts a ha).2.2.2.1 y (by linarith)
    have hφ : Periodic (fun w => gfV .torus a ((p - q) + w)) := by
      intro w k hk
      show gfV .torus a ((p - q) + (w + k)) = gfV .torus a ((p - q) + w)
      rw [← add_assoc]
      exact gfq_V_periodic a _ k hk
    calc ∫ x in cell, per (eta a) (x - p) * gfV .torus a (x - q)
        = ∫ w in cell, per (eta a) (p + w - p) * gfV .torus a (p + w - q) := (gc_cell_add hF p).symm
      _ = ∫ w in cell, ThermalChaos.Torus.periodize (eta a) w * gfV .torus a ((p - q) + w) := by
          congr 1
          funext w
          rw [add_sub_cancel_left, gbu_per_eq_periodize, show p + w - q = (p - q) + w by abel]
      _ = ∫ w, eta a w * gfV .torus a ((p - q) + w) := ge_per_unfold_general hf hφ
      _ = smoothGreen .torus a (p - q) := gfq_tail .torus a ha ha' (p - q)
  | trap om =>
    show ∫ x, eta a (x - p) * gfV (.trap om) a (x - q) = smoothGreen (.trap om) a (p - q)
    calc ∫ x, eta a (x - p) * gfV (.trap om) a (x - q)
        = ∫ w, eta a (p + w - p) * gfV (.trap om) a (p + w - q) :=
          (integral_add_left_eq_self (fun x => eta a (x - p) * gfV (.trap om) a (x - q)) p).symm
      _ = ∫ w, eta a w * gfV (.trap om) a ((p - q) + w) := by
          congr 1
          funext w
          rw [add_sub_cancel_left, show p + w - q = (p - q) + w by abel]
      _ = smoothGreen (.trap om) a (p - q) := gfq_tail (.trap om) a ha ha' (p - q)

/-- The kernel `y ↦ green(x - y) u_q(y)` is integrable on the domain. -/
theorem gfq_K2 (g : Geometry) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (x q : Pos) :
    Integrable (fun y => green g (x - y) * periodised g (eta a) (y - q)) (gfD g) := by
  cases g with
  | torus =>
    have hG0 : IntegrableOn torusGreen cell := gb_torusGreen_spec.integrable_cell
    have hK : IntegrableOn (fun z => torusGreen (-z)) cell :=
      gb_cell_reflect_integrable gb_torusGreen_spec.periodic hG0
    have hKi : IntegrableOn (fun y => torusGreen (-(-x + y))) cell :=
      gc_cell_add_integrable (gb_neg_periodic gb_torusGreen_spec.periodic) hK (-x)
    have hGi : IntegrableOn (fun y => green .torus (x - y)) cell :=
      hKi.congr (ae_of_all _ fun y => by
        show torusGreen (-(-x + y)) = torusGreen (x - y)
        congr 1
        abel)
    have hcont : Continuous (fun y => per (eta a) (y - q)) :=
      (gfp_per_contDiff ha ha').continuous.comp (continuous_id.sub continuous_const)
    obtain ⟨C, hC⟩ := gfp_per_bdd ha ha'
    show Integrable (fun y => green .torus (x - y) * per (eta a) (y - q)) (volume.restrict cell)
    exact (Integrable.bdd_mul hGi hcont.aestronglyMeasurable (ae_of_all _ fun y => hC _)).congr
      (ae_of_all _ fun y => mul_comm _ _)
  | trap om =>
    show Integrable (fun y => green (.trap om) (x - y) * eta a (y - q)) volume
    have hcs : HasCompactSupport (fun t => eta a (t - q)) :=
      (gd_eta_facts a ha).2.2.2.2.1.comp_homeomorph (Homeomorph.subRight q)
    have hc : Continuous (fun t => eta a (t - q)) :=
      (gd_eta_facts a ha).1.continuous.comp (continuous_id.sub continuous_const)
    have h := hcs.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hc
      (ge_green_locallyIntegrable (.trap om)) x
    exact Integrable.congr h (ae_of_all _ fun y => by
      simp only [ContinuousLinearMap.mul_apply']
      ring)

/-- The periodised kernel `u_p` is integrable on the domain. -/
theorem gfq_u_int (g : Geometry) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (p : Pos) :
    Integrable (fun x => periodised g (eta a) (x - p)) (gfD g) := by
  cases g with
  | torus =>
    have hc : Continuous (fun x => per (eta a) (x - p)) :=
      (gfp_per_contDiff ha ha').continuous.comp (continuous_id.sub continuous_const)
    obtain ⟨C, hC⟩ := gfp_per_bdd ha ha'
    exact gfp_integrableOn_cell hc ⟨C, fun x => hC _⟩
  | trap om =>
    show Integrable (fun x => eta a (x - p)) volume
    have hI : Integrable (eta a) :=
      (gd_eta_facts a ha).1.continuous.integrable_of_hasCompactSupport (gd_eta_facts a ha).2.2.2.2.1
    exact hI.comp_sub_right p

end ThermalChaos.GreenProofs
