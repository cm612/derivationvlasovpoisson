module

public import VPFPChaos.Infra.ODE.RegKernel
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.Algebra.Module.ZLattice.Basic
public import CoulombCutoff.Infra.Potential.LocalIntegrability

/-!
# Group K: facts about the kernel `K` (blueprint `LIMIT.md`, group K)

The kernel `K` of the `Interaction` structure, on the whole space and on the torus: measurability,
differentiability and continuity off the periods, periodicity, the bounds `|K| ≲ d^{-2}`,
`|DK| ≲ d^{-3}` (with `d` the distance to the periods) and the local `L^1` integral of `d^{-s}`.

Main declarations: `dper`, `kernel_measurable`, `kernel_differentiableAt`, `kernel_continuousOn`,
`kernel_periodic`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal

/-- Distance to the singular set `periods` (`{0}` on `ℝ³`, `ℤ³` on the torus). -/
noncomputable def dper (G : Geometry) (x : Pos) : ℝ := Metric.infDist x G.periods

/-- The lattice `ℤ³` is countable, hence so are the periods of any geometry. -/
theorem periods_countable (G : Geometry) : G.periods.Countable := by
  cases G with
  | whole => exact (Set.countable_singleton _)
  | torus =>
    let φ : (Fin 3 → ℤ) → Pos := fun n => WithLp.toLp 2 (fun i => (n i : ℝ))
    refine Set.Countable.mono ?_ (Set.countable_range φ)
    intro y hy
    choose n hn using hy
    refine ⟨n, ?_⟩
    ext i
    simp [φ, hn i]

/-- The kernel is Borel measurable. -/
theorem kernel_measurable (I : Interaction) : Measurable I.K := by
  have hs : MeasurableSet I.geom.periods := (periods_countable I.geom).measurableSet
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · have : Countable I.geom.periods := (periods_countable I.geom).to_subtype
    exact measurable_of_countable _
  · have hc : ContinuousOn I.K I.geom.periodsᶜ := (kernel_contDiffOn I).continuousOn
    exact (hc.domRestrict).measurable

/-- The kernel is differentiable off the periods. -/
theorem kernel_differentiableAt (I : Interaction) {x : Pos} (hx : x ∉ I.geom.periods) :
    DifferentiableAt ℝ I.K x :=
  K_differentiableAt I hx

/-- The kernel is continuous off the periods. -/
theorem kernel_continuousOn (I : Interaction) : ContinuousOn I.K I.geom.periodsᶜ :=
  (kernel_contDiffOn I).continuousOn

/-- The kernel is periodic off the periods (torus). -/
theorem kernel_periodic (I : Interaction) (h : I.geom = .torus) :
    ∀ x ∉ I.geom.periods, ∀ y ∈ I.geom.periods, I.K (x + y) = I.K x :=
  fun x hx y hy => K_add_torus I h hy hx

/-! ## Bounds for the kernel -/

/-- `d^{-n} = (d⁻¹)^n` for a natural exponent `n`, as real powers. -/
theorem rpow_neg_natCast_inv {d : ℝ} (hd : 0 < d) (n : ℕ) : d ^ (-(n : ℝ)) = (d⁻¹) ^ n := by
  rw [Real.rpow_neg hd.le, Real.rpow_natCast, inv_pow]

/-- A lattice point of norm `< 1` is `0`. -/
theorem lattice_eq_zero_of_norm_lt_one {y : Pos} (hy : y ∈ Geometry.lattice) (h1 : ‖y‖ < 1) :
    y = 0 := by
  have hy' : ∀ i, ∃ n : ℤ, y i = n := hy
  have hi : ∀ i, y i = 0 := by
    intro i
    obtain ⟨n, hn⟩ := hy' i
    have hc : ‖y i‖ ≤ ‖y‖ := PiLp.norm_apply_le y i
    have h2 : |(n : ℝ)| < 1 := by
      rw [← hn, ← Real.norm_eq_abs]
      exact lt_of_le_of_lt hc h1
    have h3 : |n| < 1 := by exact_mod_cast h2
    have h4 : n = 0 := Int.abs_lt_one_iff.1 h3
    rw [hn, h4]
    simp
  ext i
  simp [hi i]

/-- The gradient of a sum of differentiable functions. -/
theorem gradient_add_of_differentiableAt {f g : Pos → ℝ} {x : Pos}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y + g y) x = gradient f x + gradient g x := by
  unfold gradient
  rw [show (fun y => f y + g y) = f + g from rfl, fderiv_add hf hg, map_add]

/-- The explicit whole-space kernel `y ↦ (a ‖y‖⁻³) • y` is differentiable off `0`. -/
theorem differentiableAt_Kw (a : ℝ) {x : Pos} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y : Pos => (a * ‖y‖⁻¹ ^ 3) • y) x := by
  have h3 := (((hasFDerivAt_norm_inv hx).pow 3).const_mul a).smul (hasFDerivAt_id x)
  have hF : HasFDerivAt (fun y : Pos => (a * ‖y‖⁻¹ ^ 3) • y) _ x := h3
  exact hF.differentiableAt

/-- Derivative of the explicit whole-space kernel: `‖D(y ↦ (a ‖y‖⁻³) • y)(x)‖ ≤ 4 |a| ‖x‖⁻³`. -/
theorem fderiv_Kw_le (a : ℝ) {x : Pos} (hx : x ≠ 0) :
    ‖fderiv ℝ (fun y : Pos => (a * ‖y‖⁻¹ ^ 3) • y) x‖ ≤ 4 * |a| * ‖x‖⁻¹ ^ 3 := by
  have h3 := (((hasFDerivAt_norm_inv hx).pow 3).const_mul a).smul (hasFDerivAt_id x)
  have hF : HasFDerivAt (fun y : Pos => (a * ‖y‖⁻¹ ^ 3) • y) _ x := h3
  rw [hF.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  simp [InnerProductSpace.toDual_apply_apply, smul_eq_mul, nsmul_eq_mul]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hn0 : ‖x‖ ≠ 0 := hn.ne'
  have hI : |inner ℝ x v| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
  have hE : 0 ≤ |a| := abs_nonneg a
  have hpos : 0 ≤ |a| * 3 * (‖x‖ ^ 2)⁻¹ * (‖x‖ ^ 3)⁻¹ * ‖x‖ := by positivity
  have h3 := mul_le_mul_of_nonneg_left hI hpos
  have h5 : |a| * 3 * (‖x‖ ^ 2)⁻¹ * (‖x‖ ^ 3)⁻¹ * ‖x‖ * (‖x‖ * ‖v‖)
      = 3 * |a| * (‖x‖ ^ 3)⁻¹ * ‖v‖ := by
    field_simp
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_smul, norm_smul]
  simp only [Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, abs_norm,
    abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have hV : 0 ≤ ‖v‖ := norm_nonneg v
  have hs : 0 ≤ (‖x‖ ^ 3)⁻¹ := by positivity
  nlinarith [h3, h5, mul_nonneg hE hV, mul_nonneg hE hs]

/-- Norm of the explicit whole-space kernel: `‖(a ‖x‖⁻³) • x‖ = |a| ‖x‖⁻²`. -/
theorem norm_Kw (a : ℝ) {x : Pos} (hx : x ≠ 0) :
    ‖(a * ‖x‖⁻¹ ^ 3) • x‖ = |a| * ‖x‖⁻¹ ^ 2 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e : ‖x‖⁻¹ ^ 3 * ‖x‖ = ‖x‖⁻¹ ^ 2 := by field_simp
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖x‖⁻¹ ^ 3),
    mul_assoc, e]

/-- Off the lattice, `K` is `K_whole - ∇h` near `0`: `K y = (εc ‖y‖⁻³) • y - ∇h y` on a punctured
neighbourhood of `z`. -/
theorem K_eventuallyEq_torus (I : Interaction) (hG : I.geom = .torus) {r0 : ℝ} (hr1 : r0 ≤ 1)
    {h : Pos → ℝ} (hhC : ContDiffOn ℝ (⊤ : ℕ∞) h (Metric.ball 0 r0))
    (hgh : ∀ x ∈ Metric.ball (0 : Pos) r0, x ≠ 0 → I.g x = I.ε * I.c / ‖x‖ + h x)
    {z : Pos} (hz0 : z ≠ 0) (hzr : z ∈ Metric.ball (0 : Pos) r0) :
    I.K =ᶠ[𝓝 z] fun y => (I.ε * I.c * ‖y‖⁻¹ ^ 3) • y - gradient h y := by
  have hopen : IsOpen (Metric.ball (0 : Pos) r0 ∩ {0}ᶜ) := isOpen_ball.inter isOpen_compl_singleton
  filter_upwards [hopen.mem_nhds ⟨hzr, hz0⟩] with y hy
  obtain ⟨hyb, hy0⟩ := hy
  have hyl : ‖y‖ < 1 := by
    have h1 := Metric.mem_ball.1 hyb
    rw [dist_zero_right] at h1
    linarith
  have hyP : y ∉ I.geom.periods := by
    rw [hG]
    intro hyl'
    exact hy0 (lattice_eq_zero_of_norm_lt_one hyl' hyl)
  have hgeq : I.g =ᶠ[𝓝 y] fun w => I.ε * I.c / ‖w‖ + h w := by
    filter_upwards [hopen.mem_nhds ⟨hyb, hy0⟩] with w hw
    exact hgh w hw.1 hw.2
  have hf1 : DifferentiableAt ℝ (fun w : Pos => I.ε * I.c / ‖w‖) y := by
    have e : (fun w : Pos => I.ε * I.c / ‖w‖) = fun w => I.ε * I.c * ‖w‖⁻¹ := by
      funext w
      simp [div_eq_mul_inv]
    rw [e]
    exact ((hasFDerivAt_norm_inv hy0).const_mul (I.ε * I.c)).differentiableAt
  have hh : DifferentiableAt ℝ h y :=
    (hhC.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hyb)
  have hgg : gradient I.g y = gradient (fun w : Pos => I.ε * I.c / ‖w‖) y + gradient h y := by
    have e : gradient I.g y = gradient (fun w : Pos => I.ε * I.c / ‖w‖ + h w) y := by
      unfold gradient
      rw [hgeq.fderiv_eq]
    rw [e]
    exact gradient_add_of_differentiableAt hf1 hh
  rw [I.K_eq y hyP, hgg, gradient_div_norm hy0]
  module

/-- Bounds for the kernel near the singular point on the torus. -/
theorem K_near_bounds (I : Interaction) (hG : I.geom = .torus) {r0 : ℝ} (hr0 : 0 < r0)
    (hr1 : r0 ≤ 1) {h : Pos → ℝ} (hhC : ContDiffOn ℝ (⊤ : ℕ∞) h (Metric.ball 0 r0))
    (hgh : ∀ x ∈ Metric.ball (0 : Pos) r0, x ≠ 0 → I.g x = I.ε * I.c / ‖x‖ + h x) :
    ∃ M M' : ℝ, 0 ≤ M ∧ 0 ≤ M' ∧ ∀ z : Pos, z ≠ 0 → ‖z‖ ≤ r0 / 2 →
      ‖I.K z‖ ≤ (|I.ε * I.c| + M) * ‖z‖⁻¹ ^ 2 ∧
        ‖fderiv ℝ I.K z‖ ≤ (4 * |I.ε * I.c| + M') * ‖z‖⁻¹ ^ 3 := by
  have hfd : ContDiffOn ℝ 1 (fun y => fderiv ℝ h y) (Metric.ball (0 : Pos) r0) :=
    hhC.fderiv_of_isOpen isOpen_ball (by simp)
  have hL : ContDiff ℝ 1 (fun v : StrongDual ℝ Pos => (InnerProductSpace.toDual ℝ Pos).symm v) :=
    (InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.contDiff
  have hH1 : ContDiffOn ℝ 1 (fun y => gradient h y) (Metric.ball (0 : Pos) r0) :=
    hL.comp_contDiffOn hfd
  have hH2 : ContinuousOn (fun y => fderiv ℝ (fun y => gradient h y) y) (Metric.ball (0 : Pos) r0) :=
    hH1.continuousOn_fderiv_of_isOpen isOpen_ball (le_refl 1)
  have hsubB : Metric.closedBall (0 : Pos) (r0 / 2) ⊆ Metric.ball (0 : Pos) r0 := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Pos) (r0 / 2)).exists_bound_of_continuousOn
    (hH1.continuousOn.mono hsubB)
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : Pos) (r0 / 2)).exists_bound_of_continuousOn
    (hH2.mono hsubB)
  refine ⟨max M0 0, max M1 0, le_max_right _ _, le_max_right _ _, fun z hz0 hzr => ?_⟩
  have hzc : z ∈ Metric.closedBall (0 : Pos) (r0 / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hzr
  have hzB : z ∈ Metric.ball (0 : Pos) r0 := hsubB hzc
  have hz1 : ‖z‖ < 1 := by linarith
  have hzP : z ∉ I.geom.periods := by
    rw [hG]
    intro hl
    exact hz0 (lattice_eq_zero_of_norm_lt_one hl hz1)
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hi : 1 ≤ ‖z‖⁻¹ := (one_le_inv₀ hn).2 hz1.le
  have hi2 : 1 ≤ ‖z‖⁻¹ ^ 2 := one_le_pow₀ hi
  have hi3 : 1 ≤ ‖z‖⁻¹ ^ 3 := one_le_pow₀ hi
  have hKz : I.K z = (I.ε * I.c * ‖z‖⁻¹ ^ 3) • z - gradient h z :=
    (K_eventuallyEq_torus I hG hr1 hhC hgh hz0 hzB).self_of_nhds
  have hH : ‖gradient h z‖ ≤ max M0 0 := (hM0 z hzc).trans (le_max_left _ _)
  have hH' : ‖fderiv ℝ (fun y => gradient h y) z‖ ≤ max M1 0 :=
    (hM1 z hzc).trans (le_max_left _ _)
  have hHd : DifferentiableAt ℝ (fun y => gradient h y) z :=
    (hH1.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hzB)
  constructor
  · rw [hKz]
    have h2 : max M0 0 ≤ max M0 0 * ‖z‖⁻¹ ^ 2 := le_mul_of_one_le_right (le_max_right _ _) hi2
    calc ‖(I.ε * I.c * ‖z‖⁻¹ ^ 3) • z - gradient h z‖
        ≤ ‖(I.ε * I.c * ‖z‖⁻¹ ^ 3) • z‖ + ‖gradient h z‖ := norm_sub_le _ _
      _ = |I.ε * I.c| * ‖z‖⁻¹ ^ 2 + ‖gradient h z‖ := by rw [norm_Kw _ hz0]
      _ ≤ |I.ε * I.c| * ‖z‖⁻¹ ^ 2 + max M0 0 * ‖z‖⁻¹ ^ 2 := by linarith
      _ = (|I.ε * I.c| + max M0 0) * ‖z‖⁻¹ ^ 2 := by ring
  · have hA := differentiableAt_Kw (I.ε * I.c) hz0
    have hfeq : fderiv ℝ I.K z = fderiv ℝ
        (fun y : Pos => (I.ε * I.c * ‖y‖⁻¹ ^ 3) • y - gradient h y) z :=
      (K_eventuallyEq_torus I hG hr1 hhC hgh hz0 hzB).fderiv_eq
    rw [hfeq, show (fun y : Pos => (I.ε * I.c * ‖y‖⁻¹ ^ 3) • y - gradient h y)
      = (fun y : Pos => (I.ε * I.c * ‖y‖⁻¹ ^ 3) • y) - (fun y => gradient h y) from rfl,
      fderiv_sub hA hHd]
    have h2 : max M1 0 ≤ max M1 0 * ‖z‖⁻¹ ^ 3 := le_mul_of_one_le_right (le_max_right _ _) hi3
    calc ‖fderiv ℝ (fun y : Pos => (I.ε * I.c * ‖y‖⁻¹ ^ 3) • y) z
          - fderiv ℝ (fun y => gradient h y) z‖
        ≤ ‖fderiv ℝ (fun y : Pos => (I.ε * I.c * ‖y‖⁻¹ ^ 3) • y) z‖
          + ‖fderiv ℝ (fun y => gradient h y) z‖ := norm_sub_le _ _
      _ ≤ 4 * |I.ε * I.c| * ‖z‖⁻¹ ^ 3 + max M1 0 :=
          add_le_add (fderiv_Kw_le _ hz0) hH'
      _ ≤ 4 * |I.ε * I.c| * ‖z‖⁻¹ ^ 3 + max M1 0 * ‖z‖⁻¹ ^ 3 := by linarith
      _ = (4 * |I.ε * I.c| + max M1 0) * ‖z‖⁻¹ ^ 3 := by ring

/-- The derivative of `K` is invariant under translation by a lattice point (torus). -/
theorem fderiv_K_add_period_torus (I : Interaction) (hG : I.geom = .torus) {y : Pos}
    (hy : y ∈ I.geom.periods) {x : Pos} (hx : x ∉ I.geom.periods) :
    fderiv ℝ I.K (x + y) = fderiv ℝ I.K x := by
  have hev : (fun w => I.K (w + y)) =ᶠ[𝓝 x] I.K := by
    filter_upwards [(isClosed_periods I.geom).isOpen_compl.mem_nhds hx] with w hw
    exact K_add_torus I hG hy hw
  have h1 : fderiv ℝ (fun w => I.K (w + y)) x = fderiv ℝ I.K x := hev.fderiv_eq
  rw [← h1, fderiv_comp_add_right]

/-- `perDist` is positive off the periods. -/
theorem perDist_pos_of_notMem_periods (I : Interaction) {x : Pos} (hx : x ∉ I.geom.periods) :
    0 < perDist I x := by
  have h0 : 0 ≤ perDist I x := Metric.infDist_nonneg
  refine lt_of_le_of_ne h0 (fun h => hx ?_)
  have h' : Metric.infDist x I.geom.periods = 0 := h.symm
  have hcl : x ∈ closure I.geom.periods :=
    (Metric.mem_closure_iff_infDist_zero (periods_nonempty I)).2 h'
  rwa [(isClosed_periods I.geom).closure_eq] at hcl

/-- Kernel bounds on the whole space. -/
theorem kernel_bounds_whole (I : Interaction) (hG : I.geom = .whole) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∉ I.geom.periods,
      ‖I.K x‖ ≤ C * dper I.geom x ^ (-2 : ℝ) ∧ ‖fderiv ℝ I.K x‖ ≤ C * dper I.geom x ^ (-3 : ℝ) := by
  refine ⟨4 * |I.ε * I.c|, by positivity, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := fun h => hx (by rw [hG]; exact h)
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hd : dper I.geom x = ‖x‖ := by
    unfold dper
    rw [hG]
    simp [Geometry.periods, Metric.infDist_singleton]
  rw [hd, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
    rpow_neg_natCast_inv hpos 2, rpow_neg_natCast_inv hpos 3]
  constructor
  · have h1 := K_whole_norm_le I hG hpos (le_refl ‖x‖)
    have h2 : 0 ≤ (‖x‖⁻¹) ^ 2 := by positivity
    nlinarith [abs_nonneg (I.ε * I.c)]
  · have h1 := fderiv_K_whole_le I hG hx0
    have h2 : 0 ≤ (‖x‖⁻¹) ^ 3 := by positivity
    nlinarith [abs_nonneg (I.ε * I.c)]

/-- Kernel bounds on the torus. -/
theorem kernel_bounds_torus (I : Interaction) (hG : I.geom = .torus) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∉ I.geom.periods,
      ‖I.K x‖ ≤ C * dper I.geom x ^ (-2 : ℝ) ∧ ‖fderiv ℝ I.K x‖ ≤ C * dper I.geom x ^ (-3 : ℝ) := by
  obtain ⟨r', hr', h, hhC, hgh⟩ := I.g_singular hG
  obtain ⟨r0, hr0def⟩ : ∃ r0 : ℝ, r0 = min r' 1 := ⟨_, rfl⟩
  have hr0 : 0 < r0 := by rw [hr0def]; exact lt_min hr' one_pos
  have hr1 : r0 ≤ 1 := by rw [hr0def]; exact min_le_right _ _
  have hsub : Metric.ball (0 : Pos) r0 ⊆ Metric.ball (0 : Pos) r' := by
    apply Metric.ball_subset_ball
    rw [hr0def]; exact min_le_left _ _
  have hhC' : ContDiffOn ℝ (⊤ : ℕ∞) h (Metric.ball 0 r0) := hhC.mono hsub
  have hgh' : ∀ x ∈ Metric.ball (0 : Pos) r0, x ≠ 0 → I.g x = I.ε * I.c / ‖x‖ + h x :=
    fun x hx hx0 => hgh x (hsub hx) hx0
  obtain ⟨M, M', hM, hM', hnear⟩ := K_near_bounds I hG hr0 hr1 hhC' hgh'
  obtain ⟨B, hB⟩ := K_region_bound I (half_pos hr0)
  obtain ⟨L, hL⟩ := fderiv_K_region_bound I (half_pos hr0)
  obtain ⟨Dc, hDc⟩ := isCompact_unitCube.exists_bound_of_continuousOn
    (continuous_norm.continuousOn)
  have hDc' : ∀ w ∈ unitCube, ‖w‖ ≤ Dc := fun w hw => by
    have := hDc w hw
    simpa using this
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = max Dc 1 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hDdef]; exact le_max_right _ _
  have hperD : ∀ x : Pos, perDist I x ≤ D := by
    intro x
    obtain ⟨y, hy, hcube⟩ := exists_lattice_shift x
    have hyP : y ∈ I.geom.periods := by rw [hG]; exact hy
    rw [← perDist_add_period_eq hyP x]
    calc perDist I (x + y) ≤ dist (x + y) 0 :=
          Metric.infDist_le_dist_of_mem (Geometry.zero_mem_periods I.geom)
      _ = ‖x + y‖ := dist_zero_right _
      _ ≤ Dc := hDc' _ hcube
      _ ≤ D := by rw [hDdef]; exact le_max_left _ _
  -- the constant
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max (max (|I.ε * I.c| + M) (4 * |I.ε * I.c| + M'))
      (max (max B 0 * D ^ 2) (max L 0 * D ^ 3)) := ⟨_, rfl⟩
  have hK1 : |I.ε * I.c| + M ≤ C := by
    rw [hCdef]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hK2 : 4 * |I.ε * I.c| + M' ≤ C := by
    rw [hCdef]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hK3 : max B 0 * D ^ 2 ≤ C := by
    rw [hCdef]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hK4 : max L 0 * D ^ 3 ≤ C := by
    rw [hCdef]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hC0 : 0 ≤ C := by
    have : 0 ≤ |I.ε * I.c| + M := add_nonneg (abs_nonneg _) hM
    linarith
  refine ⟨C, hC0, fun x hx => ?_⟩
  by_cases hnear' : dper I.geom x < r0 / 2
  · -- near the singular set: transport to the nearest lattice point
    obtain ⟨n, hn, hdist⟩ := (isClosed_periods I.geom).exists_infDist_eq_dist (periods_nonempty I) x
    obtain ⟨z, hzdef⟩ : ∃ z : Pos, z = x - n := ⟨_, rfl⟩
    have hzn : ‖z‖ = dper I.geom x := by
      show ‖z‖ = Metric.infDist x I.geom.periods
      rw [hdist, hzdef, dist_eq_norm]
    have hdp : 0 < dper I.geom x := perDist_pos_of_notMem_periods I hx
    have hzne : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hzn
      linarith
    have h0n : (0 : Pos) - n ∈ I.geom.periods := Geometry.sub_mem_periods I.geom (Geometry.zero_mem_periods I.geom) hn
    have hxeq : z - (0 - n) = x := by rw [hzdef]; abel
    have hzP : z ∉ I.geom.periods := by
      intro hzl
      apply hx
      rw [← hxeq]
      exact Geometry.sub_mem_periods I.geom hzl h0n
    have hKx : I.K x = I.K z := by
      have hxz : x = z + n := by rw [hzdef]; abel
      rw [hxz]
      exact K_add_torus I hG hn hzP
    have hFx : fderiv ℝ I.K x = fderiv ℝ I.K z := by
      have hxz : x = z + n := by rw [hzdef]; abel
      rw [hxz]
      exact fderiv_K_add_period_torus I hG hn hzP
    have hzle : ‖z‖ ≤ r0 / 2 := by rw [hzn]; exact hnear'.le
    obtain ⟨hA, hB'⟩ := hnear z hzne hzle
    have hd : 0 < dper I.geom x := hdp
    have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hzne
    rw [hKx, hFx, ← hzn, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, rpow_neg_natCast_inv hzpos 2,
      rpow_neg_natCast_inv hzpos 3]
    have p2 : 0 ≤ ‖z‖⁻¹ ^ 2 := by positivity
    have p3 : 0 ≤ ‖z‖⁻¹ ^ 3 := by positivity
    exact ⟨hA.trans (mul_le_mul_of_nonneg_right hK1 p2),
      hB'.trans (mul_le_mul_of_nonneg_right hK2 p3)⟩
  · -- away from the singular set: use the uniform bounds
    have hfar : r0 / 2 ≤ perDist I x := not_lt.1 hnear'
    have hBx := hB x hfar
    have hLx := hL x hfar
    have hdp : 0 < dper I.geom x := perDist_pos_of_notMem_periods I hx
    have hdD : dper I.geom x ≤ D := hperD x
    have hone : 1 ≤ D * (dper I.geom x)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hdp]
      linarith
    have hone2 : 1 ≤ (D * (dper I.geom x)⁻¹) ^ 2 := one_le_pow₀ hone
    have hone3 : 1 ≤ (D * (dper I.geom x)⁻¹) ^ 3 := one_le_pow₀ hone
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      rpow_neg_natCast_inv hdp 2, rpow_neg_natCast_inv hdp 3]
    have hBm : B ≤ max B 0 * (D * (dper I.geom x)⁻¹) ^ 2 := by
      have : max B 0 ≤ max B 0 * (D * (dper I.geom x)⁻¹) ^ 2 :=
        le_mul_of_one_le_right (le_max_right _ _) hone2
      linarith [le_max_left B 0]
    have hLm : L ≤ max L 0 * (D * (dper I.geom x)⁻¹) ^ 3 := by
      have : max L 0 ≤ max L 0 * (D * (dper I.geom x)⁻¹) ^ 3 :=
        le_mul_of_one_le_right (le_max_right _ _) hone3
      linarith [le_max_left L 0]
    have p2 : 0 ≤ ((dper I.geom x)⁻¹) ^ 2 := by positivity
    have p3 : 0 ≤ ((dper I.geom x)⁻¹) ^ 3 := by positivity
    have hBC : max B 0 * (D * (dper I.geom x)⁻¹) ^ 2 ≤ C * ((dper I.geom x)⁻¹) ^ 2 := by
      rw [show max B 0 * (D * (dper I.geom x)⁻¹) ^ 2
        = (max B 0 * D ^ 2) * ((dper I.geom x)⁻¹) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hK3 p2
    have hLC : max L 0 * (D * (dper I.geom x)⁻¹) ^ 3 ≤ C * ((dper I.geom x)⁻¹) ^ 3 := by
      rw [show max L 0 * (D * (dper I.geom x)⁻¹) ^ 3
        = (max L 0 * D ^ 3) * ((dper I.geom x)⁻¹) ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right hK4 p3
    exact ⟨hBx.trans (hBm.trans hBC), hLx.trans (hLm.trans hLC)⟩

/-- **Kernel bounds.** `|K(x)| ≲ d(x)^{-2}` and `|DK(x)| ≲ d(x)^{-3}`, `d = dist(x, periods)`. -/
theorem kernel_bounds (I : Interaction) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∉ I.geom.periods,
    ‖I.K x‖ ≤ C * dper I.geom x ^ (-2 : ℝ) ∧ ‖fderiv ℝ I.K x‖ ≤ C * dper I.geom x ^ (-3 : ℝ) := by
  rcases (show I.geom = .whole ∨ I.geom = .torus by cases h : I.geom <;> simp [h]) with hG | hG
  · exact kernel_bounds_whole I hG
  · exact kernel_bounds_torus I hG


/-! ## The local integral of `d^{-s}` -/

/-- The lattice `ℤ³` of the torus periods, as an additive subgroup of `Pos`. -/
def latticeSub : AddSubgroup Pos where
  carrier := Geometry.lattice
  add_mem' := by
    intro a b ha hb
    have ha' : ∀ i, ∃ n : ℤ, a i = n := ha
    have hb' : ∀ i, ∃ n : ℤ, b i = n := hb
    show ∀ i, ∃ n : ℤ, (a + b) i = n
    intro i
    obtain ⟨n, hn⟩ := ha' i
    obtain ⟨m, hm⟩ := hb' i
    exact ⟨n + m, by rw [PiLp.add_apply, hn, hm]; push_cast; ring⟩
  zero_mem' := by
    show ∀ i, ∃ n : ℤ, (0 : Pos) i = n
    intro i
    exact ⟨0, by simp⟩
  neg_mem' := by
    intro a ha
    have ha' : ∀ i, ∃ n : ℤ, a i = n := ha
    show ∀ i, ∃ n : ℤ, (-a) i = n
    intro i
    obtain ⟨n, hn⟩ := ha' i
    exact ⟨-n, by rw [PiLp.neg_apply, hn]; push_cast; ring⟩

/-- The lattice subgroup is countable. -/
instance latticeSub_countable : Countable latticeSub :=
  (periods_countable Geometry.torus).to_subtype

/-- The shifted-interval fact for `Ico`: each real has a unique integer shift into `[a, b)`. -/
theorem exists_unique_shift_Ico (a b t : ℝ) (hb : b = a + 1) :
    ∃! n : ℤ, t + n ∈ Set.Ico a b := by
  subst hb
  refine ⟨⌈a - t⌉, ⟨?_, ?_⟩, ?_⟩
  · have := Int.le_ceil (a - t)
    linarith
  · have := Int.ceil_lt_add_one (a - t)
    linarith
  · rintro m ⟨h1, h2⟩
    have hc1 := Int.le_ceil (a - t)
    have hc2 := Int.ceil_lt_add_one (a - t)
    have u1 : (m : ℝ) < ⌈a - t⌉ + 1 := by linarith
    have u2 : ((⌈a - t⌉ : ℤ) : ℝ) < m + 1 := by linarith
    have v1 : m < ⌈a - t⌉ + 1 := by exact_mod_cast u1
    have v2 : ⌈a - t⌉ < m + 1 := by exact_mod_cast u2
    omega

/-- The shifted-interval fact for `Ioc`: each real has a unique integer shift into `(a, b]`. -/
theorem exists_unique_shift_Ioc (a b t : ℝ) (hb : b = a + 1) :
    ∃! n : ℤ, t + n ∈ Set.Ioc a b := by
  subst hb
  refine ⟨⌊a - t⌋ + 1, ⟨?_, ?_⟩, ?_⟩
  · have := Int.lt_floor_add_one (a - t)
    push_cast
    linarith
  · have := Int.floor_le (a - t)
    push_cast
    linarith
  · rintro m ⟨h1, h2⟩
    have hf1 := Int.floor_le (a - t)
    have hf2 := Int.lt_floor_add_one (a - t)
    have u1 : (m : ℝ) < ⌊a - t⌋ + 2 := by linarith
    have u2 : (⌊a - t⌋ : ℝ) < m := by linarith
    have v1 : m < ⌊a - t⌋ + 2 := by exact_mod_cast u1
    have v2 : ⌊a - t⌋ < m := by exact_mod_cast u2
    omega

/-- A box `{z | ∀ i, z i ∈ J i}` is a fundamental domain for the lattice `ℤ³` when each `J i`
is a fundamental domain for `ℤ` acting on `ℝ` by translation. -/
theorem box_isAddFundamentalDomain (J : Fin 3 → Set ℝ) (hJm : ∀ i, MeasurableSet (J i))
    (hJ : ∀ i (t : ℝ), ∃! n : ℤ, t + n ∈ J i) :
    IsAddFundamentalDomain latticeSub {z : Pos | ∀ i, z i ∈ J i} volume := by
  have hmeas : MeasurableSet {z : Pos | ∀ i, z i ∈ J i} := by
    have e : {z : Pos | ∀ i, z i ∈ J i} = ⋂ i, (fun z : Pos => z i) ⁻¹' J i := by
      ext z
      simp
    rw [e]
    exact MeasurableSet.iInter fun i => (by fun_prop : Measurable fun z : Pos => z i) (hJm i)
  refine IsAddFundamentalDomain.mk' hmeas.nullMeasurableSet ?_
  intro z
  choose n hn using fun i => (hJ i (z i)).exists
  let g : Pos := WithLp.toLp 2 (fun i => (n i : ℝ))
  have hgi : ∀ i, g i = (n i : ℝ) := fun i => rfl
  have hg : g ∈ latticeSub := by
    show ∀ i, ∃ k : ℤ, g i = k
    exact fun i => ⟨n i, hgi i⟩
  refine ⟨⟨g, hg⟩, fun i => ?_, fun m hmz => ?_⟩
  · show (g + z) i ∈ J i
    rw [PiLp.add_apply, hgi, add_comm]
    exact hn i
  · obtain ⟨m', hm'⟩ := m
    have hm'' : ∀ i, ∃ k : ℤ, m' i = k := hm'
    choose k hk using hm''
    have hmz' : ∀ i, (m' + z) i ∈ J i := hmz
    have hkn : ∀ i, k i = n i := by
      intro i
      have h1 : z i + (k i : ℝ) ∈ J i := by
        have := hmz' i
        rw [PiLp.add_apply, hk i, add_comm] at this
        exact this
      exact (hJ i (z i)).unique h1 (hn i)
    apply Subtype.ext
    ext i
    rw [hk i, hkn i, hgi i]

/-- Measurability of the box `{z | ∀ i, z i ∈ J i}`. -/
theorem measurableSet_box (J : Fin 3 → Set ℝ) (hJm : ∀ i, MeasurableSet (J i)) :
    MeasurableSet {z : Pos | ∀ i, z i ∈ J i} := by
  have e : {z : Pos | ∀ i, z i ∈ J i} = ⋂ i, (fun z : Pos => z i) ⁻¹' J i := by
    ext z
    simp
  rw [e]
  exact MeasurableSet.iInter fun i => (by fun_prop : Measurable fun z : Pos => z i) (hJm i)

/-- `d = dper` on the torus is invariant under lattice translations. -/
theorem dper_torus_add_lattice {g : Pos} (hg : g ∈ latticeSub) (z : Pos) :
    dper Geometry.torus (z + g) = dper Geometry.torus z := by
  have hiso : Isometry (fun w : Pos => w + g) := Isometry.of_dist_eq fun a b => dist_add_right a b g
  have himg : (fun w : Pos => w + g) '' Geometry.periods Geometry.torus
      = Geometry.periods Geometry.torus := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact latticeSub.add_mem (show v ∈ latticeSub from hv) hg
    · intro hw
      refine ⟨w - g, latticeSub.sub_mem (show w ∈ latticeSub from hw) hg, by simp⟩
  have h := Metric.infDist_image (x := z) (t := Geometry.periods Geometry.torus) hiso
  rw [himg] at h
  unfold dper
  exact h

/-- The truncated singular power `d^{-s}` on `{d < r}` and `0` elsewhere (`d = dper G`). -/
noncomputable def truncPow (G : Geometry) (s r : ℝ) (z : Pos) : ℝ :=
  if dper G z < r then dper G z ^ (-s) else 0

/-- The truncated power is lattice periodic on the torus. -/
theorem truncPow_torus_add_lattice {s r : ℝ} {g : Pos} (hg : g ∈ latticeSub) (z : Pos) :
    truncPow Geometry.torus s r (z + g) = truncPow Geometry.torus s r z := by
  unfold truncPow
  rw [dper_torus_add_lattice hg]

/-- On the centred cube with `d < 1/2`, the distance to the lattice is the Euclidean norm. -/
theorem dper_torus_eq_norm {z : Pos} (hz : ∀ i, z i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2))
    (hd : dper Geometry.torus z < 1 / 2) :
    dper Geometry.torus z = ‖z‖ := by
  obtain ⟨n, hn, hdist⟩ := (isClosed_periods Geometry.torus).exists_infDist_eq_dist
    ⟨0, Geometry.zero_mem_periods _⟩ z
  have hdn : dist z n < 1 / 2 := by
    have : dist z n = dper Geometry.torus z := by
      unfold dper
      rw [hdist]
    rw [this]
    exact hd
  have hcoord : ∀ i, |z i - n i| < 1 / 2 := by
    intro i
    have h1 : ‖z - n‖ < 1 / 2 := by rwa [dist_eq_norm] at hdn
    have h2 : ‖(z - n) i‖ ≤ ‖z - n‖ := PiLp.norm_apply_le _ i
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h2
    linarith
  have hn' : ∀ i, ∃ k : ℤ, n i = k := hn
  have hk0 : ∀ i, n i = 0 := by
    intro i
    obtain ⟨k, hk⟩ := hn' i
    have hzi := hz i
    rw [Set.mem_Ico] at hzi
    have hci := hcoord i
    rw [abs_lt] at hci
    rw [hk] at hci ⊢
    have u1 : (k : ℝ) < 1 := by linarith [hci.1, hzi.2]
    have u2 : (-1 : ℝ) < k := by linarith [hci.2, hzi.1]
    have v1 : k < 1 := by exact_mod_cast u1
    have v2 : -1 < k := by exact_mod_cast u2
    have : k = 0 := by omega
    rw [this]
    simp
  have hn0 : n = 0 := by
    ext i
    rw [hk0 i]
    simp
  unfold dper
  rw [hdist, hn0, dist_zero_right]

/-- The truncated power on the centred cube is the indicator of the ball. -/
theorem truncPow_eq_indicator_on_box {s r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) {z : Pos}
    (hz : ∀ i, z i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)) :
    truncPow Geometry.torus s r z = (Metric.ball (0 : Pos) r).indicator
      (fun w : Pos => ‖w‖ ^ (-s)) z := by
  have hle : dper Geometry.torus z ≤ ‖z‖ := by
    have := Metric.infDist_le_dist_of_mem (Geometry.zero_mem_periods Geometry.torus)
      (x := z) (s := Geometry.periods Geometry.torus)
    rw [dist_zero_right] at this
    exact this
  by_cases hlt : ‖z‖ < r
  · have hd : dper Geometry.torus z < 1 / 2 := lt_of_le_of_lt hle (by linarith)
    have hdz : dper Geometry.torus z = ‖z‖ := dper_torus_eq_norm hz hd
    have hmem : z ∈ Metric.ball (0 : Pos) r := by
      rw [mem_ball_zero_iff]
      exact hlt
    rw [Set.indicator_of_mem hmem]
    unfold truncPow
    rw [if_pos (by rw [hdz]; exact hlt), hdz]
  · have hmem : z ∉ Metric.ball (0 : Pos) r := by
      rw [mem_ball_zero_iff]
      exact hlt
    rw [Set.indicator_of_notMem hmem]
    unfold truncPow
    rw [if_neg]
    intro hcon
    have hd : dper Geometry.torus z < 1 / 2 := lt_of_lt_of_le hcon (by linarith)
    have hdz : dper Geometry.torus z = ‖z‖ := dper_torus_eq_norm hz hd
    rw [hdz] at hcon
    exact hlt hcon

/-- Local `L^1` integral of `d^{-s}` on the torus. -/
theorem integral_truncPow_torus {s r : ℝ} (hs : s < 3) (hr : 0 < r) (hr2 : r ≤ 1 / 2) (x : Pos) :
    ∫ y in Geometry.cell Geometry.torus, truncPow Geometry.torus s r (x - y)
      = 4 * Real.pi * r ^ (3 - s) / (3 - s) := by
  -- the three fundamental domains
  have hcellE : Geometry.cell Geometry.torus = {z : Pos | ∀ i, z i ∈ Set.Ico (0 : ℝ) 1} := by
    ext z
    simp [Geometry.cell, Set.mem_Ico]
  have hA : IsAddFundamentalDomain latticeSub {z : Pos | ∀ i, z i ∈ Set.Ico (0 : ℝ) 1} volume :=
    box_isAddFundamentalDomain _ (fun _ => measurableSet_Ico)
      (fun i t => exists_unique_shift_Ico 0 1 t (by norm_num))
  have hD : IsAddFundamentalDomain latticeSub
      {z : Pos | ∀ i, z i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)} volume :=
    box_isAddFundamentalDomain _ (fun _ => measurableSet_Ico)
      (fun i t => exists_unique_shift_Ico (-(1 / 2)) (1 / 2) t (by norm_num))
  set D : Set Pos := {z : Pos | ∀ i, z i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)} with hDdef
  set E : Set Pos := {z : Pos | ∀ i, z i ∈ Set.Ioc (x i - 1 / 2) (x i + 1 / 2)} with hEdef
  have hE : IsAddFundamentalDomain latticeSub E volume :=
    box_isAddFundamentalDomain _ (fun _ => measurableSet_Ioc)
      (fun i t => exists_unique_shift_Ioc (x i - 1 / 2) (x i + 1 / 2) t (by ring))
  have hDm : MeasurableSet D := measurableSet_box _ (fun _ => measurableSet_Ico)
  have hEm : MeasurableSet E := measurableSet_box _ (fun _ => measurableSet_Ioc)
  -- periodicity of the integrand, for the change of fundamental domain
  have hper_y : ∀ (g : latticeSub) (y : Pos),
      truncPow Geometry.torus s r (x - (g +ᵥ y)) = truncPow Geometry.torus s r (x - y) := by
    intro g y
    show truncPow Geometry.torus s r (x - ((g : Pos) + y)) = truncPow Geometry.torus s r (x - y)
    have e : x - ((g : Pos) + y) = (x - y) + (-(g : Pos)) := by
      abel
    rw [e]
    exact truncPow_torus_add_lattice (latticeSub.neg_mem g.2) (x - y)
  have hper_z : ∀ (g : latticeSub) (z : Pos),
      truncPow Geometry.torus s r (g +ᵥ z) = truncPow Geometry.torus s r z := by
    intro g z
    show truncPow Geometry.torus s r ((g : Pos) + z) = truncPow Geometry.torus s r z
    rw [add_comm]
    exact truncPow_torus_add_lattice g.2 z
  -- Step 1: the cell integral is the integral over `D`
  have step1 : ∫ y in Geometry.cell Geometry.torus, truncPow Geometry.torus s r (x - y)
      = ∫ y in D, truncPow Geometry.torus s r (x - y) := by
    rw [hcellE]
    exact hA.setIntegral_eq hD hper_y
  -- Step 2: substitution `z = x - y`
  have step2 : ∫ y in D, truncPow Geometry.torus s r (x - y)
      = ∫ z in E, truncPow Geometry.torus s r z := by
    have hmemE : ∀ y : Pos, x - y ∈ E ↔ y ∈ D := by
      intro y
      simp only [hEdef, hDdef, Set.mem_setOf_eq, Set.mem_Ioc, Set.mem_Ico, PiLp.sub_apply]
      constructor
      · intro h i
        constructor <;> linarith [(h i).1, (h i).2]
      · intro h i
        constructor <;> linarith [(h i).1, (h i).2]
    have hind : ∀ y : Pos, D.indicator (fun y => truncPow Geometry.torus s r (x - y)) y
        = E.indicator (truncPow Geometry.torus s r) (x - y) := by
      intro y
      by_cases hy : y ∈ D
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((hmemE y).2 hy)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun h => hy ((hmemE y).1 h))]
    rw [← integral_indicator hDm, ← integral_indicator hEm]
    simp_rw [hind]
    rw [integral_sub_left_eq_self (fun z => E.indicator (truncPow Geometry.torus s r) z) volume x]
  -- Step 3: change of fundamental domain `E → D`
  have step3 : ∫ z in E, truncPow Geometry.torus s r z
      = ∫ z in D, truncPow Geometry.torus s r z :=
    hE.setIntegral_eq hD hper_z
  -- Step 4: on `D` the integrand is the ball indicator
  have step4 : ∫ z in D, truncPow Geometry.torus s r z
      = ∫ z in Metric.ball (0 : Pos) r, ‖z‖ ^ (-s) := by
    have hball : Metric.ball (0 : Pos) r ⊆ D := by
      intro z hz
      rw [mem_ball_zero_iff] at hz
      intro i
      have h1 : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i |> fun h => by
        rwa [Real.norm_eq_abs] at h
      rw [abs_le] at h1
      constructor <;> linarith [h1.1, h1.2]
    rw [setIntegral_congr_fun hDm (fun z hz => truncPow_eq_indicator_on_box hr hr2 hz)]
    rw [setIntegral_indicator measurableSet_ball, Set.inter_eq_right.2 hball]
  rw [step1, step2, step3, step4, integral_rpow_norm_ball hs hr]

/-- Local `L^1` integral of `d^{-s}` on the whole space. -/
theorem integral_truncPow_whole {s r : ℝ} (hs : s < 3) (hr : 0 < r) (x : Pos) :
    ∫ y in Geometry.cell Geometry.whole, truncPow Geometry.whole s r (x - y)
      = 4 * Real.pi * r ^ (3 - s) / (3 - s) := by
  have hcell : Geometry.cell Geometry.whole = Set.univ := rfl
  rw [hcell, Measure.restrict_univ]
  have hd : ∀ z : Pos, dper Geometry.whole z = ‖z‖ := by
    intro z
    unfold dper
    simp [Geometry.periods, Metric.infDist_singleton]
  have hind : ∀ z : Pos, truncPow Geometry.whole s r z
      = (Metric.ball (0 : Pos) r).indicator (fun w : Pos => ‖w‖ ^ (-s)) z := by
    intro z
    unfold truncPow
    rw [hd z]
    by_cases hz : ‖z‖ < r
    · have hmem : z ∈ Metric.ball (0 : Pos) r := by rw [mem_ball_zero_iff]; exact hz
      rw [Set.indicator_of_mem hmem, if_pos hz]
    · have hmem : z ∉ Metric.ball (0 : Pos) r := by rw [mem_ball_zero_iff]; exact hz
      rw [Set.indicator_of_notMem hmem, if_neg hz]
  simp_rw [hind]
  rw [integral_sub_left_eq_self (fun z => (Metric.ball (0 : Pos) r).indicator
    (fun w : Pos => ‖w‖ ^ (-s)) z) volume x]
  rw [integral_indicator measurableSet_ball, integral_rpow_norm_ball hs hr]

/-- **Local integral of `d^{-s}`.** For `s < 3`, `0 < r ≤ 1/2`:
`∫_{y ∈ cell, d(x-y) < r} d(x - y)^{-s} dy = 4π r^{3-s}/(3-s)`. -/
theorem integral_dper_rpow_near (G : Geometry) {s r : ℝ} (hs : s < 3) (hr : 0 < r) (hr2 : r ≤ 1 / 2)
    (x : Pos) :
    ∫ y in G.cell, (if dper G (x - y) < r then dper G (x - y) ^ (-s) else 0)
      = 4 * Real.pi * r ^ (3 - s) / (3 - s) := by
  cases G with
  | whole => exact integral_truncPow_whole hs hr x
  | torus => exact integral_truncPow_torus hs hr hr2 x


end VPFPChaos
