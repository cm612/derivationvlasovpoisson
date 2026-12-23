module

public import VPFPChaos.Infra.ODE.Field
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Compactness.Compact

/-!
# The regularised kernel

For `ρ > 0` the kernel `K` is cut off near the periods of the geometry: `θ_ρ` is `0` on
`{δ ≤ ρ/2}`, `1` on `{δ ≥ ρ}` and linear in between, where `δ(x) = infDist x periods`. The
regularised kernel is `Kt = θ_ρ • K`. It is bounded, globally Lipschitz, periodic, and equal to
`K` on `{δ ≥ ρ}` (blueprint D11, the `RegKernel` structure of `Dynkin.lean`).

Main declarations: `RegKernel`, `perDist`, `theta`, `regKernel`, `regKernel_isRegKernel`.
The bounds on `K` and on `fderiv K` over `{δ ≥ r}` are proved for the torus by compactness and
periodicity, and for `ℝ³` from the explicit formula `K x = ε c ‖x‖⁻³ • x`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Metric Set Filter Topology
open scoped NNReal

/-! ## Periods and the distance to them -/

namespace Geometry

theorem zero_mem_periods (G : Geometry) : (0 : Pos) ∈ G.periods := by
  cases G
  · exact Set.mem_singleton _
  · show ∀ i, ∃ n : ℤ, (0 : Pos) i = n
    intro i
    exact ⟨0, by simp⟩

theorem sub_mem_periods (G : Geometry) {z y : Pos} (hz : z ∈ G.periods) (hy : y ∈ G.periods) :
    z - y ∈ G.periods := by
  cases G
  · have hz0 : z = 0 := hz
    have hy0 : y = 0 := hy
    rw [hz0, hy0, sub_self]
    exact Set.mem_singleton _
  · have hz' : ∀ i, ∃ n : ℤ, z i = n := hz
    have hy' : ∀ i, ∃ n : ℤ, y i = n := hy
    show ∀ i, ∃ n : ℤ, (z - y) i = n
    intro i
    obtain ⟨m, hm⟩ := hz' i
    obtain ⟨n, hn⟩ := hy' i
    exact ⟨m - n, by simp [hm, hn]⟩

end Geometry

/-- The distance of a position to the periods of the geometry. -/
noncomputable def perDist (I : Interaction) (x : Pos) : ℝ := infDist x I.geom.periods

theorem periods_nonempty (I : Interaction) : I.geom.periods.Nonempty :=
  ⟨0, Geometry.zero_mem_periods _⟩

theorem perDist_lipschitz (I : Interaction) : LipschitzWith 1 (perDist I) :=
  Metric.lipschitz_infDist_pt _

theorem abs_perDist_sub_le (I : Interaction) (x y : Pos) :
    |perDist I x - perDist I y| ≤ ‖x - y‖ := by
  have h := (perDist_lipschitz I).dist_le_mul x y
  simpa [Real.dist_eq, dist_eq_norm] using h

theorem le_perDist_iff {I : Interaction} {r : ℝ} {x : Pos} :
    r ≤ perDist I x ↔ ∀ y ∈ I.geom.periods, r ≤ ‖x - y‖ := by
  unfold perDist
  rw [Metric.le_infDist (periods_nonempty I)]
  simp only [dist_eq_norm]

theorem perDist_eq_zero {I : Interaction} {x : Pos} (h : x ∈ I.geom.periods) :
    perDist I x = 0 :=
  infDist_zero_of_mem h

theorem perDist_add_period {I : Interaction} {y : Pos} (hy : y ∈ I.geom.periods) (x : Pos) :
    perDist I x ≤ perDist I (x + y) := by
  refine le_perDist_iff.2 (fun z hz => ?_)
  have h1 : perDist I x ≤ ‖x - (z - y)‖ := by
    rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem (Geometry.sub_mem_periods _ hz hy)
  calc perDist I x ≤ ‖x - (z - y)‖ := h1
    _ = ‖x + y - z‖ := by congr 1; abel

theorem perDist_add_period_eq {I : Interaction} {y : Pos} (hy : y ∈ I.geom.periods) (x : Pos) :
    perDist I (x + y) = perDist I x := by
  refine le_antisymm ?_ (perDist_add_period hy x)
  have hny : -y ∈ I.geom.periods := by
    simpa using Geometry.sub_mem_periods I.geom (Geometry.zero_mem_periods I.geom) hy
  have h := perDist_add_period hny (x + y)
  simpa using h

/-! ## The regularising cutoff and the regularised kernel -/

/-- The cutoff `θ_ρ`: `0` on `{δ ≤ ρ/2}`, `1` on `{δ ≥ ρ}`, linear in between. -/
noncomputable def theta (I : Interaction) (ρ : ℝ) (x : Pos) : ℝ :=
  min 1 (max 0 (2 * perDist I x / ρ - 1))

/-- The regularised kernel `Kt = θ_ρ • K`. -/
noncomputable def regKernel (I : Interaction) (ρ : ℝ) (x : Pos) : Pos :=
  theta I ρ x • I.K x

theorem theta_nonneg (I : Interaction) (ρ : ℝ) (x : Pos) : 0 ≤ theta I ρ x :=
  le_min zero_le_one (le_max_left _ _)

theorem theta_le_one (I : Interaction) (ρ : ℝ) (x : Pos) : theta I ρ x ≤ 1 :=
  min_le_left _ _

theorem theta_eq_zero {I : Interaction} {ρ : ℝ} (hρ : 0 < ρ) {x : Pos}
    (h : perDist I x ≤ ρ / 2) : theta I ρ x = 0 := by
  have h1 : 2 * perDist I x / ρ ≤ 1 := by
    rw [div_le_one hρ]; linarith
  have h2 : 2 * perDist I x / ρ - 1 ≤ 0 := by linarith
  unfold theta
  rw [max_eq_left h2, min_eq_right zero_le_one]

theorem theta_eq_one {I : Interaction} {ρ : ℝ} (hρ : 0 < ρ) {x : Pos}
    (h : ρ ≤ perDist I x) : theta I ρ x = 1 := by
  have h1 : 2 ≤ 2 * perDist I x / ρ := by
    rw [le_div_iff₀ hρ]; linarith
  have h2 : 1 ≤ 2 * perDist I x / ρ - 1 := by linarith
  unfold theta
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ 2 * perDist I x / ρ - 1), min_eq_left h2]

theorem theta_add_period {I : Interaction} (ρ : ℝ) {y : Pos} (hy : y ∈ I.geom.periods)
    (x : Pos) : theta I ρ (x + y) = theta I ρ x := by
  unfold theta
  rw [perDist_add_period_eq hy]

theorem abs_theta_sub_le {I : Interaction} {ρ : ℝ} (hρ : 0 < ρ) (x y : Pos) :
    |theta I ρ x - theta I ρ y| ≤ 2 / ρ * ‖x - y‖ := by
  have hpq : |(2 * perDist I x / ρ - 1) - (2 * perDist I y / ρ - 1)| ≤ 2 / ρ * ‖x - y‖ := by
    have e : (2 * perDist I x / ρ - 1) - (2 * perDist I y / ρ - 1)
        = 2 / ρ * (perDist I x - perDist I y) := by ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / ρ)]
    exact mul_le_mul_of_nonneg_left (abs_perDist_sub_le I x y) (by positivity)
  have hmax : |max 0 (2 * perDist I x / ρ - 1) - max 0 (2 * perDist I y / ρ - 1)|
      ≤ |(2 * perDist I x / ρ - 1) - (2 * perDist I y / ρ - 1)| := by
    rw [max_comm 0, max_comm 0 (2 * perDist I y / ρ - 1)]
    exact abs_max_sub_max_le_abs _ _ _
  have hmin : |min 1 (max 0 (2 * perDist I x / ρ - 1)) - min 1 (max 0 (2 * perDist I y / ρ - 1))|
      ≤ |max 0 (2 * perDist I x / ρ - 1) - max 0 (2 * perDist I y / ρ - 1)| := by
    have := abs_min_sub_min_le_max (1 : ℝ) (max 0 (2 * perDist I x / ρ - 1)) 1
      (max 0 (2 * perDist I y / ρ - 1))
    rwa [sub_self, abs_zero, max_eq_right (abs_nonneg (max 0 (2 * perDist I x / ρ - 1) - max 0 (2 * perDist I y / ρ - 1)))] at this
  unfold theta
  exact hmin.trans (hmax.trans hpq)

/-! ## The kernel on the set `{δ ≥ r}` -/

/-- The unit cube in `ℝ³`. -/
def unitCube : Set Pos := {z | ∀ i, 0 ≤ z i ∧ z i ≤ 1}

theorem isCompact_unitCube : IsCompact unitCube := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have e : unitCube = ⋂ i, {z : Pos | 0 ≤ z i ∧ z i ≤ 1} := by
      ext z; simp [unitCube]
    rw [e]
    refine isClosed_iInter fun i => ?_
    show IsClosed ({z : Pos | 0 ≤ z i} ∩ {z : Pos | z i ≤ 1})
    exact IsClosed.inter (isClosed_le continuous_const (by fun_prop))
      (isClosed_le (by fun_prop) continuous_const)
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨2, fun z hz => ?_⟩
    have hz' : ∀ i, 0 ≤ z i ∧ z i ≤ 1 := hz
    rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    simp only [Fin.sum_univ_three, Real.norm_eq_abs]
    obtain ⟨a0, a1⟩ := hz' 0
    obtain ⟨b0, b1⟩ := hz' 1
    obtain ⟨c0, c1⟩ := hz' 2
    rw [abs_of_nonneg a0, abs_of_nonneg b0, abs_of_nonneg c0]
    nlinarith

/-- Every position is a lattice translate of a point of the unit cube. -/
theorem exists_lattice_shift (x : Pos) : ∃ y ∈ Geometry.lattice, x + y ∈ unitCube := by
  refine ⟨WithLp.toLp 2 (fun i => ((-⌊x i⌋ : ℤ) : ℝ)), ?_, ?_⟩
  · simp only [Geometry.lattice, Set.mem_setOf_eq]
    intro i
    exact ⟨-⌊x i⌋, by simp⟩
  · intro i
    simp only [PiLp.add_apply, PiLp.toLp_apply]
    have h1 := Int.floor_le (x i)
    have h2 := Int.lt_floor_add_one (x i)
    constructor
    · push_cast; linarith
    · push_cast; linarith


/-- `(‖y‖²)^{-1/2} = ‖y‖⁻¹`, for every `y` (both sides vanish at `0`). -/
theorem rpow_norm_sq_neg_half (y : Pos) : (‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) = ‖y‖⁻¹ := by
  rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg y)]
  norm_num
  exact Real.rpow_neg_one _

/-- The derivative of `y ↦ ‖y‖⁻¹` at `x ≠ 0`, as a dual vector. -/
theorem hasFDerivAt_norm_inv {x : Pos} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Pos => ‖y‖⁻¹) (InnerProductSpace.toDual ℝ Pos (-(‖x‖⁻¹ ^ 3) • x)) x := by
  have hsq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have h := ((hasStrictFDerivAt_norm_sq x).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hsq)).hasFDerivAt
  have hP : (‖x‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1) = ‖x‖⁻¹ ^ 3 := by
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg x)]
    rw [show (2 : ℝ) * (-(1 / 2 : ℝ) - 1) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    simp [zpow_neg, inv_pow]
  convert h using 1
  · funext y
    exact (rpow_norm_sq_neg_half y).symm
  · ext v
    rw [hP]
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    ring

/-- The gradient of `y ↦ a / ‖y‖` at `x ≠ 0`. -/
theorem gradient_div_norm {a : ℝ} {x : Pos} (hx : x ≠ 0) :
    gradient (fun y : Pos => a / ‖y‖) x = -(a * ‖x‖⁻¹ ^ 3) • x := by
  have h : HasFDerivAt (fun y : Pos => a / ‖y‖)
      (InnerProductSpace.toDual ℝ Pos (-(a * ‖x‖⁻¹ ^ 3) • x)) x := by
    convert (hasFDerivAt_norm_inv hx).const_mul a using 1
    · funext y
      simp [div_eq_mul_inv]
    · ext v
      simp [InnerProductSpace.toDual_apply_apply]
      ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr h).gradient


/-! ## Periodicity of the kernel off the periods -/

theorem K_add_torus (I : Interaction) (hG : I.geom = .torus) {y : Pos}
    (hy : y ∈ I.geom.periods) {x : Pos} (hx : x ∉ I.geom.periods) :
    I.K (x + y) = I.K x := by
  have hx' : x + y ∉ I.geom.periods := fun h =>
    hx (by simpa using Geometry.sub_mem_periods I.geom h hy)
  rw [I.K_eq x hx, I.K_eq (x + y) hx']
  congr 1
  have hyL : y ∈ Geometry.lattice := by
    have h := hy
    rw [hG] at h
    exact h
  have hfun : (fun z => I.g (z + y)) = I.g := funext fun z => I.g_periodic hG z y hyL
  have h2 : fderiv ℝ (fun z => I.g (z + y)) x = fderiv ℝ I.g (x + y) :=
    fderiv_comp_add_right y
  rw [hfun] at h2
  unfold gradient
  rw [h2]

theorem K_add_period (I : Interaction) {y : Pos} (hy : y ∈ I.geom.periods) {x : Pos}
    (hx : x ∉ I.geom.periods) : I.K (x + y) = I.K x := by
  rcases (show I.geom = .whole ∨ I.geom = .torus by cases h : I.geom <;> simp [h]) with hG | hG
  · have hy0 : y = 0 := by rw [hG] at hy; exact hy
    rw [hy0, add_zero]
  · exact K_add_torus I hG hy hx

theorem fderiv_K_add_torus (I : Interaction) (hG : I.geom = .torus) {y : Pos}
    (hy : y ∈ I.geom.periods) {x : Pos} (hx : x ∉ I.geom.periods) :
    fderiv ℝ I.K (x + y) = fderiv ℝ I.K x := by
  have hopen : I.geom.periodsᶜ ∈ 𝓝 x := (isClosed_periods I.geom).isOpen_compl.mem_nhds hx
  have hev : (fun z => I.K (z + y)) =ᶠ[𝓝 x] I.K := by
    filter_upwards [hopen] with z hz
    exact K_add_period I hy hz
  have h1 : fderiv ℝ (fun z => I.K (z + y)) x = fderiv ℝ I.K x := hev.fderiv_eq
  have h2 : fderiv ℝ (fun z => I.K (z + y)) x = fderiv ℝ I.K (x + y) :=
    fderiv_comp_add_right y
  rw [← h2, h1]

/-! ## The whole-space kernel `K x = ε c ‖x‖⁻³ • x` -/

theorem K_whole_eq (I : Interaction) (hG : I.geom = .whole) {x : Pos} (hx : x ≠ 0) :
    I.K x = (I.ε * I.c * ‖x‖⁻¹ ^ 3) • x := by
  have hP : x ∉ I.geom.periods := by
    rw [hG]; exact fun h => hx h
  have hg : I.g =ᶠ[𝓝 x] fun y => I.ε * I.c / ‖y‖ := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact I.g_whole hG y hy
  have hgrad : gradient I.g x = gradient (fun y : Pos => I.ε * I.c / ‖y‖) x := by
    unfold gradient
    rw [hg.fderiv_eq]
  rw [I.K_eq x hP, hgrad, gradient_div_norm hx, neg_smul, neg_neg]

theorem K_whole_norm_le (I : Interaction) (hG : I.geom = .whole) {r : ℝ} (hr : 0 < r)
    {x : Pos} (hx : r ≤ ‖x‖) : ‖I.K x‖ ≤ |I.ε * I.c| * (r⁻¹) ^ 2 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
    linarith
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have ht : ‖x‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr hx
  rw [K_whole_eq I hG hx0, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖x‖⁻¹ ^ 3)]
  have e : |I.ε * I.c| * ‖x‖⁻¹ ^ 3 * ‖x‖ = |I.ε * I.c| * ‖x‖⁻¹ ^ 2 := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2) (abs_nonneg _)


/-- The derivative of the whole-space kernel: `‖D K x‖ ≤ 4 |ε c| ‖x‖⁻³`. -/
theorem fderiv_K_whole_le (I : Interaction) (hG : I.geom = .whole) {x : Pos} (hx : x ≠ 0) :
    ‖fderiv ℝ I.K x‖ ≤ 4 * |I.ε * I.c| * ‖x‖⁻¹ ^ 3 := by
  have hev : I.K =ᶠ[𝓝 x] fun y => (I.ε * I.c * ‖y‖⁻¹ ^ 3) • y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact K_whole_eq I hG hy
  have h3 := (((hasFDerivAt_norm_inv hx).pow 3).const_mul (I.ε * I.c)).smul (hasFDerivAt_id x)
  have hF : HasFDerivAt (fun y : Pos => (I.ε * I.c * ‖y‖⁻¹ ^ 3) • y) _ x := h3
  rw [hev.fderiv_eq, hF.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  simp [InnerProductSpace.toDual_apply_apply, smul_eq_mul, nsmul_eq_mul]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hn0 : ‖x‖ ≠ 0 := hn.ne'
  have hI : |inner ℝ x v| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
  have hE : 0 ≤ |I.ε| * |I.c| := by positivity
  have hpos : 0 ≤ |I.ε| * |I.c| * 3 * (‖x‖ ^ 2)⁻¹ * (‖x‖ ^ 3)⁻¹ * ‖x‖ := by positivity
  have h3 := mul_le_mul_of_nonneg_left hI hpos
  have h5 : |I.ε| * |I.c| * 3 * (‖x‖ ^ 2)⁻¹ * (‖x‖ ^ 3)⁻¹ * ‖x‖ * (‖x‖ * ‖v‖)
      = 3 * (|I.ε| * |I.c|) * (‖x‖ ^ 3)⁻¹ * ‖v‖ := by
    field_simp
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_smul, norm_smul]
  simp only [Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, abs_norm,
    abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have hV : 0 ≤ ‖v‖ := norm_nonneg v
  have hs : 0 ≤ (‖x‖ ^ 3)⁻¹ := by positivity
  nlinarith [h3, h5, mul_nonneg hE hV, mul_nonneg hE hs]

/-- The kernel is differentiable off the periods. -/
theorem K_differentiableAt (I : Interaction) {z : Pos} (hz : z ∉ I.geom.periods) :
    DifferentiableAt ℝ I.K z := by
  have hopen : I.geom.periodsᶜ ∈ 𝓝 z := (isClosed_periods I.geom).isOpen_compl.mem_nhds hz
  exact ((kernel_contDiffOn I).differentiableOn (by norm_num)).differentiableAt hopen

/-- On the torus, a function that is periodic and continuous off the periods is bounded on
`{δ ≥ r}`, by compactness of the unit cube intersected with that set. -/
theorem bound_region_torus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Interaction}
    (hG : I.geom = .torus) (f : Pos → E) (hf : ContinuousOn f I.geom.periodsᶜ)
    (hper : ∀ x ∉ I.geom.periods, ∀ y ∈ I.geom.periods, f (x + y) = f x) {r : ℝ} (hr : 0 < r) :
    ∃ B, ∀ x, r ≤ perDist I x → ‖f x‖ ≤ B := by
  have hcl : IsClosed {x : Pos | r ≤ perDist I x} :=
    isClosed_le continuous_const (perDist_lipschitz I).continuous
  have hcpt : IsCompact (unitCube ∩ {x : Pos | r ≤ perDist I x}) :=
    isCompact_unitCube.inter_right hcl
  have hsub : unitCube ∩ {x : Pos | r ≤ perDist I x} ⊆ I.geom.periodsᶜ := by
    intro z hz hzP
    have h1 := perDist_eq_zero hzP
    have h2 : r ≤ perDist I z := hz.2
    linarith
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn (hf.mono hsub)
  refine ⟨C, fun x hx => ?_⟩
  have hxP : x ∉ I.geom.periods := fun h => by
    have := perDist_eq_zero h
    linarith
  obtain ⟨y, hy, hcube⟩ := exists_lattice_shift x
  have hyP : y ∈ I.geom.periods := by
    rw [hG]; exact hy
  have hmem : x + y ∈ unitCube ∩ {x : Pos | r ≤ perDist I x} := by
    refine ⟨hcube, ?_⟩
    show r ≤ perDist I (x + y)
    rw [perDist_add_period_eq hyP]
    exact hx
  rw [← hper x hxP y hyP]
  exact hC _ hmem

/-- `K` is bounded on `{δ ≥ r}`. -/
theorem K_region_bound (I : Interaction) {r : ℝ} (hr : 0 < r) :
    ∃ B, ∀ x, r ≤ perDist I x → ‖I.K x‖ ≤ B := by
  rcases (show I.geom = .whole ∨ I.geom = .torus by cases h : I.geom <;> simp [h]) with hG | hG
  · refine ⟨|I.ε * I.c| * (r⁻¹) ^ 2, fun x hx => ?_⟩
    have hx' : r ≤ ‖x‖ := by
      have h := le_perDist_iff.1 hx 0 (Geometry.zero_mem_periods _)
      simpa using h
    exact K_whole_norm_le I hG hr hx'
  · exact bound_region_torus hG I.K (kernel_contDiffOn I).continuousOn
      (fun x hx y hy => K_add_torus I hG hy hx) hr

/-- `D K` is bounded on `{δ ≥ r}`. -/
theorem fderiv_K_region_bound (I : Interaction) {r : ℝ} (hr : 0 < r) :
    ∃ L, ∀ x, r ≤ perDist I x → ‖fderiv ℝ I.K x‖ ≤ L := by
  rcases (show I.geom = .whole ∨ I.geom = .torus by cases h : I.geom <;> simp [h]) with hG | hG
  · refine ⟨4 * |I.ε * I.c| * (r⁻¹) ^ 3, fun x hx => ?_⟩
    have hx' : r ≤ ‖x‖ := by
      have h := le_perDist_iff.1 hx 0 (Geometry.zero_mem_periods _)
      simpa using h
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx'
      linarith
    have ht : ‖x‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr hx'
    refine (fderiv_K_whole_le I hG hx0).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 3) (by positivity)
  · have hfd : ContinuousOn (fderiv ℝ I.K) I.geom.periodsᶜ :=
      (kernel_contDiffOn I).continuousOn_fderiv_of_isOpen
        ((isClosed_periods I.geom).isOpen_compl) le_rfl
    exact bound_region_torus hG (fderiv ℝ I.K) hfd
      (fun x hx y hy => fderiv_K_add_torus I hG hy hx) hr


/-! ## The regularised kernel is a `RegKernel` -/

/-- The properties of a regularised kernel (blueprint `RegKernel`, `Dynkin.lean`). -/
structure RegKernel (I : Interaction) (ρ : ℝ) (Kt : Pos → Pos) : Prop where
  lip : ∃ L : ℝ≥0, LipschitzWith L Kt
  bdd : ∃ B : ℝ, ∀ x, ‖Kt x‖ ≤ B
  eq_off : ∀ x, (∀ y ∈ I.geom.periods, ρ ≤ ‖x - y‖) → Kt x = I.K x
  periodic : ∀ y ∈ I.geom.periods, ∀ x, Kt (x + y) = Kt x

/-- The regularised kernel `θ_ρ • K` is a `RegKernel` for every `ρ > 0`. -/
theorem regKernel_isRegKernel (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ) :
    RegKernel I ρ (regKernel I ρ) := by
  have hq : (0 : ℝ) < ρ / 4 := by positivity
  obtain ⟨B, hB⟩ := K_region_bound I hq
  obtain ⟨L0, hL0⟩ := fderiv_K_region_bound I hq
  have hdiff : ∀ z, ρ / 4 ≤ perDist I z → DifferentiableAt ℝ I.K z := fun z hz =>
    K_differentiableAt I (fun h => by
      have := perDist_eq_zero h
      linarith)
  set B' : ℝ := max B 0 with hB'def
  set L1 : ℝ := max L0 0 with hL1def
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hL1_0 : 0 ≤ L1 := le_max_right _ _
  set Lc : ℝ := max (8 * B' / ρ) (2 / ρ * B' + L1) with hLcdef
  have hLc0 : 0 ≤ Lc := le_max_of_le_left (div_nonneg (by linarith) hρ.le)
  have hbd : ∀ x, ‖regKernel I ρ x‖ ≤ B' := by
    intro x
    unfold regKernel
    by_cases hx : ρ / 4 ≤ perDist I x
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (theta_nonneg I ρ x)]
      calc theta I ρ x * ‖I.K x‖ ≤ 1 * B' :=
            mul_le_mul (theta_le_one I ρ x) ((hB x hx).trans (le_max_left _ _)) (norm_nonneg _)
              zero_le_one
        _ = B' := one_mul _
    · push_neg at hx
      rw [theta_eq_zero hρ (by linarith), zero_smul, norm_zero]
      exact hB'0
  -- the estimate when `x` is at distance `≥ ρ/2` from the periods and `y` is close to `x`
  have hcenter : ∀ x y : Pos, ‖x - y‖ ≤ ρ / 4 → ρ / 2 ≤ perDist I x →
      ‖regKernel I ρ x - regKernel I ρ y‖ ≤ Lc * ‖x - y‖ := by
    intro x y hxy hx
    have hball : ∀ z ∈ closedBall x (ρ / 4), ρ / 4 ≤ perDist I z := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      have h := (abs_le.1 (abs_perDist_sub_le I z x)).1
      linarith
    have hKL : ‖I.K y - I.K x‖ ≤ L1 * ‖y - x‖ := by
      have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := I.K) (s := closedBall x (ρ / 4))
        (C := L1) (x := x) (y := y) (fun z hz => hdiff z (hball z hz))
        (fun z hz => (hL0 z (hball z hz)).trans (le_max_left _ _)) (convex_closedBall x (ρ / 4))
        (mem_closedBall_self (by positivity))
        (by rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hxy)
      exact this
    have hKL' : ‖I.K x - I.K y‖ ≤ L1 * ‖x - y‖ := by
      rw [norm_sub_rev (I.K x) (I.K y), norm_sub_rev x y]
      exact hKL
    have hsplit : regKernel I ρ x - regKernel I ρ y
        = (theta I ρ x - theta I ρ y) • I.K x + theta I ρ y • (I.K x - I.K y) := by
      unfold regKernel
      rw [sub_smul, smul_sub]
      abel
    rw [hsplit]
    calc ‖(theta I ρ x - theta I ρ y) • I.K x + theta I ρ y • (I.K x - I.K y)‖
        ≤ ‖(theta I ρ x - theta I ρ y) • I.K x‖ + ‖theta I ρ y • (I.K x - I.K y)‖ :=
          norm_add_le _ _
      _ = |theta I ρ x - theta I ρ y| * ‖I.K x‖ + theta I ρ y * ‖I.K x - I.K y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (theta_nonneg I ρ y)]
      _ ≤ (2 / ρ * ‖x - y‖) * B' + 1 * (L1 * ‖x - y‖) := by
          apply add_le_add
          · exact mul_le_mul (abs_theta_sub_le hρ x y) ((hB x (le_trans (by linarith) hx)).trans
              (le_max_left _ _)) (norm_nonneg _) (by positivity)
          · exact mul_le_mul (theta_le_one I ρ y) hKL' (norm_nonneg _) zero_le_one
      _ ≤ Lc * ‖x - y‖ := by
          have e : (2 / ρ * ‖x - y‖) * B' + 1 * (L1 * ‖x - y‖)
              = (2 / ρ * B' + L1) * ‖x - y‖ := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hlip : ∀ x y : Pos, ‖regKernel I ρ x - regKernel I ρ y‖ ≤ Lc * ‖x - y‖ := by
    intro x y
    by_cases hxy : ρ / 4 < ‖x - y‖
    · have h2B : 2 * B' ≤ 8 * B' / ρ * ‖x - y‖ := by
        have e : 8 * B' / ρ * (ρ / 4) = 2 * B' := by
          field_simp
          ring
        have := mul_le_mul_of_nonneg_left hxy.le (by positivity : (0 : ℝ) ≤ 8 * B' / ρ)
        linarith
      calc ‖regKernel I ρ x - regKernel I ρ y‖
          ≤ ‖regKernel I ρ x‖ + ‖regKernel I ρ y‖ := norm_sub_le _ _
        _ ≤ B' + B' := add_le_add (hbd x) (hbd y)
        _ = 2 * B' := by ring
        _ ≤ 8 * B' / ρ * ‖x - y‖ := h2B
        _ ≤ Lc * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · push_neg at hxy
      by_cases hx : ρ / 2 ≤ perDist I x
      · exact hcenter x y hxy hx
      · by_cases hy : ρ / 2 ≤ perDist I y
        · have h := hcenter y x (by rw [norm_sub_rev]; exact hxy) hy
          rw [norm_sub_rev (regKernel I ρ x) (regKernel I ρ y), norm_sub_rev x y]
          exact h
        · push_neg at hx hy
          unfold regKernel
          rw [theta_eq_zero hρ hx.le, theta_eq_zero hρ hy.le, zero_smul, zero_smul, sub_self,
            norm_zero]
          exact mul_nonneg hLc0 (norm_nonneg _)
  refine
    { lip := ⟨Real.toNNReal Lc, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      bdd := ⟨B', hbd⟩
      eq_off := ?_
      periodic := ?_ }
  · rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLc0]
    exact hlip x y
  · intro x hx
    have hd : ρ ≤ perDist I x := le_perDist_iff.2 hx
    unfold regKernel
    rw [theta_eq_one hρ hd, one_smul]
  · intro y hy x
    unfold regKernel
    rw [theta_add_period ρ hy x]
    by_cases hxP : x ∈ I.geom.periods
    · have h0 : theta I ρ x = 0 :=
        theta_eq_zero hρ (by rw [perDist_eq_zero hxP]; linarith)
      rw [h0, zero_smul, zero_smul]
    · rw [K_add_period I hy hxP]

end VPFPChaos
