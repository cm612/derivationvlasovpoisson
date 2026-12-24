module

public import ThermalChaos.Setting.Equilibrium.LocalSplit

/-! Part E, block EC5 (`ec_potential_c2`), file 1 of 3: the cut-off kernel `N(z) = χ(‖z‖)/‖z‖`
of the local Coulomb split (`ec_local_split`, with an arbitrary cut-off `χ`), its derivative
`M_e = fderiv N · e`, the bound `|M_e(z)| ≤ K ‖e‖ ‖z‖⁻²`, support in `‖z‖ ≤ 1/16`, integrability,
and the splitting of `fderiv green` off the singular set (`rk_torus_fderiv`, `rk_trap_fderiv`). -/

@[expose] public section
namespace ThermalChaos.EquilibriumProofs

open MeasureTheory Set Filter Topology ThermalChaos.GreenProofs

/-- Extension of a density on `Position g` to `Pos` (trap: identity; torus: periodic extension through `wrap`).
Used to apply Part A (`ℝ³`). -/
noncomputable def extend (g : Geometry) (ρ : Position g → ℝ) (x : Pos) : ℝ := ρ (wrap g x)

/-- Properties of a cut-off profile as produced by `ec_local_split`. -/
def RkCut (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ ∀ r, 1 / 16 ≤ r → χ r = 0

/-- The singular kernel `χ(‖z‖) / ‖z‖`. -/
noncomputable def rk_N (χ : ℝ → ℝ) (z : Pos) : ℝ := χ ‖z‖ * ‖z‖⁻¹

/-- The derivative `M_e(z) = fderiv N z e` of the kernel. -/
noncomputable def rk_M (χ : ℝ → ℝ) (e z : Pos) : ℝ := fderiv ℝ (rk_N χ) z e

theorem rk_N_zero {χ : ℝ → ℝ} (hχ : RkCut χ) {z : Pos} (hz : 1 / 16 ≤ ‖z‖) : rk_N χ z = 0 := by
  unfold rk_N
  rw [hχ.2.2 _ hz, zero_mul]

theorem rk_M_zero {χ : ℝ → ℝ} (hχ : RkCut χ) {e z : Pos} (hz : 1 / 16 < ‖z‖) : rk_M χ e z = 0 := by
  have hev : rk_N χ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    exact rk_N_zero hχ (le_of_lt hw)
  unfold rk_M
  rw [hev.fderiv_eq]
  simp

theorem rk_norm_differentiableAt {z : Pos} (hz : z ≠ 0) : DifferentiableAt ℝ (fun w : Pos => ‖w‖) z :=
  (contDiffAt_norm (𝕜 := ℝ) (n := 1) hz).differentiableAt (by norm_num)

/-- The derivative of the norm at `z ≠ 0` is a functional of norm `1`. -/
theorem rk_norm_fderiv_le {z : Pos} (_hz : z ≠ 0) (e : Pos) :
    |fderiv ℝ (fun w : Pos => ‖w‖) z e| ≤ ‖e‖ := by
  have h1 : ‖fderiv ℝ (fun w : Pos => ‖w‖) z‖ ≤ 1 := by
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := z) (lipschitzWith_one_norm (E := Pos))
    simpa using this
  have h2 := (fderiv ℝ (fun w : Pos => ‖w‖) z).le_opNorm e
  have h3 : |(fderiv ℝ (fun w : Pos => ‖w‖) z) e| ≤ 1 * ‖e‖ :=
    le_trans (by rw [Real.norm_eq_abs] at h2; exact h2) (mul_le_mul_of_nonneg_right h1 (norm_nonneg e))
  simpa using h3

theorem rk_differentiableAt {χ : ℝ → ℝ} (hχ : RkCut χ) {z : Pos} (hz : z ≠ 0) :
    DifferentiableAt ℝ (rk_N χ) z := by
  have hn : HasFDerivAt (fun w : Pos => ‖w‖) (fderiv ℝ (fun w : Pos => ‖w‖) z) z :=
    (rk_norm_differentiableAt hz).hasFDerivAt
  have hχd : HasDerivAt χ (deriv χ ‖z‖) ‖z‖ :=
    ((hχ.1.differentiable (by simp)) _).hasDerivAt
  have hi : HasDerivAt (fun t : ℝ => t⁻¹) (-(‖z‖ ^ 2)⁻¹) ‖z‖ :=
    hasDerivAt_inv (norm_ne_zero_iff.2 hz)
  have f1 : HasFDerivAt (fun w : Pos => χ ‖w‖) (deriv χ ‖z‖ • fderiv ℝ (fun w : Pos => ‖w‖) z) z :=
    hχd.comp_hasFDerivAt z hn
  have f2 : HasFDerivAt (fun w : Pos => ‖w‖⁻¹) ((-(‖z‖ ^ 2)⁻¹) • fderiv ℝ (fun w : Pos => ‖w‖) z) z :=
    hi.comp_hasFDerivAt z hn
  exact (f1.mul f2).differentiableAt

/-- Formula for `M_e` at `z ≠ 0`. -/
theorem rk_M_formula {χ : ℝ → ℝ} (hχ : RkCut χ) {e z : Pos} (hz : z ≠ 0) :
    rk_M χ e z = deriv χ ‖z‖ * fderiv ℝ (fun w : Pos => ‖w‖) z e * ‖z‖⁻¹ +
      χ ‖z‖ * (-(‖z‖ ^ 2)⁻¹ * fderiv ℝ (fun w : Pos => ‖w‖) z e) := by
  have hn : HasFDerivAt (fun w : Pos => ‖w‖) (fderiv ℝ (fun w : Pos => ‖w‖) z) z :=
    (rk_norm_differentiableAt hz).hasFDerivAt
  have hχd : HasDerivAt χ (deriv χ ‖z‖) ‖z‖ :=
    ((hχ.1.differentiable (by simp)) _).hasDerivAt
  have hi : HasDerivAt (fun t : ℝ => t⁻¹) (-(‖z‖ ^ 2)⁻¹) ‖z‖ :=
    hasDerivAt_inv (norm_ne_zero_iff.2 hz)
  have f1 : HasFDerivAt (fun w : Pos => χ ‖w‖) (deriv χ ‖z‖ • fderiv ℝ (fun w : Pos => ‖w‖) z) z :=
    hχd.comp_hasFDerivAt z hn
  have f2 : HasFDerivAt (fun w : Pos => ‖w‖⁻¹) ((-(‖z‖ ^ 2)⁻¹) • fderiv ℝ (fun w : Pos => ‖w‖) z) z :=
    hi.comp_hasFDerivAt z hn
  have f3 : HasFDerivAt (fun w : Pos => χ ‖w‖ * ‖w‖⁻¹)
      (χ ‖z‖ • ((-(‖z‖ ^ 2)⁻¹) • fderiv ℝ (fun w : Pos => ‖w‖) z) +
        ‖z‖⁻¹ • (deriv χ ‖z‖ • fderiv ℝ (fun w : Pos => ‖w‖) z)) z := f1.mul f2
  unfold rk_M rk_N
  rw [f3.fderiv]
  simp
  ring

/-- Uniform bound `|M_e(z)| ≤ K ‖e‖ ‖z‖⁻²` for all `z ≠ 0`. -/
theorem rk_M_bound {χ : ℝ → ℝ} (hχ : RkCut χ) :
    ∃ K : ℝ, 0 < K ∧ ∀ e z : Pos, z ≠ 0 → |rk_M χ e z| ≤ K * ‖e‖ * (‖z‖⁻¹ ^ 2) := by
  have hcont : Continuous (deriv χ) := hχ.1.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 16)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 ⟨le_rfl, by norm_num⟩)
  refine ⟨C / 16 + 1, by positivity, fun e z hz => ?_⟩
  by_cases h16 : 1 / 16 < ‖z‖
  · rw [rk_M_zero hχ h16, abs_zero]
    positivity
  push Not at h16
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  set r := ‖z‖ with hr_def
  set u := r⁻¹ with hu_def
  have hu : 0 < u := inv_pos.2 hr
  have hru : r * u = 1 := mul_inv_cancel₀ hr.ne'
  have hD := rk_norm_fderiv_le hz e
  set D := fderiv ℝ (fun w : Pos => ‖w‖) z e with hD_def
  have hdC : |deriv χ r| ≤ C := by
    have := hC r ⟨hr.le, h16⟩
    simpa [Real.norm_eq_abs] using this
  have hχ01 := hχ.2.1 r
  have hχ0 : 0 ≤ χ r := hχ01.1
  have hχ1 : |χ r| ≤ 1 := by rw [abs_of_nonneg hχ0]; exact hχ01.2
  rw [rk_M_formula hχ hz, ← hr_def, ← hD_def, inv_pow]
  have hpow : (r ^ 2)⁻¹ = u ^ 2 := by rw [hu_def, inv_pow]
  rw [hpow]
  have hu_le : u ≤ u ^ 2 / 16 := by
    have : u = r * u ^ 2 := by nlinarith
    nlinarith
  have hA : |deriv χ r * D * u| ≤ C * ‖e‖ * (u ^ 2 / 16) := by
    rw [abs_mul, abs_mul, abs_of_pos hu]
    have h1 : |deriv χ r| * |D| ≤ C * ‖e‖ := mul_le_mul hdC hD (abs_nonneg _) hC0
    have h2 : |deriv χ r| * |D| * u ≤ C * ‖e‖ * u := mul_le_mul_of_nonneg_right h1 hu.le
    have h3 : C * ‖e‖ * u ≤ C * ‖e‖ * (u ^ 2 / 16) :=
      mul_le_mul_of_nonneg_left hu_le (mul_nonneg hC0 (norm_nonneg _))
    linarith
  have hB : |χ r * (-(u ^ 2) * D)| ≤ ‖e‖ * u ^ 2 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg u)]
    have h1 : |χ r| * (u ^ 2 * |D|) ≤ 1 * (u ^ 2 * ‖e‖) :=
      mul_le_mul hχ1 (mul_le_mul_of_nonneg_left hD (sq_nonneg u)) (by positivity) zero_le_one
    linarith
  calc |deriv χ r * D * u + χ r * (-(u ^ 2) * D)|
      ≤ |deriv χ r * D * u| + |χ r * (-(u ^ 2) * D)| := abs_add_le _ _
    _ ≤ C * ‖e‖ * (u ^ 2 / 16) + ‖e‖ * u ^ 2 := add_le_add hA hB
    _ = (C / 16 + 1) * ‖e‖ * u ^ 2 := by ring

theorem rk_M_measurable (χ : ℝ → ℝ) (e : Pos) : Measurable (fun z => rk_M χ e z) :=
  (ContinuousLinearMap.apply ℝ ℝ e).continuous.measurable.comp (measurable_fderiv (𝕜 := ℝ) (f := rk_N χ))

theorem rk_rpow_two_eq {r : ℝ} (hr : 0 < r) : r ^ (-(2 : ℝ)) = r⁻¹ ^ 2 := by
  rw [Real.rpow_neg hr.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]

/-- `M_e` is integrable with `∫ |M_e| ≤ K₁ ‖e‖`. -/
theorem rk_M_integrable {χ : ℝ → ℝ} (hχ : RkCut χ) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ e : Pos, Integrable (fun z => ‖rk_M χ e z‖) ∧
      ∫ z, ‖rk_M χ e z‖ ≤ K₁ * ‖e‖ := by
  obtain ⟨K, hK, hb⟩ := rk_M_bound hχ
  have hI : IntegrableOn (fun x : Pos => ‖x‖ ^ (-(2 : ℝ))) (Metric.ball (0 : Pos) 1) :=
    CoulombCutoff.integrableOn_rpow_norm_ball (s := 2) (by norm_num) one_pos
  set ind : Pos → ℝ := (Metric.ball (0 : Pos) 1).indicator (fun x : Pos => ‖x‖ ^ (-(2 : ℝ))) with hind
  have hind_int : Integrable ind := hI.integrable_indicator measurableSet_ball
  have hind_nonneg : ∀ z, 0 ≤ ind z := fun z => by
    rw [hind]
    exact Set.indicator_nonneg (fun x _ => Real.rpow_nonneg (norm_nonneg _) _) z
  have hI0 : 0 ≤ ∫ z, ind z := integral_nonneg hind_nonneg
  refine ⟨K * ∫ z, ind z, mul_nonneg hK.le hI0, fun e => ?_⟩
  have hbound : ∀ᵐ z ∂(volume : Measure Pos), ‖rk_M χ e z‖ ≤ K * ‖e‖ * ind z := by
    have hne : ∀ᵐ z ∂(volume : Measure Pos), z ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hne] with z hz
    by_cases hz1 : ‖z‖ < 1
    · have hzmem : z ∈ Metric.ball (0 : Pos) 1 := by
        rw [Metric.mem_ball, dist_zero_right]; exact hz1
      have hind_eq : ind z = ‖z‖ ^ (-(2 : ℝ)) := by
        rw [hind, indicator_of_mem hzmem]
      rw [hind_eq, rk_rpow_two_eq (norm_pos_iff.2 hz), Real.norm_eq_abs]
      exact hb e z hz
    · push Not at hz1
      have hzero : rk_M χ e z = 0 := rk_M_zero hχ (by linarith)
      rw [hzero, norm_zero]
      exact mul_nonneg (mul_nonneg hK.le (norm_nonneg _)) (hind_nonneg z)
  have hint : Integrable (fun z => K * ‖e‖ * ind z) := hind_int.const_mul _
  have hmeas : AEStronglyMeasurable (fun z => ‖rk_M χ e z‖) (volume : Measure Pos) :=
    (rk_M_measurable χ e).norm.aestronglyMeasurable
  have hnorm_int : Integrable (fun z => ‖rk_M χ e z‖) :=
    hint.mono' hmeas (by filter_upwards [hbound] with z hz; rw [norm_norm]; exact hz)
  refine ⟨hnorm_int, ?_⟩
  calc ∫ z, ‖rk_M χ e z‖ ≤ ∫ z, K * ‖e‖ * ind z :=
        integral_mono_ae hnorm_int hint hbound
    _ = K * ‖e‖ * ∫ z, ind z := integral_const_mul _ _
    _ = K * (∫ z, ind z) * ‖e‖ := by ring

/-- Near any point only finitely many translates of the lattice contribute: the terms with `k ∉ S`
are at distance `≥ 1` from `x` (copy of the coordinate argument of `ls_per_local`). -/
theorem rk_far_local (x0 : Pos) : ∃ S : Finset (Fin 3 → ℤ),
    ∀ x ∈ Metric.ball x0 (1 / 2), ∀ k ∉ S, 1 ≤ ‖x - intVec k‖ := by
  set S : Finset (Fin 3 → ℤ) :=
    Fintype.piFinset (fun i => Finset.Icc (⌊x0 i⌋ - 1) (⌊x0 i⌋ + 2)) with hS
  refine ⟨S, fun x hx k hk => ?_⟩
  have hxd : ‖x - x0‖ < 1 / 2 := by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hx
  have hcoord : ∃ i, k i < ⌊x0 i⌋ - 1 ∨ ⌊x0 i⌋ + 2 < k i := by
    by_contra hcon
    push Not at hcon
    apply hk
    rw [hS, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    exact ⟨(hcon i).1, (hcon i).2⟩
  obtain ⟨i, hi⟩ := hcoord
  have hfl := Int.floor_le (x0 i)
  have hfl2 := Int.lt_floor_add_one (x0 i)
  have hd : |x i - x0 i| < 1 / 2 := by
    have := PiLp.norm_apply_le (x - x0) i
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
    linarith
  obtain ⟨h1, h2⟩ := abs_lt.1 hd
  have hc : ‖(x - intVec k) i‖ ≤ ‖x - intVec k‖ := PiLp.norm_apply_le _ i
  have hc2 : ‖(x - intVec k) i‖ = |x i - (k i : ℝ)| := by
    simp [intVec, Real.norm_eq_abs]
  rw [hc2] at hc
  have h3 : (3 / 2 : ℝ) ≤ |x i - (k i : ℝ)| := by
    rcases hi with hi | hi
    · have : (k i : ℝ) ≤ (⌊x0 i⌋ : ℝ) - 2 := by
        exact_mod_cast (by omega : k i ≤ ⌊x0 i⌋ - 2)
      exact le_abs.2 (Or.inl (by linarith))
    · have : (⌊x0 i⌋ : ℝ) + 3 ≤ (k i : ℝ) := by
        exact_mod_cast (by omega : ⌊x0 i⌋ + 3 ≤ k i)
      exact le_abs.2 (Or.inr (by linarith))
  linarith

/-- Finite-sum form of `per (N)` and of `per (M_e)` near `x0`. -/
theorem rk_per_local {χ : ℝ → ℝ} (hχ : RkCut χ) (e : Pos) (x0 : Pos) : ∃ S : Finset (Fin 3 → ℤ),
    ∀ x ∈ Metric.ball x0 (1 / 2), per (rk_N χ) x = ∑ k ∈ S, rk_N χ (x - intVec k) ∧
      per (rk_M χ e) x = ∑ k ∈ S, rk_M χ e (x - intVec k) := by
  obtain ⟨S, hS⟩ := rk_far_local x0
  refine ⟨S, fun x hx => ⟨?_, ?_⟩⟩
  · unfold per
    apply tsum_eq_sum
    intro k hk
    exact rk_N_zero hχ (by linarith [hS x hx k hk])
  · unfold per
    apply tsum_eq_sum
    intro k hk
    exact rk_M_zero hχ (by linarith [hS x hx k hk])

/-- Translation of the kernel: its derivative at `x` in the direction of `y ↦ y - a`. -/
theorem rk_translate_hasFDerivAt {χ : ℝ → ℝ} (hχ : RkCut χ) {x a : Pos} (hx : x - a ≠ 0) :
    HasFDerivAt (fun y : Pos => rk_N χ (y - a)) (fderiv ℝ (rk_N χ) (x - a)) x := by
  have h := (rk_differentiableAt hχ hx).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
  simpa [Function.comp_def] using h

/-- If `F = Gs + H` near `x` with both summands differentiable, `fderiv F` splits. -/
theorem rk_fderiv_eventually {F Gs H : Pos → ℝ} {x : Pos} (hGs : DifferentiableAt ℝ Gs x)
    (hH : DifferentiableAt ℝ H x) (hev : ∀ᶠ y in 𝓝 x, F y = Gs y + H y) :
    fderiv ℝ F x = fderiv ℝ Gs x + fderiv ℝ H x := by
  have hev' : F =ᶠ[𝓝 x] fun y => Gs y + H y := hev
  rw [hev'.fderiv_eq]
  exact (hGs.hasFDerivAt.add hH.hasFDerivAt).fderiv

/-- Torus: off the lattice the Green function is `Gs + per N`, so `fderiv` in direction `e` is
`fderiv Gs e + per (M_e)`. -/
theorem rk_torus_fderiv {χ : ℝ → ℝ} (hχ : RkCut χ) {Gs : Pos → ℝ} (hGs : ContDiff ℝ 1 Gs)
    (hsplit : ∀ x, x ∉ lattice → torusGreen x = Gs x + per (rk_N χ) x)
    {x : Pos} (hx : x ∉ lattice) (e : Pos) :
    fderiv ℝ torusGreen x e = fderiv ℝ Gs x e + per (rk_M χ e) x := by
  obtain ⟨S, hS⟩ := rk_per_local hχ e x
  have hxa : ∀ k : Fin 3 → ℤ, x - intVec k ≠ 0 := by
    intro k h
    apply hx
    have hxk : x = intVec k := sub_eq_zero.1 h
    rw [hxk]
    exact (ls_mem_lattice_iff).2 fun i => ⟨k i, by simp [intVec]⟩
  set H : Pos → ℝ := fun y => ∑ k ∈ S, rk_N χ (y - intVec k) with hHdef
  have hev : ∀ᶠ y in 𝓝 x, torusGreen y = Gs y + H y := by
    filter_upwards [gb_lattice_closed.isOpen_compl.mem_nhds hx,
      Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)] with y hy1 hy2
    rw [hsplit y hy1, hHdef, (hS y hy2).1]
  have hH' : HasFDerivAt H (∑ k ∈ S, fderiv ℝ (rk_N χ) (x - intVec k)) x := by
    have := HasFDerivAt.sum (u := S) (A := fun k y => rk_N χ (y - intVec k))
      (A' := fun k => fderiv ℝ (rk_N χ) (x - intVec k)) (x := x)
      (fun k _ => rk_translate_hasFDerivAt hχ (hxa k))
    convert this using 1
    funext y
    simp [hHdef, Finset.sum_apply]
  have hHd : DifferentiableAt ℝ H x := hH'.differentiableAt
  have hGd : DifferentiableAt ℝ Gs x := (hGs.differentiable (by norm_num)) x
  have hF := rk_fderiv_eventually hGd hHd hev
  have hm : x ∈ Metric.ball x (1 / 2) := Metric.mem_ball_self (by norm_num)
  rw [hF, (hS x hm).2, hH'.fderiv]
  simp [rk_M]

/-- Trap: off the origin the Green function is `Gs + N`. -/
theorem rk_trap_fderiv {χ : ℝ → ℝ} (hχ : RkCut χ) {ω : ℝ} {Gs : Pos → ℝ} (hGs : ContDiff ℝ 1 Gs)
    (hsplit : ∀ x, x ≠ 0 → green (Geometry.trap ω) x = Gs x + rk_N χ x)
    {x : Pos} (hx : x ≠ 0) (e : Pos) :
    fderiv ℝ (green (Geometry.trap ω)) x e = fderiv ℝ Gs x e + rk_M χ e x := by
  have hev : ∀ᶠ y in 𝓝 x, green (Geometry.trap ω) y = Gs y + rk_N χ y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact hsplit y hy
  have hGd : DifferentiableAt ℝ Gs x := (hGs.differentiable (by norm_num)) x
  have hHd : DifferentiableAt ℝ (rk_N χ) x := rk_differentiableAt hχ hx
  have hF := rk_fderiv_eventually (F := green (Geometry.trap ω)) hGd hHd hev
  rw [hF]
  simp [rk_M]

end ThermalChaos.EquilibriumProofs
