module

public import RieszChaos.Setting.Linearised
public import RieszChaos.Setting.PathLossProfile
public import RieszChaos.Estimates.Schatten
public import RieszChaos.Infra.CentredL2
public import RieszChaos.Infra.Schatten
public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Finite set of observables for the Coulomb loss (`lem:tubes`, TeX 2325–2358)

This module formalises the statement and the elementary support layer of
Lemma 13 (`lem:tubes`) of `Coulomb-subcritical-rev1.tex`, TeX 2325–2358,
in the Coulomb case `α = 2` of TeX 2274–2292.

The headline declaration is `lemma_tubes`.  It is an analytic lemma whose proof
uses the encounter lower bound `eq:encounter`; as in the rest of Gate 2b the
analytic lower bound is left as an explicit `sorry`, while all definitions are
total and all completed support lemmas pass the standard-axiom audit.

Conventions and degeneracy checks:

* The measured inner product is always the `L²(f_0 dz)` inner product with
  `f_0 dz = vlasovMeasure f 0`; centring means zero `f_0`-mean.
* The three operators are `-J_t`, `U_t U_t^* - I = Sigma_t - 1`, and
  `U_t^* U_t - I = A_t`.  Their definitions are the total operator-algebra
  definitions of `RieszChaos.Setting.Linearised`.
* `tubeStartTime m` is `m^{-1/2} = 1 / sqrt m` (total at `m = 0`).  The
  threshold `m0` in `lemma_tubes` is required to satisfy
  `tubeStartTime m0 ≤ tStar` and `2 ≤ m0`, so the quantified time interval is
  nonempty and `log m > 0` for every `m ≥ m0`.
* Constants `C6` and `Cj` are quantified outside the `∀ m` quantifier, so the
  `l ≲ m^6` and `C_b^j ≲_j m^{3+j}` assertions are uniform in `m ≥ m0`.
* No particle number `N` appears in `lem:tubes`; `N = 0,1` are vacuous for this
  linearised statement.  The reference laws `Q_s` of TeX 2274–2292 do not enter
  the lemma statement, only the fixed profile `f` and its linearised data.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProduct InnerProductSpace BigOperators MatrixOrder Matrix ENNReal

set_option linter.style.haveILetI false

namespace RieszChaos

/-! ## The `C_b^j` norm and smooth bounded tests -/

/-- The `C_b^j` norm of a phase-space test, as the supremum of the operator
norms of all iterated derivatives of order at most `j` (TeX 2325–2335).  The
definition is total; for a smooth compactly supported (or smooth bounded with
bounded derivatives) test it is finite and agrees with the usual
`C_b^j` norm. -/
noncomputable def tubeCbNorm (j : ℕ) (φ : Phase → ℝ) : ℝ≥0∞ :=
  ⨆ (k : Fin (j + 1)) (z : Phase),
    ENNReal.ofReal ‖iteratedFDeriv ℝ (k : ℕ) φ z‖

/-- A bound `‖φ‖_{C_b^k} ≤ C` for all `k ≤ j` (in particular `φ` is smooth). -/
structure IsCbBound (j : ℕ) (φ : Phase → ℝ) (C : ℝ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) φ
  bound : ∀ k : ℕ, k ≤ j → ∀ z : Phase, ‖iteratedFDeriv ℝ k φ z‖ ≤ C

/-- A smooth bounded phase-space function. -/
structure IsSmoothBounded (φ : Phase → ℝ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) φ
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase, |φ z| ≤ C

/-- A centred test with respect to the probability measure `μ`: smooth bounded
and with zero `μ`-mean (TeX 2325–2335, "centred tests"). -/
structure IsCentredTest (μ : Measure Phase) (φ : Phase → ℝ) : Prop where
  smoothBounded : IsSmoothBounded φ
  mean_zero : ∫ z : Phase, φ z ∂μ = 0

lemma IsCbBound.isSmoothBounded {j : ℕ} {φ : Phase → ℝ} {C : ℝ}
    (h : IsCbBound j φ C) (hC : 0 ≤ C) : IsSmoothBounded φ := by
  refine ⟨h.contDiff, C, hC, ?_⟩
  intro z
  have h0 := h.bound 0 (Nat.zero_le j) z
  simpa [iteratedFDeriv_zero_eq_comp, Real.norm_eq_abs] using h0

lemma tubeCbNorm_le_of_bound {j : ℕ} {φ : Phase → ℝ} {C : ℝ}
    (h : ∀ k : ℕ, k ≤ j → ∀ z : Phase, ‖iteratedFDeriv ℝ k φ z‖ ≤ C) :
    tubeCbNorm j φ ≤ ENNReal.ofReal C := by
  unfold tubeCbNorm
  refine iSup_le ?_
  intro k
  refine iSup_le ?_
  intro z
  exact ENNReal.ofReal_le_ofReal (h (k : ℕ) (by omega) z)

lemma tubeCbNorm_le_of_isCbBound {j : ℕ} {φ : Phase → ℝ} {C : ℝ}
    (h : IsCbBound j φ C) : tubeCbNorm j φ ≤ ENNReal.ofReal C :=
  tubeCbNorm_le_of_bound h.bound

/-! ## Measured inner product, centring and `L²` classes -/

/-- The measured inner product `∫ φ ψ dμ` on phase-space functions, used only
for smooth bounded tests where the integral is genuine. -/
noncomputable def measuredIntegralInner (μ : Measure Phase) (φ ψ : Phase → ℝ) : ℝ :=
  ∫ z : Phase, φ z * ψ z ∂μ

/-- A smooth bounded test is square integrable for every finite measure. -/
lemma IsSmoothBounded.memLp {μ : Measure Phase} [IsFiniteMeasure μ]
    {φ : Phase → ℝ} (hφ : IsSmoothBounded φ) : MemLp φ 2 μ := by
  rcases hφ.bounded with ⟨C, hC, hbound⟩
  refine MemLp.of_bound hφ.contDiff.continuous.aestronglyMeasurable C ?_
  filter_upwards with z
  simpa [Real.norm_eq_abs] using hbound z

/-- The `L²(μ)` class of a smooth bounded test. -/
noncomputable def smoothBoundedLp (μ : Measure Phase) [IsFiniteMeasure μ]
    (φ : Phase → ℝ) (hφ : IsSmoothBounded φ) : Lp ℝ 2 μ :=
  (hφ.memLp (μ := μ)).toLp φ

/-- The `centredL2 μ` class of a centred test. -/
noncomputable def centredTestClass (μ : Measure Phase) [IsFiniteMeasure μ]
    (φ : Phase → ℝ) (hφ : IsCentredTest μ φ) : centredL2 μ :=
  ⟨smoothBoundedLp μ φ hφ.smoothBounded, by
    rw [mem_centredL2_iff]
    have hcoe : (smoothBoundedLp μ φ hφ.smoothBounded : Phase → ℝ) =ᵐ[μ] φ :=
      (hφ.smoothBounded.memLp (μ := μ)).coeFn_toLp
    rw [integral_congr_ae hcoe]
    exact hφ.mean_zero⟩

@[simp] lemma centredTestClass_coe (μ : Measure Phase) [IsFiniteMeasure μ]
    (φ : Phase → ℝ) (hφ : IsCentredTest μ φ) :
    (centredTestClass μ φ hφ : Lp ℝ 2 μ) = smoothBoundedLp μ φ hφ.smoothBounded := rfl

lemma smoothBoundedLp_inner (μ : Measure Phase) [IsFiniteMeasure μ]
    (φ ψ : Phase → ℝ) (hφ : IsSmoothBounded φ) (hψ : IsSmoothBounded ψ) :
    ⟪smoothBoundedLp μ φ hφ, smoothBoundedLp μ ψ hψ⟫_ℝ =
      measuredIntegralInner μ φ ψ := by
  rw [L2.inner_def, measuredIntegralInner]
  refine integral_congr_ae ?_
  filter_upwards [hφ.memLp (μ := μ) |>.coeFn_toLp, hψ.memLp (μ := μ) |>.coeFn_toLp] with z hzφ hzψ
  simp only [RCLike.inner_apply, conj_trivial, smoothBoundedLp]
  rw [show ((hφ.memLp (μ := μ)).toLp φ : Phase → ℝ) z = φ z from hzφ,
      show ((hψ.memLp (μ := μ)).toLp ψ : Phase → ℝ) z = ψ z from hzψ]
  ring

/-! ## The three operators of `lem:tubes` -/

/-- The three operator choices in `lem:tubes`, TeX 2330–2333. -/
inductive TubeOperatorChoice where
  | negJ
  | covariance
  | adjoint
  deriving DecidableEq, Fintype

/-- The operator `D_t` for the three choices of `lem:tubes`: `-J_t`,
`U_t U_t^* - I`, and `U_t^* U_t - I` (TeX 2330–2333). -/
noncomputable def tubeOperator {μ : Measure Phase} [IsFiniteMeasure μ]
    (Tfam : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (Ufam : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (choice : TubeOperatorChoice) (t : ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  match choice with
  | TubeOperatorChoice.negJ => - J_t Tfam t
  | TubeOperatorChoice.covariance => Sigma_t Ufam t - 1
  | TubeOperatorChoice.adjoint => A_t Ufam t

/-- The squared matrix-entry sum `∑_{a,b} |⟪φ_a, D φ_b⟫|²` of a bounded
operator on a real Hilbert space. -/
noncomputable def matrixSqSum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l : ℕ} (D : E →L[ℝ] E) (φ : Fin l → E) : ℝ :=
  ∑ a : Fin l, ∑ b : Fin l, (⟪φ a, D (φ b)⟫_ℝ) ^ 2

/-- The squared matrix-entry sum `∑_{a,b} |⟪φ_a, D_t φ_b⟫|²` of
`lem:tubes` (TeX 2333–2334), measured in `L²(μ)` (for centred tests `μ` is
`f_0 dz`). -/
noncomputable def tubeMatrixSqSum {μ : Measure Phase} [IsFiniteMeasure μ]
    {l : ℕ} (D : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (φ : Fin l → centredL2 μ) : ℝ :=
  matrixSqSum D (fun a => (φ a : Lp ℝ 2 μ))

/-- The family of centred test classes associated to functions satisfying
`IsCentredTest`. -/
noncomputable def centredTestFamily (μ : Measure Phase) [IsFiniteMeasure μ]
    {l : ℕ} (φ : Fin l → Phase → ℝ) (hφ : ∀ a, IsCentredTest μ (φ a)) :
    Fin l → centredL2 μ :=
  fun a => centredTestClass μ (φ a) (hφ a)


/-! ## A fixed smooth bump and the explicit grid bumps (TeX 2337–2356) -/

/-- A fixed smooth bump on phase space, supported in the Euclidean ball of
radius `1/2` around the origin and equal to `1` on the ball of radius `1/4`. -/
noncomputable def baseBumpData : ContDiffBump (0 : Phase) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The fixed bump function used to build the tests of `lem:tubes`. -/
noncomputable def baseBump (z : Phase) : ℝ := baseBumpData z

lemma baseBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) baseBump := baseBumpData.contDiff

lemma baseBump_mem_Icc (z : Phase) : baseBump z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨baseBumpData.nonneg, baseBumpData.le_one⟩

lemma baseBump_nonneg (z : Phase) : 0 ≤ baseBump z := baseBumpData.nonneg

lemma baseBump_le_one (z : Phase) : baseBump z ≤ 1 := baseBumpData.le_one

lemma baseBump_hasCompactSupport : HasCompactSupport baseBump :=
  baseBumpData.hasCompactSupport

lemma baseBump_support_eq : Function.support baseBump = Metric.ball (0 : Phase) (1 / 2 : ℝ) :=
  baseBumpData.support_eq

/-- Uniform bounds for all iterated derivatives up to order `j` of the fixed
bump (TeX 2337–2342: the fixed smooth bump on the unit cube). -/
lemma baseBump_iteratedFDeriv_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, k ≤ j → ∀ z : Phase,
      ‖iteratedFDeriv ℝ k baseBump z‖ ≤ C :=
  baseBump_hasCompactSupport.exists_bound_iteratedFDeriv baseBump_contDiff j

/-- The bump `h_a(z) = m^3 b(m(z-c_a))`, supported in the ball of radius
`1/(2m)` and of amplitude `m^3` (TeX 2339–2341).  Total in `m` and `c`. -/
noncomputable def bumpAt (m : ℕ) (c : Phase) : Phase → ℝ :=
  fun z => (m : ℝ) ^ 3 * baseBump ((m : ℝ) • (z - c))

lemma bumpAt_contDiff (m : ℕ) (c : Phase) : ContDiff ℝ (⊤ : ℕ∞) (bumpAt m c) := by
  unfold bumpAt
  exact contDiff_const.mul (baseBump_contDiff.comp (by fun_prop))

/-- Exact scaling formula for the iterated derivatives of `bumpAt`. -/
lemma iteratedFDeriv_bumpAt (m : ℕ) (c : Phase) (k : ℕ) (z : Phase) :
    iteratedFDeriv ℝ k (bumpAt m c) z =
      (m : ℝ) ^ 3 • ((m : ℝ) ^ k • iteratedFDeriv ℝ k baseBump ((m : ℝ) • (z - c))) := by
  unfold bumpAt
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => baseBump ((m : ℝ) • (z - c))) :=
    baseBump_contDiff.comp (by fun_prop)
  have h0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Phase => baseBump ((m : ℝ) • (z - c))) z :=
    hsm.contDiffAt
  change iteratedFDeriv ℝ k (fun z : Phase => ((m : ℝ) ^ 3) • baseBump ((m : ℝ) • (z - c))) z = _
  have hk : ((k : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  rw [iteratedFDeriv_const_smul_apply' (h0.of_le hk)]
  congr 1
  have h1 : (fun z : Phase => baseBump ((m : ℝ) • (z - c))) =
      (fun w : Phase => baseBump ((m : ℝ) • w)) ∘ (fun z : Phase => z - c) := rfl
  rw [h1]
  change iteratedFDeriv ℝ k (fun z : Phase => (fun w : Phase => baseBump ((m : ℝ) • w)) (z - c)) z = _
  rw [iteratedFDeriv_comp_sub (f := fun w : Phase => baseBump ((m : ℝ) • w)) (a := c) (x := z) k]
  rw [iteratedFDeriv_comp_const_smul (m : ℝ) (baseBump_contDiff.of_le hk)]

lemma norm_iteratedFDeriv_bumpAt_le (m : ℕ) (hm : 1 ≤ m) (c : Phase) (k : ℕ) (z : Phase)
    {C : ℝ} (hC : ∀ z : Phase, ‖iteratedFDeriv ℝ k baseBump z‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (bumpAt m c) z‖ ≤ (m : ℝ) ^ (3 + k) * C := by
  rw [iteratedFDeriv_bumpAt]
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.zero_le m
  have habs3 : |(m : ℝ) ^ 3| = (m : ℝ) ^ 3 := abs_of_nonneg (pow_nonneg hm0 3)
  have habsk : |(m : ℝ) ^ k| = (m : ℝ) ^ k := abs_of_nonneg (pow_nonneg hm0 k)
  rw [habs3, habsk]
  calc (m : ℝ) ^ 3 * ((m : ℝ) ^ k * ‖iteratedFDeriv ℝ k baseBump ((m : ℝ) • (z - c))‖)
      ≤ (m : ℝ) ^ 3 * ((m : ℝ) ^ k * C) := by
        gcongr
        exact hC _
    _ = (m : ℝ) ^ (3 + k) * C := by
        rw [pow_add]
        ring

lemma bumpAt_nonneg (m : ℕ) (c : Phase) (z : Phase) : 0 ≤ bumpAt m c z := by
  unfold bumpAt
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg m) 3) (baseBump_nonneg _)

lemma bumpAt_le (m : ℕ) (c : Phase) (z : Phase) :
    bumpAt m c z ≤ (m : ℝ) ^ 3 := by
  unfold bumpAt
  have hm0 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg m) 3
  calc (m : ℝ) ^ 3 * baseBump ((m : ℝ) • (z - c))
      ≤ (m : ℝ) ^ 3 * 1 := by gcongr; exact baseBump_le_one _
    _ = (m : ℝ) ^ 3 := mul_one _

lemma bumpAt_isSmoothBounded (m : ℕ) (c : Phase) : IsSmoothBounded (bumpAt m c) := by
  refine ⟨bumpAt_contDiff m c, |(m : ℝ) ^ 3|, abs_nonneg _, ?_⟩
  intro z
  rw [bumpAt, abs_mul, abs_of_nonneg (baseBump_nonneg _)]
  have hbase : baseBump ((m : ℝ) • (z - c)) ≤ (1 : ℝ) := baseBump_le_one _
  have hb0 : 0 ≤ baseBump ((m : ℝ) • (z - c)) := baseBump_nonneg _
  calc |(m : ℝ) ^ 3| * baseBump ((m : ℝ) • (z - c))
      ≤ |(m : ℝ) ^ 3| * 1 := by gcongr
    _ = |(m : ℝ) ^ 3| := mul_one _

/-- Support of the rescaled bump: the open ball of radius `1/(2m)` around its
centre, for `m > 0`. -/
lemma support_bumpAt (m : ℕ) (hm : 0 < m) (c : Phase) :
    Function.support (bumpAt m c) = Metric.ball c (1 / (2 * (m : ℝ))) := by
  ext z
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmpos : (0 : ℝ) < (m : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg m) (Ne.symm hmR)
  have hm3 : (m : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hmR
  rw [Function.mem_support]
  change (m : ℝ) ^ 3 * baseBump ((m : ℝ) • (z - c)) ≠ 0 ↔ z ∈ Metric.ball c (1 / (2 * (m : ℝ)))
  rw [mul_ne_zero_iff, and_iff_right hm3]
  rw [← Function.mem_support, baseBump_support_eq]
  rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hmpos, dist_eq_norm]
  constructor
  · intro h
    have h2 : (1 : ℝ) / (2 * (m : ℝ)) = (1 / 2) / (m : ℝ) := by field_simp
    rw [h2]
    exact (lt_div_iff₀ hmpos).mpr (by simpa [mul_comm] using h)
  · intro h
    have h2 : (1 : ℝ) / (2 * (m : ℝ)) = (1 / 2) / (m : ℝ) := by field_simp
    rw [h2] at h
    have hlt := (lt_div_iff₀ hmpos).mp h
    simpa [mul_comm] using hlt

lemma bumpAt_pos_of_mem_ball (m : ℕ) (hm : 0 < m) (c : Phase) {z : Phase}
    (hz : z ∈ Metric.ball c (1 / (2 * (m : ℝ)))) : 0 < bumpAt m c z := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmpos : (0 : ℝ) < (m : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg m) (Ne.symm hmR)
  have hmem : (m : ℝ) • (z - c) ∈ Metric.ball (0 : Phase) (1 / 2 : ℝ) := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hmpos]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h2 : (1 : ℝ) / (2 * (m : ℝ)) = (1 / 2) / (m : ℝ) := by field_simp
    rw [h2] at hz
    have hlt := (lt_div_iff₀ hmpos).mp hz
    simpa [mul_comm] using hlt
  unfold bumpAt
  exact mul_pos (pow_pos hmpos 3) (baseBumpData.pos_of_mem_ball hmem)

/-- The `f_0`-mass of a grid bump, i.e. the `μ`-integral of `bumpAt`. -/
noncomputable def bumpMass (μ : Measure Phase) (m : ℕ) (c : Phase) : ℝ :=
  ∫ z : Phase, bumpAt m c z ∂μ

/-- The bump centred against its `μ`-mean: `h_a - μ(h_a)` (TeX 2348). -/
noncomputable def centredBump (μ : Measure Phase) (m : ℕ) (c : Phase) : Phase → ℝ :=
  fun z => bumpAt m c z - bumpMass μ m c

lemma bumpAt_integrable {μ : Measure Phase} [IsFiniteMeasure μ] (m : ℕ) (c : Phase) :
    Integrable (bumpAt m c) μ :=
  (bumpAt_isSmoothBounded m c).memLp (μ := μ) |>.integrable (by norm_num)

lemma bumpMass_abs_le {μ : Measure Phase} [IsFiniteMeasure μ] (m : ℕ) (c : Phase) :
    |bumpMass μ m c| ≤ (m : ℝ) ^ 3 * μ.real Set.univ := by
  unfold bumpMass
  have hm3_nonneg : 0 ≤ (m : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg m) 3
  calc |∫ z : Phase, bumpAt m c z ∂μ|
      ≤ ∫ z : Phase, |bumpAt m c z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _z : Phase, (m : ℝ) ^ 3 ∂μ := by
        refine integral_mono (bumpAt_integrable m c).abs (integrable_const _) ?_
        intro z
        change |bumpAt m c z| ≤ (m : ℝ) ^ 3
        rw [abs_of_nonneg (bumpAt_nonneg m c z)]
        exact bumpAt_le m c z
    _ = (m : ℝ) ^ 3 * μ.real Set.univ := by
        rw [integral_const, smul_eq_mul, mul_comm]

lemma centredBump_isSmoothBounded {μ : Measure Phase} [IsFiniteMeasure μ]
    (m : ℕ) (c : Phase) : IsSmoothBounded (centredBump μ m c) := by
  rcases (bumpAt_isSmoothBounded m c).bounded with ⟨C, hC0, hC⟩
  have hmass : 0 ≤ |bumpMass μ m c| := abs_nonneg _
  refine ⟨?_, C + |bumpMass μ m c|, add_nonneg hC0 hmass, ?_⟩
  · exact (bumpAt_contDiff m c).sub contDiff_const
  · intro z
    unfold centredBump
    calc |bumpAt m c z - bumpMass μ m c|
        ≤ |bumpAt m c z| + |bumpMass μ m c| := abs_sub _ _
      _ ≤ C + |bumpMass μ m c| := by gcongr; exact hC z

lemma centredBump_mean_zero {μ : Measure Phase} [IsProbabilityMeasure μ]
    (m : ℕ) (c : Phase) :
    ∫ z : Phase, centredBump μ m c z ∂μ = 0 := by
  haveI : IsFiniteMeasure μ := ⟨by simp⟩
  unfold centredBump bumpMass
  rw [integral_sub (bumpAt_integrable m c) (integrable_const _)]
  simp [integral_const, Measure.real]

lemma centredBump_isCentredTest {μ : Measure Phase} [IsProbabilityMeasure μ]
    (m : ℕ) (c : Phase) : IsCentredTest μ (centredBump μ m c) := by
  exact ⟨centredBump_isSmoothBounded m c, centredBump_mean_zero m c⟩

/-- `C_b^j` bound for the centred bump: subtracting the constant `μ(h_a)`
preserves positive-order derivatives and adds a bounded value term
(TeX 2325–2328 and 2348–2352). -/
lemma centredBump_tubeCbNorm_le_uniform {μ : Measure Phase} [IsFiniteMeasure μ]
    (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ c : Phase,
      tubeCbNorm j (centredBump μ m c) ≤ ENNReal.ofReal (C * (m : ℝ) ^ (3 + j)) := by
  rcases baseBump_iteratedFDeriv_bound j with ⟨Cbase, hCb0, hCb⟩
  let R : ℝ := 1 + μ.real Set.univ
  have hR0 : 0 ≤ R := by
    have hreal : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
    dsimp [R]; linarith
  let C : ℝ := Cbase + R
  have hC0 : 0 ≤ C := add_nonneg hCb0 hR0
  refine ⟨C, hC0, ?_⟩
  intro m hm c
  refine tubeCbNorm_le_of_bound (C := C * (m : ℝ) ^ (3 + j)) ?_
  intro k hk z
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  by_cases hk0 : k = 0
  · subst k
    rw [norm_iteratedFDeriv_zero]
    unfold centredBump
    have h1 : |bumpAt m c z - bumpMass μ m c| ≤ (m : ℝ) ^ 3 * R := by
      calc |bumpAt m c z - bumpMass μ m c|
          ≤ |bumpAt m c z| + |bumpMass μ m c| := abs_sub _ _
        _ ≤ (m : ℝ) ^ 3 + (m : ℝ) ^ 3 * μ.real Set.univ := by
            gcongr
            · rw [abs_of_nonneg (bumpAt_nonneg m c z)]; exact bumpAt_le m c z
            · exact bumpMass_abs_le m c
        _ = (m : ℝ) ^ 3 * R := by dsimp [R]; ring
    have hm3pow : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ (3 + j) :=
      pow_le_pow_right₀ hm1 (by omega)
    have hRle : (m : ℝ) ^ 3 * R ≤ (m : ℝ) ^ (3 + j) * R :=
      mul_le_mul_of_nonneg_right hm3pow hR0
    have hRleC : (m : ℝ) ^ (3 + j) * R ≤ C * (m : ℝ) ^ (3 + j) := by
      have htmp : (m : ℝ) ^ (3 + j) * R ≤ (m : ℝ) ^ (3 + j) * C :=
        mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) (pow_nonneg (Nat.cast_nonneg m) _)
      simpa [mul_comm] using htmp
    exact h1.trans (hRle.trans hRleC)
  · have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hsub : iteratedFDeriv ℝ k (fun z : Phase => bumpAt m c z - bumpMass μ m c) z =
        iteratedFDeriv ℝ k (bumpAt m c) z := by
      have hfun : (fun z : Phase => bumpAt m c z - bumpMass μ m c) =
          fun z : Phase => bumpAt m c z + (-bumpMass μ m c) := by
        funext z; ring
      rw [hfun, iteratedFDeriv_add_const_apply hkpos]
    change ‖iteratedFDeriv ℝ k (fun z : Phase => bumpAt m c z - bumpMass μ m c) z‖ ≤ _
    rw [hsub]
    have h1 := norm_iteratedFDeriv_bumpAt_le m hm c k z (C := Cbase) (fun w => hCb k hk w)
    have hpow : (m : ℝ) ^ (3 + k) ≤ (m : ℝ) ^ (3 + j) :=
      pow_le_pow_right₀ hm1 (by omega)
    have hstep : ‖iteratedFDeriv ℝ k (bumpAt m c) z‖ ≤ Cbase * (m : ℝ) ^ (3 + j) := by
      calc ‖iteratedFDeriv ℝ k (bumpAt m c) z‖
          ≤ (m : ℝ) ^ (3 + k) * Cbase := h1
        _ ≤ (m : ℝ) ^ (3 + j) * Cbase := by gcongr
        _ = Cbase * (m : ℝ) ^ (3 + j) := mul_comm _ _
    have hCbase_le : Cbase ≤ C := by dsimp [C]; linarith
    exact hstep.trans (mul_le_mul_of_nonneg_right hCbase_le (pow_nonneg (by positivity) _))

lemma centredBump_tubeCbNorm_le {μ : Measure Phase} [IsFiniteMeasure μ]
    (m : ℕ) (hm : 1 ≤ m) (c : Phase) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ tubeCbNorm j (centredBump μ m c) ≤ ENNReal.ofReal (C * (m : ℝ) ^ (3 + j)) := by
  rcases centredBump_tubeCbNorm_le_uniform (μ := μ) j with ⟨C, hC0, hC⟩
  exact ⟨C, hC0, hC m hm c⟩

lemma IsSmoothBounded.mul {φ ψ : Phase → ℝ} (hφ : IsSmoothBounded φ)
    (hψ : IsSmoothBounded ψ) : IsSmoothBounded (fun z => φ z * ψ z) := by
  rcases hφ.bounded with ⟨C1, hC1, h1⟩
  rcases hψ.bounded with ⟨C2, hC2, h2⟩
  refine ⟨hφ.contDiff.mul hψ.contDiff, C1 * C2, mul_nonneg hC1 hC2, ?_⟩
  intro z
  rw [abs_mul]
  exact mul_le_mul (h1 z) (h2 z) (abs_nonneg _) hC1

lemma centredBump_integrable {μ : Measure Phase} [IsProbabilityMeasure μ]
    (m : ℕ) (c : Phase) : Integrable (centredBump μ m c) μ := by
  haveI : IsFiniteMeasure μ := ⟨by simp⟩
  exact (centredBump_isSmoothBounded m c).memLp (μ := μ) |>.integrable (by norm_num)

/-- Measured inner product of a bump and a centred bump with disjoint
supports: the uncoupled product integral vanishes and only the constant tails
remain (TeX 2348–2352). -/
lemma measuredIntegralInner_centredBump_disjoint {μ : Measure Phase} [IsProbabilityMeasure μ]
    (m m' : ℕ) (c c' : Phase)
    (hdisj : Disjoint (Function.support (bumpAt m c)) (Function.support (bumpAt m' c'))) :
    measuredIntegralInner μ (centredBump μ m c) (centredBump μ m' c')
      = - bumpMass μ m c * bumpMass μ m' c' := by
  haveI : IsFiniteMeasure μ := ⟨by simp⟩
  let M1 := bumpMass μ m c
  let M2 := bumpMass μ m' c'
  have h1 := bumpAt_integrable (μ := μ) m c
  have h2 := bumpAt_integrable (μ := μ) m' c'
  have hprod_sb : IsSmoothBounded (fun z : Phase => bumpAt m c z * bumpAt m' c' z) :=
    (bumpAt_isSmoothBounded m c).mul (bumpAt_isSmoothBounded m' c')
  have h12 : Integrable (fun z : Phase => bumpAt m c z * bumpAt m' c' z) μ :=
    hprod_sb.memLp (μ := μ) |>.integrable (by norm_num)
  have hprod_zero : (fun z : Phase => bumpAt m c z * bumpAt m' c' z) = 0 := by
    funext z
    by_cases hz : bumpAt m c z = 0
    · simp [hz]
    · have hz' : bumpAt m' c' z = 0 := by
        by_contra hne
        have hmem1 : z ∈ Function.support (bumpAt m c) := by
          simpa [Function.mem_support] using hz
        have hmem2 : z ∈ Function.support (bumpAt m' c') := by
          simpa [Function.mem_support] using hne
        exact Set.disjoint_left.mp hdisj hmem1 hmem2
      simp [hz']
  have hpoint : (fun z : Phase => centredBump μ m c z * centredBump μ m' c' z) =
      fun z : Phase => (bumpAt m c z * bumpAt m' c' z) - M2 * bumpAt m c z -
        M1 * bumpAt m' c' z + M1 * M2 := by
    funext z
    unfold centredBump
    dsimp [M1, M2]
    ring
  unfold measuredIntegralInner
  rw [hpoint]
  have hint1 : Integrable (fun z : Phase => M2 * bumpAt m c z) μ := h1.const_mul M2
  have hint2 : Integrable (fun z : Phase => M1 * bumpAt m' c' z) μ := h2.const_mul M1
  have hint3 : Integrable (fun _z : Phase => M1 * M2) μ := integrable_const _
  have hAB : Integrable (fun z : Phase => bumpAt m c z * bumpAt m' c' z - M2 * bumpAt m c z) μ :=
    h12.sub hint1
  have hDC : Integrable (fun z : Phase => M1 * M2 - M1 * bumpAt m' c' z) μ :=
    hint3.sub hint2
  have hgroup : (fun z : Phase => bumpAt m c z * bumpAt m' c' z - M2 * bumpAt m c z -
        M1 * bumpAt m' c' z + M1 * M2) =
      fun z : Phase => (bumpAt m c z * bumpAt m' c' z - M2 * bumpAt m c z) +
        (M1 * M2 - M1 * bumpAt m' c' z) := by
    funext z
    ring
  rw [hgroup]
  change ∫ z : Phase, ((bumpAt m c z * bumpAt m' c' z - M2 * bumpAt m c z) +
      (M1 * M2 - M1 * bumpAt m' c' z)) ∂μ = _
  rw [integral_add hAB hDC, integral_sub h12 hint1, integral_sub hint3 hint2]
  change (∫ z : Phase, bumpAt m c z * bumpAt m' c' z ∂μ -
      ∫ z : Phase, M2 * bumpAt m c z ∂μ) +
      (∫ _z : Phase, M1 * M2 ∂μ - ∫ z : Phase, M1 * bumpAt m' c' z ∂μ) = _
  simp only [hprod_zero, integral_const_mul, integral_const, smul_eq_mul]
  rw [show integral μ (0 : Phase → ℝ) = 0 by
    simpa using (integral_zero : ∫ _z : Phase, (0 : ℝ) ∂μ = 0)]
  have hmuniv : μ.real Set.univ = 1 := by simp [Measure.real]
  rw [hmuniv]
  simp only [M1, M2, bumpMass]
  ring

/-- Diagonal measured inner product of a centred bump:
`∫ (h_a - μ(h_a))^2 dμ = ∫ h_a^2 dμ - μ(h_a)^2`. -/
lemma measuredIntegralInner_centredBump_self {μ : Measure Phase} [IsProbabilityMeasure μ]
    (m : ℕ) (c : Phase) :
    measuredIntegralInner μ (centredBump μ m c) (centredBump μ m c)
      = (∫ z : Phase, (bumpAt m c z) ^ 2 ∂μ) - (bumpMass μ m c) ^ 2 := by
  haveI : IsFiniteMeasure μ := ⟨by simp⟩
  let M := bumpMass μ m c
  have h1 := bumpAt_integrable (μ := μ) m c
  have hsq_sb : IsSmoothBounded (fun z : Phase => (bumpAt m c z) ^ 2) := by
    simpa [sq] using (bumpAt_isSmoothBounded m c).mul (bumpAt_isSmoothBounded m c)
  have hsq : Integrable (fun z : Phase => (bumpAt m c z) ^ 2) μ :=
    hsq_sb.memLp (μ := μ) |>.integrable (by norm_num)
  have hpoint : (fun z : Phase => centredBump μ m c z * centredBump μ m c z) =
      fun z : Phase => (bumpAt m c z) ^ 2 - (2 * M) * bumpAt m c z + M * M := by
    funext z
    unfold centredBump
    dsimp [M]
    ring
  unfold measuredIntegralInner
  rw [hpoint]
  have hint1 : Integrable (fun z : Phase => (2 * M) * bumpAt m c z) μ := h1.const_mul (2 * M)
  have hint2 : Integrable (fun _z : Phase => M * M) μ := integrable_const _
  have hAB : Integrable (fun z : Phase => (bumpAt m c z) ^ 2 - (2 * M) * bumpAt m c z) μ :=
    hsq.sub hint1
  have hgroup : (fun z : Phase => (bumpAt m c z) ^ 2 - (2 * M) * bumpAt m c z + M * M) =
      fun z : Phase => ((bumpAt m c z) ^ 2 - (2 * M) * bumpAt m c z) + M * M := by
    funext z
    ring
  rw [hgroup]
  change ∫ z : Phase, (((bumpAt m c z) ^ 2 - (2 * M) * bumpAt m c z) + M * M) ∂μ = _
  rw [integral_add hAB hint2, integral_sub hsq hint1,
    integral_const_mul, integral_const, smul_eq_mul]
  have hmuniv : μ.real Set.univ = 1 := by simp [Measure.real]
  rw [hmuniv]
  simp only [M, bumpMass]
  ring



/-! ## The explicit `m^{-6}`-scale grid (TeX 2339–2341) -/

/-- Grid indices for positions: one index per coordinate direction. -/
abbrev PosGridIdx (m : ℕ) := Fin 3 → Fin m

/-- Grid indices for phase space: position and velocity grid indices. -/
abbrev PhaseGridIdx (m : ℕ) := PosGridIdx m × PosGridIdx m

/-- The centre in position space of the grid cube indexed by `i`, with spacing
`1/m` and cube side `1/m` (TeX 2339–2341). -/
noncomputable def posGridCenter (m : ℕ) (i : PosGridIdx m) : Pos :=
  WithLp.toLp 2 (fun k : Fin 3 => ((i k : ℝ) + 1 / 2) / (m : ℝ))

/-- The phase-space centre of the grid cube indexed by `a`, with phase-space
spacing `1/m` in each of the six coordinates. -/
noncomputable def phaseGridCenter (m : ℕ) (a : PhaseGridIdx m) : Phase :=
  (posGridCenter m a.1, posGridCenter m a.2)

lemma card_posGridIdx (m : ℕ) : Fintype.card (PosGridIdx m) = m ^ 3 := by
  simp [PosGridIdx]

lemma card_phaseGridIdx (m : ℕ) : Fintype.card (PhaseGridIdx m) = m ^ 6 := by
  change Fintype.card (PosGridIdx m × PosGridIdx m) = m ^ 6
  rw [Fintype.card_prod, card_posGridIdx]
  ring

lemma posGridCenter_coord (m : ℕ) (i : PosGridIdx m) (k : Fin 3) :
    (posGridCenter m i : Fin 3 → ℝ) k = ((i k : ℝ) + 1 / 2) / (m : ℝ) := by
  simp [posGridCenter]

/-- Distinct position grid centring points are at distance at least `1/m`. -/
lemma posGridCenter_dist_ge (m : ℕ) (i j : PosGridIdx m) (h : i ≠ j) :
    (1 : ℝ) / (m : ℝ) ≤ dist (posGridCenter m i) (posGridCenter m j) := by
  have hex : ∃ k, i k ≠ j k := by
    by_contra hnone
    push Not at hnone
    exact h (funext hnone)
  rcases hex with ⟨k, hk⟩
  have hkR : (i k : ℝ) ≠ (j k : ℝ) := by
    intro hh; apply hk
    have hnat : (i k : ℕ) = (j k : ℕ) := by exact_mod_cast hh
    exact Fin.ext hnat
  have hdist_ge : |(i k : ℝ) - (j k : ℝ)| / (m : ℝ) ≤
      dist (posGridCenter m i) (posGridCenter m j) := by
    rw [dist_eq_norm]
    have hcoord : ((posGridCenter m i - posGridCenter m j : Pos) : Fin 3 → ℝ) k =
        ((i k : ℝ) - (j k : ℝ)) / (m : ℝ) := by
      simp [posGridCenter, sub_eq_add_neg]
      ring_nf
    have hle : ‖((posGridCenter m i - posGridCenter m j : Pos) : Fin 3 → ℝ) k‖ ≤
        ‖posGridCenter m i - posGridCenter m j‖ := PiLp.norm_apply_le _ k
    rw [hcoord, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ))] at hle
    exact hle
  have h_one : (1 : ℝ) ≤ |(i k : ℝ) - (j k : ℝ)| := by
    have h_int : ∃ n : ℤ, n ≠ 0 ∧ (n : ℝ) = (i k : ℝ) - (j k : ℝ) := by
      refine ⟨(i k : ℤ) - (j k : ℤ), ?_, ?_⟩
      · intro h0; apply hk
        have hsub : (i k : ℤ) = (j k : ℤ) := sub_eq_zero.mp h0
        have hnat : (i k : ℕ) = (j k : ℕ) := by exact_mod_cast hsub
        exact Fin.ext hnat
      · push_cast; ring
    rcases h_int with ⟨n, hn0, hn⟩
    rw [← hn]
    have hnabs : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
    exact_mod_cast hnabs
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    cases m with
    | zero => exact Fin.elim0 (i k)
    | succ m => positivity
  calc (1 : ℝ) / (m : ℝ) = 1 / (m : ℝ) := rfl
    _ ≤ |(i k : ℝ) - (j k : ℝ)| / (m : ℝ) := by gcongr
    _ ≤ dist (posGridCenter m i) (posGridCenter m j) := hdist_ge

/-- Distinct phase-space grid centres are at product-distance at least `1/m`. -/
lemma phaseGridCenter_dist_ge (m : ℕ) (a b : PhaseGridIdx m) (h : a ≠ b) :
    (1 : ℝ) / (m : ℝ) ≤ dist (phaseGridCenter m a) (phaseGridCenter m b) := by
  by_cases hfst : a.1 = b.1
  · have hsnd : a.2 ≠ b.2 := by
      intro hs; apply h; exact Prod.ext hfst hs
    have hlow := posGridCenter_dist_ge m a.2 b.2 hsnd
    have hle : dist (phaseGridCenter m a).2 (phaseGridCenter m b).2 ≤
        dist (phaseGridCenter m a) (phaseGridCenter m b) := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    exact hlow.trans hle
  · have hlow := posGridCenter_dist_ge m a.1 b.1 hfst
    have hle : dist (phaseGridCenter m a).1 (phaseGridCenter m b).1 ≤
        dist (phaseGridCenter m a) (phaseGridCenter m b) := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    exact hlow.trans hle

/-- Bumps on distinct grid centres have disjoint supports for `m > 0`
(TeX 2339–2345). -/
lemma support_bumpAt_grid_disjoint (m : ℕ) (hm : 0 < m) {a b : PhaseGridIdx m}
    (hab : a ≠ b) :
    Disjoint (Function.support (bumpAt m (phaseGridCenter m a)))
      (Function.support (bumpAt m (phaseGridCenter m b))) := by
  rw [support_bumpAt m hm, support_bumpAt m hm]
  refine Set.disjoint_left.mpr ?_
  intro z hza hzb
  have hdist := phaseGridCenter_dist_ge m a b hab
  have h2 : dist (phaseGridCenter m a) z < 1 / (2 * (m : ℝ)) := by
    simpa [Metric.mem_ball, dist_comm] using hza
  have h3 : dist z (phaseGridCenter m b) < 1 / (2 * (m : ℝ)) := by
    simpa [Metric.mem_ball, dist_comm] using hzb
  have htri : dist (phaseGridCenter m a) (phaseGridCenter m b) ≤
      dist (phaseGridCenter m a) z + dist z (phaseGridCenter m b) := dist_triangle _ _ _
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsum : dist (phaseGridCenter m a) z + dist z (phaseGridCenter m b) < 1 / (m : ℝ) := by
    calc dist (phaseGridCenter m a) z + dist z (phaseGridCenter m b)
        < 1 / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) := add_lt_add h2 h3
      _ = 1 / (m : ℝ) := by
          field_simp [ne_of_gt hmpos]
          ring
  linarith

/-! ## Linear combinations and Gram-matrix orthonormalisation (TeX 2350–2354) -/

/-- Linear combination `∑_b A_{ab} φ_b` of a finite family of phase-space
tests. -/
noncomputable def linCombFun {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ)
    (φ : Fin l → Phase → ℝ) (a : Fin l) : Phase → ℝ :=
  fun z => ∑ b : Fin l, A a b * φ b z

lemma linCombFun_contDiff {l : ℕ} {A : Matrix (Fin l) (Fin l) ℝ}
    {φ : Fin l → Phase → ℝ} (hφ : ∀ b, ContDiff ℝ (⊤ : ℕ∞) (φ b))
    (a : Fin l) : ContDiff ℝ (⊤ : ℕ∞) (linCombFun A φ a) := by
  unfold linCombFun
  exact ContDiff.sum fun b _ => contDiff_const.mul (hφ b)

lemma linCombFun_isSmoothBounded {l : ℕ} {A : Matrix (Fin l) (Fin l) ℝ}
    {φ : Fin l → Phase → ℝ} (hφ : ∀ b, IsSmoothBounded (φ b))
    (a : Fin l) : IsSmoothBounded (linCombFun A φ a) := by
  have hcont : ContDiff ℝ (⊤ : ℕ∞) (linCombFun A φ a) :=
    linCombFun_contDiff (fun b => (hφ b).contDiff) a
  let C : Fin l → ℝ := fun b => Classical.choose (hφ b).bounded
  have hC0 : ∀ b, 0 ≤ C b := fun b => (Classical.choose_spec (hφ b).bounded).1
  have hC : ∀ b z, |φ b z| ≤ C b := fun b z =>
    (Classical.choose_spec (hφ b).bounded).2 z
  refine ⟨hcont, ∑ b : Fin l, |A a b| * C b, ?_, ?_⟩
  · exact Finset.sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (hC0 b)
  · intro z
    unfold linCombFun
    calc |∑ b : Fin l, A a b * φ b z|
        ≤ ∑ b : Fin l, |A a b * φ b z| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ b : Fin l, |A a b| * |φ b z| := by
          refine Finset.sum_congr rfl ?_
          intro b _
          rw [abs_mul]
      _ ≤ ∑ b : Fin l, |A a b| * C b := by
          refine Finset.sum_le_sum ?_
          intro b _
          exact mul_le_mul_of_nonneg_left (hC b z) (abs_nonneg _)

lemma iteratedFDeriv_linCombFun {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ)
    {φ : Fin l → Phase → ℝ} (hφ : ∀ b, ContDiff ℝ (⊤ : ℕ∞) (φ b))
    (a : Fin l) (k : ℕ) (z : Phase) :
    iteratedFDeriv ℝ k (linCombFun A φ a) z =
      ∑ b : Fin l, A a b • iteratedFDeriv ℝ k (φ b) z := by
  have hsum : linCombFun A φ a = ∑ b : Fin l, (fun z : Phase => A a b • φ b z) := by
    funext z
    simp [linCombFun, Finset.sum_apply]
  rw [hsum]
  have hk : ((k : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  rw [iteratedFDeriv_sum_apply (u := Finset.univ)]
  · refine Finset.sum_congr rfl ?_
    intro b _
    have hsm : ContDiffAt ℝ ((k : ℕ) : WithTop ℕ∞) (φ b) z :=
      (hφ b).contDiffAt.of_le hk
    rw [iteratedFDeriv_const_smul_apply' hsm]
  · intro b _
    exact ((hφ b).contDiffAt.of_le hk).const_smul (A a b)

lemma tubeCbNorm_linCombFun_le {l : ℕ} {A : Matrix (Fin l) (Fin l) ℝ}
    {φ : Fin l → Phase → ℝ} {j : ℕ} {C : ℝ}
    (hφ : ∀ b, IsCbBound j (φ b) C) (a : Fin l) :
    tubeCbNorm j (linCombFun A φ a) ≤ ENNReal.ofReal ((∑ b : Fin l, |A a b|) * C) := by
  refine tubeCbNorm_le_of_bound (C := (∑ b : Fin l, |A a b|) * C) ?_
  intro k hk z
  rw [iteratedFDeriv_linCombFun A (fun b => (hφ b).contDiff) a k z]
  calc ‖∑ b : Fin l, A a b • iteratedFDeriv ℝ k (φ b) z‖
      ≤ ∑ b : Fin l, ‖A a b • iteratedFDeriv ℝ k (φ b) z‖ := norm_sum_le _ _
    _ = ∑ b : Fin l, |A a b| * ‖iteratedFDeriv ℝ k (φ b) z‖ := by
        refine Finset.sum_congr rfl ?_
        intro b _
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ b : Fin l, |A a b| * C := by
        refine Finset.sum_le_sum ?_
        intro b _
        exact mul_le_mul_of_nonneg_left ((hφ b).bound k hk z) (abs_nonneg _)
    _ = (∑ b : Fin l, |A a b|) * C := by rw [Finset.sum_mul]

/-- Gram matrix of a finite family in `L²(μ)` with respect to the measured
inner product. -/
noncomputable def gramMatrixLp {μ : Measure Phase} {l : ℕ}
    (v : Fin l → Lp ℝ 2 μ) : Matrix (Fin l) (Fin l) ℝ :=
  fun a b => ⟪v a, v b⟫_ℝ

/-- The inverse square root `G^{-1/2}` of a positive definite matrix, realised
through Mathlib's continuous functional calculus. -/
noncomputable def invSqrtMatrix {l : ℕ} (G : Matrix (Fin l) (Fin l) ℝ) :
    Matrix (Fin l) (Fin l) ℝ :=
  (CFC.sqrt G)⁻¹

lemma invSqrtMatrix_transpose {l : ℕ} {G : Matrix (Fin l) (Fin l) ℝ} (hG : G.PosDef) :
    Matrix.transpose (invSqrtMatrix G) = invSqrtMatrix G := by
  have hGnonneg : 0 ≤ G := hG.posSemidef.nonneg
  have hSn : 0 ≤ CFC.sqrt G := CFC.sqrt_nonneg G
  have hSpos : (CFC.sqrt G).PosSemidef := Matrix.nonneg_iff_posSemidef.mp hSn
  have hSh : (CFC.sqrt G).IsHermitian := hSpos.isHermitian
  have hSsym : (CFC.sqrt G).IsSymm := Matrix.isHermitian_iff_isSymm.mp hSh
  have hStrans : Matrix.transpose (CFC.sqrt G) = CFC.sqrt G := hSsym.eq
  unfold invSqrtMatrix
  rw [Matrix.transpose_nonsing_inv, hStrans]

lemma invSqrtMatrix_mul_gram_mul_transpose {l : ℕ} {G : Matrix (Fin l) (Fin l) ℝ}
    (hG : G.PosDef) :
    invSqrtMatrix G * G * Matrix.transpose (invSqrtMatrix G) = 1 := by
  have hGnonneg : 0 ≤ G := hG.posSemidef.nonneg
  have hSsq : CFC.sqrt G * CFC.sqrt G = G := CFC.sqrt_mul_sqrt_self G hGnonneg
  have hSn : 0 ≤ CFC.sqrt G := CFC.sqrt_nonneg G
  have hSpos : (CFC.sqrt G).PosSemidef := Matrix.nonneg_iff_posSemidef.mp hSn
  have hSh : (CFC.sqrt G).IsHermitian := hSpos.isHermitian
  have hSsym : (CFC.sqrt G).IsSymm := Matrix.isHermitian_iff_isSymm.mp hSh
  have hStrans : Matrix.transpose (CFC.sqrt G) = CFC.sqrt G := hSsym.eq
  have hGunit : IsUnit G := hG.isUnit
  have hSunit : IsUnit (CFC.sqrt G) := (CFC.isUnit_sqrt_iff G hGnonneg).mpr hGunit
  have hSdet : IsUnit (CFC.sqrt G).det := (Matrix.isUnit_iff_isUnit_det (CFC.sqrt G)).mp hSunit
  have hinvS : (CFC.sqrt G)⁻¹ * CFC.sqrt G = 1 := Matrix.nonsing_inv_mul _ hSdet
  have hinvS' : CFC.sqrt G * (CFC.sqrt G)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hSdet
  have hinvtrans : Matrix.transpose (CFC.sqrt G)⁻¹ = (CFC.sqrt G)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hStrans]
  unfold invSqrtMatrix
  rw [hinvtrans]
  calc (CFC.sqrt G)⁻¹ * G * (CFC.sqrt G)⁻¹
      = (CFC.sqrt G)⁻¹ * (CFC.sqrt G * CFC.sqrt G) * (CFC.sqrt G)⁻¹ := by rw [hSsq]
    _ = ((CFC.sqrt G)⁻¹ * CFC.sqrt G) * (CFC.sqrt G * (CFC.sqrt G)⁻¹) := by
        simp [Matrix.mul_assoc]
    _ = 1 := by rw [hinvS, hinvS']; simp

/-- Orthonormalisation of a finite family in `L²(μ)` via the inverse square
root of its Gram matrix (TeX 2350–2354). -/
noncomputable def orthonormaliseLp {μ : Measure Phase} {l : ℕ}
    (v : Fin l → Lp ℝ 2 μ) (hG : (gramMatrixLp v).PosDef) : Fin l → Lp ℝ 2 μ :=
  fun a => ∑ b : Fin l, (invSqrtMatrix (gramMatrixLp v)) a b • v b

lemma orthonormaliseLp_orthonormal {μ : Measure Phase} {l : ℕ}
    (v : Fin l → Lp ℝ 2 μ) (hG : (gramMatrixLp v).PosDef) :
    Orthonormal ℝ (orthonormaliseLp v hG) := by
  classical
  rw [orthonormal_iff_ite]
  intro a c
  unfold orthonormaliseLp
  rw [sum_inner]
  simp_rw [inner_smul_left]
  simp_rw [inner_sum]
  simp_rw [inner_smul_right]
  simp only [conj_trivial]
  let A := invSqrtMatrix (gramMatrixLp v)
  have hAtrans : Matrix.transpose A = A := invSqrtMatrix_transpose hG
  have hAG : A * gramMatrixLp v * Matrix.transpose A = 1 :=
    invSqrtMatrix_mul_gram_mul_transpose hG
  have hcalc : (∑ x : Fin l, A a x * ∑ y : Fin l, A c y * ⟪v x, v y⟫_ℝ) =
      (A * gramMatrixLp v * Matrix.transpose A) a c := by
    have hRHS : (A * gramMatrixLp v * Matrix.transpose A) a c =
        ∑ y : Fin l, ∑ x : Fin l, A a x * (A c y * ⟪v x, v y⟫_ℝ) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [gramMatrixLp, Matrix.transpose_apply]
      ring
    rw [hRHS, Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  rw [hcalc, hAG]
  simp [Matrix.one_apply]

/-! ## Hilbert–Schmidt absorption (TeX 2354–2357) -/

section SchattenAbsorption

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Adjoint preserves summability of squared basis images.  This is the
corresponding private lemma of `RieszChaos.Infra.Schatten`, reproduced here
because that lemma is private there. -/
private lemma tube_summable_norm_adjoint_sq {ι : Type*} (b : HilbertBasis ι ℝ E)
    (A : E →L[ℝ] E) (hb : Summable fun i => ‖A (b i)‖ ^ 2) :
    Summable fun i => ‖(A†) (b i)‖ ^ 2 := by
  let f : ι × ι → ℝ := fun p => ‖⟪b p.2, A (b p.1)⟫_ℝ‖ ^ 2
  have hf_slice : ∀ i, Summable fun j => f (i, j) := by
    intro i
    simpa only [f] using b.summable_norm_inner_sq (A (b i))
  have hf_outer : Summable fun i => ∑' j, f (i, j) := by
    simpa only [f, b.tsum_norm_inner_sq] using hb
  have hf : Summable f :=
    (summable_prod_of_nonneg (f := f) (fun _ => sq_nonneg _)).2 ⟨hf_slice, hf_outer⟩
  have hf_swap : Summable fun j => ∑' i, f (i, j) := hf.prod_symm.prod
  have h_eq : ∀ j, (∑' i, f (i, j)) = ‖(A†) (b j)‖ ^ 2 := by
    intro j
    calc
      ∑' i, f (i, j) = ∑' i, ‖⟪b i, (A†) (b j)⟫_ℝ‖ ^ 2 := by
        apply tsum_congr
        intro i
        simp only [f]
        rw [← ContinuousLinearMap.adjoint_inner_left A (b i) (b j), real_inner_comm]
      _ = ‖(A†) (b j)‖ ^ 2 := b.tsum_norm_inner_sq ((A†) (b j))
  have hfun : (fun j => ∑' i, f (i, j)) = fun j => ‖(A†) (b j)‖ ^ 2 := funext h_eq
  rwa [hfun] at hf_swap

/-- The squared Hilbert–Schmidt sum is invariant under taking the adjoint.
Adapted from the corresponding private lemma of `RieszChaos.Infra.Schatten`. -/
private lemma tube_tsum_norm_adjoint_sq_eq {ι : Type*} (b : HilbertBasis ι ℝ E)
    (A : E →L[ℝ] E) (hb : Summable fun i => ‖A (b i)‖ ^ 2) :
    ∑' i, ‖(A†) (b i)‖ ^ 2 = ∑' i, ‖A (b i)‖ ^ 2 := by
  let f : ι → ι → ℝ := fun i j => ‖⟪b j, A (b i)⟫_ℝ‖ ^ 2
  have hf_slice : ∀ i, Summable (f i) := by
    intro i
    exact b.summable_norm_inner_sq (A (b i))
  have hf_outer : Summable fun i => ∑' j, f i j := by
    simpa only [f, b.tsum_norm_inner_sq] using hb
  have hf_prod : Summable (fun p : ι × ι => f p.1 p.2) :=
    (summable_prod_of_nonneg (f := fun p : ι × ι => f p.1 p.2)
      (fun _ => sq_nonneg _)).2 ⟨hf_slice, hf_outer⟩
  have hf_uncurry : Summable (Function.uncurry f) := hf_prod
  calc
    ∑' i, ‖(A†) (b i)‖ ^ 2 = ∑' j, ∑' i, f i j := by
      apply tsum_congr
      intro j
      calc
        ‖(A†) (b j)‖ ^ 2 = ∑' i, ‖⟪b i, (A†) (b j)⟫_ℝ‖ ^ 2 :=
          (b.tsum_norm_inner_sq ((A†) (b j))).symm
        _ = ∑' i, f i j := by
          apply tsum_congr
          intro i
          simp only [f]
          rw [← ContinuousLinearMap.adjoint_inner_left A (b i) (b j), real_inner_comm]
    _ = ∑' i, ∑' j, f i j := Summable.tsum_comm hf_uncurry
    _ = ∑' i, ‖A (b i)‖ ^ 2 := by
      apply tsum_congr
      intro i
      exact b.tsum_norm_inner_sq (A (b i))

/-- For an orthonormal finite family `φ` and a Hilbert–Schmidt operator `A`,
the squared matrix-entry sum is bounded by the squared Hilbert–Schmidt norm:
`∑_{a,b} |⟪φ_a, A φ_b⟫|² ≤ ‖A‖_{HS}²` (Parseval/Bessel). -/
theorem hsMatrixSqSum_le_hsNormSq (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A)
    {l : ℕ} (φ : Fin l → E) (hφ : Orthonormal ℝ φ) :
    ∑ a : Fin l, ∑ b : Fin l, |⟪φ a, A (φ b)⟫_ℝ| ^ 2 ≤ hsNormSq A hA := by
  classical
  let b := hsBasis A hA
  have hb : Summable fun i : (hsBasisData A hA).1 => ‖A (b i)‖ ^ 2 :=
    hsBasis_summable A hA
  have hstep1 : ∑ c : Fin l, ∑ a : Fin l, |⟪φ a, A (φ c)⟫_ℝ| ^ 2 ≤
      ∑ c : Fin l, ‖A (φ c)‖ ^ 2 := by
    refine Finset.sum_le_sum ?_
    intro c _
    have hB := hφ.sum_inner_products_le (s := Finset.univ) (A (φ c))
    simpa [Real.norm_eq_abs] using hB
  have hstep2 : ∑ c : Fin l, ‖A (φ c)‖ ^ 2 ≤ ∑' i : (hsBasisData A hA).1, ‖A (b i)‖ ^ 2 := by
    have hparse : ∀ c : Fin l, ‖A (φ c)‖ ^ 2 =
        ∑' i : (hsBasisData A hA).1, ‖⟪b i, A (φ c)⟫_ℝ‖ ^ 2 :=
      fun c => (b.tsum_norm_inner_sq (A (φ c))).symm
    calc ∑ c : Fin l, ‖A (φ c)‖ ^ 2
        = ∑ c : Fin l, ∑' i : (hsBasisData A hA).1, ‖⟪b i, A (φ c)⟫_ℝ‖ ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro c _
          exact hparse c
      _ = ∑' i : (hsBasisData A hA).1, ∑ c : Fin l, ‖⟪b i, A (φ c)⟫_ℝ‖ ^ 2 := by
          rw [← Summable.tsum_finsetSum (s := Finset.univ)
            (f := fun c i => ‖⟪b i, A (φ c)⟫_ℝ‖ ^ 2)
            (fun c _ => b.summable_norm_inner_sq (A (φ c)))]
      _ ≤ ∑' i : (hsBasisData A hA).1, ‖(A†) (b i)‖ ^ 2 := by
          refine Summable.tsum_le_tsum ?_ ?_ (tube_summable_norm_adjoint_sq b A hb)
          · intro i
            have hB := hφ.sum_inner_products_le (s := Finset.univ) ((A†) (b i))
            refine le_trans ?_ hB
            refine Finset.sum_le_sum ?_
            intro c _
            rw [show ‖⟪b i, A (φ c)⟫_ℝ‖ ^ 2 = ‖⟪φ c, (A†) (b i)⟫_ℝ‖ ^ 2 from by
              congr 1
              rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]]
          · exact summable_sum (s := Finset.univ)
              (fun c _ => b.summable_norm_inner_sq (A (φ c)))
      _ = ∑' i : (hsBasisData A hA).1, ‖A (b i)‖ ^ 2 :=
          tube_tsum_norm_adjoint_sq_eq b A hb
  rw [hsNormSq_eq_tsum]
  rw [Finset.sum_comm]
  exact hstep1.trans hstep2

end SchattenAbsorption

/-- An orthonormal family in the centred space is orthonormal in the ambient
`L²(μ)` space (the two inner products agree). -/
lemma orthonormal_coe_centredL2 {μ : Measure Phase} [IsFiniteMeasure μ] {l : ℕ}
    {φ : Fin l → centredL2 μ} (hφ : Orthonormal ℝ φ) :
    Orthonormal ℝ (fun a => (φ a : Lp ℝ 2 μ)) := by
  rw [orthonormal_iff_ite] at hφ ⊢
  intro a b
  rw [CentredL2.inner_coe]
  exact hφ a b

/-- Elementary Hilbert–Schmidt perturbation bound:
`∑ |⟪φ_a, (Op + R) φ_b⟫|² ≥ (1/2) ∑ |⟪φ_a, Op φ_b⟫|² - ‖R‖_{HS}²`
for an orthonormal family `φ` and a Hilbert–Schmidt `R`.  This is the
absorption used for the last two operators of `lem:tubes` (TeX 2354–2357). -/
lemma matrixSqSum_add_hs_lower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {l : ℕ}
    (Op R : E →L[ℝ] E) (hR : IsHilbertSchmidt R)
    (φ : Fin l → E) (hφ : Orthonormal ℝ φ) :
    (1 / 2 : ℝ) * matrixSqSum Op φ - hsNormSq R hR ≤ matrixSqSum (Op + R) φ := by
  have hterm : ∀ a b : Fin l,
      (1 / 2 : ℝ) * (⟪φ a, Op (φ b)⟫_ℝ) ^ 2 - (⟪φ a, R (φ b)⟫_ℝ) ^ 2 ≤
        (⟪φ a, (Op + R) (φ b)⟫_ℝ) ^ 2 := by
    intro a b
    have hsum : ⟪φ a, (Op + R) (φ b)⟫_ℝ =
        ⟪φ a, Op (φ b)⟫_ℝ + ⟪φ a, R (φ b)⟫_ℝ := by
      simp [inner_add_right]
    rw [hsum]
    nlinarith [sq_nonneg (⟪φ a, Op (φ b)⟫_ℝ + 2 * ⟪φ a, R (φ b)⟫_ℝ)]
  have hsummed := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hterm a b
  have hleft : (∑ a : Fin l, ∑ b : Fin l,
        ((1 / 2 : ℝ) * (⟪φ a, Op (φ b)⟫_ℝ) ^ 2 - (⟪φ a, R (φ b)⟫_ℝ) ^ 2)) =
      (1 / 2 : ℝ) * matrixSqSum Op φ -
        ∑ a : Fin l, ∑ b : Fin l, (⟪φ a, R (φ b)⟫_ℝ) ^ 2 := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, matrixSqSum]
  have hRle : ∑ a : Fin l, ∑ b : Fin l, (⟪φ a, R (φ b)⟫_ℝ) ^ 2 ≤ hsNormSq R hR := by
    simpa [sq_abs] using hsMatrixSqSum_le_hsNormSq R hR φ hφ
  rw [matrixSqSum]
  calc (1 / 2 : ℝ) * matrixSqSum Op φ - hsNormSq R hR
      ≤ (1 / 2 : ℝ) * matrixSqSum Op φ -
          ∑ a : Fin l, ∑ b : Fin l, (⟪φ a, R (φ b)⟫_ℝ) ^ 2 := by
        linarith
    _ = ∑ a : Fin l, ∑ b : Fin l,
          ((1 / 2 : ℝ) * (⟪φ a, Op (φ b)⟫_ℝ) ^ 2 - (⟪φ a, R (φ b)⟫_ℝ) ^ 2) := by
        rw [hleft]
    _ ≤ ∑ a : Fin l, ∑ b : Fin l, (⟪φ a, (Op + R) (φ b)⟫_ℝ) ^ 2 := hsummed


/-! ## The time scale `m^{-1/2}` and the three-choice absorption theorem -/

/-- The lower endpoint `m^{-1/2}` of the time interval in `lem:tubes`
(TeX 2331–2334).  The definition is total (`0` at `m = 0`). -/
noncomputable def tubeStartTime (m : ℕ) : ℝ :=
  ((m : ℝ)) ^ (-(1 / 2 : ℝ))

lemma tubeStartTime_pos {m : ℕ} (hm : 0 < m) : 0 < tubeStartTime m := by
  unfold tubeStartTime
  exact Real.rpow_pos_of_pos (by exact_mod_cast hm) _

lemma tubeStartTime_eq_inv_sqrt {m : ℕ} (hm : 0 < m) :
    tubeStartTime m = 1 / Real.sqrt (m : ℝ) := by
  unfold tubeStartTime
  rw [Real.rpow_neg (Nat.cast_nonneg m), Real.sqrt_eq_rpow, inv_eq_one_div]

lemma tubeStartTime_antitone {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    tubeStartTime n ≤ tubeStartTime m := by
  have hnpos : 0 < n := lt_of_lt_of_le hm hmn
  rw [tubeStartTime_eq_inv_sqrt hnpos, tubeStartTime_eq_inv_sqrt hm]
  have hsqrt : Real.sqrt (m : ℝ) ≤ Real.sqrt (n : ℝ) := by
    exact Real.sqrt_le_sqrt (by exact_mod_cast hmn)
  have hmpos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hnpos' : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hnpos)
  exact one_div_le_one_div_of_le hmpos hsqrt

lemma tubeStartTime_le_one {m : ℕ} (hm : 1 ≤ m) : tubeStartTime m ≤ 1 := by
  have hmpos : 0 < m := by omega
  rw [tubeStartTime_eq_inv_sqrt hmpos]
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hsqrt1

lemma tubeOperator_covariance_eq {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) (t : ℝ) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    tubeOperator D.Tfam D.Ufam TubeOperatorChoice.covariance t =
      (- J_t D.Tfam t) + schattenCovarianceRemainder D t := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  ext x
  simp [tubeOperator, schattenCovarianceRemainder, Sigma_t]

lemma tubeOperator_adjoint_eq {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) (t : ℝ) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    tubeOperator D.Tfam D.Ufam TubeOperatorChoice.adjoint t =
      (- J_t D.Tfam t) + schattenAdjointRemainder D t := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  ext x
  simp [tubeOperator, schattenAdjointRemainder, A_t]

/-- Conditional Schatten absorption, with the Hilbert–Schmidt witnesses and
the `O(t²)` bound exposed rather than imported from the open node
`lemma_schatten`.  Once the `-J_t` matrix-entry lower bound holds on `[0,T]`,
all three choices `D_t = -J_t, U_t U_t^* - I, U_t^* U_t - I` satisfy the
same lower bound up to the squared Hilbert–Schmidt error `C² t⁴`
(TeX 2354–2357). -/
theorem tube_three_choices_lower_of_hs {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f)
    [hμ : IsFiniteMeasure (vlasovMeasure f 0)]
    {l : ℕ} (φ : Fin l → centredL2 (vlasovMeasure f 0))
    (hφ : Orthonormal ℝ φ) {m : ℕ} (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (hJ : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) T → tubeStartTime m ≤ t →
      c * t * Real.log (m : ℝ) ≤
        tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t) φ)
    (hRadj : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) T →
      IsHilbertSchmidt (schattenAdjointRemainder D t))
    (hRcov : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) T →
      IsHilbertSchmidt (schattenCovarianceRemainder D t))
    (C : ℝ) (hC0 : 0 ≤ C)
    (hRbound : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
      hsNorm (schattenAdjointRemainder D t) (hRadj t ht) +
        hsNorm (schattenCovarianceRemainder D t) (hRcov t ht) ≤ C * t ^ 2) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (choice : TubeOperatorChoice) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) T → tubeStartTime m ≤ t →
      (1 / 2 : ℝ) * c * t * Real.log (m : ℝ) - C' ^ 2 * t ^ 4 ≤
        tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam choice t) φ := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := hμ
  refine ⟨C, hC0, ?_⟩
  intro choice t ht ht0
  have ht0' : 0 ≤ t := ht.1
  have hlog0 : 0 ≤ Real.log (m : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have hphiAmb : Orthonormal ℝ (fun a => (φ a : Lp ℝ 2 (vlasovMeasure f 0))) :=
    orthonormal_coe_centredL2 hφ
  have hnegJ : tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t = -J_t D.Tfam t := rfl
  have hSneg : c * t * Real.log (m : ℝ) ≤
      tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t) φ :=
    hJ t ht ht0
  have hremSq : ∀ (R : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
      (hRHS : IsHilbertSchmidt R),
      hsNorm R hRHS ≤ C * t ^ 2 → hsNormSq R hRHS ≤ C ^ 2 * t ^ 4 := by
    intro R hRHS hle
    have hR0 : 0 ≤ hsNorm R hRHS := hsNorm_nonneg R hRHS
    have hCt0 : 0 ≤ C * t ^ 2 := mul_nonneg hC0 (sq_nonneg t)
    have hsq : hsNorm R hRHS ^ 2 ≤ (C * t ^ 2) ^ 2 := by
      nlinarith
    rw [← hsNorm_sq R hRHS]
    nlinarith
  cases choice with
  | negJ =>
      have hhalf : (1 / 2 : ℝ) * c * t * Real.log (m : ℝ) - C ^ 2 * t ^ 4 ≤
          c * t * Real.log (m : ℝ) := by
        have h1 : 0 ≤ (1 / 2 : ℝ) * c * t * Real.log (m : ℝ) := by positivity
        have h2 : 0 ≤ C ^ 2 * t ^ 4 := by positivity
        nlinarith
      exact hhalf.trans hSneg
  | covariance =>
      have hOp := tubeOperator_covariance_eq D t
      have hR := hRcov t ht
      have hRle : hsNorm (schattenCovarianceRemainder D t) hR ≤ C * t ^ 2 := by
        have hnonneg : 0 ≤ hsNorm (schattenAdjointRemainder D t) (hRadj t ht) :=
          hsNorm_nonneg _ _
        have hsum := hRbound t ht
        linarith
      have hSbound := hremSq (schattenCovarianceRemainder D t) hR hRle
      have hlow := matrixSqSum_add_hs_lower (-J_t D.Tfam t)
        (schattenCovarianceRemainder D t) hR
        (fun a => (φ a : Lp ℝ 2 (vlasovMeasure f 0))) hphiAmb
      have hlow' : (1 / 2 : ℝ) * tubeMatrixSqSum
            (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t) φ -
            hsNormSq (schattenCovarianceRemainder D t) hR ≤
          tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.covariance t) φ := by
        rw [hOp]
        simpa [tubeMatrixSqSum, hnegJ] using hlow
      have hhalf : (1 / 2 : ℝ) * c * t * Real.log (m : ℝ) ≤
          (1 / 2 : ℝ) * tubeMatrixSqSum
            (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t) φ := by
        linarith [hSneg]
      linarith
  | adjoint =>
      have hOp := tubeOperator_adjoint_eq D t
      have hR := hRadj t ht
      have hRle : hsNorm (schattenAdjointRemainder D t) hR ≤ C * t ^ 2 := by
        have hnonneg : 0 ≤ hsNorm (schattenCovarianceRemainder D t) (hRcov t ht) :=
          hsNorm_nonneg _ _
        have hsum := hRbound t ht
        linarith
      have hSbound := hremSq (schattenAdjointRemainder D t) hR hRle
      have hlow := matrixSqSum_add_hs_lower (-J_t D.Tfam t)
        (schattenAdjointRemainder D t) hR
        (fun a => (φ a : Lp ℝ 2 (vlasovMeasure f 0))) hphiAmb
      have hlow' : (1 / 2 : ℝ) * tubeMatrixSqSum
            (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t) φ -
            hsNormSq (schattenAdjointRemainder D t) hR ≤
          tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.adjoint t) φ := by
        rw [hOp]
        simpa [tubeMatrixSqSum, hnegJ] using hlow
      have hhalf : (1 / 2 : ℝ) * c * t * Real.log (m : ℝ) ≤
          (1 / 2 : ℝ) * tubeMatrixSqSum
            (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t) φ := by
        linarith [hSneg]
      linarith

/-- The three-choice absorption theorem using the open B06 node
`lemma_schatten`; its proof is conditional on the `O(t²)` Hilbert–Schmidt
bounds of `lem:schatten` (which is itself an explicit `sorry` node of the
Gate 2b statement batch). -/
theorem tube_three_choices_lower {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile 2 T f) (D : LinearisedPropagatorData 2 T f)
    [hμ : IsFiniteMeasure (vlasovMeasure f 0)]
    {l : ℕ} (φ : Fin l → centredL2 (vlasovMeasure f 0))
    (hφ : Orthonormal ℝ φ) {m : ℕ} (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (hJ : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) T → tubeStartTime m ≤ t →
      c * t * Real.log (m : ℝ) ≤
        tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t) φ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (choice : TubeOperatorChoice) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) T → tubeStartTime m ≤ t →
      (1 / 2 : ℝ) * c * t * Real.log (m : ℝ) - C' ^ 2 * t ^ 4 ≤
        tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam choice t) φ := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := hμ
  obtain ⟨hTS, hR, hJint, C, hC0, hTSbound, hRbound⟩ :=
    lemma_schatten (α := 2) (T := T) (f := f) (by norm_num) le_rfl hbase D
  exact tube_three_choices_lower_of_hs D φ hφ hm hc hJ
    (fun t ht => (hR t ht).1) (fun t ht => (hR t ht).2) C hC0 hRbound

/-! ## Function-level orthonormalisation and `C_b^j` preservation -/

lemma smoothBoundedLp_linCombFun {μ : Measure Phase} [IsFiniteMeasure μ] {l : ℕ}
    (A : Matrix (Fin l) (Fin l) ℝ) {φ : Fin l → Phase → ℝ}
    (hφ : ∀ b, IsSmoothBounded (φ b)) (a : Fin l) :
    smoothBoundedLp μ (linCombFun A φ a) (linCombFun_isSmoothBounded hφ a) =
      ∑ b : Fin l, A a b • smoothBoundedLp μ (φ b) (hφ b) := by
  apply Lp.ext
  have hleft : (smoothBoundedLp μ (linCombFun A φ a)
      (linCombFun_isSmoothBounded hφ a) : Phase → ℝ) =ᵐ[μ] linCombFun A φ a :=
    (linCombFun_isSmoothBounded hφ a).memLp (μ := μ) |>.coeFn_toLp
  have hsumfun := Lp.coeFn_fun_finsetSum (μ := μ) (p := 2) (E := ℝ)
    (s := Finset.univ) (f := fun b => A a b • smoothBoundedLp μ (φ b) (hφ b))
  have hterm : ∀ b : Fin l, ∀ᵐ z ∂μ,
      (A a b • smoothBoundedLp μ (φ b) (hφ b) : Lp ℝ 2 μ) z =
        A a b * φ b z := by
    intro b
    filter_upwards [Lp.coeFn_smul (A a b) (smoothBoundedLp μ (φ b) (hφ b)),
      (hφ b).memLp (μ := μ) |>.coeFn_toLp] with z hz1 hz2
    rw [hz1]
    simp [smoothBoundedLp, hz2]
  have hsum : ∀ᵐ z ∂μ,
      (∑ b : Fin l, A a b • smoothBoundedLp μ (φ b) (hφ b) : Lp ℝ 2 μ) z =
        ∑ b : Fin l, A a b * φ b z := by
    filter_upwards [hsumfun,
      eventuallyEq_sum (s := Finset.univ) (fun b _ => hterm b)] with z hz htermz
    rw [hz]
    simpa [Finset.sum_apply] using htermz
  filter_upwards [hleft, hsum] with z hz1 hz2
  rw [hz1, hz2]
  rfl

/-- Centring is preserved by finite linear combinations. -/
lemma linCombFun_mean_zero {μ : Measure Phase} [IsProbabilityMeasure μ] {l : ℕ}
    (A : Matrix (Fin l) (Fin l) ℝ) {φ : Fin l → Phase → ℝ}
    (hφ : ∀ b, IsCentredTest μ (φ b)) (a : Fin l) :
    ∫ z : Phase, linCombFun A φ a z ∂μ = 0 := by
  haveI : IsFiniteMeasure μ := ⟨by simp⟩
  have hint : ∀ b : Fin l, Integrable (fun z : Phase => A a b * φ b z) μ := by
    intro b
    exact ((hφ b).smoothBounded.memLp (μ := μ) |>.integrable (by norm_num)).const_mul (A a b)
  unfold linCombFun
  rw [integral_finsetSum _ (fun b _ => hint b)]
  refine Finset.sum_eq_zero ?_
  intro b _
  rw [integral_const_mul, (hφ b).mean_zero, mul_zero]

lemma linCombFun_isCentredTest {μ : Measure Phase} [IsProbabilityMeasure μ] {l : ℕ}
    (A : Matrix (Fin l) (Fin l) ℝ) {φ : Fin l → Phase → ℝ}
    (hφ : ∀ b, IsCentredTest μ (φ b)) (a : Fin l) :
    IsCentredTest μ (linCombFun A φ a) :=
  ⟨linCombFun_isSmoothBounded (fun b => (hφ b).smoothBounded) a,
   linCombFun_mean_zero A hφ a⟩

/-- Function-level orthonormalisation: multiply the finite family by the
inverse square root of its measured Gram matrix (TeX 2350–2354). -/
noncomputable def orthonormaliseTests {μ : Measure Phase} [IsFiniteMeasure μ] {l : ℕ}
    (φ : Fin l → Phase → ℝ) (hφ : ∀ b, IsSmoothBounded (φ b))
    (_hG : (gramMatrixLp (fun b => smoothBoundedLp μ (φ b) (hφ b))).PosDef) :
    Fin l → Phase → ℝ :=
  fun a => linCombFun (invSqrtMatrix (gramMatrixLp (fun b => smoothBoundedLp μ (φ b) (hφ b)))) φ a

lemma orthonormaliseTests_isSmoothBounded {μ : Measure Phase} [IsFiniteMeasure μ] {l : ℕ}
    (φ : Fin l → Phase → ℝ) (hφ : ∀ b, IsSmoothBounded (φ b))
    (hG : (gramMatrixLp (fun b => smoothBoundedLp μ (φ b) (hφ b))).PosDef)
    (a : Fin l) : IsSmoothBounded (orthonormaliseTests φ hφ hG a) :=
  linCombFun_isSmoothBounded hφ a

/-- `C_b^j` preservation under orthonormalisation when the inverse-square-root
matrix has uniformly bounded row `ℓ¹` sums (TeX 2350–2354). -/
lemma orthonormaliseTests_tubeCbNorm_le {μ : Measure Phase} [IsFiniteMeasure μ] {l : ℕ}
    {φ : Fin l → Phase → ℝ} {hφ : ∀ b, IsSmoothBounded (φ b)}
    {hG : (gramMatrixLp (fun b => smoothBoundedLp μ (φ b) (hφ b))).PosDef}
    {j : ℕ} {C K : ℝ} (hC0 : 0 ≤ C)
    (hcb : ∀ b, IsCbBound j (φ b) C)
    (hrow : ∀ a : Fin l,
      ∑ b : Fin l, |(invSqrtMatrix (gramMatrixLp (fun b => smoothBoundedLp μ (φ b) (hφ b)))) a b| ≤ K) :
    ∀ a : Fin l, tubeCbNorm j (orthonormaliseTests φ hφ hG a) ≤ ENNReal.ofReal (K * C) := by
  intro a
  unfold orthonormaliseTests
  refine (tubeCbNorm_linCombFun_le hcb a).trans ?_
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hrow a) hC0)

/-- The function-level orthonormalised family is orthonormal in `L²₀(μ)`. -/
lemma orthonormaliseTests_orthonormal {μ : Measure Phase} [IsProbabilityMeasure μ] {l : ℕ}
    (φ : Fin l → Phase → ℝ) (hφ : ∀ b, IsCentredTest μ (φ b))
    (hG : (gramMatrixLp (fun b => smoothBoundedLp μ (φ b)
      ((hφ b).smoothBounded))).PosDef) :
    Orthonormal ℝ (fun a => centredTestClass μ
      (orthonormaliseTests φ (fun b => (hφ b).smoothBounded) hG a)
      (linCombFun_isCentredTest
        (invSqrtMatrix (gramMatrixLp (fun b => smoothBoundedLp μ (φ b) ((hφ b).smoothBounded))))
        hφ a)) := by
  haveI : IsFiniteMeasure μ := ⟨by simp⟩
  let v : Fin l → Lp ℝ 2 μ := fun b => smoothBoundedLp μ (φ b) ((hφ b).smoothBounded)
  let A := invSqrtMatrix (gramMatrixLp v)
  have hclass : ∀ a : Fin l,
      (smoothBoundedLp μ (orthonormaliseTests φ (fun b => (hφ b).smoothBounded) hG a)
        (orthonormaliseTests_isSmoothBounded φ (fun b => (hφ b).smoothBounded) hG a) :
          Lp ℝ 2 μ) = orthonormaliseLp v hG a := by
    intro a
    unfold orthonormaliseTests orthonormaliseLp
    simpa [v, A] using smoothBoundedLp_linCombFun (μ := μ) A
      (φ := φ) (hφ := fun b => (hφ b).smoothBounded) a
  have horthLp := orthonormaliseLp_orthonormal v hG
  rw [orthonormal_iff_ite] at horthLp ⊢
  intro a c
  rw [← CentredL2.inner_coe μ
    (centredTestClass μ (orthonormaliseTests φ (fun b => (hφ b).smoothBounded) hG a)
      (linCombFun_isCentredTest A hφ a))
    (centredTestClass μ (orthonormaliseTests φ (fun b => (hφ b).smoothBounded) hG c)
      (linCombFun_isCentredTest A hφ c))]
  change ⟪(smoothBoundedLp μ (orthonormaliseTests φ (fun b => (hφ b).smoothBounded) hG a)
      (orthonormaliseTests_isSmoothBounded φ (fun b => (hφ b).smoothBounded) hG a) : Lp ℝ 2 μ),
    (smoothBoundedLp μ (orthonormaliseTests φ (fun b => (hφ b).smoothBounded) hG c)
      (orthonormaliseTests_isSmoothBounded φ (fun b => (hφ b).smoothBounded) hG c) : Lp ℝ 2 μ)⟫_ℝ = _
  rw [hclass a, hclass c]
  exact horthLp a c

/-! ## Positive definiteness of the centred-bump Gram matrix (TeX 2350–2354) -/

/-- Quadratic form of the measured Gram matrix of centred bumps with pairwise
disjoint supports:
`∑_{a,b} x_a x_b ⟨h_a - μ(h_a), h_b - μ(h_b)⟩ = ∑_a x_a² ∫ h_a² dμ - (∑_a x_a μ(h_a))²`. -/
lemma centredBump_gram_quadratic {μ : Measure Phase} [IsProbabilityMeasure μ]
    {l : ℕ} (m : ℕ) (c : Fin l → Phase)
    (hdisj : ∀ a b : Fin l, a ≠ b →
      Disjoint (Function.support (bumpAt m (c a))) (Function.support (bumpAt m (c b))))
    (x : Fin l → ℝ) :
    ∑ a : Fin l, ∑ b : Fin l, x a * x b *
        measuredIntegralInner μ (centredBump μ m (c a)) (centredBump μ m (c b)) =
      (∑ a : Fin l, x a ^ 2 * (∫ z : Phase, (bumpAt m (c a) z) ^ 2 ∂μ)) -
        (∑ a : Fin l, x a * bumpMass μ m (c a)) ^ 2 := by
  have hG : ∀ a b : Fin l,
      measuredIntegralInner μ (centredBump μ m (c a)) (centredBump μ m (c b)) =
        if a = b then
          (∫ z : Phase, (bumpAt m (c a) z) ^ 2 ∂μ) -
            (bumpMass μ m (c a)) ^ 2
        else - bumpMass μ m (c a) * bumpMass μ m (c b) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp [measuredIntegralInner_centredBump_self]
    · simp [hab, measuredIntegralInner_centredBump_disjoint m m (c a) (c b) (hdisj a b hab)]
  have hpoint : ∀ a b : Fin l,
      x a * x b * measuredIntegralInner μ (centredBump μ m (c a)) (centredBump μ m (c b)) =
        (if a = b then x a ^ 2 * (∫ z : Phase, (bumpAt m (c a) z) ^ 2 ∂μ) else 0) -
          (x a * bumpMass μ m (c a)) * (x b * bumpMass μ m (c b)) := by
    intro a b
    rw [hG a b]
    by_cases hab : a = b
    · subst hab
      simp
      ring
    · simp [hab]
      ring
  calc ∑ a : Fin l, ∑ b : Fin l, x a * x b *
        measuredIntegralInner μ (centredBump μ m (c a)) (centredBump μ m (c b))
      = ∑ a : Fin l, ∑ b : Fin l,
          ((if a = b then x a ^ 2 * (∫ z : Phase, (bumpAt m (c a) z) ^ 2 ∂μ) else 0) -
            (x a * bumpMass μ m (c a)) * (x b * bumpMass μ m (c b))) := by
        refine Finset.sum_congr rfl ?_
        intro a _
        refine Finset.sum_congr rfl ?_
        intro b _
        exact hpoint a b
    _ = (∑ a : Fin l, ∑ b : Fin l,
          if a = b then x a ^ 2 * (∫ z : Phase, (bumpAt m (c a) z) ^ 2 ∂μ) else 0) -
        ∑ a : Fin l, ∑ b : Fin l,
          (x a * bumpMass μ m (c a)) * (x b * bumpMass μ m (c b)) := by
        simp_rw [Finset.sum_sub_distrib]
    _ = (∑ a : Fin l, x a ^ 2 * (∫ z : Phase, (bumpAt m (c a) z) ^ 2 ∂μ)) -
        (∑ a : Fin l, x a * bumpMass μ m (c a)) ^ 2 := by
        have hdiag : (∑ a : Fin l, ∑ b : Fin l,
            if a = b then x a ^ 2 * (∫ z : Phase, (bumpAt m (c a) z) ^ 2 ∂μ) else 0) =
            ∑ a : Fin l, x a ^ 2 * (∫ z : Phase, (bumpAt m (c a) z) ^ 2 ∂μ) := by
          refine Finset.sum_congr rfl ?_
          intro a _
          simp
        have hoff : (∑ a : Fin l, ∑ b : Fin l,
            (x a * bumpMass μ m (c a)) * (x b * bumpMass μ m (c b))) =
            (∑ a : Fin l, x a * bumpMass μ m (c a)) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
        rw [hdiag, hoff]

/-- The measured Gram matrix of a disjoint family of centred bumps is positive
definite when the Cauchy–Schwarz mass ratio is strictly less than one (the
"box has mass strictly less than one" condition in TeX 2350–2354). -/
theorem gramMatrixLp_centredBumps_posDef {μ : Measure Phase} [IsProbabilityMeasure μ]
    {l : ℕ} (m : ℕ) (c : Fin l → Phase)
    (hdisj : ∀ a b : Fin l, a ≠ b →
      Disjoint (Function.support (bumpAt m (c a))) (Function.support (bumpAt m (c b))))
    (hdiagpos : ∀ a : Fin l, 0 < ∫ z : Phase, (bumpAt m (c a) z) ^ 2 ∂μ)
    (hsmall : (∑ a : Fin l,
      (bumpMass μ m (c a)) ^ 2 / (∫ z : Phase, (bumpAt m (c a) z) ^ 2 ∂μ)) < 1) :
    (gramMatrixLp (fun a : Fin l => smoothBoundedLp μ (centredBump μ m (c a))
      (centredBump_isSmoothBounded m (c a)))).PosDef := by
  haveI : IsFiniteMeasure μ := ⟨by simp⟩
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · -- symmetry
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    refine Matrix.IsSymm.ext ?_
    intro a b
    simp only [Matrix.transpose_apply, gramMatrixLp]
    rw [real_inner_comm]
  · intro x hx
    -- rewrite the dot product as the quadratic form
    have hquad : star x ⬝ᵥ ((gramMatrixLp (fun a : Fin l => smoothBoundedLp μ
        (centredBump μ m (c a)) (centredBump_isSmoothBounded m (c a)))) *ᵥ x) =
        ∑ a : Fin l, ∑ b : Fin l, x a * x b *
          measuredIntegralInner μ (centredBump μ m (c a)) (centredBump μ m (c b)) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, gramMatrixLp, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro a _
      refine Finset.sum_congr rfl ?_
      intro b _
      rw [smoothBoundedLp_inner]
      ring
    rw [hquad, centredBump_gram_quadratic m c hdisj x]
    set A : Fin l → ℝ := fun a => ∫ z : Phase, (bumpAt m (c a) z) ^ 2 ∂μ
    set Mv : Fin l → ℝ := fun a => bumpMass μ m (c a)
    have hApos : ∀ a, 0 < A a := fun a => hdiagpos a
    have hsumApos : 0 < ∑ a : Fin l, x a ^ 2 * A a := by
      have hex : ∃ a, x a ≠ 0 := by
        by_contra hnone
        push Not at hnone
        apply hx
        ext a
        exact hnone a
      rcases hex with ⟨a, ha⟩
      refine Finset.sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (le_of_lt (hApos i)))
        ⟨a, Finset.mem_univ a, ?_⟩
      exact mul_pos (sq_pos_of_ne_zero ha) (hApos a)
    -- Cauchy-Schwarz with square roots
    let s : Fin l → ℝ := fun a => Real.sqrt (A a)
    have hsne : ∀ a, s a ≠ 0 := by
      intro a
      exact Real.sqrt_ne_zero'.mpr (hApos a)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun a => x a * s a) (g := fun a => Mv a / s a)
    have hprod : ∀ a : Fin l, (x a * s a) * (Mv a / s a) = x a * Mv a := by
      intro a
      field_simp [hsne a]
    have hsq1 : ∀ a : Fin l, (x a * s a) ^ 2 = x a ^ 2 * A a := by
      intro a
      dsimp [s]
      rw [mul_pow, Real.sq_sqrt (le_of_lt (hApos a))]
    have hsq2 : ∀ a : Fin l, (Mv a / s a) ^ 2 = Mv a ^ 2 / A a := by
      intro a
      dsimp [s]
      rw [div_pow, Real.sq_sqrt (le_of_lt (hApos a))]
    have hcs' : (∑ a : Fin l, x a * Mv a) ^ 2 ≤
        (∑ a : Fin l, x a ^ 2 * A a) * (∑ a : Fin l, Mv a ^ 2 / A a) := by
      simpa [hprod, hsq1, hsq2] using hcs
    have hstrict : (∑ a : Fin l, x a * Mv a) ^ 2 <
        ∑ a : Fin l, x a ^ 2 * A a := by
      have h1 : (∑ a : Fin l, x a ^ 2 * A a) * (∑ a : Fin l, Mv a ^ 2 / A a) <
          (∑ a : Fin l, x a ^ 2 * A a) * 1 := by
        exact mul_lt_mul_of_pos_left hsmall hsumApos
      nlinarith
    linarith


/-! ## Positivity of the measured bump integrals under `eq:base` -/

/-- Under `eq:base`, every open phase-space ball has positive `f_0 dz` measure
(positive continuous density against Lebesgue measure). -/
lemma BaseProfile.vlasovMeasure_ball_pos_tube {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : BaseProfile α T f) (z : Phase) (r : ℝ) (hr : 0 < r) :
    0 < vlasovMeasure f 0 (Metric.ball z r) := by
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  have hpos : ∀ z : Phase, 0 < f 0 z := fun z => h.positive 0 h0mem z
  have hcont : Continuous (f 0) := (h.schwartz.contDiff 0 h0mem).continuous
  have hmeas : Measurable (f 0) := hcont.measurable
  have hmeasENN : Measurable (fun z : Phase => ENNReal.ofReal (f 0 z)) :=
    ENNReal.measurable_ofReal.comp hmeas
  have hsupp : Function.support (fun z : Phase => ENNReal.ofReal (f 0 z)) = Set.univ := by
    ext z
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (hpos z))
  rw [vlasovMeasure, withDensity_apply _ (Metric.isOpen_ball.measurableSet)]
  rw [MeasureTheory.setLIntegral_pos_iff hmeasENN]
  rw [hsupp, Set.univ_inter]
  exact Metric.measure_ball_pos volume z hr

/-- The squared bump integral is strictly positive for `m > 0`. -/
lemma integral_bumpAt_sq_pos {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (m : ℕ) (hm : 0 < m) (c : Phase) :
    0 < ∫ z : Phase, (bumpAt m c z) ^ 2 ∂(vlasovMeasure f 0) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := by
    let _ := isProbabilityMeasure_vlasovMeasure_zero hbase
    infer_instance
  have hsb : IsSmoothBounded (fun z : Phase => (bumpAt m c z) ^ 2) := by
    simpa [sq] using (bumpAt_isSmoothBounded m c).mul (bumpAt_isSmoothBounded m c)
  have hint : Integrable (fun z : Phase => (bumpAt m c z) ^ 2) (vlasovMeasure f 0) :=
    hsb.memLp (μ := vlasovMeasure f 0) |>.integrable (by norm_num)
  have hnonneg : ∀ z : Phase, 0 ≤ (bumpAt m c z) ^ 2 := fun z => sq_nonneg _
  rw [integral_pos_iff_support_of_nonneg hnonneg hint]
  have hsupp : Function.support (fun z : Phase => (bumpAt m c z) ^ 2) =
      Metric.ball c (1 / (2 * (m : ℝ))) := by
    rw [← support_bumpAt m hm c]
    ext z
    simp [sq_eq_zero_iff]
  rw [hsupp]
  exact BaseProfile.vlasovMeasure_ball_pos_tube hbase c _ (by positivity)

/-! ## The headline statement `lem:tubes` (TeX 2325–2335) -/

/-- Lemma 13 (`lem:tubes`) of `Coulomb-subcritical-rev1.tex`, TeX 2325–2335.

In the Coulomb setting `α = 2` of TeX 2274–2292 and under the finite-`C²`
path-loss profile assumptions of TeX 2274–2276 (positivity, bounded
Lipschitz field/score, and uniform rapid decay of `f_s` and its first two
phase derivatives; encoded by `PathLossProfile T f`, with `BaseProfile`
only as a special case), for any sufficiently large integer `m` there is an
orthonormal family `(φ_a)_{1 ≤ a ≤ l}` of centred tests (zero `f_0`-mean)
with `l ≲ m^6` and `‖φ_a‖_{C_b^j} ≲_j m^{3+j}` such that for each of the
three operators `D_t = -J_t`, `U_t U_t^* - I`, `U_t^* U_t - I`,
`∑_{a,b} |⟨φ_a, D_t φ_b⟩|² ≥ c t log m` for all `m^{-1/2} ≤ t ≤ t_*`.

The propagator input `D : LinearisedPropagatorData 2 T f` is kept separate
from the profile predicate.  The constants `m0, c, t_*, C6, Cj` are quantified
outside `∀ m`, so they are independent of `m` and of the family; `m0 ≥ 2` and
`m0^{-1/2} ≤ t_*` make the quantified time interval nonempty.  This is an
analytic headline statement; its proof uses the encounter lower bound
`eq:encounter` (TeX 2342–2346) and is left as an explicit `sorry` in Gate 2b
Part 1. -/
theorem lemma_tubes {T : ℝ} {f : ℝ → Phase → ℝ}
    (hprofile : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    ∃ (m0 : ℕ) (c tStar C6 : ℝ) (Cj : ℕ → ℝ),
      2 ≤ m0 ∧ 0 < c ∧ 0 < tStar ∧ tStar ≤ T ∧
      tubeStartTime m0 ≤ tStar ∧ 0 < C6 ∧ (∀ j : ℕ, 0 < Cj j) ∧
      ∀ m : ℕ, m0 ≤ m →
        ∃ (l : ℕ) (φ : Fin l → Phase → ℝ)
          (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
          (l : ℝ) ≤ C6 * (m : ℝ) ^ 6 ∧
          Orthonormal ℝ
            (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) ∧
          (∀ j : ℕ, ∀ a : Fin l,
            tubeCbNorm j (φ a) ≤ ENNReal.ofReal (Cj j * (m : ℝ) ^ (3 + j))) ∧
          ∀ (choice : TubeOperatorChoice) (t : ℝ),
            tubeStartTime m ≤ t → t ≤ tStar →
            c * t * Real.log (m : ℝ) ≤
              tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam choice t)
                (fun a : Fin l =>
                  centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  sorry

/-! ## Assembly of the explicit grid family -/

/-- Equivalence between the phase-space grid index type and `Fin (m^6)`,
using `Fintype.card (PhaseGridIdx m) = m^6`. -/
noncomputable def gridEquiv (m : ℕ) : PhaseGridIdx m ≃ Fin (m ^ 6) :=
  Fintype.equivFinOfCardEq (card_phaseGridIdx m)

/-- The grid centres indexed by `Fin (m^6)`. -/
noncomputable def gridCenterFin (m : ℕ) (a : Fin (m ^ 6)) : Phase :=
  phaseGridCenter m ((gridEquiv m).symm a)

/-- The explicit family of centred grid bumps indexed by `Fin (m^6)`. -/
noncomputable def gridCentredBumps (μ : Measure Phase) (m : ℕ) :
    Fin (m ^ 6) → Phase → ℝ :=
  fun a => centredBump μ m (gridCenterFin m a)

lemma gridCentredBumps_isCentredTest {μ : Measure Phase} [IsProbabilityMeasure μ]
    (m : ℕ) (a : Fin (m ^ 6)) :
    IsCentredTest μ (gridCentredBumps μ m a) :=
  centredBump_isCentredTest m (gridCenterFin m a)

lemma gridCentredBumps_disjoint (m : ℕ) (hm : 0 < m) {a b : Fin (m ^ 6)} (hab : a ≠ b) :
    Disjoint (Function.support (bumpAt m (gridCenterFin m a)))
      (Function.support (bumpAt m (gridCenterFin m b))) := by
  have hne : (gridEquiv m).symm a ≠ (gridEquiv m).symm b := by
    intro h
    exact hab ((gridEquiv m).symm.injective h)
  exact support_bumpAt_grid_disjoint m hm hne

lemma gridCentredBumps_tubeCbNorm_le {μ : Measure Phase} [IsFiniteMeasure μ]
    (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ a : Fin (m ^ 6),
      tubeCbNorm j (gridCentredBumps μ m a) ≤ ENNReal.ofReal (C * (m : ℝ) ^ (3 + j)) := by
  rcases centredBump_tubeCbNorm_le_uniform (μ := μ) j with ⟨C, hC0, hC⟩
  exact ⟨C, hC0, fun m hm a => hC m hm (gridCenterFin m a)⟩

/-- The Gram matrix of the explicit grid family is positive definite whenever
the mass-ratio condition (the "box mass < 1" condition) holds. -/
theorem gridCentredBumps_gram_posDef {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) [IsFiniteMeasure (vlasovMeasure f 0)]
    (m : ℕ) (hm : 0 < m)
    (hsmall : (∑ a : Fin (m ^ 6),
      (bumpMass (vlasovMeasure f 0) m (gridCenterFin m a)) ^ 2 /
        (∫ z : Phase, (bumpAt m (gridCenterFin m a) z) ^ 2 ∂(vlasovMeasure f 0))) < 1) :
    (gramMatrixLp (fun a : Fin (m ^ 6) =>
      smoothBoundedLp (vlasovMeasure f 0) (centredBump (vlasovMeasure f 0) m (gridCenterFin m a))
        (centredBump_isSmoothBounded m (gridCenterFin m a)))).PosDef := by
  letI : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hbase
  refine gramMatrixLp_centredBumps_posDef (μ := vlasovMeasure f 0) m (gridCenterFin m)
    ?_ ?_ hsmall
  · intro a b hab
    exact gridCentredBumps_disjoint m hm hab
  · intro a
    exact integral_bumpAt_sq_pos hbase m hm (gridCenterFin m a)



/-- Explicit grid family support theorem: for every `m ≥ 1` there is a family
indexed by `Fin (m^6)` of smooth centred tests with uniform `C_b^j` bounds
`O_j(m^{3+j})`, pairwise disjoint bump supports, and the measured inner
product/centring identities against `μ` (TeX 2337–2352). -/
theorem exists_gridCentredBumps {μ : Measure Phase} [IsProbabilityMeasure μ] :
    ∃ Cj : ℕ → ℝ, (∀ j : ℕ, 0 ≤ Cj j) ∧
      ∀ (m : ℕ), 1 ≤ m →
      ∃ (φ : Fin (m ^ 6) → Phase → ℝ) (hφ : ∀ a : Fin (m ^ 6), IsCentredTest μ (φ a)),
        (∀ j : ℕ, ∀ a : Fin (m ^ 6),
          tubeCbNorm j (φ a) ≤ ENNReal.ofReal (Cj j * (m : ℝ) ^ (3 + j))) ∧
        (∀ a : Fin (m ^ 6), ∫ z : Phase, φ a z ∂μ = 0) ∧
        (∀ a b : Fin (m ^ 6), a ≠ b →
          Disjoint (Function.support (bumpAt m (gridCenterFin m a)))
            (Function.support (bumpAt m (gridCenterFin m b)))) ∧
        (∀ a : Fin (m ^ 6),
          measuredIntegralInner μ (φ a) (φ a) =
            (∫ z : Phase, (bumpAt m (gridCenterFin m a) z) ^ 2 ∂μ) -
              (bumpMass μ m (gridCenterFin m a)) ^ 2) ∧
        (∀ a b : Fin (m ^ 6), a ≠ b →
          measuredIntegralInner μ (φ a) (φ b) =
            - bumpMass μ m (gridCenterFin m a) * bumpMass μ m (gridCenterFin m b)) := by
  classical
  choose C hC0 hC using fun j : ℕ => centredBump_tubeCbNorm_le_uniform (μ := μ) j
  refine ⟨C, hC0, fun m hm => ?_⟩
  have hm0 : 0 < m := by omega
  refine ⟨gridCentredBumps μ m, fun a => gridCentredBumps_isCentredTest m a, ?_, ?_, ?_, ?_, ?_⟩
  · intro j a
    exact hC j m hm (gridCenterFin m a)
  · intro a
    exact (gridCentredBumps_isCentredTest (μ := μ) m a).mean_zero
  · intro a b hab
    exact gridCentredBumps_disjoint m hm0 hab
  · intro a
    exact measuredIntegralInner_centredBump_self m (gridCenterFin m a)
  · intro a b hab
    exact measuredIntegralInner_centredBump_disjoint m m
      (gridCenterFin m a) (gridCenterFin m b)
      (gridCentredBumps_disjoint m hm0 hab)


/-- Degenerate-time check: at `t = 0` all three operators of `lem:tubes`
vanish (`J_0 = 0`, `U_0 = I`), so the matrix-entry sum is zero. -/
lemma tubeOperator_zero_time {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile 2 T f) (D : LinearisedPropagatorData 2 T f)
    [hμ : IsFiniteMeasure (vlasovMeasure f 0)]
    (choice : TubeOperatorChoice) :
    tubeOperator D.Tfam D.Ufam choice 0 = 0 := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := hμ
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  have hU0 : D.Ufam 0 0 = 1 := D.propagator.identity 0 h0
  cases choice with
  | negJ => simp [tubeOperator, J_t_zero]
  | covariance =>
      ext x
      simp [tubeOperator, Sigma_t, U_t, hU0, ContinuousLinearMap.adjoint_one]
  | adjoint =>
      ext x
      simp [tubeOperator, A_t, U_t, hU0, ContinuousLinearMap.adjoint_one]

lemma tubeMatrixSqSum_zero_time {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile 2 T f) (D : LinearisedPropagatorData 2 T f)
    [hμ : IsFiniteMeasure (vlasovMeasure f 0)]
    {l : ℕ} (φ : Fin l → centredL2 (vlasovMeasure f 0))
    (choice : TubeOperatorChoice) :
    tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam choice 0) φ = 0 := by
  rw [tubeOperator_zero_time hbase D choice]
  simp [tubeMatrixSqSum, matrixSqSum]


/-! ## Support for the finite-`C²` path-loss profile predicate -/

/-- Under `PathLossProfile`, the initial measure `f_0 dz` is a probability
measure. -/
lemma PathLossProfile.isProbabilityMeasure_vlasovMeasure_zero {T : ℝ}
    {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) :
    IsProbabilityMeasure (vlasovMeasure f 0) := by
  constructor
  rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  have hint : Integrable (f 0) (volume : Measure Phase) := h.classical.integrable 0 h0
  have hnn : 0 ≤ᵐ[volume] f 0 := by
    filter_upwards with z
    exact le_of_lt (h.positive 0 h0 z)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, h.initial_mass_one]
  simp

/-- Under `PathLossProfile`, every open phase-space ball has positive
`f_0 dz` measure (only `C²` continuity of `f_0` and positivity are needed). -/
lemma PathLossProfile.vlasovMeasure_ball_pos_tube {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) (z : Phase) (r : ℝ) (hr : 0 < r) :
    0 < vlasovMeasure f 0 (Metric.ball z r) := by
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  have hpos : ∀ z : Phase, 0 < f 0 z := fun z => h.positive 0 h0mem z
  have hcont : Continuous (f 0) := (h.contDiff_two 0 h0mem).continuous
  have hmeas : Measurable (f 0) := hcont.measurable
  have hmeasENN : Measurable (fun z : Phase => ENNReal.ofReal (f 0 z)) :=
    ENNReal.measurable_ofReal.comp hmeas
  have hsupp : Function.support (fun z : Phase => ENNReal.ofReal (f 0 z)) = Set.univ := by
    ext z
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (hpos z))
  rw [vlasovMeasure, withDensity_apply _ (Metric.isOpen_ball.measurableSet)]
  rw [MeasureTheory.setLIntegral_pos_iff hmeasENN]
  rw [hsupp, Set.univ_inter]
  exact Metric.measure_ball_pos volume z hr

/-- The squared bump integral is strictly positive under the finite-`C²`
profile predicate. -/
lemma PathLossProfile.integral_bumpAt_sq_pos {T : ℝ} {f : ℝ → Phase → ℝ}
    (hprofile : PathLossProfile T f) (m : ℕ) (hm : 0 < m) (c : Phase) :
    0 < ∫ z : Phase, (bumpAt m c z) ^ 2 ∂(vlasovMeasure f 0) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := by
    let _ := hprofile.isProbabilityMeasure_vlasovMeasure_zero
    infer_instance
  have hsb : IsSmoothBounded (fun z : Phase => (bumpAt m c z) ^ 2) := by
    simpa [sq] using (bumpAt_isSmoothBounded m c).mul (bumpAt_isSmoothBounded m c)
  have hint : Integrable (fun z : Phase => (bumpAt m c z) ^ 2) (vlasovMeasure f 0) :=
    hsb.memLp (μ := vlasovMeasure f 0) |>.integrable (by norm_num)
  have hnonneg : ∀ z : Phase, 0 ≤ (bumpAt m c z) ^ 2 := fun z => sq_nonneg _
  rw [integral_pos_iff_support_of_nonneg hnonneg hint]
  have hsupp : Function.support (fun z : Phase => (bumpAt m c z) ^ 2) =
      Metric.ball c (1 / (2 * (m : ℝ))) := by
    rw [← support_bumpAt m hm c]
    ext z
    simp [sq_eq_zero_iff]
  rw [hsupp]
  exact PathLossProfile.vlasovMeasure_ball_pos_tube hprofile c _ (by positivity)


/-- Grid Gram positive definiteness under the finite-`C²` path-loss profile
predicate (the small-box condition is exposed exactly as in the `BaseProfile`
special case). -/
theorem PathLossProfile.gridCentredBumps_gram_posDef {T : ℝ} {f : ℝ → Phase → ℝ}
    (hprofile : PathLossProfile T f) [IsFiniteMeasure (vlasovMeasure f 0)]
    (m : ℕ) (hm : 0 < m)
    (hsmall : (∑ a : Fin (m ^ 6),
      (bumpMass (vlasovMeasure f 0) m (gridCenterFin m a)) ^ 2 /
        (∫ z : Phase, (bumpAt m (gridCenterFin m a) z) ^ 2 ∂(vlasovMeasure f 0))) < 1) :
    (gramMatrixLp (fun a : Fin (m ^ 6) =>
      smoothBoundedLp (vlasovMeasure f 0) (centredBump (vlasovMeasure f 0) m (gridCenterFin m a))
        (centredBump_isSmoothBounded m (gridCenterFin m a)))).PosDef := by
  letI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    hprofile.isProbabilityMeasure_vlasovMeasure_zero
  refine gramMatrixLp_centredBumps_posDef (μ := vlasovMeasure f 0) m (gridCenterFin m)
    ?_ ?_ hsmall
  · intro a b hab
    exact gridCentredBumps_disjoint m hm hab
  · intro a
    exact PathLossProfile.integral_bumpAt_sq_pos hprofile m hm (gridCenterFin m a)

end RieszChaos
