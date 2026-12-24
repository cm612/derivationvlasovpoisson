module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Independent Brownian motions on one probability space

Self-contained construction of standard Brownian motion with continuous paths
on `C(ℝ≥0, ℝ)`, and of an independent pair `(B, B̃)` on the product path space
`C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)`.

The continuous modification is adapted from the proven modules
`VPFPChaos/Infra/Wiener/{Kolmogorov,Gauss,Interp,Limit,Modification}.lean`
of the sibling package `vpfp-no-cutoff` (same Lean/Mathlib version), which use
Mathlib's Kolmogorov extension theorem for
`BrownianReal.projectiveFamily` and a dyadic Borel–Cantelli interpolation
argument.  Only Mathlib is imported here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace RieszChaos.ProofsB.Wiener

/-! ## Adapted from `VPFPChaos/Infra/Wiener/Kolmogorov.lean` -/



open MeasureTheory ProbabilityTheory

open scoped NNReal
open ProbabilityTheory

/-- There is a probability measure on `ℝ≥0 → ℝ` whose coordinate process is pre-Brownian. -/
theorem exists_prebrownian : ∃ P : Measure (ℝ≥0 → ℝ), IsProbabilityMeasure P ∧
    IsPreBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) P := by
  have hP := BrownianReal.isProjectiveMeasureFamily_projectiveFamily
  refine ⟨projectiveLimit BrownianReal.projectiveFamily hP, inferInstance, ?_⟩
  refine ⟨fun I => ⟨?_, ?_⟩⟩
  · exact (Finset.measurable_restrict I).aemeasurable
  · exact isProjectiveLimit_projectiveLimit hP I

/-! ## Adapted from `VPFPChaos/Infra/Wiener/Gauss.lean` -/



open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- The fourth moment of the standard Gaussian law (a finite constant). -/
noncomputable def gaussFourth : ℝ := ∫ z, z ^ 4 ∂(gaussianReal 0 1)

/-- The centred Gaussian law of variance `v` is a rescaled standard Gaussian. -/
lemma gaussianReal_zero_eq_map (v : ℝ≥0) :
    gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ => Real.sqrt v * z) := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · apply NNReal.eq
    simp

/-- Integrability of the fourth power under a centred Gaussian law. -/
lemma integrable_pow_four_gaussianReal (v : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
  have h1 : MemLp id ((4 : ℕ) : ℝ≥0∞) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' _ (by simp)
  have h2 : Integrable (fun x : ℝ => ‖x‖ ^ 4) (gaussianReal 0 1) :=
    h1.integrable_norm_pow' (p := 4)
  have h3 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
    refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs]
    exact Even.pow_abs (by decide) x
  rw [gaussianReal_zero_eq_map v]
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  have h4 : (fun x : ℝ => (Real.sqrt v * x) ^ 4) = fun x => Real.sqrt v ^ 4 * x ^ 4 := by
    funext x; ring
  change Integrable ((fun x : ℝ => x ^ 4) ∘ (fun z : ℝ => Real.sqrt v * z)) (gaussianReal 0 1)
  simp only [Function.comp_def]
  rw [h4]
  exact h3.const_mul _

/-- The fourth moment of `gaussianReal 0 v` is `v^2 * gaussFourth`. -/
lemma integral_pow_four_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂(gaussianReal 0 v) = (v : ℝ) ^ 2 * gaussFourth := by
  rw [gaussianReal_zero_eq_map v, integral_map (by fun_prop) (by fun_prop)]
  have h4 : Real.sqrt v ^ 4 = (v : ℝ) ^ 2 := by
    calc Real.sqrt v ^ 4 = (Real.sqrt v ^ 2) ^ 2 := by ring
      _ = (v : ℝ) ^ 2 := by rw [Real.sq_sqrt (NNReal.coe_nonneg v)]
  simp only [mul_pow]
  rw [integral_const_mul, h4, gaussFourth]

/-- Tail bound for a centred Gaussian variable: `P(c ≤ |X|) ≤ gaussFourth v^2 / c^4`. -/
lemma measureReal_abs_ge_le_gaussian {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P)
    {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ |X ω|} ≤ (v : ℝ) ^ 2 * gaussFourth / c ^ 4 := by
  have hint : Integrable (fun ω => X ω ^ 4) P := by
    exact hX.integrable_comp (integrable_pow_four_gaussianReal v)
  have hI : ∫ ω, X ω ^ 4 ∂P = (v : ℝ) ^ 2 * gaussFourth := by
    rw [← integral_pow_four_gaussianReal v]
    exact hX.integral_comp (f := fun x : ℝ => x ^ 4) (by fun_prop)
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => X ω ^ 4)
    (Filter.Eventually.of_forall fun ω => by positivity) hint (c ^ 4)
  have hsub : P.real {ω | c ≤ |X ω|} ≤ P.real {ω | c ^ 4 ≤ X ω ^ 4} := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    have hω' : c ≤ |X ω| := hω
    show c ^ 4 ≤ X ω ^ 4
    have h4 : X ω ^ 4 = |X ω| ^ 4 := (Even.pow_abs (by decide) (X ω)).symm
    rw [h4]
    exact pow_le_pow_left₀ hc.le hω' 4
  rw [hI] at hmk
  have hpos : (0 : ℝ) < c ^ 4 := by positivity
  have key : c ^ 4 * P.real {ω | c ≤ |X ω|} ≤ (v : ℝ) ^ 2 * gaussFourth := by
    calc c ^ 4 * P.real {ω | c ≤ |X ω|} ≤ c ^ 4 * P.real {ω | c ^ 4 ≤ X ω ^ 4} :=
          mul_le_mul_of_nonneg_left hsub hpos.le
      _ ≤ (v : ℝ) ^ 2 * gaussFourth := hmk
  rw [le_div_iff₀ hpos, mul_comm]
  exact key

/-- Borel-Cantelli: if the event probabilities are summable then almost surely the events
eventually fail. -/
lemma ae_eventually_notMem_of_summable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (A : ℕ → Set Ω) (b : ℕ → ℝ) (hb : Summable b) (hb0 : ∀ n, 0 ≤ b n)
    (hA : ∀ n, P (A n) ≤ ENNReal.ofReal (b n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n := by
  apply ae_eventually_notMem
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' i, b i)) ENNReal.ofReal_ne_top
  calc ∑' i, P (A i) ≤ ∑' i, ENNReal.ofReal (b i) := tsum_le_tsum hA
    _ = ENNReal.ofReal (∑' i, b i) := (ENNReal.ofReal_tsum_of_nonneg hb0 hb).symm

/-! ## Adapted from `VPFPChaos/Infra/Wiener/Interp.lean` -/



open Set

/-- Piecewise linear interpolant of the node values `v j` at the integers. -/
noncomputable def piLin (v : ℤ → ℝ) (x : ℝ) : ℝ :=
  v ⌊x⌋ + (x - ⌊x⌋) * (v (⌊x⌋ + 1) - v ⌊x⌋)

/-- The interpolant takes the node values at integers. -/
lemma piLin_int (v : ℤ → ℝ) (j : ℤ) : piLin v j = v j := by
  simp [piLin]

/-- On a closed cell `[j, j+1]` the interpolant is affine. -/
lemma piLin_eq_affine (v : ℤ → ℝ) {j : ℤ} {x : ℝ} (h1 : (j : ℝ) ≤ x) (h2 : x ≤ j + 1) :
    piLin v x = v j + (x - j) * (v (j + 1) - v j) := by
  rcases h2.lt_or_eq with h2 | h2
  · have hf : ⌊x⌋ = j := Int.floor_eq_iff.mpr ⟨h1, h2⟩
    simp [piLin, hf]
  · have hf : ⌊x⌋ = j + 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    unfold piLin
    rw [hf, h2]
    push_cast
    ring

/-- The interpolant is continuous on each cell. -/
lemma continuousOn_piLin_cell (v : ℤ → ℝ) (j : ℤ) :
    ContinuousOn (piLin v) (Icc (j : ℝ) (j + 1)) := by
  have hc : Continuous (fun x : ℝ => v j + (x - j) * (v (j + 1) - v j)) := by fun_prop
  refine hc.continuousOn.congr ?_
  intro x hx
  exact piLin_eq_affine v hx.1 hx.2

/-- The piecewise linear interpolant is continuous. -/
lemma continuous_piLin (v : ℤ → ℝ) : Continuous (piLin v) := by
  rw [continuous_iff_continuousAt]
  intro x
  have h1 : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
  have h2 : x < ((⌊x⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one x
  have hc0 := continuousOn_piLin_cell v (⌊x⌋ - 1)
  have hc1 := continuousOn_piLin_cell v ⌊x⌋
  have hU := ContinuousOn.union_of_isClosed hc0 hc1 isClosed_Icc isClosed_Icc
  have hmid : ((⌊x⌋ - 1 : ℤ) : ℝ) + 1 = (⌊x⌋ : ℝ) := by push_cast; ring
  have hle1 : ((⌊x⌋ - 1 : ℤ) : ℝ) + 1 ≤ (⌊x⌋ : ℝ) + 1 := by push_cast; linarith
  rw [hmid] at hU
  have hle2 : ((⌊x⌋ - 1 : ℤ) : ℝ) ≤ (⌊x⌋ : ℝ) := by push_cast; linarith
  rw [Icc_union_Icc_eq_Icc hle2 (by linarith)] at hU
  apply ContinuousOn.continuousAt hU
  apply Icc_mem_nhds
  · push_cast; linarith
  · linarith

/-- For reals: `|s (a - b)| ≤ |a| + |b|` when `0 ≤ s ≤ 1`. -/
lemma abs_mul_sub_le (a b s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |s * (a - b)| ≤ |a| + |b| := by
  rw [abs_mul, abs_of_nonneg h0]
  have h2 : |a - b| ≤ |a| + |b| := abs_sub a b
  have h3 : s * |a - b| ≤ 1 * |a - b| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  linarith

/-- Level comparison. Let `w` be the nodes of a grid of mesh `h/2`, and let `x` lie in the cell
`[j, j+1]`, with `s = x - j`. The interpolant of `w` at `2x` differs from the linear
interpolation between `w (2j)` and `w (2j+2)` by at most the two finer increments
`|w (2j+1) - w (2j)|` and `|w (2j+2) - w (2j+1)|`. -/
lemma abs_piLin_double_sub_le (w : ℤ → ℝ) (x : ℝ) :
    |piLin w (2 * x) - (w (2 * ⌊x⌋) + (x - ⌊x⌋) * (w (2 * ⌊x⌋ + 2) - w (2 * ⌊x⌋)))| ≤
      |w (2 * ⌊x⌋ + 1) - w (2 * ⌊x⌋)| + |w (2 * ⌊x⌋ + 2) - w (2 * ⌊x⌋ + 1)| := by
  have hx1 : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
  have hx2 : x < ((⌊x⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one x
  have hs0 : 0 ≤ x - ⌊x⌋ := by linarith
  have hs1 : x - ⌊x⌋ < 1 := by linarith
  rcases lt_or_ge (x - ⌊x⌋) (1 / 2) with hs | hs
  · -- here `⌊2x⌋ = 2⌊x⌋`
    have hf : ⌊2 * x⌋ = 2 * ⌊x⌋ := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hval : piLin w (2 * x) =
        w (2 * ⌊x⌋) + (2 * (x - ⌊x⌋)) * (w (2 * ⌊x⌋ + 1) - w (2 * ⌊x⌋)) := by
      unfold piLin
      rw [hf]
      push_cast
      ring
    rw [hval]
    have key : w (2 * ⌊x⌋) + (2 * (x - ⌊x⌋)) * (w (2 * ⌊x⌋ + 1) - w (2 * ⌊x⌋)) -
        (w (2 * ⌊x⌋) + (x - ⌊x⌋) * (w (2 * ⌊x⌋ + 2) - w (2 * ⌊x⌋))) =
        (x - ⌊x⌋) * ((w (2 * ⌊x⌋ + 1) - w (2 * ⌊x⌋)) - (w (2 * ⌊x⌋ + 2) - w (2 * ⌊x⌋ + 1))) := by
      ring
    rw [key]
    exact abs_mul_sub_le _ _ _ hs0 hs1.le
  · -- here `⌊2x⌋ = 2⌊x⌋ + 1`
    have hf : ⌊2 * x⌋ = 2 * ⌊x⌋ + 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have h2 : (2 * ⌊x⌋ + 1 + 1 : ℤ) = 2 * ⌊x⌋ + 2 := by ring
    have hval : piLin w (2 * x) =
        w (2 * ⌊x⌋ + 1) + (2 * (x - ⌊x⌋) - 1) * (w (2 * ⌊x⌋ + 2) - w (2 * ⌊x⌋ + 1)) := by
      unfold piLin
      rw [hf, h2]
      push_cast
      ring
    rw [hval]
    have key : w (2 * ⌊x⌋ + 1) + (2 * (x - ⌊x⌋) - 1) * (w (2 * ⌊x⌋ + 2) - w (2 * ⌊x⌋ + 1)) -
        (w (2 * ⌊x⌋) + (x - ⌊x⌋) * (w (2 * ⌊x⌋ + 2) - w (2 * ⌊x⌋))) =
        (1 - (x - ⌊x⌋)) * ((w (2 * ⌊x⌋ + 1) - w (2 * ⌊x⌋)) - (w (2 * ⌊x⌋ + 2) - w (2 * ⌊x⌋ + 1))) := by
      ring
    rw [key]
    exact abs_mul_sub_le _ _ _ (by linarith) (by linarith)

/-! ## Adapted from `VPFPChaos/Infra/Wiener/Limit.lean` -/



open Filter Topology Set

/-- Values of `G` on the grid of mesh `2^(-n)`. -/
noncomputable def gridVal (G : ℝ → ℝ) (n : ℕ) (j : ℤ) : ℝ := G ((j : ℝ) / 2 ^ n)

/-- The dyadic increment of `G` at level `n` and index `i`. -/
noncomputable def inc (G : ℝ → ℝ) (n : ℕ) (i : ℤ) : ℝ := gridVal G n (i + 1) - gridVal G n i

/-- The piecewise linear interpolant of `G` on the level-`n` dyadic grid. -/
noncomputable def approx (G : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ := piLin (gridVal G n) (t * 2 ^ n)

/-- The bound on the dyadic increments at level `n`. -/
noncomputable def cR (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2

/-- Dyadic increments of `G` are eventually of size `cR n`, on every bounded range. -/
def GoodPath (G : ℝ → ℝ) : Prop :=
  ∀ m : ℕ, ∀ᶠ n in atTop, ∀ i : ℤ, 0 ≤ i → (i : ℝ) < (m : ℝ) * 2 ^ n → |inc G n i| ≤ cR n

lemma gridVal_double (G : ℝ → ℝ) (n : ℕ) (j : ℤ) :
    gridVal G (n + 1) (2 * j) = gridVal G n j := by
  unfold gridVal
  congr 1
  push_cast
  rw [pow_succ]
  field_simp

lemma approx_cont (G : ℝ → ℝ) (n : ℕ) : Continuous (approx G n) := by
  unfold approx
  exact (continuous_piLin _).comp (continuous_id.mul continuous_const)

/-- Level comparison for the approximants: between levels `n` and `n+1` the interpolants differ,
on `[0, ∞)`, by at most the two finer increments of the cell. -/
lemma approx_diff_le (G : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    |approx G (n + 1) t - approx G n t| ≤
      |inc G (n + 1) (2 * ⌊t * 2 ^ n⌋)| + |inc G (n + 1) (2 * ⌊t * 2 ^ n⌋ + 1)| := by
  have hA := abs_piLin_double_sub_le (gridVal G (n + 1)) (t * 2 ^ n)
  have e1 : approx G (n + 1) t = piLin (gridVal G (n + 1)) (2 * (t * 2 ^ n)) := by
    unfold approx
    congr 1
    rw [pow_succ]
    ring
  have e2 : approx G n t = gridVal G n ⌊t * 2 ^ n⌋ +
      (t * 2 ^ n - ⌊t * 2 ^ n⌋) * (gridVal G n (⌊t * 2 ^ n⌋ + 1) - gridVal G n ⌊t * 2 ^ n⌋) := rfl
  have hw0 : gridVal G (n + 1) (2 * ⌊t * 2 ^ n⌋) = gridVal G n ⌊t * 2 ^ n⌋ :=
    gridVal_double G n _
  have f2 : gridVal G (n + 1) (2 * ⌊t * 2 ^ n⌋ + 2) = gridVal G n (⌊t * 2 ^ n⌋ + 1) := by
    rw [show 2 * ⌊t * 2 ^ n⌋ + 2 = 2 * (⌊t * 2 ^ n⌋ + 1) by ring, gridVal_double]
  have hdiff : approx G (n + 1) t - approx G n t =
      piLin (gridVal G (n + 1)) (2 * (t * 2 ^ n)) - (gridVal G n ⌊t * 2 ^ n⌋ +
        (t * 2 ^ n - ⌊t * 2 ^ n⌋) * (gridVal G n (⌊t * 2 ^ n⌋ + 1) - gridVal G n ⌊t * 2 ^ n⌋)) := by
    rw [e1, e2]
  have hi0 : inc G (n + 1) (2 * ⌊t * 2 ^ n⌋) =
      gridVal G (n + 1) (2 * ⌊t * 2 ^ n⌋ + 1) - gridVal G (n + 1) (2 * ⌊t * 2 ^ n⌋) := rfl
  have hi1 : inc G (n + 1) (2 * ⌊t * 2 ^ n⌋ + 1) =
      gridVal G (n + 1) (2 * ⌊t * 2 ^ n⌋ + 2) - gridVal G (n + 1) (2 * ⌊t * 2 ^ n⌋ + 1) := by
    unfold inc
    rw [show 2 * ⌊t * 2 ^ n⌋ + 1 + 1 = 2 * ⌊t * 2 ^ n⌋ + 2 by ring]
  rw [hdiff, hi0, hi1, ← hw0, ← f2]
  exact hA

/-- The uniform step bound on `[0, m]`, from `GoodPath`. -/
lemma approx_step_bound (G : ℝ → ℝ) (hG : GoodPath G) (m : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) m, |approx G (n + 1) t - approx G n t| ≤ 2 * cR (n + 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hG (m + 1))
  refine ⟨N, fun n hn t ht => ?_⟩
  have h := hN (n + 1) (by omega)
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hp1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hx0 : 0 ≤ t * 2 ^ n := mul_nonneg ht.1 hp.le
  have hxm : t * 2 ^ n ≤ (m : ℝ) * 2 ^ n := mul_le_mul_of_nonneg_right ht.2 hp.le
  have hj0 : 0 ≤ ⌊t * 2 ^ n⌋ := Int.floor_nonneg.mpr hx0
  have hjx : ((⌊t * 2 ^ n⌋ : ℤ) : ℝ) ≤ t * 2 ^ n := Int.floor_le _
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have h1 := h (2 * ⌊t * 2 ^ n⌋) (by omega) (by
    rw [hcast, pow_succ]; push_cast; nlinarith)
  have h2 := h (2 * ⌊t * 2 ^ n⌋ + 1) (by omega) (by
    rw [hcast, pow_succ]; push_cast; nlinarith)
  have := approx_diff_le G n t
  linarith

/-- Summability of the step bounds `2 cR (n+1)`. -/
lemma summable_cR_succ : Summable (fun n : ℕ => 2 * cR (n + 1)) := by
  have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr one_lt_two
  have h2 := (summable_nat_add_iff 2).mpr h1
  have h3 : (fun n : ℕ => 2 * cR (n + 1)) = fun n : ℕ => 2 * (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := by
    funext n
    unfold cR
    push_cast
    ring_nf
  rw [h3]
  exact h2.mul_left 2

/-- Tail sums of the step bounds control the distance of the approximants. -/
lemma dist_approx_tail_le (G : ℝ → ℝ) (_hG : GoodPath G) (m : ℕ) (N : ℕ)
    (hN : ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) m, |approx G (n + 1) t - approx G n t| ≤ 2 * cR (n + 1))
    (M : ℕ) (hM : N ≤ M) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) m) (n : ℕ) (hn : M ≤ n) :
    |approx G n t - approx G M t| ≤
      ∑' i : ℕ, 2 * cR (i + M + 1) := by
  have hsum : Summable (fun i : ℕ => 2 * cR (i + M + 1)) := by
    have := (summable_nat_add_iff M).mpr summable_cR_succ
    simpa [add_assoc] using this
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have key : ∀ k : ℕ, |approx G (M + k) t - approx G M t| ≤
      ∑ i ∈ Finset.range k, 2 * cR (i + M + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hN (M + k) (by omega) t ht
      rw [Finset.sum_range_succ]
      have e : M + (k + 1) = M + k + 1 := by ring
      rw [e]
      have htri : |approx G (M + k + 1) t - approx G M t| ≤
          |approx G (M + k + 1) t - approx G (M + k) t| + |approx G (M + k) t - approx G M t| := by
        have := abs_add_le (approx G (M + k + 1) t - approx G (M + k) t)
          (approx G (M + k) t - approx G M t)
        simpa using this
      have hs' : 2 * cR (M + k + 1) = 2 * cR (k + M + 1) := by ring_nf
      rw [hs'] at hs
      linarith
  have hk := key k
  have hle : ∑ i ∈ Finset.range k, 2 * cR (i + M + 1) ≤ ∑' i : ℕ, 2 * cR (i + M + 1) :=
    hsum.sum_le_tsum _ (fun i _ => by
      unfold cR
      positivity)
  linarith

/-- The approximants form a uniformly Cauchy family on `[0, m]`. -/
lemma uniformCauchySeqOn_approx (G : ℝ → ℝ) (hG : GoodPath G) (m : ℕ) :
    UniformCauchySeqOn (fun (n : ℕ) (t : ℝ) => approx G n t) atTop (Icc (0 : ℝ) m) := by
  obtain ⟨N, hN⟩ := approx_step_bound G hG m
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hT : Tendsto (fun M : ℕ => ∑' i : ℕ, 2 * cR (i + M + 1)) atTop (𝓝 0) := by
    have := tendsto_sum_nat_add (fun i : ℕ => 2 * cR (i + 1))
    simpa [add_assoc] using this
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp ((tendsto_order.1 hT).2 (ε / 2) (half_pos hε))
  refine ⟨max N M1, fun a ha b hb t ht => ?_⟩
  have hNa : N ≤ max N M1 := le_max_left _ _
  have hM1' : ∑' i : ℕ, 2 * cR (i + max N M1 + 1) < ε / 2 := hM1 _ (le_max_right _ _)
  have d1 := dist_approx_tail_le G hG m N hN (max N M1) hNa t ht a (by omega)
  have d2 := dist_approx_tail_le G hG m N hN (max N M1) hNa t ht b (by omega)
  rw [Real.dist_eq]
  have : approx G a t - approx G b t = (approx G a t - approx G (max N M1) t) -
      (approx G b t - approx G (max N M1) t) := by ring
  rw [this]
  have := abs_sub (approx G a t - approx G (max N M1) t) (approx G b t - approx G (max N M1) t)
  rw [abs_sub_comm (approx G b t) (approx G (max N M1) t)] at *
  linarith

/-- The limit of the approximants at `t`, defined as `limUnder`. -/
noncomputable def Yb (G : ℝ → ℝ) (t : ℝ) : ℝ := limUnder atTop (fun n => approx G n t)

lemma tendsto_approx_Yb (G : ℝ → ℝ) (hG : GoodPath G) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => approx G n t) atTop (𝓝 (Yb G t)) := by
  have hc : CauchySeq (fun n => approx G n t) :=
    (uniformCauchySeqOn_approx G hG ⌈t⌉₊).cauchySeq
      (show t ∈ Icc (0 : ℝ) ⌈t⌉₊ from ⟨ht, Nat.le_ceil t⟩)
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

/-- `Yb G` is continuous on every bounded interval `[0, m]`. -/
lemma continuousOn_Yb (G : ℝ → ℝ) (hG : GoodPath G) (m : ℕ) : ContinuousOn (Yb G) (Icc 0 m) := by
  have hU := uniformCauchySeqOn_approx G hG m
  have hT := hU.tendstoUniformlyOn_of_tendsto (f := Yb G)
    (fun t ht => tendsto_approx_Yb G hG t ht.1)
  exact hT.continuousOn (Eventually.frequently (Eventually.of_forall fun n =>
    (approx_cont G n).continuousOn))

/-- Dyadic values of an approximant are eventually the values of `G`. -/
lemma approx_dyadic (G : ℝ → ℝ) (p k : ℕ) (i : ℤ) :
    approx G (p + k) ((i : ℝ) / 2 ^ p) = G ((i : ℝ) / 2 ^ p) := by
  have h1 : ((i : ℝ) / 2 ^ p) * 2 ^ (p + k) = (((i * 2 ^ k : ℤ)) : ℝ) := by
    push_cast
    rw [pow_add]
    field_simp
  unfold approx
  rw [h1, piLin_int]
  unfold gridVal
  congr 1
  push_cast
  rw [pow_add]
  field_simp

/-- The limit `Yb G` agrees with `G` at dyadic points. -/
lemma Yb_dyadic (G : ℝ → ℝ) (p : ℕ) (i : ℤ) :
    Yb G ((i : ℝ) / 2 ^ p) = G ((i : ℝ) / 2 ^ p) := by
  have hc : Tendsto (fun n => approx G n ((i : ℝ) / 2 ^ p)) atTop (𝓝 (G ((i : ℝ) / 2 ^ p))) := by
    refine tendsto_const_nhds.congr' ?_
    refine eventually_atTop.2 ⟨p, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (approx_dyadic G p k i).symm
  exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_, hc⟩) hc

/-! ## Adapted from `VPFPChaos/Infra/Wiener/Modification.lean` -/



open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- A path `ω` of a process on `ℝ≥0`, seen as a function on `ℝ`. -/
noncomputable def Gp (ω : ℝ≥0 → ℝ) : ℝ → ℝ := fun x => ω (Real.toNNReal x)

/-- The dyadic increment of `ω` of level `n` at index `k`. -/
noncomputable def incN (ω : ℝ≥0 → ℝ) (n k : ℕ) : ℝ :=
  ω (Real.toNNReal (((k : ℝ) + 1) / 2 ^ n)) - ω (Real.toNNReal ((k : ℝ) / 2 ^ n))

lemma inc_Gp_eq (ω : ℝ≥0 → ℝ) (n k : ℕ) : inc (Gp ω) n (k : ℤ) = incN ω n k := by
  unfold inc gridVal Gp incN
  push_cast
  rfl

/-- Summability of `(n+1)^k r^n` for `0 < r < 1`. -/
lemma summable_poly_mul_geom (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k * r ^ n) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ k * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k
      (by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)
  have h2 := ((summable_nat_add_iff 1).mpr h).mul_left (1 / r)
  refine h2.congr (fun n => ?_)
  push_cast
  field_simp
  ring

lemma gaussFourth_nonneg : 0 ≤ gaussFourth :=
  integral_nonneg fun z => by positivity

/-- Tail bound for a difference of two values of a pre-Brownian process. -/
lemma tail_sub {P : Measure (ℝ≥0 → ℝ)} [IsProbabilityMeasure P]
    (hX : IsPreBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) P) (s t : ℝ≥0) {c : ℝ}
    (hc : 0 < c) :
    P.real {ω | c ≤ |ω s - ω t|} ≤ ((s : ℝ) - t) ^ 2 * gaussFourth / c ^ 4 := by
  have h := measureReal_abs_ge_le_gaussian P (hX.hasLaw_sub s t) hc
  have hv : ((nnDist (s : ℝ) (t : ℝ) : ℝ≥0) : ℝ) ^ 2 = ((s : ℝ) - t) ^ 2 := by
    rw [coe_nnDist, Real.dist_eq, sq_abs]
  exact h.trans (le_of_eq (by rw [← hv]; rfl))

/-- The good event: for each `m`, eventually in `n`, all dyadic increments of level `n` with
index `k < m 2^n` are below `cR n` in absolute value. -/
def goodSet : Set (ℝ≥0 → ℝ) :=
  ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ k : ℕ, {ω | N ≤ n → k < m * 2 ^ n → |incN ω n k| < cR n}

lemma measurableSet_imp_mem {Ω : Type*} {mΩ : MeasurableSpace Ω} {p : Prop} {s : Set Ω}
    (hs : MeasurableSet s) : MeasurableSet {ω : Ω | p → ω ∈ s} := by
  by_cases hp : p <;> simp [hp, hs]

lemma measurableSet_goodSet : MeasurableSet goodSet := by
  unfold goodSet
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun k => ?_
  have hm : Measurable (fun ω : ℝ≥0 → ℝ => |incN ω n k|) := by
    unfold incN
    fun_prop
  have hT : MeasurableSet {ω : ℝ≥0 → ℝ | |incN ω n k| < cR n} :=
    measurableSet_lt hm measurable_const
  exact measurableSet_imp_mem (p := N ≤ n) (s := {ω : ℝ≥0 → ℝ | k < m * 2 ^ n → |incN ω n k| < cR n})
    (measurableSet_imp_mem (p := k < m * 2 ^ n) hT)

/-- Probability bound for the bad event of the level-`n` increments. -/
lemma prob_bad_le {P : Measure (ℝ≥0 → ℝ)} [IsProbabilityMeasure P]
    (hX : IsPreBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) P) (m n : ℕ) :
    P {ω | ∃ k : ℕ, k < m * 2 ^ n ∧ cR n ≤ |incN ω n k|} ≤
      ENNReal.ofReal ((m : ℝ) * gaussFourth * (((n : ℝ) + 1) ^ 8 * (1 / 2 : ℝ) ^ n)) := by
  set B : ℕ → Set (ℝ≥0 → ℝ) := fun k => {ω | cR n ≤ |incN ω n k|} with hB
  have hcR : 0 < cR n := by unfold cR; positivity
  have hsub : {ω | ∃ k : ℕ, k < m * 2 ^ n ∧ cR n ≤ |incN ω n k|} ⊆
      ⋃ k ∈ Finset.range (m * 2 ^ n), B k := by
    intro ω hω
    obtain ⟨k, hk, h⟩ := hω
    exact Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, h⟩
  have hterm : ∀ k : ℕ, P (B k) ≤ ENNReal.ofReal (gaussFourth * (1 / 2 ^ n) ^ 2 * ((n : ℝ) + 1) ^ 8) := by
    intro k
    have hs : (((k : ℝ) + 1) / 2 ^ n : ℝ) ≥ 0 := by positivity
    have ht : ((k : ℝ) / 2 ^ n : ℝ) ≥ 0 := by positivity
    have h := tail_sub hX (Real.toNNReal (((k : ℝ) + 1) / 2 ^ n))
      (Real.toNNReal ((k : ℝ) / 2 ^ n)) hcR
    rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht] at h
    have e : ((((k : ℝ) + 1) / 2 ^ n) - (k : ℝ) / 2 ^ n) ^ 2 * gaussFourth / (cR n) ^ 4 =
        gaussFourth * (1 / 2 ^ n) ^ 2 * ((n : ℝ) + 1) ^ 8 := by
      unfold cR
      field_simp
      ring
    rw [e] at h
    have hq : 0 ≤ gaussFourth * (1 / 2 ^ n) ^ 2 * ((n : ℝ) + 1) ^ 8 := by
      have := gaussFourth_nonneg
      positivity
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq).2 h
  calc P {ω | ∃ k : ℕ, k < m * 2 ^ n ∧ cR n ≤ |incN ω n k|}
      ≤ P (⋃ k ∈ Finset.range (m * 2 ^ n), B k) := measure_mono hsub
    _ ≤ ∑ k ∈ Finset.range (m * 2 ^ n), P (B k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range (m * 2 ^ n),
          ENNReal.ofReal (gaussFourth * (1 / 2 ^ n) ^ 2 * ((n : ℝ) + 1) ^ 8) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ENNReal.ofReal (∑ k ∈ Finset.range (m * 2 ^ n),
          gaussFourth * (1 / 2 ^ n) ^ 2 * ((n : ℝ) + 1) ^ 8) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro k _
        have := gaussFourth_nonneg
        positivity
    _ = ENNReal.ofReal ((m : ℝ) * gaussFourth * (((n : ℝ) + 1) ^ 8 * (1 / 2 : ℝ) ^ n)) := by
        congr 1
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        have key : (2 : ℝ) ^ n * (1 / 2 ^ n) ^ 2 = (1 / 2 : ℝ) ^ n := by
          rw [one_div_pow, one_div_pow]
          field_simp
        linear_combination ((m : ℝ) * gaussFourth * ((n : ℝ) + 1) ^ 8) * key

/-- Almost surely the good event holds. -/
lemma ae_mem_goodSet {P : Measure (ℝ≥0 → ℝ)} [IsProbabilityMeasure P]
    (hX : IsPreBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) P) :
    ∀ᵐ ω ∂P, ω ∈ goodSet := by
  have hm : ∀ m : ℕ, ∀ᵐ ω ∂P, ω ∈ ⋃ N : ℕ, ⋂ n : ℕ, ⋂ k : ℕ,
      {ω | N ≤ n → k < m * 2 ^ n → |incN ω n k| < cR n} := by
    intro m
    have hsum : Summable (fun n : ℕ => (m : ℝ) * gaussFourth * (((n : ℝ) + 1) ^ 8 * (1 / 2 : ℝ) ^ n)) :=
      (summable_poly_mul_geom 8 (by norm_num) (by norm_num)).mul_left _
    have hbc := ae_eventually_notMem_of_summable P
      (fun n => {ω | ∃ k : ℕ, k < m * 2 ^ n ∧ cR n ≤ |incN ω n k|})
      (fun n => (m : ℝ) * gaussFourth * (((n : ℝ) + 1) ^ 8 * (1 / 2 : ℝ) ^ n)) hsum
      (fun n => by have := gaussFourth_nonneg; positivity)
      (fun n => prob_bad_le hX m n)
    filter_upwards [hbc] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    refine Set.mem_iUnion.2 ⟨N, Set.mem_iInter.2 fun n => Set.mem_iInter.2 fun k => ?_⟩
    intro hn hk
    have h := hN n hn
    by_contra hlt
    exact h ⟨k, hk, not_lt.mp hlt⟩
  filter_upwards [ae_all_iff.2 hm] with ω hω
  exact Set.mem_iInter.2 hω

/-- Paths in `goodSet` satisfy the summability hypothesis of the interpolation. -/
lemma goodPath_of_mem {ω : ℝ≥0 → ℝ} (h : ω ∈ goodSet) : GoodPath (Gp ω) := by
  intro m
  obtain ⟨N, hN⟩ := Set.mem_iUnion.1 (Set.mem_iInter.1 h m)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn i hi0 hi => ?_⟩
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  rw [inc_Gp_eq]
  have hk' : (k : ℝ) < ((m * 2 ^ n : ℕ) : ℝ) := by
    have h1 : (((k : ℤ)) : ℝ) = (k : ℝ) := Int.cast_natCast k
    rw [h1] at hi
    push_cast
    exact hi
  have hk : k < m * 2 ^ n := by exact_mod_cast hk'
  exact le_of_lt (Set.mem_iInter.1 (Set.mem_iInter.1 hN n) k hn hk)

/-- Dyadic approximation of `t` from below at level `j`. -/
noncomputable def sdy (t : ℝ) (j : ℕ) : ℝ := (⌊t * 2 ^ j⌋ : ℝ) / 2 ^ j

lemma sdy_bounds (t : ℝ) (ht : 0 ≤ t) (j : ℕ) :
    0 ≤ sdy t j ∧ sdy t j ≤ t ∧ t - sdy t j ≤ (1 / 2 : ℝ) ^ j := by
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have hx0 : 0 ≤ t * 2 ^ j := by positivity
  have hf0 : (0 : ℝ) ≤ (⌊t * 2 ^ j⌋ : ℝ) := by
    have := Int.floor_nonneg.mpr hx0
    exact_mod_cast this
  have h1 : (⌊t * 2 ^ j⌋ : ℝ) ≤ t * 2 ^ j := Int.floor_le _
  have h2 : t * 2 ^ j < (⌊t * 2 ^ j⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨?_, ?_, ?_⟩
  · unfold sdy; positivity
  · unfold sdy
    rw [div_le_iff₀ hp]
    nlinarith
  · unfold sdy
    have e : (1 / 2 : ℝ) ^ j = 1 / 2 ^ j := by rw [one_div_pow]
    rw [e]
    have : t - (⌊t * 2 ^ j⌋ : ℝ) / 2 ^ j = (t * 2 ^ j - (⌊t * 2 ^ j⌋ : ℝ)) / 2 ^ j := by
      field_simp
    rw [this]
    apply div_le_div_of_nonneg_right _ hp.le
    linarith

/-- The increments of a pre-Brownian process along the grid `sdy t j` converge to zero a.s. -/
lemma ae_tendsto_sdy {P : Measure (ℝ≥0 → ℝ)} [IsProbabilityMeasure P]
    (hX : IsPreBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) P) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => ω (Real.toNNReal (sdy t j))) atTop
      (𝓝 (ω (Real.toNNReal t))) := by
  have hsum : Summable (fun j : ℕ => gaussFourth * (((j : ℝ) + 1) ^ 8 * (1 / 4 : ℝ) ^ j)) :=
    (summable_poly_mul_geom 8 (by norm_num) (by norm_num)).mul_left _
  have hbc := ae_eventually_notMem_of_summable P
    (fun j => {ω | cR j ≤ |ω (Real.toNNReal (sdy t j)) - ω (Real.toNNReal t)|})
    (fun j => gaussFourth * (((j : ℝ) + 1) ^ 8 * (1 / 4 : ℝ) ^ j)) hsum
    (fun j => by have := gaussFourth_nonneg; positivity)
    (fun j => by
      have hcR : 0 < cR j := by unfold cR; positivity
      have hb := sdy_bounds t ht j
      have h := tail_sub hX (Real.toNNReal (sdy t j)) (Real.toNNReal t) hcR
      rw [Real.coe_toNNReal _ hb.1, Real.coe_toNNReal _ ht] at h
      have hd : (t - sdy t j) ^ 2 ≤ ((1 / 2 : ℝ) ^ j) ^ 2 := by
        have h0 : 0 ≤ t - sdy t j := by linarith [hb.2.1]
        exact pow_le_pow_left₀ h0 hb.2.2 2
      have hcoe : ((sdy t j) - t) ^ 2 = (t - sdy t j) ^ 2 := by ring
      have e : ((1 / 2 : ℝ) ^ j) ^ 2 * gaussFourth / (cR j) ^ 4 =
          gaussFourth * (((j : ℝ) + 1) ^ 8 * (1 / 4 : ℝ) ^ j) := by
        unfold cR
        have : ((1 / 2 : ℝ) ^ j) ^ 2 = (1 / 4 : ℝ) ^ j := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        rw [this]
        field_simp
      have hfin : P.real {ω | cR j ≤ |ω (Real.toNNReal (sdy t j)) - ω (Real.toNNReal t)|} ≤
          gaussFourth * (((j : ℝ) + 1) ^ 8 * (1 / 4 : ℝ) ^ j) := by
        refine h.trans ?_
        rw [hcoe]
        rw [← e]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right hd gaussFourth_nonneg
      have hq : 0 ≤ gaussFourth * (((j : ℝ) + 1) ^ 8 * (1 / 4 : ℝ) ^ j) := by
        have := gaussFourth_nonneg
        positivity
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq).2 hfin)
  filter_upwards [hbc] with ω hω
  have hcR0 : Tendsto (fun j : ℕ => cR j) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => ?_) (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    · unfold cR; positivity
    · unfold cR
      apply one_div_le_one_div_of_le (by positivity)
      have : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      nlinarith
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hcR0
  filter_upwards [hω] with j hj
  rw [Real.norm_eq_abs]
  exact le_of_lt (not_le.mp (show ¬ (cR j ≤ |ω (Real.toNNReal (sdy t j)) - ω (Real.toNNReal t)|) from hj))

/-- Along the dyadic approximations from below, `Yb G` converges to its value. -/
lemma tendsto_Yb_sdy (G : ℝ → ℝ) (hG : GoodPath G) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun j : ℕ => Yb G (sdy t j)) atTop (𝓝 (Yb G t)) := by
  have hcont : ContinuousWithinAt (Yb G) (Icc 0 ((⌈t⌉₊ : ℕ) : ℝ)) t :=
    (continuousOn_Yb G hG ⌈t⌉₊) t ⟨ht, Nat.le_ceil t⟩
  have h0 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl : Tendsto (fun j : ℕ => t - (1 / 2 : ℝ) ^ j) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub h0
  have hsl : Tendsto (sdy t) atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun j => by have := (sdy_bounds t ht j).2.2; linarith)
      (fun j => (sdy_bounds t ht j).2.1)
  have hmem : ∀ᶠ j in atTop, sdy t j ∈ Icc (0 : ℝ) ((⌈t⌉₊ : ℕ) : ℝ) :=
    Eventually.of_forall fun j =>
      ⟨(sdy_bounds t ht j).1, (sdy_bounds t ht j).2.1.trans (Nat.le_ceil t)⟩
  have hs : Tendsto (sdy t) atTop (𝓝[Icc 0 ((⌈t⌉₊ : ℕ) : ℝ)] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsl hmem
  exact hcont.tendsto.comp hs

/-- On `goodSet`, the limit `Yb (Gp ω)` agrees with `ω` at each fixed time, almost surely. -/
lemma ae_Yb_eq {P : Measure (ℝ≥0 → ℝ)} [IsProbabilityMeasure P]
    (hX : IsPreBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) P) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, ω ∈ goodSet → Yb (Gp ω) t = ω (Real.toNNReal t) := by
  filter_upwards [ae_tendsto_sdy hX t ht] with ω hω hmem
  have hG := goodPath_of_mem hmem
  have h1 := tendsto_Yb_sdy (Gp ω) hG t ht
  have h2 : (fun j : ℕ => Yb (Gp ω) (sdy t j)) =
      fun j : ℕ => ω (Real.toNNReal (sdy t j)) := by
    funext j
    exact Yb_dyadic (Gp ω) j ⌊t * 2 ^ j⌋
  rw [h2] at h1
  exact tendsto_nhds_unique h1 hω

/-- The limit `Yb G` is continuous on `ℝ≥0`. -/
lemma continuous_Yb_nnreal (G : ℝ → ℝ) (hG : GoodPath G) :
    Continuous (fun s : ℝ≥0 => Yb G (s : ℝ)) := by
  rw [continuous_iff_continuousAt]
  intro s
  have hlt : (s : ℝ) < ((⌈(s : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil (s : ℝ)]
  have hU : ContinuousOn (fun x : ℝ≥0 => Yb G (x : ℝ))
      ((fun x : ℝ≥0 => (x : ℝ)) ⁻¹' Icc 0 (((⌈(s : ℝ)⌉₊ + 1 : ℕ) : ℝ))) :=
    (continuousOn_Yb G hG (⌈(s : ℝ)⌉₊ + 1)).comp NNReal.continuous_coe.continuousOn
      (fun x hx => hx)
  have hnhds : ((fun x : ℝ≥0 => (x : ℝ)) ⁻¹' Icc 0 (((⌈(s : ℝ)⌉₊ + 1 : ℕ) : ℝ))) ∈ 𝓝 s := by
    apply Filter.mem_of_superset
      ((NNReal.continuous_coe.continuousAt (x := s)).preimage_mem_nhds (Iio_mem_nhds hlt))
    intro x hx
    exact ⟨NNReal.coe_nonneg x, le_of_lt hx⟩
  exact hU.continuousAt hnhds

open scoped Classical in
/-- The continuous modification: `Yb (Gp ω)` on `goodSet`, and `0` off it. -/
noncomputable def Zc (ω : ℝ≥0 → ℝ) : C(ℝ≥0, ℝ) :=
  if h : ω ∈ goodSet then
    ⟨fun s : ℝ≥0 => Yb (Gp ω) (s : ℝ), continuous_Yb_nnreal (Gp ω) (goodPath_of_mem h)⟩
  else 0

lemma Zc_of_mem {ω : ℝ≥0 → ℝ} (h : ω ∈ goodSet) (s : ℝ≥0) :
    Zc ω s = Yb (Gp ω) (s : ℝ) := by
  unfold Zc
  rw [dif_pos h]
  rfl

lemma Zc_of_not_mem {ω : ℝ≥0 → ℝ} (h : ω ∉ goodSet) (s : ℝ≥0) : Zc ω s = 0 := by
  unfold Zc
  rw [dif_neg h]
  rfl

lemma measurable_approx_Gp (n : ℕ) (t : ℝ) :
    Measurable (fun ω : ℝ≥0 → ℝ => approx (Gp ω) n t) := by
  unfold approx piLin gridVal Gp
  fun_prop

lemma measurable_Zc_eval (s : ℝ≥0) : Measurable (fun ω : ℝ≥0 → ℝ => Zc ω s) := by
  have hlim : ∀ ω : ℝ≥0 → ℝ, Tendsto
      (fun n : ℕ => goodSet.indicator (fun ω => approx (Gp ω) n (s : ℝ)) ω) atTop
      (𝓝 (Zc ω s)) := by
    intro ω
    by_cases h : ω ∈ goodSet
    · simp only [Set.indicator_of_mem h, Zc_of_mem h]
      exact tendsto_approx_Yb (Gp ω) (goodPath_of_mem h) (s : ℝ) (NNReal.coe_nonneg s)
    · simp only [Set.indicator_of_notMem h, Zc_of_not_mem h]
      exact tendsto_const_nhds
  refine measurable_of_tendsto_metrizable (f := fun n ω =>
    goodSet.indicator (fun ω => approx (Gp ω) n (s : ℝ)) ω) (fun n => ?_)
    (tendsto_pi_nhds.2 hlim)
  exact (measurable_approx_Gp n s).indicator measurableSet_goodSet

/-- The modification is measurable as a map into `C(ℝ≥0, ℝ)`. -/
lemma measurable_Zc : Measurable (fun ω : ℝ≥0 → ℝ => Zc ω) :=
  ContinuousMap.measurable_iff_eval.2 measurable_Zc_eval

/-- For each fixed time the modification agrees with the process, almost surely. -/
lemma ae_Zc_eq {P : Measure (ℝ≥0 → ℝ)} [IsProbabilityMeasure P]
    (hX : IsPreBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) P) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, Zc ω s = ω s := by
  filter_upwards [ae_mem_goodSet hX, ae_Yb_eq hX (s : ℝ) (NNReal.coe_nonneg s)] with ω hmem hY
  rw [Zc_of_mem hmem, hY hmem, Real.toNNReal_coe]

/-! ## Existence of independent Brownian motions on one probability space -/

/-- The canonical evaluation map from `C(ℝ≥0, ℝ)` to the space of all functions
`ℝ≥0 → ℝ` is measurable. -/
lemma measurable_evalPath : Measurable (fun c : C(ℝ≥0, ℝ) => fun t : ℝ≥0 => c t) :=
  measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t

/-- **A Brownian motion with continuous paths exists** on `C(ℝ≥0, ℝ)`:
the Wiener measure `P.map Zc` and the coordinate evaluation process. -/
theorem exists_brownian : ∃ μ : Measure C(ℝ≥0, ℝ), IsProbabilityMeasure μ ∧
    IsBrownianReal (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) => w t) μ := by
  obtain ⟨P, hP, hX⟩ := exists_prebrownian
  refine ⟨P.map Zc, inferInstance, ?_⟩
  refine ⟨⟨fun I => ⟨?_, ?_⟩⟩, ae_of_all _ fun w => w.continuous⟩
  · exact ((Finset.measurable_restrict I).comp
      (measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t)).aemeasurable
  · have hF : Measurable (fun w : C(ℝ≥0, ℝ) => I.restrict (fun t => w t)) :=
      (Finset.measurable_restrict I).comp (measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t)
    rw [Measure.map_map hF measurable_Zc]
    have hae : ((fun w : C(ℝ≥0, ℝ) => I.restrict (fun t => w t)) ∘ Zc) =ᵐ[P]
        (fun ω : ℝ≥0 → ℝ => I.restrict (fun t => ω t)) := by
      filter_upwards [ae_all_iff.2 (fun i : I => ae_Zc_eq hX (i : ℝ≥0))] with ω hω
      funext i
      exact hω i
    rw [Measure.map_congr hae]
    exact (hX.hasLaw I).map_eq

/-- Marginal law of the first coordinate evaluation process on the product path space. -/
lemma map_evalPath_prod_fst (μ : Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure μ] :
    (μ.prod μ).map (fun ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => fun t : ℝ≥0 => ω.1 t) =
      μ.map (fun w : C(ℝ≥0, ℝ) => fun t : ℝ≥0 => w t) := by
  have h1 : (fun ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => fun t : ℝ≥0 => ω.1 t) =
      (fun w : C(ℝ≥0, ℝ) => fun t : ℝ≥0 => w t) ∘ Prod.fst := rfl
  rw [h1, ← Measure.map_map measurable_evalPath measurable_fst, Measure.map_fst_prod]
  simp

/-- Marginal law of the second coordinate evaluation process on the product path space. -/
lemma map_evalPath_prod_snd (μ : Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure μ] :
    (μ.prod μ).map (fun ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => fun t : ℝ≥0 => ω.2 t) =
      μ.map (fun w : C(ℝ≥0, ℝ) => fun t : ℝ≥0 => w t) := by
  have h1 : (fun ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => fun t : ℝ≥0 => ω.2 t) =
      (fun w : C(ℝ≥0, ℝ) => fun t : ℝ≥0 => w t) ∘ Prod.snd := rfl
  rw [h1, ← Measure.map_map measurable_evalPath measurable_snd, Measure.map_snd_prod]
  simp

/-- The first coordinate evaluation process on the product path space
`C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)` is a Brownian motion under `μ.prod μ`. -/
theorem isBrownianReal_fst_prod {μ : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure μ]
    (hB : IsBrownianReal (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) => w t) μ) :
    IsBrownianReal (fun (t : ℝ≥0) (ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) => ω.1 t) (μ.prod μ) := by
  refine ⟨⟨fun I => ⟨?_, ?_⟩⟩, ae_of_all _ fun ω => ω.1.continuous⟩
  · exact ((Finset.measurable_restrict I).comp
      (measurable_pi_iff.2 fun t =>
        (ContinuousMap.measurable_eval t).comp measurable_fst)).aemeasurable
  · have h_eval : Measurable (fun ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) =>
        fun t : ℝ≥0 => ω.1 t) :=
      measurable_pi_iff.2 fun t => (ContinuousMap.measurable_eval t).comp measurable_fst
    change (μ.prod μ).map ((fun f : ℝ≥0 → ℝ => I.restrict f) ∘
      (fun ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => fun t : ℝ≥0 => ω.1 t)) =
      BrownianReal.projectiveFamily I
    rw [← Measure.map_map (Finset.measurable_restrict I) h_eval, map_evalPath_prod_fst μ]
    rw [Measure.map_map (Finset.measurable_restrict I) measurable_evalPath]
    exact (hB.toIsPreBrownianReal.hasLaw I).map_eq

/-- The second coordinate evaluation process on the product path space
`C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)` is a Brownian motion under `μ.prod μ`. -/
theorem isBrownianReal_snd_prod {μ : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure μ]
    (hB : IsBrownianReal (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) => w t) μ) :
    IsBrownianReal (fun (t : ℝ≥0) (ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) => ω.2 t) (μ.prod μ) := by
  refine ⟨⟨fun I => ⟨?_, ?_⟩⟩, ae_of_all _ fun ω => ω.2.continuous⟩
  · exact ((Finset.measurable_restrict I).comp
      (measurable_pi_iff.2 fun t =>
        (ContinuousMap.measurable_eval t).comp measurable_snd)).aemeasurable
  · have h_eval : Measurable (fun ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) =>
        fun t : ℝ≥0 => ω.2 t) :=
      measurable_pi_iff.2 fun t => (ContinuousMap.measurable_eval t).comp measurable_snd
    change (μ.prod μ).map ((fun f : ℝ≥0 → ℝ => I.restrict f) ∘
      (fun ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => fun t : ℝ≥0 => ω.2 t)) =
      BrownianReal.projectiveFamily I
    rw [← Measure.map_map (Finset.measurable_restrict I) h_eval, map_evalPath_prod_snd μ]
    rw [Measure.map_map (Finset.measurable_restrict I) measurable_evalPath]
    exact (hB.toIsPreBrownianReal.hasLaw I).map_eq

/-- The coordinate processes on the product path space are independent. -/
theorem indepFun_fst_snd_prod (μ : Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure μ] :
    ∀ I J : Finset ℝ≥0,
      IndepFun (fun ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) =>
          I.restrict (fun t : ℝ≥0 => ω.1 t))
        (fun ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) =>
          J.restrict (fun t : ℝ≥0 => ω.2 t)) (μ.prod μ) := by
  intro I J
  have mX : Measurable (fun w : C(ℝ≥0, ℝ) => I.restrict (fun t : ℝ≥0 => w t)) :=
    (Finset.measurable_restrict I).comp
      (measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t)
  have mY : Measurable (fun w : C(ℝ≥0, ℝ) => J.restrict (fun t : ℝ≥0 => w t)) :=
    (Finset.measurable_restrict J).comp
      (measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t)
  exact indepFun_prod mX mY

/-- **Independent Brownian motions on one probability space.**
There are a probability space `(Ω, mΩ, μ)` and two processes
`B, Btilde : ℝ≥0 → Ω → ℝ` which are both Brownian motions with continuous
paths, and whose finite-dimensional restrictions are independent:
`∀ I J : Finset ℝ≥0, IndepFun (I.restrict (B ·)) (J.restrict (Btilde ·)) μ`.
The last predicate is definitionally `RieszChaos.softIndependentBrownian B Btilde μ`.

Moreover the construction is explicit: `Ω = C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)`,
`μ = wienerMeasure.prod wienerMeasure`, `B t ω = ω.1 t`,
`Btilde t ω = ω.2 t`. -/
theorem exists_independent_brownian_pair :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω),
      @IsProbabilityMeasure Ω mΩ μ ∧
      ∃ (B Btilde : ℝ≥0 → Ω → ℝ),
        @IsBrownianReal Ω mΩ B μ ∧
        @IsBrownianReal Ω mΩ Btilde μ ∧
        ∀ I J : Finset ℝ≥0,
          @IndepFun Ω (↥I → ℝ) (↥J → ℝ) mΩ inferInstance inferInstance
            (fun ω => I.restrict (fun t => B t ω))
            (fun ω => J.restrict (fun t => Btilde t ω)) μ := by
  obtain ⟨μ₀, hμ₀, hB⟩ := exists_brownian
  letI : IsProbabilityMeasure μ₀ := hμ₀
  refine ⟨C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ), inferInstance, μ₀.prod μ₀, inferInstance,
    fun t ω => ω.1 t, fun t ω => ω.2 t,
    isBrownianReal_fst_prod hB, isBrownianReal_snd_prod hB, ?_⟩
  intro I J
  exact indepFun_fst_snd_prod μ₀ I J

end RieszChaos.ProofsB.Wiener
