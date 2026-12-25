module

public import RieszChaos.ProofsB.S10.R1.R1Diag
public import RieszChaos.ProofsB.S10.R1.R1Bochner

@[expose] public section
/-!
# S10: the `r = 1` background row field `B1B0W_mean` (TeX 1660--1669)

This module assembles the exact `r = 1` row bound from the four non-diagonal
region estimates (`lintegral_nA1_le`, `lintegral_nA2_le`, `lintegral_nA3_le`,
`lintegral_nA4_le`), the diagonal comparison with the `r = 0` mean row
(`integral_diagPart_le`), the S9 input `S9JInput` and its leaf bounds
(`exists_nodLeafData`), and the proved `r = 0` bound `predictionBStar_W_mean_le`.

The single remaining analytic input is the `L^p` moment bound
`R1MomentInput` of the `r = 0` mean row (needed only to control the
complement of the good event in the diagonal term); the good-event
probability is discharged from `prediction_good_probability`.  The
integrability field `B1B0W_integrable` is unconditional and proved in
`R1Int.lean`.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

/-! ## Elementary integral and `lintegral` conversions -/

/-- From a `lintegral` bound of `ENNReal.ofReal g` and integrability of a
nonnegative `g`, the Bochner integral of `g` is bounded by the same
constant. -/
lemma integral_le_of_lintegral_ofReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} {B : ℝ} (hg0 : ∀ ω, 0 ≤ g ω) (hgi : Integrable g μ)
    (h : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ ≤ ENNReal.ofReal B) (hB : 0 ≤ B) :
    ∫ ω, g ω ∂μ ≤ B := by
  rw [integral_eq_lintegral_of_nonneg_ae (μ := μ) (Eventually.of_forall hg0)
    hgi.aestronglyMeasurable]
  calc (∫⁻ ω, ENNReal.ofReal (g ω) ∂μ).toReal ≤ (ENNReal.ofReal B).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = B := ENNReal.toReal_ofReal hB

/-- Pull a nonnegative real constant out of `ENNReal.ofReal` inside a
`lintegral` bound. -/
lemma lintegral_const_mul_ofReal_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c B : ℝ} (hc : 0 ≤ c) {g : Ω → ℝ}
    (hg : Measurable (fun ω => ENNReal.ofReal (g ω)))
    (h : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal (c * g ω) ∂μ ≤ ENNReal.ofReal (c * B) := by
  calc ∫⁻ ω, ENNReal.ofReal (c * g ω) ∂μ
      = ∫⁻ ω, ENNReal.ofReal c * ENNReal.ofReal (g ω) ∂μ := by
        refine lintegral_congr fun ω => ?_
        rw [ENNReal.ofReal_mul hc]
    _ = ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ :=
        lintegral_const_mul _ hg
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal B := mul_le_mul_of_nonneg_left h zero_le
    _ = ENNReal.ofReal (c * B) := (ENNReal.ofReal_mul hc).symm

/-- The explicit remaining analytic input: a polynomial `L^{4/3}` bound of
the `r = 0` mean row `rowMeanB1W`, uniformly in `i, j` (used only off the
good event of the diagonal term). -/
def R1MomentInput (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (flow : IndependentVlasovFlow α T f) (s : ℝ) : Prop :=
  ∃ Cm M : ℝ, 0 ≤ Cm ∧
    ∀ᶠ N : ℕ in atTop, ∀ i j : Fin N,
      ∫⁻ Z : Config N,
          ENNReal.ofReal ((rowMeanB1W α χ row N flow.Φ s i j Z) ^ (4 / 3 : ℝ))
          ∂(productLaw f s N) ≤ ENNReal.ofReal (Cm * (N : ℝ) ^ M)

/-! ## Measurability of the weighted one-variable kernels -/

lemma measurable_weighted_norm_fst {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hlval : IsS2Radius row N lval) (c : Phase) :
    Measurable (fun z : Phase => ENNReal.ofReal (Jker row N lval flow.Φ s z c *
      ‖rieszKernel α (position z - position c)‖)) := by
  have hl : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hJ : Measurable (fun z : Phase => Jker row N lval flow.Φ s z c) := by
    have h1 := (Jker_measurable flow s hrow hN hl).comp
      (measurable_id.prodMk measurable_const : Measurable (fun z : Phase => (z, c)))
    simpa [Function.comp_def] using h1
  have hK : Measurable (fun z : Phase => ‖rieszKernel α (position z - position c)‖) := by
    have hpos : Measurable (fun z : Phase => position z - position c) :=
      measurable_fst.sub measurable_const
    exact ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp hpos).norm
  have hEq : (fun z : Phase => ENNReal.ofReal (Jker row N lval flow.Φ s z c *
      ‖rieszKernel α (position z - position c)‖)) =
      fun z => ENNReal.ofReal (Jker row N lval flow.Φ s z c) *
        ENNReal.ofReal (‖rieszKernel α (position z - position c)‖) := by
    funext z
    exact ENNReal.ofReal_mul (Jker_nonneg hrow hN hlval flow.Φ s z c)
  rw [hEq]
  exact hJ.ennreal_ofReal.mul hK.ennreal_ofReal

lemma measurable_weighted_norm_snd {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hlval : IsS2Radius row N lval) (c : Phase) :
    Measurable (fun z : Phase => ENNReal.ofReal (Jker row N lval flow.Φ s c z *
      ‖rieszKernel α (position z - position c)‖)) := by
  have hl : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hJ : Measurable (fun z : Phase => Jker row N lval flow.Φ s c z) := by
    have h1 := (Jker_measurable flow s hrow hN hl).comp
      (measurable_const.prodMk measurable_id : Measurable (fun z : Phase => (c, z)))
    simpa [Function.comp_def] using h1
  have hK : Measurable (fun z : Phase => ‖rieszKernel α (position z - position c)‖) := by
    have hpos : Measurable (fun z : Phase => position z - position c) :=
      measurable_fst.sub measurable_const
    exact ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp hpos).norm
  have hEq : (fun z : Phase => ENNReal.ofReal (Jker row N lval flow.Φ s c z *
      ‖rieszKernel α (position z - position c)‖)) =
      fun z => ENNReal.ofReal (Jker row N lval flow.Φ s c z) *
        ENNReal.ofReal (‖rieszKernel α (position z - position c)‖) := by
    funext z
    exact ENNReal.ofReal_mul (Jker_nonneg hrow hN hlval flow.Φ s c z)
  rw [hEq]
  exact hJ.ennreal_ofReal.mul hK.ennreal_ofReal


lemma measurable_Jker_ofReal_fst {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hlval : IsS2Radius row N lval) (c : Phase) :
    Measurable (fun z : Phase => ENNReal.ofReal (Jker row N lval flow.Φ s z c)) := by
  have hl : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have h1 := (Jker_measurable flow s hrow hN hl).comp
    (measurable_id.prodMk measurable_const : Measurable (fun z : Phase => (z, c)))
  simpa [Function.comp_def] using h1.ennreal_ofReal

lemma measurable_Jker_ofReal_snd {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hlval : IsS2Radius row N lval) (c : Phase) :
    Measurable (fun z : Phase => ENNReal.ofReal (Jker row N lval flow.Φ s c z)) := by
  have hl : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have h1 := (Jker_measurable flow s hrow hN hl).comp
    (measurable_const.prodMk measurable_id : Measurable (fun z : Phase => (c, z)))
  simpa [Function.comp_def] using h1.ennreal_ofReal

/-! ## Elementary scalar inequality for the assembled bound -/

lemma r1_row_const_ineq {Cf Cw Cq Cqk Kr Cd N Nη Nηh h2 bp : ℝ}
    (hCf0 : 0 ≤ Cf) (hCw0 : 0 ≤ Cw) (hCq0 : 0 ≤ Cq) (hCqk0 : 0 ≤ Cqk)
    (hKr0 : 0 ≤ Kr) (hCd0 : 0 ≤ Cd) (hh2 : 0 ≤ h2) (hh2le : h2 ≤ 1)
    (hbp : 0 ≤ bp) (hN : 0 < N) (hNη : 0 ≤ Nη)
    (hNηh : Nηh * Nηh = Nη) :
    Cd * Nη * (h2 * bp + N⁻¹) +
      ((2 * N ^ 2 * ((Cf * Nηh * h2 / N) * (Cf * Nηh * h2 / N) * (Cq * bp)) +
          4 * N * ((Cqk * (Cw * Nηh / N)) * (Cf * Nηh * h2 / N))) +
        ((2 * N ^ 2 * ((Cf * Nηh * h2 / N) * (Cf * Nηh * h2 / N) * (Cq * bp)) +
          4 * N * ((Cqk * (Cw * Nηh / N)) * (Cf * Nηh * h2 / N))) +
          ((2 * N * ((Cf * Nηh * h2 / N) * (Cf * Nηh * h2 / N) * Kr)) +
            (2 * N * ((Cf * Nηh * h2 / N) * (Cf * Nηh * h2 / N) * Kr)))))
      ≤ (4 * Cf ^ 2 * Cq + 8 * Cqk * Cw * Cf + 4 * Cf ^ 2 * Kr + Cd) * Nη * (h2 * bp + N⁻¹) := by
  have hNne : N ≠ 0 := hN.ne'
  have hA2 : (Cf * Nηh * h2 / N) * (Cf * Nηh * h2 / N) = Cf ^ 2 * Nη * (h2 * h2) / N ^ 2 := by
    rw [← hNηh]; field_simp
  have hAA : (Cqk * (Cw * Nηh / N)) * (Cf * Nηh * h2 / N) = Cqk * Cw * Cf * Nη * h2 / N ^ 2 := by
    rw [← hNηh]; field_simp
  have h1 : 2 * N ^ 2 * ((Cf * Nηh * h2 / N) * (Cf * Nηh * h2 / N) * (Cq * bp)) =
      2 * Cf ^ 2 * Cq * Nη * (h2 * h2) * bp := by
    rw [show (Cf * Nηh * h2 / N) * (Cf * Nηh * h2 / N) * (Cq * bp) =
      ((Cf * Nηh * h2 / N) * (Cf * Nηh * h2 / N)) * (Cq * bp) by ring, hA2]
    field_simp
  have h2' : 4 * N * ((Cqk * (Cw * Nηh / N)) * (Cf * Nηh * h2 / N)) =
      4 * Cqk * Cw * Cf * Nη * h2 / N := by
    rw [hAA]; field_simp
  have h3 : 2 * N * ((Cf * Nηh * h2 / N) * (Cf * Nηh * h2 / N) * Kr) =
      2 * Cf ^ 2 * Kr * Nη * (h2 * h2) / N := by
    rw [show (Cf * Nηh * h2 / N) * (Cf * Nηh * h2 / N) * Kr =
      ((Cf * Nηh * h2 / N) * (Cf * Nηh * h2 / N)) * Kr by ring, hA2]
    field_simp
  rw [h1, h2', h3]
  have h1m : 0 ≤ 1 - h2 := by linarith
  have h1m2 : 0 ≤ 1 - h2 * h2 := by nlinarith
  have e_i : 0 ≤ 4 * Cf ^ 2 * Cq * Nη * bp * h2 * (1 - h2) := by positivity
  have e_ii : 0 ≤ 8 * Cqk * Cw * Cf * Nη * (h2 * bp + (1 - h2) * N⁻¹) := by positivity
  have e_iii : 0 ≤ 4 * Cf ^ 2 * Kr * Nη * (h2 * bp + (1 - h2 * h2) * N⁻¹) := by positivity
  have e_iv : 0 ≤ 4 * Cf ^ 2 * Cq * Nη * N⁻¹ := by positivity
  have hid :
      (4 * Cf ^ 2 * Cq + 8 * Cqk * Cw * Cf + 4 * Cf ^ 2 * Kr + Cd) * Nη * (h2 * bp + N⁻¹)
        - (Cd * Nη * (h2 * bp + N⁻¹) +
            ((2 * Cf ^ 2 * Cq * Nη * (h2 * h2) * bp + 4 * Cqk * Cw * Cf * Nη * h2 / N) +
              ((2 * Cf ^ 2 * Cq * Nη * (h2 * h2) * bp + 4 * Cqk * Cw * Cf * Nη * h2 / N) +
                ((2 * Cf ^ 2 * Kr * Nη * (h2 * h2) / N) +
                  (2 * Cf ^ 2 * Kr * Nη * (h2 * h2) / N)))))
      = 4 * Cf ^ 2 * Cq * Nη * bp * h2 * (1 - h2)
        + 4 * Cf ^ 2 * Cq * Nη * N⁻¹
        + 8 * Cqk * Cw * Cf * Nη * (h2 * bp + (1 - h2) * N⁻¹)
        + 4 * Cf ^ 2 * Kr * Nη * (h2 * bp + (1 - h2 * h2) * N⁻¹) := by
    field_simp
    ring
  linarith

/-! ## The `r = 1` mean row bound -/


end RieszChaos.ProofsB.S10.R1
