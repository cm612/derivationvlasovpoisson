module

public import RieszChaos.ProofsB.S10.R1.R1Moment02
public import RieszChaos.ProofsB.S10.R1.R1Bound01
public import RieszChaos.ProofsB.S10.R1.R1Wrappers
public import RieszChaos.ProofsB.S10.S10RowWbp
public import RieszChaos.ProofsB.S10.AllR.S10AllRMeas
public import RieszChaos.ProofsB.S10.AllR.S10Tail
public import RieszChaos.ProofsB.IndDSplit

/-!
# S10 `L^{4/3}` moments and the discrepancy mean bound

This module discharges the analytic inputs of `S10RowMomentInputs` at
`p = 4 / 3`, `KΔ = 0`:

* `Kforce_rpow43_lintegral_le_of_le_two`: the bare-kernel `L^{4/3}` row
  bound without `α ≤ maxSubcriticalAlpha` (only `α ≤ 2`, obtained from
  `row.d ≤ 2 - α` and `row.d ≥ 0`);
* `allRWbMean_rpow43_lintegral_le`: the `L^{4/3}` lintegral of the mean row
  `N^{-1} ∑_k W_k^{b,-j}` is bounded uniformly in `N` and `i ≠ j`;
* `allRTailDeltaMean_*`: integrability, `L^{4/3}` moment and `L^1` mean
  bound (`≤ CΔ`, i.e. `KΔ = 0`) of the discrepancy mean row
  `N^{-1} ∑_k ‖Δ_k‖`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.Proofs
open RieszChaos.ProofsB.S10.R1

/-! ## The `L^{4/3}` bare-kernel bound with `α ≤ 2` -/

lemma isRieszExponent_four_thirds_of_le_two {α : ℝ} (hα : IsRieszExponent α)
    (hα2 : α ≤ 2) : IsRieszExponent ((4 / 3 : ℝ) * α) := by
  constructor
  · nlinarith [hα.one_lt]
  · nlinarith [hα.pos, hα2]

lemma Kforce_rpow43_lintegral_le_of_le_two
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    ∃ Kr43 : ℝ, 0 ≤ Kr43 ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ∫⁻ z' : Phase, ENNReal.ofReal ((Kforce α z z') ^ (4 / 3 : ℝ))
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Kr43 := by
  have hβ : IsRieszExponent ((4 / 3 : ℝ) * α) :=
    isRieszExponent_four_thirds_of_le_two hα hα2
  obtain ⟨M, hMtop, hM⟩ := bkA_conv_rpow_uniform hβ
  obtain ⟨c, hctop, hc⟩ := bk_weight hbase
  have hcM : c * M ≠ ⊤ := ENNReal.mul_ne_top hctop.ne hMtop
  refine ⟨(c * M).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro s hs z
  let g : Pos → ℝ≥0∞ := fun u => ENNReal.ofReal (‖u‖ ^ (-((4 / 3 : ℝ) * α)))
  have hg : Measurable g := measurable_ofReal_rpow_norm _
  have hEqfun : (fun z' : Phase => ENNReal.ofReal ((Kforce α z z') ^ (4 / 3 : ℝ))) =
      fun z' : Phase => g (position z - position z') := by
    funext z'
    rw [Kforce_rpow43_eq_kernel hα]
    unfold g
    by_cases h : position z' - position z = 0
    · have hx : position z - position z' = 0 := by
        rw [← neg_sub, h, neg_zero]
      rw [h, hx, rieszKernel_zero, norm_zero, Real.zero_rpow (by linarith [hβ.pos])]
    · rw [norm_rieszKernel _ h]
      congr 2
      rw [norm_sub_rev]
  rw [hEqfun]
  have h1 := hc s hs g hg (position z)
  have h2 : c * ∫⁻ y : Pos, g (position z - y) * ENNReal.ofReal (bkA y)
        ∂(volume : Measure Pos) ≤ c * M :=
    mul_le_mul_of_nonneg_left (hM (position z)) zero_le
  have hle : ∫⁻ w : Phase, g (position z - w.1) ∂(vlasovMeasure f s) ≤ c * M :=
    h1.trans h2
  calc ∫⁻ z' : Phase, g (position z - position z') ∂(vlasovMeasure f s)
      = ∫⁻ w : Phase, g (position z - w.1) ∂(vlasovMeasure f s) := rfl
    _ ≤ c * M := hle
    _ = ENNReal.ofReal (c * M).toReal := (ENNReal.ofReal_toReal hcM).symm

/-- The `L^{4/3}` pair bound of `Kforce` under the product law, uniform in
the pair and `N`. -/
lemma Kforce_rpow43_pair_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    ∃ Kr : ℝ, 0 ≤ Kr ∧ ∀ s ∈ profileTimeInterval T, ∀ (N : ℕ) (a b : Fin N),
      a ≠ b →
      ∫⁻ Z : Config N, ENNReal.ofReal ((Kforce α (Z a) (Z b)) ^ (4 / 3 : ℝ))
          ∂(productLaw f s N) ≤ ENNReal.ofReal Kr := by
  obtain ⟨Kr, hKr0, hKr⟩ := Kforce_rpow43_lintegral_le_of_le_two hbase hα hα2
  refine ⟨Kr, hKr0, ?_⟩
  intro s hs N a b hab
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hs
  let F : Phase → Phase → ℝ≥0∞ := fun z c =>
    ENNReal.ofReal ((Kforce α c z) ^ (4 / 3 : ℝ))
  have hFmeas : Measurable (Function.uncurry F) := by
    have hβ := isRieszExponent_four_thirds_of_le_two hα hα2
    have hpos : Measurable (fun p : Phase × Phase =>
        position p.1 - position p.2) := by
      have hposproj : Measurable (fun z : Phase => position z) := measurable_fst
      exact (hposproj.comp measurable_fst).sub (hposproj.comp measurable_snd)
    have hnorm : Measurable (fun p : Phase × Phase =>
        ENNReal.ofReal ‖rieszKernel ((4 / 3 : ℝ) * α) (position p.1 - position p.2)‖) :=
      (((RieszChaos.Proofs.pr_rieszKernel_measurable _).comp hpos).norm).ennreal_ofReal
    have hEq : Function.uncurry F =
        fun p : Phase × Phase =>
          ENNReal.ofReal ‖rieszKernel ((4 / 3 : ℝ) * α) (position p.1 - position p.2)‖ := by
      funext p
      simp only [Function.uncurry, F]
      rw [Kforce_rpow43_eq_kernel hα (p.2) (p.1)]
    rw [hEq]
    exact hnorm
  have hFA : ∀ c : Phase, ∫⁻ z : Phase, F z c ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Kr := by
    intro c
    exact hKr s hs c
  have hmain := productLaw_left_le (f := f) (s := s) (N := N) hab F hFmeas hFA
  exact hmain

/-! ## From an `L^p` lintegral bound to `MemLp` and the Bochner moment -/

lemma memLp_of_lintegral_rpow_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {p C : ℝ}
    (hp : 0 < p) (hf : Measurable f) (hnn : ∀ x, 0 ≤ f x)
    (h : ∫⁻ x, ENNReal.ofReal ((f x) ^ p) ∂μ ≤ ENNReal.ofReal C) :
    MemLp f (ENNReal.ofReal p) μ := by
  rw [memLp_iff_eLpNorm_of_pos (by simpa using ENNReal.ofReal_pos.mpr hp)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable]
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hEq : ∫⁻ x, ‖f x‖ₑ ^ (ENNReal.ofReal p).toReal ∂μ =
      ∫⁻ x, ENNReal.ofReal ((f x) ^ p) ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [htoReal, ← ofReal_norm, Real.norm_of_nonneg (hnn x)]
    exact ENNReal.ofReal_rpow_of_nonneg (hnn x) hp.le
  rw [hEq]
  have hlt : (∫⁻ x, ENNReal.ofReal ((f x) ^ p) ∂μ) < ∞ :=
    lt_of_le_of_lt h ENNReal.ofReal_lt_top
  rw [htoReal]
  rw [ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < 1 / p)]
  exact hlt

lemma integral_rpow_le_of_lintegral
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {p C : ℝ}
    (hp : 0 < p) (hf : Measurable f) (hnn : ∀ x, 0 ≤ f x) (hC : 0 ≤ C)
    (h : ∫⁻ x, ENNReal.ofReal ((f x) ^ p) ∂μ ≤ ENNReal.ofReal C) :
    ∫ x, (f x) ^ p ∂μ ≤ C := by
  have hpow_meas : Measurable (fun x => (f x) ^ p) :=
    (Real.continuous_rpow_const (le_of_lt hp)).measurable.comp hf
  have hlt : (∫⁻ x, ENNReal.ofReal ((f x) ^ p) ∂μ) < ∞ :=
    lt_of_le_of_lt h ENNReal.ofReal_lt_top
  have hint : Integrable (fun x => (f x) ^ p) μ := by
    refine ⟨hpow_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x => Real.rpow_nonneg (hnn x) p)]
    exact hlt
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => Real.rpow_nonneg (hnn x) p)
    hpow_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC h

end RieszChaos.ProofsB.S10.M1
