module

public import RieszChaos.Setting.Linearised
public import RieszChaos.Setting.Measures
public import RieszChaos.Proofs.BeApply
public import RieszChaos.Proofs.BeKernel
public import RieszChaos.Proofs.Centring
public import RieszChaos.ProofsB.ZeroSub.Zsp11Kern
public import RieszChaos.ProofsB.ZeroSub.Zsp11Cut

/-!
# zsp_11: analytic input and weighted integrals

`Zsp11Setting` collects the uniform (in `N ≥ 1`, `s ∈ I`) facts about the densities `F N` that the
truncation uses: positivity, smoothness, the score bound, the decay, the field bound and the
weighted marginal bound (the content of `ZspBasic.weight`). The lemmas here turn the lintegral
form of the weight bound into Bochner integrals, and bound the small-density tail.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- Uniform analytic input of the static truncation (constants independent of `N`, `s`). -/
structure Zsp11Setting (α : ℝ) (F : ℕ → ℝ → Phase → ℝ) (I : Set ℝ) : Prop where
  pos : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ I, ∀ z : Phase, 0 < F N s z
  smooth : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ I, ContDiff ℝ 1 (F N s)
  prob : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ I, IsProbabilityMeasure (vlasovMeasure (F N) s)
  score : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ I, ∀ z : Phase,
    ‖velocityScore (F N) s z‖ ≤ C * F N s z ^ (-(1 / 512 : ℝ))
  score_meas : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ I, Measurable (fun z : Phase => velocityScore (F N) s z)
  decay : ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ I, ∀ z : Phase,
    (1 + ‖z‖) ^ (4 : ℕ) * F N s z ≤ A
  field : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ I, ∀ x : Pos, ‖rieszField α (F N) s x‖ ≤ C
  field_meas : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ I, Measurable (fun x : Pos => rieszField α (F N) s x)
  weight : ∀ q : ℝ, 0 ≤ q → q < 1 → ∃ c : ℝ≥0∞, c < ⊤ ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ I,
    (∫⁻ w, ENNReal.ofReal (F N s w ^ (-q)) ∂vlasovMeasure (F N) s) ≤ c ∧
    ∀ g : Pos → ℝ≥0∞, Measurable g → ∀ x : Pos,
      (∫⁻ w, ENNReal.ofReal (F N s w ^ (-q)) * g (x - w.1) ∂vlasovMeasure (F N) s) ≤
        c * ∫⁻ y, g (x - y) * ENNReal.ofReal (RieszChaos.Proofs.bkA y)

/-- A nonnegative measurable function with finite lintegral is integrable, and its Bochner
integral is bounded by the lintegral bound. -/
theorem zsp11_bochner_of_lintegral {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f : Ω → ℝ} (hfm : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) {c : ℝ≥0∞} (hc : c < ⊤)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂ν ≤ c) :
    Integrable f ν ∧ ∫ ω, f ω ∂ν ≤ c.toReal := by
  have hnn : 0 ≤ᵐ[ν] f := Eventually.of_forall hf0
  have hfin : ∫⁻ ω, ENNReal.ofReal (f ω) ∂ν < ⊤ := lt_of_le_of_lt h hc
  have hHF : HasFiniteIntegral f ν := (hasFiniteIntegral_iff_ofReal hnn).mpr hfin
  have hI : Integrable f ν := ⟨hfm.aestronglyMeasurable, hHF⟩
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hfm.aestronglyMeasurable]
  exact ENNReal.toReal_mono hc.ne h

/-- Uniform bound of the weighted marginal `∫ F^(-q) dμ`. -/
theorem zsp11_weight_int {α : ℝ} {F : ℕ → ℝ → Phase → ℝ} {I : Set ℝ}
    (hS : Zsp11Setting α F I) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ I,
      Integrable (fun w : Phase => F N s w ^ (-q)) (vlasovMeasure (F N) s) ∧
      ∫ w, F N s w ^ (-q) ∂(vlasovMeasure (F N) s) ≤ C := by
  obtain ⟨c, hc, hw⟩ := hS.weight q hq0 hq1
  refine ⟨c.toReal, ENNReal.toReal_nonneg, fun N hN s hs => ?_⟩
  have hmeas : Measurable (fun w : Phase => F N s w ^ (-q)) :=
    ((hS.smooth N hN s hs).continuous.measurable).pow_const _
  have hnn : ∀ w : Phase, 0 ≤ F N s w ^ (-q) := fun w =>
    Real.rpow_nonneg (hS.pos N hN s hs w).le _
  exact zsp11_bochner_of_lintegral hmeas hnn hc (((hw N hN s hs).1))

/-- Uniform row bound with the weight `F^(-q)`: `∫ F^(-q)(w) ‖K(x-w)‖ dμ(w) ≤ C`. -/
theorem zsp11_row_int {α : ℝ} {F : ℕ → ℝ → Phase → ℝ} {I : Set ℝ}
    (hS : Zsp11Setting α F I) (hα0 : 0 < α) (hα3 : α < 3) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ I, ∀ x : Pos,
      Integrable (fun w : Phase => F N s w ^ (-q) * ‖RieszChaos.rieszKernel α (x - w.1)‖)
        (vlasovMeasure (F N) s) ∧
      ∫ w, F N s w ^ (-q) * ‖RieszChaos.rieszKernel α (x - w.1)‖ ∂(vlasovMeasure (F N) s) ≤ C := by
  obtain ⟨c, hc, hw⟩ := hS.weight q hq0 hq1
  have hRowC0 : 0 ≤ (∫ u : Pos, zsp11_k α u) + ∫ y : Pos, (1 + ‖y‖) ^ (-(4 : ℝ)) := by
    have h1 : 0 ≤ ∫ u : Pos, zsp11_k α u := integral_nonneg fun u => zsp11_k_nonneg α u
    have h2 : 0 ≤ ∫ y : Pos, (1 + ‖y‖) ^ (-(4 : ℝ)) :=
      integral_nonneg fun y => Real.rpow_nonneg (by positivity) _
    linarith
  set RowC : ℝ := (∫ u : Pos, zsp11_k α u) + ∫ y : Pos, (1 + ‖y‖) ^ (-(4 : ℝ)) with hRowC
  have hKm : Measurable (fun u : Pos => ENNReal.ofReal ‖RieszChaos.rieszKernel α u‖) :=
    ENNReal.measurable_ofReal.comp (RieszChaos.Proofs.pr_rieszKernel_measurable α).norm
  refine ⟨(c * ENNReal.ofReal RowC).toReal, ENNReal.toReal_nonneg, fun N hN s hs x => ?_⟩
  have hmeasF : Measurable (fun w : Phase => F N s w ^ (-q)) :=
    ((hS.smooth N hN s hs).continuous.measurable).pow_const _
  have hmeasK : Measurable (fun w : Phase => ‖RieszChaos.rieszKernel α (x - w.1)‖) :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp
      (measurable_const.sub measurable_fst)).norm
  have hmeas : Measurable (fun w : Phase => F N s w ^ (-q) * ‖RieszChaos.rieszKernel α (x - w.1)‖) :=
    hmeasF.mul hmeasK
  have hnn : ∀ w : Phase, 0 ≤ F N s w ^ (-q) * ‖RieszChaos.rieszKernel α (x - w.1)‖ := fun w =>
    mul_nonneg (Real.rpow_nonneg (hS.pos N hN s hs w).le _) (norm_nonneg _)
  -- the lintegral of the row against the weight
  have hlin : ∫⁻ y : Pos, ENNReal.ofReal ‖RieszChaos.rieszKernel α (x - y)‖ *
      ENNReal.ofReal (RieszChaos.Proofs.bkA y) ≤ ENNReal.ofReal RowC := by
    obtain ⟨hI, _⟩ := zsp11_row hα0 hα3 x
    have hfun : (fun y : Pos => ENNReal.ofReal ‖RieszChaos.rieszKernel α (x - y)‖ *
        ENNReal.ofReal (RieszChaos.Proofs.bkA y)) =
        fun y => ENNReal.ofReal (‖RieszChaos.rieszKernel α (x - y)‖ * (1 + ‖y‖) ^ (-(4 : ℝ))) := by
      funext y
      rw [← ENNReal.ofReal_mul (norm_nonneg _)]
      rfl
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hI]
    · refine ENNReal.ofReal_le_ofReal ?_
      exact (zsp11_row hα0 hα3 x).2
    · exact Eventually.of_forall fun y => mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (by positivity) _)
  have hbound : ∫⁻ w : Phase, ENNReal.ofReal (F N s w ^ (-q) *
      ‖RieszChaos.rieszKernel α (x - w.1)‖) ∂(vlasovMeasure (F N) s) ≤
      c * ENNReal.ofReal RowC := by
    have heq : ∀ w : Phase, ENNReal.ofReal (F N s w ^ (-q) * ‖RieszChaos.rieszKernel α (x - w.1)‖)
        = ENNReal.ofReal (F N s w ^ (-q)) * (fun u : Pos => ENNReal.ofReal ‖RieszChaos.rieszKernel α u‖) (x - w.1) := by
      intro w
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hS.pos N hN s hs w).le _)]
    simp_rw [heq]
    refine le_trans ((hw N hN s hs).2 _ hKm x) ?_
    gcongr
  obtain ⟨hI, hle⟩ := zsp11_bochner_of_lintegral hmeas hnn
    (ENNReal.mul_lt_top hc ENNReal.ofReal_lt_top) hbound
  exact ⟨hI, hle⟩

end RieszChaos.ProofsB
