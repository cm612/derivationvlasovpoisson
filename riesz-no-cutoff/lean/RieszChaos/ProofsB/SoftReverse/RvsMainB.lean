module

public import RieszChaos.ProofsB.SoftReverse.RvsMainA
public import RieszChaos.ProofsB.SoftReverse.RvsDensL1
public import RieszChaos.ProofsB.SoftReverse.RvsTvLimit
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- `E[f | 𝓕]` is bounded by `C` a.e. if `f` is. -/
lemma rvs_condExp_bdd {Ω : Type*} {m m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ m0) (f : Ω → ℝ) (hf : Integrable f μ) {C : ℝ} (h : ∀ᵐ ω ∂μ, |f ω| ≤ C) :
    ∀ᵐ ω ∂μ, |μ[f | m] ω| ≤ C := by
  have hup : μ[f | m] ≤ᵐ[μ] μ[fun _ => C | m] :=
    condExp_mono hf (integrable_const C) (h.mono fun ω hω => (abs_le.1 hω).2)
  have hlo : μ[fun _ => -C | m] ≤ᵐ[μ] μ[f | m] :=
    condExp_mono (integrable_const (-C)) hf (h.mono fun ω hω => (abs_le.1 hω).1)
  rw [condExp_const hm] at hup
  rw [condExp_const hm] at hlo
  filter_upwards [hup, hlo] with ω h1 h2
  exact abs_le.2 ⟨h2, h1⟩

/-- Mass one gives integrability. -/
lemma rvs_integrable_of_mass_one {Ω : Type*} [MeasurableSpace Ω] (G : Measure Ω) (ρ : Ω → ℝ)
    (hρ1 : ∫ ω, ρ ω ∂G = 1) : Integrable ρ G := by
  by_contra h
  rw [integral_undef h] at hρ1
  norm_num at hρ1

/-- The `F`-mass of a set is the `ρ`-integral over it. -/
lemma rvs_wd_toReal {Ω : Type*} [MeasurableSpace Ω] (G : Measure Ω) (ρ : Ω → ℝ)
    (hρ0 : ∀ ω, 0 ≤ ρ ω) (hint : Integrable ρ G) {S : Set Ω} (hS : MeasurableSet S) :
    (rvsWD G ρ S).toReal = ∫ ω in S, ρ ω ∂G := by
  unfold rvsWD
  rw [withDensity_apply _ hS]
  rw [← ofReal_integral_eq_lintegral_ofReal hint.restrict (ae_of_all _ hρ0)]
  exact ENNReal.toReal_ofReal (setIntegral_nonneg hS fun ω _ => hρ0 ω)

/-- L² → L¹ on probability spaces (AM–GM with a free scale η). -/
lemma rvs_l1_of_l2 {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (G : (N : ℕ) → Measure (Ω N)) [∀ N, IsProbabilityMeasure (G N)]
    (f : (N : ℕ) → Ω N → ℝ) (hfm : ∀ N, AEStronglyMeasurable (f N) (G N))
    (hf2 : ∀ N, Integrable (fun ω => f N ω ^ 2) (G N))
    (hL2 : Tendsto (fun N => ∫ ω, f N ω ^ 2 ∂(G N)) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ ω, |f N ω| ∂(G N)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hsq := (Metric.tendsto_nhds.1 hL2) (η ^ 2) (by positivity)
  filter_upwards [hsq] with N hN
  rw [Real.dist_eq, sub_zero] at hN
  have hnn : 0 ≤ ∫ ω, f N ω ^ 2 ∂(G N) := integral_nonneg fun ω => sq_nonneg _
  have hsq_lt : ∫ ω, f N ω ^ 2 ∂(G N) < η ^ 2 := by
    rw [abs_of_nonneg hnn] at hN; exact hN
  have hI1 : Integrable (fun ω => |f N ω|) (G N) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hf2 N))
      (continuous_abs.comp_aestronglyMeasurable (hfm N))
      (ae_of_all _ fun ω => ?_)
    have : |f N ω| ≤ 1 + f N ω ^ 2 := by
      nlinarith [sq_abs (f N ω), abs_nonneg (f N ω), sq_nonneg (|f N ω| - 1)]
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    simpa using this
  have hpt : ∀ ω, |f N ω| ≤ η / 2 + f N ω ^ 2 / (2 * η) := by
    intro ω
    have h2η : 0 < 2 * η := by positivity
    rw [← sub_nonneg]
    have : η / 2 + f N ω ^ 2 / (2 * η) - |f N ω| = (|f N ω| - η) ^ 2 / (2 * η) := by
      field_simp
      nlinarith [sq_abs (f N ω)]
    rw [this]; positivity
  have hint : ∫ ω, |f N ω| ∂(G N)
      ≤ ∫ ω, (η / 2 + f N ω ^ 2 / (2 * η)) ∂(G N) :=
    integral_mono hI1 ((integrable_const _).add ((hf2 N).div_const _)) hpt
  rw [integral_add (integrable_const _) ((hf2 N).div_const _), integral_const,
    integral_div] at hint
  simp only [probReal_univ, one_smul] at hint
  have hfrac : (∫ ω, f N ω ^ 2 ∂(G N)) / (2 * η) < η / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hnonneg : 0 ≤ ∫ ω, |f N ω| ∂(G N) := integral_nonneg fun ω => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- **Total-variation limit (G7c-B).** -/
theorem rvs_main_tv {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (𝓕 : (j : ℕ) → MeasurableSpace (Ω j)) {mΩ : (j : ℕ) → MeasurableSpace (Ω j)}
    (G : (j : ℕ) → Measure (Ω j)) [∀ j, IsProbabilityMeasure (G j)]
    (h𝓕 : ∀ j, 𝓕 j ≤ mΩ j)
    (ρ : (j : ℕ) → Ω j → ℝ) (hρ : ∀ j, Measurable (ρ j))
    (hρ0 : ∀ j ω, 0 ≤ ρ j ω) (hρ1 : ∀ j, ∫ ω, ρ j ω ∂(G j) = 1)
    (X : (j : ℕ) → Ω j → ℝ) (hX : ∀ j, Measurable (X j))
    (A : ℕ → ℝ) (hA1 : ∀ j, 1 ≤ A j) (hA : Tendsto A atTop atTop)
    (V : (j : ℕ) → Ω j → ℝ) (hV : ∀ j, Measurable (V j)) (hV0 : ∀ j ω, 0 ≤ V j ω)
    (hVb : ∀ j, ∃ K, ∀ ω, |V j ω| ≤ K)
    (hlog : ∀ ε > 0, Tendsto (fun j =>
      (rvsWD (G j) (ρ j) {ω | 0 < ρ j ω ∧ ε < |Real.log (ρ j ω) - X j ω|}).toReal) atTop (𝓝 0))
    (hbig : Tendsto (fun j =>
      (rvsWD (G j) (ρ j) {ω | (1 / 2) * Real.log (A j) < Real.log (ρ j ω)}).toReal)
        atTop (𝓝 0))
    (hWlim : Tendsto (fun j => ∫ ω, rvsTruncGA (A j) (X j ω) ∂(G j)) atTop (𝓝 1))
    (hL2 : Tendsto (fun j => ∫ ω, (condExp (𝓕 j) (G j)
        (fun ω => rvsTruncGA (A j) (X j ω)) ω - V j ω) ^ 2 ∂(G j)) atTop (𝓝 0)) :
    Tendsto (fun j => |@tvDistPaper (Ω j) (𝓕 j) ((G j).trim (h𝓕 j))
        (((G j).withDensity fun ω => ENNReal.ofReal (ρ j ω)).trim (h𝓕 j))
        - ∫ ω, max (1 - V j ω) 0 ∂(G j)|) atTop (𝓝 0) := by
  have hWm : ∀ j, Measurable (fun ω => rvsTruncGA (A j) (X j ω)) := fun j =>
    ((rvsTruncGA_contDiff (A j)).continuous.measurable).comp (hX j)
  have hWb : ∀ j ω, |rvsTruncGA (A j) (X j ω)| ≤ 2 * A j := fun j ω => by
    have h0 := rvsTruncGA_nonneg (hA1 j) (X j ω)
    have h2 := (rvsTruncScale_spec (hA1 j)).2.2.2.1 (X j ω)
    rw [abs_of_nonneg h0]
    linarith [h2.2, min_le_right (Real.exp (X j ω)) (2 * A j)]
  have hWint : ∀ j, Integrable (fun ω => rvsTruncGA (A j) (X j ω)) (G j) := fun j =>
    (integrable_const (2 * A j)).mono' (hWm j).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hWb j ω)
  have hVint : ∀ j, Integrable (V j) (G j) := fun j => by
    obtain ⟨K, hK⟩ := hVb j
    exact (integrable_const K).mono' (hV j).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hK ω)
  -- L¹ error of the ratio, from the ratio lemma and rvs_l1
  have hl1 : Tendsto (fun j => ∫ ω, |rvsTruncGA (A j) (X j ω) - ρ j ω| ∂(G j)) atTop (𝓝 0) :=
    rvs_l1 G ρ (fun j ω => rvsTruncGA (A j) (X j ω)) hρ hρ0 hρ1 hWm
      (fun j ω => rvsTruncGA_nonneg (hA1 j) _) hWint hWlim (fun ε hε => by
        refine (rvs_main_ratio G ρ hρ hρ0 hρ1 X A hA hlog hbig ε hε).congr (fun j => ?_)
        have hS : MeasurableSet {ω | ε * ρ j ω < |rvsTruncGA (A j) (X j ω) - ρ j ω|} :=
          measurableSet_lt (measurable_const.mul (hρ j))
            (continuous_abs.measurable.comp ((hWm j).sub (hρ j)))
        exact (rvs_wd_toReal (G j) (ρ j) (hρ0 j)
          (rvs_integrable_of_mass_one (G j) (ρ j) (hρ1 j)) hS))
  -- the conditional-expectation error is bounded in L²
  have hfm : ∀ j, AEStronglyMeasurable
      (fun ω => condExp (𝓕 j) (G j) (fun ω => rvsTruncGA (A j) (X j ω)) ω - V j ω) (G j) :=
    fun j => (((stronglyMeasurable_condExp (m := 𝓕 j)).mono (h𝓕 j)).aestronglyMeasurable).sub
      (hV j).aestronglyMeasurable
  have hf2 : ∀ j, Integrable (fun ω =>
      (condExp (𝓕 j) (G j) (fun ω => rvsTruncGA (A j) (X j ω)) ω - V j ω) ^ 2) (G j) := by
    intro j
    obtain ⟨K, hK⟩ := hVb j
    have hcb := rvs_condExp_bdd (G j) (h𝓕 j) (fun ω => rvsTruncGA (A j) (X j ω))
      (hWint j) (ae_of_all _ (hWb j))
    refine (integrable_const ((2 * A j + K) ^ 2)).mono' ((hfm j).pow 2) ?_
    filter_upwards [hcb] with ω hω
    have hb := (abs_sub _ _).trans (add_le_add hω (hK ω))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hl2 := rvs_l1_of_l2 G
    (fun j ω => condExp (𝓕 j) (G j) (fun ω => rvsTruncGA (A j) (X j ω)) ω - V j ω) hfm hf2 hL2
  exact rvs_tv_limit 𝓕 G h𝓕 ρ (fun j ω => rvsTruncGA (A j) (X j ω)) V hρ hρ0 hρ1 hWint hVint
    hl1 hl2

end RieszChaos.ProofsB
