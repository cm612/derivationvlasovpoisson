module

public import VPFPChaos.Tracking.R3.RealNorms
public import VPFPChaos.Limit.Minkowski
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Block R3: normalized `ℓᵖ` norm and Minkowski's inequality for time integrals

`avgNorm p` is the `L^p` norm for counting measure on `Fin N`.  Minkowski's integral
inequality therefore bounds the normalized `ℓᵖ` norm of a time integral of functions
by the time integral of the normalized `ℓᵖ` norms.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R3

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface

/-- Splitting the normalization factor out of `avgNorm`. -/
lemma trkR3_avgNorm_eq_mul_raw {N : ℕ} {p : ℝ} (hp : 0 ≤ 1 / p) (u : Fin N → ℝ≥0∞) :
    avgNorm p u = ((N : ℝ≥0∞)⁻¹) ^ (1 / p) * (∑ i : Fin N, u i ^ p) ^ (1 / p) := by
  unfold avgNorm
  exact ENNReal.mul_rpow_of_nonneg _ _ hp

/-- Measurability of `(t,i) ↦ f i t` from measurability of each section. -/
lemma trkR3_measurable_uncurry_fin {N : ℕ} {α : Type} [MeasurableSpace α]
    {f : Fin N → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable (Function.uncurry f) := by
  classical
  have hsum : Measurable (fun q : Fin N × α =>
      ∑ i : Fin N, if q.1 = i then f i q.2 else 0) := by
    refine Finset.measurable_sum (s := Finset.univ) (fun i _ => ?_)
    have hset : MeasurableSet {q : Fin N × α | q.1 = i} :=
      (measurableSet_singleton i).preimage measurable_fst
    exact Measurable.ite hset ((hf i).comp measurable_snd) measurable_const
  convert hsum using 1
  funext q
  have hsingle : (∑ i : Fin N, if q.1 = i then f i q.2 else 0) = f q.1 q.2 := by
    rw [Finset.sum_eq_single q.1]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  exact hsingle.symm

/-- Minkowski's inequality for the normalized `ℓᵖ` norm of time integrals. -/
lemma trkR3_avgNorm_lintegral_le {N : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {α : Type} [MeasurableSpace α] (ν : Measure α) [SFinite ν]
    {f : Fin N → α → ℝ≥0∞}
    (hF : Measurable (Function.uncurry f)) :
    avgNorm p (fun i : Fin N => ∫⁻ t, f i t ∂ν) ≤
      ∫⁻ t, avgNorm p (fun i : Fin N => f i t) ∂ν := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpinv : 0 ≤ 1 / p := by positivity
  let c : ℝ≥0∞ := (N : ℝ≥0∞)⁻¹
  let F : α → Fin N → ℝ≥0∞ := fun t i => f i t
  have hFm : Measurable (Function.uncurry F) := by
    have h := hF.comp measurable_swap
    convert h using 1
    ext q
    rfl
  have hm := minkowski_integral (μ := Measure.count) (ν := ν) (F := F) hFm hp
  have hsumL : ∀ u : Fin N → ℝ≥0∞,
      (∫⁻ i : Fin N, u i ^ p ∂Measure.count) = ∑ i : Fin N, u i ^ p := by
    intro u
    rw [lintegral_count]
    simp [tsum_fintype]
  simp only [F, hsumL] at hm
  have hraw_meas : Measurable (fun t : α => (∑ i : Fin N, (f i t) ^ p) ^ (1 / p)) := by
    have hsum : Measurable (fun t : α => ∑ i : Fin N, (f i t) ^ p) := by
      refine Finset.measurable_sum (s := Finset.univ) (fun i _ => ?_)
      have hi : Measurable (fun t : α => f i t) := by
        have hpair : Measurable (fun t : α => (i, t)) :=
          (measurable_const : Measurable fun _ : α => (i : Fin N)).prodMk measurable_id
        have h := hF.comp hpair
        simpa [Function.uncurry, Function.comp_def] using h
      exact hi.pow_const p
    exact (ENNReal.continuous_rpow_const (y := 1 / p)).measurable.comp hsum
  calc avgNorm p (fun i : Fin N => ∫⁻ t, f i t ∂ν)
      = c ^ (1 / p) * (∑ i : Fin N, (∫⁻ t, f i t ∂ν) ^ p) ^ (1 / p) :=
        trkR3_avgNorm_eq_mul_raw hpinv _
    _ ≤ c ^ (1 / p) * ∫⁻ t, (∑ i : Fin N, (f i t) ^ p) ^ (1 / p) ∂ν := by
        gcongr
    _ = ∫⁻ t, c ^ (1 / p) * (∑ i : Fin N, (f i t) ^ p) ^ (1 / p) ∂ν :=
        (lintegral_const_mul _ hraw_meas).symm
    _ = ∫⁻ t, avgNorm p (fun i : Fin N => f i t) ∂ν := by
        congr 1
        ext t
        exact (trkR3_avgNorm_eq_mul_raw hpinv _).symm

end VPFPChaos.Tracking.R3
