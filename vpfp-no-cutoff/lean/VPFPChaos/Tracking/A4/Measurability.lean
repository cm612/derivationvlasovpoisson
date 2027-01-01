module

public import VPFPChaos.Tracking.A4.FlowAdapter
public import VPFPChaos.Tracking.A4.KernelBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A4 support: measurability, boundedness and continuity of the backward function `u`

The frozen A4 interface defines `trkA4_u` as a Bochner integral over the noise law `W`
of `J_a(y - (Φ s t z w)_t)`.  This file checks that this integral is genuine under
`trkA4_Flow` and `IsWienerMeasure W`: the integrand is `W`-aemeasurable and uniformly
bounded by `C a⁻²`, so `u` is bounded and continuous in the phase variable `z`.
Continuity in `z` uses `trkA4_end_continuous` and dominated convergence over the
probability measure `W`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Pointwise form of `trkA4_u` through the endpoint map. -/
lemma trkA4_u_apply (φ : Pos → ℝ) (a : ℝ) (W : Measure C(ℝ≥0, Pos))
    (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase) (s t : ℝ) (y : Pos) (k : Fin 3)
    (z : Phase) :
    trkA4_u φ a W Φ s t y k z =
      ∫ w : C(ℝ≥0, Pos), trkA4_Ja φ a y ((trkA4_end Φ w s t z).1) k ∂W := rfl

/-- The integrand of `trkA4_u` at fixed phase is `W`-aemeasurable. -/
lemma trkA4_u_integrand_aemeasurable {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {ν T : ℝ} {E : ℝ → Pos → Pos} {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (y : Pos) (k : Fin 3) (z : Phase) :
    AEMeasurable (fun w : C(ℝ≥0, Pos) =>
      trkA4_Ja φ a y ((trkA4_end Φ w s t z).1) k) W := by
  have hcont : Continuous (fun x : Pos => trkA4_Ja φ a y x k) :=
    trkA4_Ja_continuous hφ ha y k
  have hae0 : AEMeasurable (fun w : C(ℝ≥0, Pos) => (Φ s t z w) t) W :=
    hΦ.aemeasurable s t hs hst htT z
  have hae : AEMeasurable (fun w : C(ℝ≥0, Pos) => (Φ s t z w t).1) W :=
    continuous_fst.measurable.comp_aemeasurable hae0
  have hae' : AEMeasurable (fun w : C(ℝ≥0, Pos) => (trkA4_end Φ w s t z).1) W := by
    simpa [trkA4_end, Function.comp_def] using hae
  exact hcont.measurable.comp_aemeasurable hae'

/-- The integrand of `trkA4_u` is bounded by `C a⁻²`, uniformly in the noise. -/
lemma trkA4_u_integrand_bound {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a →
      ∀ (_W : Measure C(ℝ≥0, Pos))
        (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase) (s t : ℝ) (y : Pos) (k : Fin 3)
        (z : Phase) (w : C(ℝ≥0, Pos)),
        ‖trkA4_Ja φ a y ((trkA4_end Φ w s t z).1) k‖ ≤ C * a ^ (-(2 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := trkA4_Ja_bound hφ
  refine ⟨C, hC0, fun a ha W Φ s t y k z w => ?_⟩
  exact hC a ha y ((trkA4_end Φ w s t z).1) k

/-- The backward function `u` is well-defined and uniformly bounded by `C a⁻²`. -/
lemma trkA4_u_bound {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {ν T : ℝ} {E : ℝ → Pos → Pos} {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W)
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (y : Pos) (k : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      ‖trkA4_u φ a W Φ s t y k z‖ ≤ C * a ^ (-(2 : ℝ)) := by
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  obtain ⟨C, hC0, hC⟩ := trkA4_Ja_bound hφ
  refine ⟨C, hC0, fun z => ?_⟩
  let f : C(ℝ≥0, Pos) → ℝ := fun w =>
    trkA4_Ja φ a y ((trkA4_end Φ w s t z).1) k
  have hf_ae : AEStronglyMeasurable f W :=
    (trkA4_u_integrand_aemeasurable hφ ha hΦ hs hst htT y k z).aestronglyMeasurable
  have hf_int : Integrable f W :=
    Integrable.of_bound hf_ae (C * a ^ (-(2 : ℝ))) (Filter.Eventually.of_forall (fun w => hC a ha y ((trkA4_end Φ w s t z).1) k))
  have hconst_int : Integrable (fun _ : C(ℝ≥0, Pos) => C * a ^ (-(2 : ℝ))) W :=
    integrable_const _
  have hbound : ‖trkA4_u φ a W Φ s t y k z‖ = ‖∫ w, f w ∂W‖ := by
    rw [trkA4_u_apply]
  rw [hbound]
  calc ‖∫ w, f w ∂W‖ ≤ ∫ w, ‖f w‖ ∂W := norm_integral_le_integral_norm f
    _ ≤ ∫ _ : C(ℝ≥0, Pos), C * a ^ (-(2 : ℝ)) ∂W := by
        refine integral_mono hf_int.norm hconst_int (fun w => ?_)
        exact hC a ha y ((trkA4_end Φ w s t z).1) k
    _ = C * a ^ (-(2 : ℝ)) * W.real Set.univ := by
        rw [integral_const, smul_eq_mul, mul_comm]
    _ = C * a ^ (-(2 : ℝ)) := by
        rw [probReal_univ, mul_one]

/-- Continuity in the phase variable `z` of the backward function `u`. -/
lemma trkA4_u_continuous {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {ν T C₀ : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (y : Pos) (k : Fin 3) :
    Continuous (fun z : Phase => trkA4_u φ a W Φ s t y k z) := by
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  obtain ⟨C, hC0, hC⟩ := trkA4_Ja_bound hφ
  let F : Phase → C(ℝ≥0, Pos) → ℝ := fun z w =>
    trkA4_Ja φ a y ((trkA4_end Φ w s t z).1) k
  have hF_meas : ∀ z : Phase, AEStronglyMeasurable (F z) W := fun z =>
    (trkA4_u_integrand_aemeasurable hφ ha hΦ hs hst htT y k z).aestronglyMeasurable
  have hF_bound : ∀ z : Phase, ∀ᵐ w ∂W, ‖F z w‖ ≤ C * a ^ (-(2 : ℝ)) := fun z =>
    Filter.Eventually.of_forall (fun w => hC a ha y ((trkA4_end Φ w s t z).1) k)
  have hbound_int : Integrable (fun _ : C(ℝ≥0, Pos) => C * a ^ (-(2 : ℝ))) W :=
    integrable_const _
  have hF_cont : ∀ᵐ w ∂W, Continuous fun z : Phase => F z w := by
    filter_upwards with w
    have hend : Continuous (fun z : Phase => trkA4_end Φ w s t z) :=
      trkA4_end_continuous hT hν hE_meas hE_bdd hE_lip hΦ w hs hst htT
    have hfst : Continuous (fun z : Phase => (trkA4_end Φ w s t z).1) :=
      continuous_fst.comp hend
    exact (trkA4_Ja_continuous hφ ha y k).comp hfst
  have hmain : Continuous (fun z : Phase => ∫ w, F z w ∂W) :=
    continuous_of_dominated hF_meas hF_bound hbound_int hF_cont
  simpa [trkA4_u, F, trkA4_end] using hmain

end VPFPChaos.Tracking.A4
