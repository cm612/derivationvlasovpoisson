module

public import ChaosF.Final.Proofs.ThpEn3
public import CoulombCutoff.Infra.VP.Apriori.Frame
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Filter Topology Metric
/-- Uniform kinetic energy bound on `[0, T₀]` (M, assembly): `KE(t) ≤ K(ω, c, M, B)`. Hint:
`energy_identity`; `ω = 1`: `KE(t) ≤ KE(0) + 2U(0)`, `coulombEnergy_nonneg`; `ω = -1`:
`KE(t) ≤ KE(0) + 2U(t) ≤ K₀ + 2C√(1 + KE(t))`, solve the quadratic in `√(1 + KE)`;
`U(0) ≤ C √(1 + K₀)`, `K₀ = 2M/c²` (`TheTail.kinetic_le`), `F = A` from
`TheTail.exists_le_exp`. -/
theorem IsVPFlowOn.kinetic_le {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (c M B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ) (T₀ : ℝ) (G : ℝ → Pos → Pos)
      (φ : ℝ → ℝ → Phase → Phase), TheTail c M B fin → IsVPFlowOn ω f fin T₀ G φ →
      ∀ t ∈ Icc 0 T₀, kineticEnergy f t ≤ K := by
  obtain ⟨A, hA0, hA⟩ := TheTail.exists_le_exp c M B
  obtain ⟨CU, hCU⟩ := coulombEnergy_le_sqrt hA0.le
  set K₀ : ℝ := 2 * M / c ^ 2 with hK₀
  set C' : ℝ := |CU| with hC'
  have hC'0 : 0 ≤ C' := abs_nonneg _
  refine ⟨|K₀| + 2 * C' * Real.sqrt (1 + |K₀|) + (4 * C' ^ 2 + 2 * |K₀| + 1), by positivity,
    fun fin f T₀ G φ hfin hfl t ht => ?_⟩
  have hfacts : ∀ s ∈ Icc 0 T₀, coulombEnergy f s ≤ C' * Real.sqrt (1 + kineticEnergy f s) ∧
      0 ≤ coulombEnergy f s ∧ 0 ≤ kineticEnergy f s := by
    intro s hs
    obtain ⟨hf0, hfi, -, -, -⟩ := hfl.mass hfin hs
    have hfle : ∀ z, f s z ≤ A := fun z => by
      rw [hfl.transport s hs z]
      refine (hA fin hfin _).trans ?_
      have : Real.exp (-(c * ‖(φ 0 s z).2‖)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [hfin.c_pos, norm_nonneg (φ 0 s z).2])
      nlinarith
    have hU := hCU f s hf0 hfle hfi (hfl.integral_slice_eq_one hfin hs)
      (hfl.integrable_kinetic hfin hs)
    have hKE0 : 0 ≤ kineticEnergy f s := integral_nonneg fun z => by have := hf0 z; positivity
    exact ⟨hU.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)),
      coulombEnergy_nonneg f s hf0, hKE0⟩
  have h0 : (0:ℝ) ∈ Icc 0 T₀ := ⟨le_rfl, hfl.nonneg_T⟩
  obtain ⟨hU0, hU0', hK00⟩ := hfacts 0 h0
  obtain ⟨hUt, hUt', hKt0⟩ := hfacts t ht
  have hKE0 : kineticEnergy f 0 ≤ K₀ := by
    have : kineticEnergy f 0 = ∫ z, ‖z.2‖ ^ 2 * fin z := by
      unfold kineticEnergy; congr 1; funext z; rw [hfl.transport 0 h0 z, hfl.self]
    rw [this]; exact (TheTail.kinetic_le hfin).2
  have hE := hfl.energy_identity hω hfin ht
  have hsq0 : Real.sqrt (1 + kineticEnergy f 0) ≤ Real.sqrt (1 + |K₀|) :=
    Real.sqrt_le_sqrt (by linarith [le_abs_self K₀])
  have hK₀a := le_abs_self K₀
  have hsq1 : 0 ≤ Real.sqrt (1 + |K₀|) := Real.sqrt_nonneg _
  rcases hω with rfl | rfl
  · have h1 : kineticEnergy f t ≤ kineticEnergy f 0 + 2 * coulombEnergy f 0 := by linarith
    have h2 : coulombEnergy f 0 ≤ C' * Real.sqrt (1 + |K₀|) :=
      hU0.trans (mul_le_mul_of_nonneg_left hsq0 hC'0)
    nlinarith [sq_nonneg C', abs_nonneg K₀]
  · have h1 : kineticEnergy f t ≤ K₀ + 2 * coulombEnergy f t := by linarith
    set y := Real.sqrt (1 + kineticEnergy f t) with hy
    have hy2 : y ^ 2 = 1 + kineticEnergy f t := Real.sq_sqrt (by linarith)
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (y - 2 * C'), mul_nonneg hC'0 hsq1]


end CoulombCutoff.Thp
