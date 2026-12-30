module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpFixed
public import RieszChaos.ProofsB.StrongProfile.Dilation.SPDilationMain

/-!
# Dilation reduction for the non-Gaussian strong-profile route

The remaining local fixed-point/bootstrap theorem is deliberately not asserted
here.  This module contains only the proved reduction from that local statement.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

namespace RieszChaos.I1

open RieszChaos

/-- Reduction of the local short-time statement to `StrongProfile` on an
arbitrary positive interval, using the production dilation lemma. -/
theorem spExp_exists_strongProfile_of_local
    (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2)
    (h : ∃ (τ : ℝ) (f : ℝ → Phase → ℝ), 0 < τ ∧ f 0 = spExpDatum ∧
      IsClassicalVlasovOnInterval α (τ - 1) f ∧
      (∀ t ∈ profileTimeInterval (τ - 1), ∀ z : Phase, 0 < f t z) ∧
      (∫ z : Phase, f 0 z = 1) ∧
      UniformSchwartz (τ - 1) f ∧
      UniformBoundedLipschitzField α (τ - 1) f ∧
      UniformBoundedLipschitzScore (τ - 1) f ∧
      UniformLogDerivativeBounds (τ - 1) f) :
    ∃ (T : ℝ) (g : ℝ → Phase → ℝ), 0 < T ∧ StrongProfile α T g := by
  obtain ⟨τ, f, hτpos, -, hfclass, hfpos, hfmass, hfsch, hfbl, hfscore, hflog⟩ := h
  let T : ℝ := 1
  have hT : 0 < T := by norm_num
  let μ : ℝ := (τ / (T + 1)) ^ (2 / (α + 1))
  have hτdiv : 0 < τ / (T + 1) := div_pos hτpos (by linarith [show T = 1 from rfl])
  have hμ : 0 < μ := Real.rpow_pos_of_pos hτdiv _
  have hlam_eq : spDilT α μ = τ / (T + 1) := by
    unfold spDilT
    rw [show μ = (τ / (T + 1)) ^ (2 / (α + 1)) from rfl, ← Real.rpow_mul hτdiv.le]
    have hexp : (2 / (α + 1)) * ((α + 1) / 2) = 1 := by field_simp
    rw [hexp, Real.rpow_one]
  have hT_eq : τ / spDilT α μ - 1 = T := by
    rw [hlam_eq]
    field_simp
    ring
  have hfint : Integrable (f 0) := by
    have h0 : (0 : ℝ) ∈ profileTimeInterval (τ - 1) := by
      unfold profileTimeInterval
      constructor <;> linarith
    exact hfclass.integrable 0 h0
  exact ⟨T, spDil α μ f, hT,
    spDil_strongProfile hμ hτpos hT hT_eq hfclass hfpos hfint hfmass hfsch hfbl hfscore hflog⟩

end RieszChaos.I1
