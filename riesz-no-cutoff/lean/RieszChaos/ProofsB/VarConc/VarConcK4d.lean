module

public import RieszChaos.ProofsB.VarConc.VarConcK4c
public import RieszChaos.ProofsB.VarConc.VarConcD

/-! # K4d: helpers for the assembly of the concentration criterion -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction Topology

namespace RieszChaos.ProofsB

open RieszChaos

/-- The overlap bound at the mesh step `N^{-γ}` tends to zero. -/
lemma conc_eta_tendsto {C γ m : ℝ} (hm0 : 0 < m) (hmω : m ≤ coulombOmega)
    (hmγ : m ≤ γ - coulombOmega) (hC : 0 ≤ C) :
    Tendsto (fun N : ℕ => C * (N : ℝ) ^ (m / 2) * overlapError N ((N : ℝ) ^ (-γ))) atTop
      (𝓝 0) := by
  have hup : ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ (m / 2) * overlapError N ((N : ℝ) ^ (-γ))
      ≤ 2 * C * (N : ℝ) ^ (-(m / 2)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < N := by linarith
    have ha := Real.rpow_le_rpow_of_exponent_le hN1
      (show m / 2 - coulombOmega ≤ -(m / 2) by linarith)
    have hb := Real.rpow_le_rpow_of_exponent_le hN1
      (show m / 2 - γ + coulombOmega ≤ -(m / 2) by linarith)
    have e1 : (N : ℝ) ^ (m / 2) * (N : ℝ) ^ (-coulombOmega)
        = (N : ℝ) ^ (m / 2 - coulombOmega) := by
      rw [← Real.rpow_add hNpos]; congr 1
    have e2 : (N : ℝ) ^ (m / 2) * ((N : ℝ) ^ (-γ) * (N : ℝ) ^ coulombOmega)
        = (N : ℝ) ^ (m / 2 - γ + coulombOmega) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
    unfold overlapError
    calc C * (N : ℝ) ^ (m / 2) * ((N : ℝ) ^ (-coulombOmega) + (N : ℝ) ^ (-γ) * (N : ℝ) ^ coulombOmega)
        = C * ((N : ℝ) ^ (m / 2) * (N : ℝ) ^ (-coulombOmega)
            + (N : ℝ) ^ (m / 2) * ((N : ℝ) ^ (-γ) * (N : ℝ) ^ coulombOmega)) := by ring
      _ = C * ((N : ℝ) ^ (m / 2 - coulombOmega) + (N : ℝ) ^ (m / 2 - γ + coulombOmega)) := by
          rw [e1, e2]
      _ ≤ C * ((N : ℝ) ^ (-(m / 2)) + (N : ℝ) ^ (-(m / 2))) := by gcongr
      _ = 2 * C * (N : ℝ) ^ (-(m / 2)) := by ring
  have hlow : ∀ N : ℕ, 0 ≤ C * (N : ℝ) ^ (m / 2) * overlapError N ((N : ℝ) ^ (-γ)) := by
    intro N
    unfold overlapError
    have h1 : 0 ≤ (N : ℝ) ^ (m / 2) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have h2 : 0 ≤ (N : ℝ) ^ (-coulombOmega) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have h3 : 0 ≤ (N : ℝ) ^ (-γ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have h4 : 0 ≤ (N : ℝ) ^ coulombOmega := Real.rpow_nonneg (Nat.cast_nonneg N) _
    exact mul_nonneg (mul_nonneg hC h1) (add_nonneg h2 (mul_nonneg h3 h4))
  have hmain : Tendsto (fun N : ℕ => 2 * C * (N : ℝ) ^ (-(m / 2))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < m / 2 by linarith)).comp
      tendsto_natCast_atTop_atTop
    have h2 := h.const_mul (2 * C)
    simpa using h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmain
    (Eventually.of_forall hlow) hup

/-- Scaling of an ENNReal inequality: `p * x ≤ q` gives `x ≤ q / p`. -/
lemma conc_scale {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {x : ℝ≥0∞}
    (h : ENNReal.ofReal p * x ≤ ENNReal.ofReal q) : x ≤ ENNReal.ofReal (q / p) := by
  have e : x = ENNReal.ofReal p⁻¹ * (ENNReal.ofReal p * x) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hp.le), inv_mul_cancel₀ hp.ne',
      ENNReal.ofReal_one, one_mul]
  rw [e]
  calc ENNReal.ofReal p⁻¹ * (ENNReal.ofReal p * x)
      ≤ ENNReal.ofReal p⁻¹ * ENNReal.ofReal q := by gcongr
    _ = ENNReal.ofReal (p⁻¹ * q) := (ENNReal.ofReal_mul (inv_nonneg.2 hp.le)).symm
    _ = ENNReal.ofReal (q / p) := by rw [div_eq_inv_mul]

/-- Bad-event bound: if the first interval (centre `c0`, radius `r0`) carries mass `≥ 1 - p`
and `r0 + |c0 - ct| ≤ δ`, then the event `δ < |m - ct|` has mass at most `p`. -/
lemma conc_bad_le {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    (m : α → ℝ) (hm : Measurable m) {ct c0 r0 δ p : ℝ}
    (hδ : r0 + |c0 - ct| ≤ δ) (hmass : 1 - p ≤ P.real {z | |m z - c0| ≤ r0}) :
    P.real {z | δ < |m z - ct|} ≤ p := by
  have hsub : {z | δ < |m z - ct|} ⊆ {z | |m z - c0| ≤ r0}ᶜ := by
    intro z hz
    simp only [mem_setOf_eq] at hz
    simp only [mem_compl_iff, mem_setOf_eq, not_le]
    by_contra hc
    have h2 : |m z - c0| ≤ r0 := not_lt.1 hc
    have h1 : |m z - ct| ≤ |m z - c0| + |c0 - ct| := by
      have := abs_add_le (m z - c0) (c0 - ct)
      simpa using this
    linarith
  have hmeas : MeasurableSet {z | |m z - c0| ≤ r0} :=
    measurableSet_le ((hm.sub_const _).abs) measurable_const
  calc P.real {z | δ < |m z - ct|} ≤ P.real {z | |m z - c0| ≤ r0}ᶜ := measureReal_mono hsub
    _ = 1 - P.real {z | |m z - c0| ≤ r0} := probReal_compl_eq_one_sub hmeas
    _ ≤ p := by linarith

end RieszChaos.ProofsB
