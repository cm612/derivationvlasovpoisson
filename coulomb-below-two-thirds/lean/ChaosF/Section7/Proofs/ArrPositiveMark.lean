module

public import ChaosF.Section7.Proofs.ArrProbeSets
public import ChaosF.Section7.RestartDefs

/-! # Positive weights tested by dyadic superlevel sets -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 MeasureTheory Classical
open scoped ENNReal

def arr_Positive {N n : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (g : (Fin (n+2) → Phase) → ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∃ (H : (Fin (n+2) → Phase) → ℝ≥0∞) (Q : (Fin (n+2) → Phase) → Prop),
    Measurable H ∧ MeasurableSet {w | Q w} ∧
    (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → 0 < g w →
      let w' := Function.update w 1 ((w 1).1 + scRf N • ξ,(w 1).2)
      Q w' ∧ ENNReal.ofReal (g w) ≤ H w') ∧
    (N : ℝ≥0∞)^(n+2) * (∫⁻ w in arr_probe_coarse N F (L.I.from' b) L.I.b L.T' Q,
      H w ∂Measure.pi fun _ : Fin (n+2) => RepulsiveChaos.markLaw F.E.f (L.I.from' b)) ≤
      ENNReal.ofReal M

theorem arr_positive_mark {N n : ℕ} {F : Pred} {L : Restart N} {b : Bool}
    {g : (Fin (n+2) → Phase) → ℝ} {M : ℝ}
    (h : arr_Positive F L b g M) (r : ℝ) (hr : 0 < r) :
    ∃ Q' : (Fin (n+2) → Phase) → Prop, MeasurableSet {w | Q' w} ∧
      (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → r ≤ g w →
        Q' (Function.update w 1 ((w 1).1 + scRf N • ξ,(w 1).2))) ∧
      (N : ℝ≥0∞)^(n+2) * (Measure.pi fun _ : Fin (n+2) =>
        RepulsiveChaos.markLaw F.E.f (L.I.from' b))
          (arr_probe_coarse N F (L.I.from' b) L.I.b L.T' Q') ≤ ENNReal.ofReal (M/r) := by
  obtain ⟨_,H,Q,hH,hQ,hshift,hm⟩ := h
  let μ := Measure.pi fun _ : Fin (n+2) => RepulsiveChaos.markLaw F.E.f (L.I.from' b)
  let A := arr_probe_coarse N F (L.I.from' b) L.I.b L.T' Q
  let B := {w | ENNReal.ofReal r ≤ H w}
  have hB : MeasurableSet B := measurableSet_le measurable_const hH
  let Q' w := Q w ∧ ENNReal.ofReal r ≤ H w
  refine ⟨Q',hQ.inter hB,?_,?_⟩
  · intro w ξ hξ hw
    obtain ⟨hq,he⟩ := hshift w ξ hξ (hr.trans_le hw)
    exact ⟨hq,(ENNReal.ofReal_le_ofReal hw).trans he⟩
  have he : arr_probe_coarse N F (L.I.from' b) L.I.b L.T' Q' = B ∩ A := by
    ext w
    simp only [arr_probe_coarse,Q',A,B,mem_inter_iff,mem_setOf_eq]
    tauto
  rw [he,ENNReal.ofReal_div_of_pos hr]
  change _ * μ (B ∩ A) ≤ _
  rw [← Measure.restrict_apply hB]
  have hb : μ.restrict A B ≤ (∫⁻ w, H w ∂μ.restrict A) / ENNReal.ofReal r :=
    meas_ge_le_lintegral_div hH.aemeasurable (ENNReal.ofReal_pos.mpr hr).ne'
      ENNReal.ofReal_ne_top
  exact (mul_le_mul_of_nonneg_left hb bot_le).trans (by
    rw [← mul_div_assoc]
    exact ENNReal.div_le_div_right hm _)

end ChaosF.Proofs
