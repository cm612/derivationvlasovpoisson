module

public import ChaosF.Section7.Proofs.ArrExtProbe
public import ChaosF.Section7.Proofs.ArrRepeatSetup
public import ChaosF.Section7.Proofs.ArrRepeatMeas
public import ChaosF.Section7.Proofs.ArrVisitProbe

/-! # Superlevel tests for a random weight determined by the external labels -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

def arr_ExtPrice {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (J : Finset (Fin N))
    (g : Config N → (Fin 2 → Phase) → ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ Measurable (fun p : Config N × (Fin 2 → Phase) => g p.1 p.2) ∧
    (∀ X Y : Config N, (∀ i ∈ J, X i = Y i) → g X = g Y) ∧
    (∀ X w (ξ : Pos), g X (Function.update w 1 ((w 1).1 + scRf N • ξ,(w 1).2)) = g X w) ∧
    ∀ X, (N : ℝ≥0∞)^2 * (∫⁻ w in arr_probe_coarse N F (L.I.from' b) L.I.b L.T'
      (arr_rep_speed F L b (n:=0) (8*logScale N^2)), ENNReal.ofReal (g X w)
        ∂Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw F.E.f (L.I.from' b)) ≤ ENNReal.ofReal M

theorem arr_ext_mark {N : ℕ} {F : Pred} {L : Restart N} {b : Bool} {J : Finset (Fin N)}
    {g : Config N → (Fin 2 → Phase) → ℝ} {M : ℝ} (hg : arr_ExtPrice F L b J g M)
    (r : ℝ) (hr : 0 < r) :
    ∀ X, (N : ℝ≥0∞)^2 * (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw F.E.f (L.I.from' b))
      (arr_probe_coarse N F (L.I.from' b) L.I.b L.T' (n:=0) (fun w =>
        arr_rep_speed F L b (n:=0) (8*logScale N^2) w ∧ ENNReal.ofReal r ≤ ENNReal.ofReal (g X w)))
      ≤ ENNReal.ofReal (M/r) := by
  intro X
  let μ := Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw F.E.f (L.I.from' b)
  let A := arr_probe_coarse N F (L.I.from' b) L.I.b L.T' (arr_rep_speed F L b (n:=0) (8*logScale N^2))
  let H w := ENNReal.ofReal (g X w)
  let B := {w | ENNReal.ofReal r ≤ H w}
  have hH : Measurable H := (hg.2.1.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hB : MeasurableSet B := measurableSet_le measurable_const hH
  suffices (N : ℝ≥0∞)^2 * μ (B ∩ A) ≤ ENNReal.ofReal (M/r) by
    refine le_trans (mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le) this
    exact fun w hw => ⟨hw.1.2,hw.1.1,hw.2⟩
  rw [ENNReal.ofReal_div_of_pos hr,← Measure.restrict_apply hB]
  have hb : μ.restrict A B ≤ (∫⁻ w, H w ∂μ.restrict A) / ENNReal.ofReal r :=
    meas_ge_le_lintegral_div hH.aemeasurable (ENNReal.ofReal_pos.mpr hr).ne'
      ENNReal.ofReal_ne_top
  exact (mul_le_mul_of_nonneg_left hb bot_le).trans (by
    rw [← mul_div_assoc]
    exact ENNReal.div_le_div_right (hg.2.2.2.2 X) _)

end ChaosF.Proofs
