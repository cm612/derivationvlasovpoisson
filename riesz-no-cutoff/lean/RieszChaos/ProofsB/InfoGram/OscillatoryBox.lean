module

public import RieszChaos.ProofsB.InfoGram.VelocityGeometry
public import RieszChaos.ProofsB.InfoGram.EncounterPullback

/-! # Uniform crossing volume for the oscillatory data -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set Metric
open scoped ENNReal

noncomputable def infoGram_oscillatoryBox (L ε δ r : ℝ) : Set (Phase × Phase) :=
  infoGram_encounterBox (closedBall (0 : Pos) 1)
    (infoGram_velocitySlice false L ε) (infoGram_velocitySlice true L ε)
    (fun q => infoGram_transverse infoGram_axis (q.1-q.2)) r δ

/-- The coefficient of (r^3) is positive and independent of frequency
whenever the two fixed velocity boxes contain enough full periods. -/
theorem infoGram_oscillatory_box_volume {L ε δ r : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hlen : 8*Real.pi ≤ L*(2*ε)) :
    MeasurableSet (infoGram_oscillatoryBox L ε δ r) ∧
      ENNReal.ofReal (tbW^2*((2*ε)^3/48)^2*δ^3*r^3) ≤
        volume (infoGram_oscillatoryBox L ε δ r) := by
  obtain ⟨hA,hvA⟩ := infoGram_velocity_slice_mass false L ε hL hε hlen
  obtain ⟨hB,hvB⟩ := infoGram_velocity_slice_mass true L ε hL hε hlen
  have he : Measurable (fun q : Pos × Pos => infoGram_transverse infoGram_axis (q.1-q.2)) :=
    (infoGram_transverse_measurable infoGram_axis).comp (measurable_fst.sub measurable_snd)
  obtain ⟨hB₀,hBv⟩ := infoGram_encounter_box_volume (closedBall (0 : Pos) 1) _ _ _ r δ
    hr hδ.le measurableSet_closedBall hA hB he
  refine ⟨hB₀,?_⟩
  unfold infoGram_oscillatoryBox
  rw [hBv,tb_volume_closedBall (0:Pos) zero_le_one]
  simp only [one_pow,one_mul]
  have hW := tbW_pos
  calc
    _ = ENNReal.ofReal tbW * ENNReal.ofReal ((2*ε)^3/48) * ENNReal.ofReal ((2*ε)^3/48) *
      ENNReal.ofReal ((δ*r)^3*tbW) := by
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ ≤ _ := by gcongr

end RieszChaos
