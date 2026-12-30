module

public import RieszChaos.ProofsB.Dense.ShortFrame
public import RieszChaos.ProofsB.SoftVlasovFrameCore

/-! # The supplied smooth fixed datum has the genuine short-time Vlasov frame -/

@[expose] public section
namespace RieszChaos.ProofsB

/-- The fixed-data and soft Coulomb formulations have the same actual
closed time window, classical equation, and first two decay orders. -/
theorem dense_smooth_to_soft {T : ℝ} {x : FixedDatumRaw} (hx : IsSmoothFixedDatum T x) :
    SoftProfileCoulomb T (fixedDatumProfile x) := by
  let f := fixedDatumProfile x
  have h0 : (0:ℝ)∈fixedTimeInterval T := ⟨le_rfl,hx.hT.le⟩
  exact ⟨hx.positive 0 h0,hx.mass_one 0 h0,
    ⟨hx.classical.contDiffOn,hx.classical.integrable,hx.classical.spatialDensity_integrable,
      hx.classical.field_integrable,hx.classical.equation⟩,
    ⟨hx.classical.contDiffOn,hx.contDiff_time,fun j _ k=>hx.rapid_decay j k⟩,
    ⟨hx.field_boundedLipschitz.bounded,hx.field_boundedLipschitz.lipschitz⟩,
    ⟨hx.score_boundedLipschitz.bounded,hx.score_boundedLipschitz.lipschitz⟩⟩

theorem dense_smooth_datum_frame {T : ℝ} {x : FixedDatumRaw} (hx : IsSmoothFixedDatum T x) :
    ∃ Φ : ℝ→ℝ→Phase→Phase,
      DenseShortFrame 2 T (fixedDatumProfile x) Φ ∧
      SoftVlasovFrameFields T (fixedDatumProfile x) Φ := by
  obtain ⟨Φ,H⟩ := softVlasovFrame_fields (dense_smooth_to_soft hx) hx.hT
  exact ⟨Φ,⟨H.identity,H.composition,H.deriv⟩,H⟩

end RieszChaos.ProofsB
