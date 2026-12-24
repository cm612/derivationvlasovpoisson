module
public import ThermalChaos.Setting.Law
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

@[expose] public section
namespace ThermalChaos.ChaosProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem conditioned_probability {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (G : Set α) (hpos : 0 < μ G) : IsProbabilityMeasure (conditioned μ G) := by
  constructor
  rw [conditioned,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)]

/-- Conditioning costs exactly the omitted probability before pushforward, and at most
that much after pushforward, in the half-L¹ convention. The common submeasure is
the pushforward of the restriction. -/
theorem tv_map_conditioned_le {α β' : Type*} [MeasurableSpace α] [MeasurableSpace β'] (μ : Measure α)
    [IsProbabilityMeasure μ] (G : Set α) (hG : MeasurableSet G) (hpos : 0 < μ G) (f : α → β')
    (hf : Measurable f) (ν : Measure β') [IsProbabilityMeasure ν] :
    tvDist (μ.map f) ν / 2 ≤ tvDist ((conditioned μ G).map f) ν / 2 + (μ Gᶜ).toReal := by
  let P := μ.map f
  let R := (μ.restrict G).map f
  let Q := (conditioned μ G).map f
  letI : IsProbabilityMeasure (conditioned μ G) := conditioned_probability μ G hpos
  letI : IsProbabilityMeasure P := ⟨by change μ.map f univ = 1; rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ]⟩
  letI : IsProbabilityMeasure Q := ⟨by change (conditioned μ G).map f univ = 1; rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hRP : R ≤ P := Measure.map_mono Measure.restrict_le_self hf
  have hRQ : R ≤ Q := by
    apply Measure.map_mono _ hf
    unfold conditioned
    intro s
    rw [Measure.smul_apply,smul_eq_mul]
    have h1 : 1 ≤ (μ G)⁻¹ := ENNReal.one_le_inv.mpr (prob_le_one)
    calc
      _ = 1 * (μ.restrict G) s := by simp
      _ ≤ _ := by gcongr
  have hR : R.real univ = (μ G).toReal := by
    rw [Measure.real]; change ((μ.restrict G).map f univ).toReal = _; rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  have hP : P.real univ=1 := by simp
  have hQ : Q.real univ=1 := by simp
  have hPR : tvDist P R=1-(μ G).toReal := by rw [tvDist_of_ge hRP,hP,hR]
  have hRQ' : tvDist R Q=1-(μ G).toReal := by rw [tvDist_of_le hRQ,hQ,hR]
  have hcomp : (μ G).toReal+(μ Gᶜ).toReal=1 := by
    simpa [Measure.real] using (measureReal_add_measureReal_compl (μ:=μ) hG)
  have hPQ := tvDist_triangle P R Q
  have hPν := tvDist_triangle P Q ν
  rw [hPR,hRQ'] at hPQ
  change tvDist P ν / 2 ≤ tvDist Q ν / 2 + _
  linarith

end ThermalChaos.ChaosProofs
