module

public import ChaosF.Section7.Proofs.ArrProbeShift

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal

private theorem arr_envelope_shift_meas {N : ℕ} (S : Finset (Fin N)) (R : ℝ) :
    Measurable (arrShift S R) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i ∈ S
  · simp only [arrShift, ite_eq_left hi]
    exact ((measurable_pi_apply i).const_smul R).prodMk measurable_const
  · simp [arrShift, hi]

/-- Physical arrays whose reverse shifts almost surely satisfy the coarse restriction. -/
def arrReverse {N : ℕ} (S : Finset (Fin N)) (R : ℝ) (ν : Measure (Fin N → Pos))
    (B : Set (Config N)) : Set (Config N) :=
  {Y | ∀ᵐ ξ ∂ν, Y - arrShift S R ξ ∈ B}

theorem arr_reverse_meas {N : ℕ} (S : Finset (Fin N)) (R : ℝ) (ν : Measure (Fin N → Pos))
    [SFinite ν] (B : Set (Config N)) (hB : MeasurableSet B) :
    MeasurableSet (arrReverse S R ν B) := by
  let bad := (fun p : Config N × (Fin N → Pos) => p.1 - arrShift S R p.2) ⁻¹' Bᶜ
  have hbad : MeasurableSet bad :=
    hB.compl.preimage (measurable_fst.sub ((arr_envelope_shift_meas S R).comp measurable_snd))
  have hm := measurable_measure_prodMk_left (ν := ν) hbad
  have he : arrReverse S R ν B = {Y | ν ((Prod.mk Y) ⁻¹' bad) = 0} := by
    ext Y
    exact ae_iff
  rw [he]
  exact measurableSet_eq_fun hm measurable_const

private theorem arr_envelope_imp_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (g : α → β) (hf : Measurable f) (hg : Measurable g)
    (U V : Set β) (hU : MeasurableSet U) (hV : MeasurableSet V) :
    MeasurableSet {p | f p ∈ U → g p ∈ V} := by
  rw [show {p | f p ∈ U → g p ∈ V} = (f ⁻¹' U)ᶜ ∪ (g ⁻¹' V) by
    ext p
    exact imp_iff_not_or]
  exact (hU.preimage hf).compl.union (hV.preimage hg)

/-- Forward shifts into the reverse envelope come from the coarse event almost surely. -/
theorem arr_reverse_ae {N : ℕ} (S : Finset (Fin N)) (R : ℝ) (ν : Measure (Fin N → Pos))
    [SFinite ν] (B : Set (Config N)) (hB : MeasurableSet B) (μ : Measure (Config N))
    (hμ : μ ≪ volume) :
    ∀ᵐ Z ∂μ, ∀ᵐ ξ ∂ν, Z + arrShift S R ξ ∈ arrReverse S R ν B → Z ∈ B := by
  classical
  letI : SigmaFinite (volume : Measure Phase) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  letI : SigmaFinite (volume : Measure (Config N)) := by
    rw [volume_pi]
    infer_instance
  let C := arrReverse S R ν B
  have hC := arr_reverse_meas S R ν B hB
  have hsub : Measurable (fun p : Config N × (Fin N → Pos) => p.1 - arrShift S R p.2) :=
    measurable_fst.sub ((arr_envelope_shift_meas S R).comp measurable_snd)
  have hadd : Measurable (fun p : Config N × (Fin N → Pos) => p.1 + arrShift S R p.2) :=
    measurable_fst.add ((arr_envelope_shift_meas S R).comp measurable_snd)
  have hr : ∀ᵐ Y ∂(volume : Measure (Config N)), ∀ᵐ ξ ∂ν,
      Y ∈ C → Y - arrShift S R ξ ∈ B := by
    apply ae_of_all
    intro Y
    by_cases hY : Y ∈ C
    · change ∀ᵐ ξ ∂ν, Y - arrShift S R ξ ∈ B at hY
      exact hY.mono (fun _ hξ _ => hξ)
    · exact ae_of_all _ (fun _ h => False.elim (hY h))
  have hr' := (Measure.ae_ae_comm (arr_envelope_imp_meas _ _ measurable_fst hsub C B hC hB)).mp hr
  have hvol : (volume : Measure Phase).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hf : ∀ᵐ ξ ∂ν, ∀ᵐ Z ∂(volume : Measure (Config N)),
      Z + arrShift S R ξ ∈ C → Z ∈ B := by
    filter_upwards [hr'] with ξ hξ
    let c := arrShift S R ξ
    have ht : MeasurePreserving (fun Z : Config N => Z + c) volume volume := by
      rw [volume_pi]
      exact measurePreserving_pi _ _ (fun i => measurePreserving_add_right volume (c i))
    have hξ' := ht.quasiMeasurePreserving.ae hξ
    simpa only [c, add_sub_cancel_right] using hξ'
  exact hμ.ae_le ((Measure.ae_ae_comm (arr_envelope_imp_meas _ _ hadd measurable_fst C B hC hB)).mpr hf)

/-- A uniform offset bound on the coarse event bounds the fine event intersected
with the reverse envelope. -/
theorem arr_shift_envelope {N : ℕ} (S : Finset (Fin N)) (R : ℝ)
    (g : Phase → ℝ≥0∞) (hgm : Measurable g) (K : ℝ≥0∞)
    (hg : ∀ (z : Phase) (x : Pos), ‖x‖ ≤ 1 → g (z + (R • x, 0)) ≤ K * g z)
    (μ : Measure (Config N)) [SFinite μ]
    (hμ : μ = volume.withDensity (fun Z : Config N => ∏ i, g (Z i)))
    (ν : Measure (Fin N → Pos)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ ξ ∂ν, ∀ i ∈ S, ‖ξ i‖ ≤ 1)
    (F B : Set (Config N)) (hF : MeasurableSet F) (hB : MeasurableSet B) (c : ℝ≥0∞)
    (hfixed : ∀ Z ∈ B, ν {ξ | Z + arrShift S R ξ ∈ F} ≤ c) :
    μ (F ∩ arrReverse S R ν B) ≤ K ^ S.card * c * μ B := by
  let C := arrReverse S R ν B
  have hC := arr_reverse_meas S R ν B hB
  have hμac : μ ≪ volume := by
    rw [hμ]
    exact withDensity_absolutelyContinuous _ _
  have hre := arr_reverse_ae S R ν B hB μ hμac
  refine (arr_shift_tonelli S R g hgm K hg μ hμ ν hν (F ∩ C) (hF.inter hC)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_right
  rw [← lintegral_indicator_const hB]
  apply lintegral_mono_ae
  filter_upwards [hre] with Z hZ
  by_cases hm : Z ∈ B
  · rw [indicator_of_mem hm]
    have hsub : {ξ | Z + arrShift S R ξ ∈ F ∩ C} ⊆ {ξ | Z + arrShift S R ξ ∈ F} :=
      fun _ hx => hx.1
    exact (measure_mono hsub).trans (hfixed Z hm)
  · rw [indicator_of_notMem hm]
    have h0 : ν {ξ | ¬ (Z + arrShift S R ξ ∈ C → Z ∈ B)} = 0 := ae_iff.mp hZ
    have hsub : {ξ | Z + arrShift S R ξ ∈ F ∩ C} ⊆
        {ξ | ¬ (Z + arrShift S R ξ ∈ C → Z ∈ B)} :=
      fun _ hx h => hm (h hx.2)
    exact (measure_mono hsub).trans_eq h0

end ChaosF.Proofs
