module

public import ChaosF.MathlibImports
public import ChaosF.Setting.Basic

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal

/-- The position increments on the selected labels. -/
noncomputable def arrShift {N : ℕ} (S : Finset (Fin N)) (R : ℝ) (ξ : Fin N → Pos) : Config N :=
  fun i => if i ∈ S then (R • ξ i, 0) else 0

/-- A per-coordinate density bound is charged once for each shifted label. -/
theorem arr_shift_density {N : ℕ} (S : Finset (Fin N)) (R : ℝ)
    (g : Phase → ℝ≥0∞) (K : ℝ≥0∞)
    (hg : ∀ (z : Phase) (x : Pos), ‖x‖ ≤ 1 → g (z + (R • x, 0)) ≤ K * g z)
    (Z : Config N) (ξ : Fin N → Pos) (hξ : ∀ i ∈ S, ‖ξ i‖ ≤ 1) :
    (∏ i, g ((Z + arrShift S R ξ) i)) ≤ K ^ S.card * ∏ i, g (Z i) := by
  calc
    _ ≤ ∏ i, (if i ∈ S then K else 1) * g (Z i) := by
      refine Finset.prod_le_prod fun i _ => ?_
      by_cases hi : i ∈ S
      · simpa only [Pi.add_apply, arrShift, ite_eq_left hi] using hg (Z i) (ξ i) (hξ i hi)
      · simp [Pi.add_apply, arrShift, hi]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private theorem arr_shift_measurable {N : ℕ} (S : Finset (Fin N)) (R : ℝ) :
    Measurable (arrShift S R) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i ∈ S
  · simp only [arrShift, ite_eq_left hi]
    exact ((measurable_pi_apply i).const_smul R).prodMk measurable_const
  · simp [arrShift, hi]

/-- Average the event after shifting positions at the selected labels.
For distinct slots `M e 1`, take `S = Finset.univ.image (fun e => M e 1)`,
so the exponent `S.card` is `k`. -/
theorem arr_shift_tonelli {N : ℕ} (S : Finset (Fin N)) (R : ℝ)
    (g : Phase → ℝ≥0∞) (hgm : Measurable g) (K : ℝ≥0∞)
    (hg : ∀ (z : Phase) (x : Pos), ‖x‖ ≤ 1 → g (z + (R • x, 0)) ≤ K * g z)
    (μ : Measure (Config N)) [SFinite μ]
    (hμ : μ = volume.withDensity (fun Z : Config N => ∏ i, g (Z i)))
    (ν : Measure (Fin N → Pos)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ ξ ∂ν, ∀ i ∈ S, ‖ξ i‖ ≤ 1)
    (A : Set (Config N)) (hA : MeasurableSet A) :
    μ A ≤ K ^ S.card * ∫⁻ Z, ν {ξ | Z + arrShift S R ξ ∈ A} ∂μ := by
  let D := fun Z : Config N => ∏ i, g (Z i)
  let I := A.indicator (fun _ => (1 : ℝ≥0∞))
  have hD : Measurable D := Finset.measurable_prod _ fun i _ => hgm.comp (measurable_pi_apply i)
  have hI : Measurable I := measurable_const.indicator hA
  have hJ : Measurable (fun p : (Fin N → Pos) × Config N => I (p.2 + arrShift S R p.1)) :=
    hI.comp (measurable_snd.add ((arr_shift_measurable S R).comp measurable_fst))
  have hJξ (ξ : Fin N → Pos) : Measurable (fun Z : Config N => I (Z + arrShift S R ξ)) :=
    hI.comp (measurable_id.add measurable_const)
  have hbound : ∀ᵐ ξ ∂ν, μ A ≤ K ^ S.card * ∫⁻ Z, I (Z + arrShift S R ξ) ∂μ := by
    filter_upwards [hν] with ξ hξ
    let c := arrShift S R ξ
    have hP : (volume : Measure Phase).IsAddRightInvariant := by
      rw [Measure.volume_eq_prod]
      infer_instance
    have htr : MeasurePreserving (fun Z : Config N => Z + c) volume volume := by
      rw [volume_pi]
      exact measurePreserving_pi _ _ (fun i => measurePreserving_add_right volume (c i))
    have hAμ : μ A = ∫⁻ Z, I Z ∂μ := by
      simp only [I, lintegral_indicator_const hA, one_mul]
    rw [hAμ, hμ, lintegral_withDensity_eq_lintegral_mul volume hD hI,
      lintegral_withDensity_eq_lintegral_mul volume hD (hJξ ξ),
      ← htr.lintegral_comp (hD.mul hI),
      ← lintegral_const_mul _ (hD.mul (hJξ ξ))]
    apply lintegral_mono
    intro Z
    change D (Z + c) * I (Z + c) ≤ K ^ S.card * (D Z * I (Z + c))
    rw [← mul_assoc]
    exact mul_le_mul_left (arr_shift_density S R g K hg Z ξ hξ) _
  have hinner : Measurable (fun ξ => ∫⁻ Z, I (Z + arrShift S R ξ) ∂μ) :=
    hJ.lintegral_prod_right'
  calc
    μ A = ∫⁻ _ : Fin N → Pos, μ A ∂ν := by simp
    _ ≤ ∫⁻ ξ, K ^ S.card * (∫⁻ Z, I (Z + arrShift S R ξ) ∂μ) ∂ν :=
      lintegral_mono_ae hbound
    _ = K ^ S.card * ∫⁻ Z, (∫⁻ ξ, I (Z + arrShift S R ξ) ∂ν) ∂μ := by
      rw [lintegral_const_mul _ hinner, lintegral_lintegral_swap hJ.aemeasurable]
    _ = _ := by
      congr 1
      apply lintegral_congr
      intro Z
      let B := {ξ | Z + arrShift S R ξ ∈ A}
      have hB : MeasurableSet B :=
        hA.preimage (measurable_const.add (arr_shift_measurable S R))
      change (∫⁻ ξ, I (Z + arrShift S R ξ) ∂ν) = ν B
      rw [show (fun ξ => I (Z + arrShift S R ξ)) = B.indicator (fun _ => 1) by
        funext ξ
        by_cases h : Z + arrShift S R ξ ∈ A
        · rw [show I (Z + arrShift S R ξ) = 1 from indicator_of_mem h _,
            indicator_of_mem (show ξ ∈ B from h)]
        · rw [show I (Z + arrShift S R ξ) = 0 from indicator_of_notMem h _,
            indicator_of_notMem (show ξ ∉ B from h)]]
      rw [lintegral_indicator_const hB, one_mul]

end ChaosF.Proofs
