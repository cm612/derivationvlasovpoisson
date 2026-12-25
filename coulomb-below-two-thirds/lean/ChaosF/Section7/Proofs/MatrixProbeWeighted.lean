module
public import ChaosF.Section7.Proofs.ArrProbeShift

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal

/-- Weighted version of the translation step in the revised fine-probe
argument. The measurable weight may depend on the entire actual array,
not only on the shifted labels. -/
theorem matrix_probe_weighted_tonelli {N : ℕ} (S : Finset (Fin N)) (R : ℝ)
    (g : Phase→ℝ≥0∞) (hgm : Measurable g) (K : ℝ≥0∞)
    (hg : ∀ (z : Phase) (x : Pos),‖x‖ ≤ 1 → g (z+(R • x,0))≤K*g z)
    (μ : Measure (Config N)) [SFinite μ]
    (hμ : μ=volume.withDensity (fun Z : Config N=>∏ i,g (Z i)))
    (ν : Measure (Fin N→Pos)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ ξ ∂ν,∀ i∈S,‖ξ i‖≤1)
    (W : Config N→ℝ≥0∞) (hW : Measurable W) :
    (∫⁻ Z,W Z ∂μ)≤K^S.card*∫⁻ Z,∫⁻ ξ,W (Z+arrShift S R ξ) ∂ν ∂μ := by
  let D := fun Z : Config N=>∏ i,g (Z i)
  have hD : Measurable D := Finset.measurable_prod _ fun i _=>hgm.comp (measurable_pi_apply i)
  have hshift : Measurable (arrShift S R) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i∈S
    · simp only [arrShift,ite_eq_left hi]
      exact ((measurable_pi_apply i).const_smul R).prodMk measurable_const
    · simp [arrShift,hi]
  have hJ : Measurable (fun p : (Fin N→Pos)×Config N=>W (p.2+arrShift S R p.1)) :=
    hW.comp (measurable_snd.add (hshift.comp measurable_fst))
  have hJξ (ξ : Fin N→Pos) : Measurable (fun Z : Config N=>W (Z+arrShift S R ξ)) :=
    hW.comp (measurable_id.add measurable_const)
  have hb : ∀ᵐ ξ ∂ν,(∫⁻ Z,W Z ∂μ)≤K^S.card*∫⁻ Z,W (Z+arrShift S R ξ) ∂μ := by
    filter_upwards [hν] with ξ hξ
    let c := arrShift S R ξ
    have hP : (volume : Measure Phase).IsAddRightInvariant := by
      rw [Measure.volume_eq_prod]
      infer_instance
    have htr : MeasurePreserving (fun Z : Config N=>Z+c) volume volume := by
      rw [volume_pi]
      exact measurePreserving_pi _ _ (fun i=>measurePreserving_add_right volume (c i))
    rw [hμ,lintegral_withDensity_eq_lintegral_mul volume hD hW,
      lintegral_withDensity_eq_lintegral_mul volume hD (hJξ ξ),
      ←htr.lintegral_comp (hD.mul hW),
      ←lintegral_const_mul _ (hD.mul (hJξ ξ))]
    apply lintegral_mono
    intro Z
    change D (Z+c)*W (Z+c)≤K^S.card*(D Z*W (Z+c))
    rw [←mul_assoc]
    exact mul_le_mul_left (arr_shift_density S R g K hg Z ξ hξ) _
  have hinner : Measurable (fun ξ=>∫⁻ Z,W (Z+arrShift S R ξ) ∂μ) := hJ.lintegral_prod_right'
  calc
    _ = ∫⁻ _ : Fin N→Pos,(∫⁻ Z,W Z ∂μ) ∂ν := by simp
    _ ≤ ∫⁻ ξ,K^S.card*(∫⁻ Z,W (Z+arrShift S R ξ) ∂μ) ∂ν := lintegral_mono_ae hb
    _ = _ := by rw [lintegral_const_mul _ hinner,lintegral_lintegral_swap hJ.aemeasurable]

/-- A frozen coarse weight H, multiplied by the probability of the
offset fine event. This handles arbitrary nonnegative weighted tuple
products without approximating them by cardinal tests. -/
theorem matrix_probe_weighted_envelope {N : ℕ} (S : Finset (Fin N)) (R : ℝ)
    (g : Phase→ℝ≥0∞) (hgm : Measurable g) (K : ℝ≥0∞)
    (hg : ∀ (z : Phase) (x : Pos),‖x‖ ≤ 1 → g (z+(R • x,0))≤K*g z)
    (μ : Measure (Config N)) [SFinite μ]
    (hμ : μ=volume.withDensity (fun Z : Config N=>∏ i,g (Z i)))
    (ν : Measure (Fin N→Pos)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ ξ ∂ν,∀ i∈S,‖ξ i‖≤1)
    (A : Set (Config N)) (hA : MeasurableSet A)
    (W H : Config N→ℝ≥0∞) (hW : Measurable W) (hH : Measurable H)
    (c : ℝ≥0∞)
    (hdom : ∀ Z,∀ᵐ ξ ∂ν,W (Z+arrShift S R ξ)≤
      (if Z+arrShift S R ξ∈A then H Z else 0))
    (hfixed : ∀ Z,H Z≠0→ν {ξ | Z+arrShift S R ξ∈A}≤c) :
    (∫⁻ Z,W Z ∂μ)≤K^S.card*c*∫⁻ Z,H Z ∂μ := by
  have hshift : Measurable (arrShift S R) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i∈S
    · simp only [arrShift,ite_eq_left hi]
      exact ((measurable_pi_apply i).const_smul R).prodMk measurable_const
    · simp [arrShift,hi]
  refine (matrix_probe_weighted_tonelli S R g hgm K hg μ hμ ν hν W hW).trans ?_
  rw [mul_assoc,←lintegral_const_mul _ hH]
  apply mul_le_mul_right
  apply lintegral_mono
  intro Z
  let V := {ξ | Z+arrShift S R ξ∈A}
  have hV : MeasurableSet V := hA.preimage (measurable_const.add hshift)
  have hD : (∫⁻ ξ,W (Z+arrShift S R ξ) ∂ν)≤∫⁻ ξ,V.indicator (fun _=>H Z) ξ ∂ν :=
    lintegral_mono_ae ((hdom Z).mono fun ξ hx=>by simpa [V,Set.indicator] using hx)
  rw [lintegral_indicator_const hV] at hD
  by_cases hz : H Z=0
  · simp [hz] at hD ⊢
    exact hD
  · exact hD.trans ((mul_le_mul_right (hfixed Z hz) (H Z)).trans_eq (mul_comm _ _))

end ChaosF.Proofs
