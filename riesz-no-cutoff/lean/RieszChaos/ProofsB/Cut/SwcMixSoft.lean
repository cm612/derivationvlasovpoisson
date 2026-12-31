module

public import RieszChaos.ProofsB.Cut.SwcSoft
public import RieszChaos.ProofsB.Cut.SwcMixFrozen
public import RieszChaos.ProofsB.Cut.PathField

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Finset S11 Set Filter
open scoped ENNReal BigOperators

theorem cut_swc_mix_field_meas (D : CutTrial) {s : ℝ}
    (ht : s ∈ profileTimeInterval D.T) : Measurable (rieszField D.α D.g s) := by
  have hc : ContinuousOn (fun x : Pos => rieszField D.α D.g s x) univ :=
    (cut_path_field_continuous (cut_path_trial D) D.flow).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht,hx⟩)
  exact (continuousOn_univ.mp hc).measurable

theorem cut_swc_mix_delta_omitted_meas (D : CutTrial) {s : ℝ}
    (ht : s ∈ profileTimeInterval D.T) (N : ℕ) (j i : Fin N) :
    Measurable (fun Z : Config N => predictionDeltaNoJ D.α D.g s N j Z i) := by
  unfold predictionDeltaNoJ
  have heval : Measurable (fun Z : Config N => position (Z i)) :=
    measurable_fst.comp (measurable_pi_apply i)
  exact (m2_measurable_newtonAccelNoJ N j i).sub ((cut_swc_mix_field_meas D ht).comp heval)

set_option maxHeartbeats 650000 in
theorem cut_swc_mix_soft_product (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 D.T, ∀ N : ℕ, 1 ≤ N →
      ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      ∀ G : Phase × Phase → ℝ≥0∞, Measurable G →
      let ρ := productLaw (D.F N) s N
      (∫⁻ Z : Config N, G (Z i, Z k) * ENNReal.ofReal ‖predictionDeltaNoJ D.α D.g s N j Z i‖ ∂ρ) ≤
        (∫⁻ Z : Config N, G (Z i, Z k) * ENNReal.ofReal
          (C * (N:ℝ)^(-(1+(D.row.d:ℝ))/3) +
            ‖rieszKernel D.α (position (Z i)-position (Z k))‖/(N:ℝ)) ∂ρ) := by
  classical
  obtain ⟨C,hC,hcond⟩ := cut_swc_mix_frozen_mean D hm
  obtain ⟨L,hL,hkn⟩ := cut_swc_mix_kernel_row D hm
  refine ⟨C,hC,?_⟩
  intro s hs N hN i j k hij hik hjk G hG ρ
  have hs' := profileTimeInterval_subset hs
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN s hs'
  let S : Finset (Fin N) := Finset.univ \ {i,j,k}
  let A (Z : Config N) := ENNReal.ofReal ‖predictionDeltaNoJ D.α D.g s N j Z i‖
  let B (Z : Config N) := ENNReal.ofReal (C * (N : ℝ) ^ (-(1 + (D.row.d:ℝ)) / 3) +
    ‖rieszKernel D.α (position (Z i) - position (Z k))‖ / (N : ℝ))
  let Q (Z : Config N) := G (Z i, Z k)
  have hiS : i ∉ S := by simp [S]
  have hkS : k ∉ S := by simp [S]
  have hA : Measurable A :=
    (cut_swc_mix_delta_omitted_meas D hs' N j i).norm.ennreal_ofReal
  have hBi (Z : Config N) (W : ↥S → Phase) :
      Function.updateFinset Z S W i = Z i := by simp [Function.updateFinset, hiS]
  have hBk (Z : Config N) (W : ↥S → Phase) :
      Function.updateFinset Z S W k = Z k := by simp [Function.updateFinset, hkS]
  have hKm : Measurable (fun Z : Config N => ‖rieszKernel D.α (position (Z i) - position (Z k))‖) :=
    ((measurable_rieszKernel D.α).comp (((measurable_pi_apply i).fst).sub (measurable_pi_apply k).fst)).norm
  have hB : Measurable B := (measurable_const.add (hKm.div_const (N : ℝ))).ennreal_ofReal
  have hQ : Measurable Q := hG.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
  apply cut_swc_freeze_lintegral (μ := μ) S hA hQ hB
    (fun Z W => by simp only [Q, hBi, hBk]) (fun Z W => by simp only [B, hBi, hBk])
  intro Z
  let x := position (Z i)
  let y := position (Z k)
  let E := rieszField D.α D.g s x
  let U (W : Config N) := cut_swc_frozen_force D.α i j k x y E W
  have hEq (W : Config N) : A (Function.updateFinset Z S (S.restrict W)) = ENNReal.ofReal ‖U W‖ := by
    unfold A
    rw [cut_swc_frozen_force_eq i j k hik hjk, hBi, hBk]
    unfold U cut_swc_frozen_force
    change ENNReal.ofReal ‖(N : ℝ)⁻¹ • ((∑ l ∈ S, rieszKernel D.α
      (x - position (Function.updateFinset Z S (S.restrict W) l))) + _) - E‖ = _
    have hsum : (∑ l ∈ S, rieszKernel D.α
        (x - position (Function.updateFinset Z S (S.restrict W) l))) =
        ∑ l ∈ S, rieszKernel D.α (x - position (W l)) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      simp [Function.updateFinset, hl, Finset.restrict]
    rw [hsum]
  have hK : Integrable (fun z : Phase => rieszKernel D.α (x - position z)) μ := by
    refine ⟨((measurable_rieszKernel D.α).comp (measurable_const.sub measurable_fst)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [← ofReal_norm]
    exact (hkn N hN s hs x).trans_lt ENNReal.ofReal_lt_top
  have hU : Integrable U ρ := by
    unfold U cut_swc_frozen_force
    exact ((integrable_finsetSum S fun l _ =>
      (measurePreserving_eval (fun _ : Fin N => μ) l).integrable_comp_of_integrable hK).add
        (integrable_const _)).smul (N : ℝ)⁻¹ |>.sub (integrable_const E)
  simp_rw [hEq]
  change (∫⁻ W : Config N, ENNReal.ofReal ‖U W‖ ∂ρ) ≤ B Z
  rw [← ofReal_integral_eq_lintegral_ofReal hU.norm (ae_of_all _ fun _ => norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hcond N hN s hs i j k hij hik hjk x y)

end RieszChaos.ProofsB
