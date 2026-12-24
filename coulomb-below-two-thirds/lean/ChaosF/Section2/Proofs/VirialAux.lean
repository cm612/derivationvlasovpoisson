module

public import ChaosF.Section2.Proofs.VirialFlow

/-! # Part F, Section 2: auxiliary facts for `projected_virial_proof` (node F-V1)

The particle force as a sum over all labels, continuity of the pair forces along the flow, the entire solution on
`goodInitial`, and the integrability of the exterior sum over the active labels. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

lemma vr_particleForce_eq {K : Pos → Pos} (hK : General.FlowKernel K) {N : ℕ} (Z : Config N) (i : Fin N) :
    CoulombCutoff.particleForce K Z i = ((N : ℝ)⁻¹) • ∑ j, K ((Z i).1 - (Z j).1) := by
  unfold CoulombCutoff.particleForce
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp [vr_K_zero hK]

lemma vr_pair_cont {K : Pos → Pos} (hK : General.FlowKernel K) {N : ℕ} {γ : ℝ → Config N}
    (hγ : Continuous γ) (hd : ∀ t, DistinctPositions (γ t)) (i j : Fin N) :
    Continuous fun t => K ((γ t i).1 - (γ t j).1) := by
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, vr_K_zero hK]
    exact continuous_const
  · have hx : Continuous fun t => (γ t i).1 - (γ t j).1 :=
      (((continuous_apply i).comp hγ).fst).sub (((continuous_apply j).comp hγ).fst)
    exact vr_K_continuous_along hK hx fun t => sub_ne_zero.mpr (hd t i j hij)

lemma vr_flow_entire {K : Pos → Pos} {N : ℕ} {Z : Config N} (hZ : Z ∈ General.goodInitial K) :
    General.IsEntire K Z (fun t => General.flow K t Z) := by
  classical
  simp only [General.flow, dif_pos hZ]
  exact Classical.choose_spec hZ

/-- The exterior sum over the active labels is integrable on compact intervals, when it is a finite sum of
indicators of continuous functions. -/
lemma vr_E_integrable {N : ℕ} (entry : Fin N → ℝ) (a b : ℝ) (ext : ℝ → Fin N → Pos)
    (G : Fin N → Fin N → ℝ → Pos) (hG : ∀ i j, Continuous (G i j))
    (hext : ∀ t i, ext t i = ∑ j, (Iio (entry j)).indicator (G i j) t) :
    IntegrableOn (fun t => ∑ i ∈ activeLabels entry t, ‖ext t i‖) (Icc a b) := by
  classical
  have hmeas : ∀ i, Measurable (fun t => ‖ext t i‖) := by
    intro i
    simp only [hext]
    apply Measurable.norm
    apply Finset.measurable_sum
    intro j _
    exact (hG i j).measurable.indicator measurableSet_Iio
  have heq : (fun t => ∑ i ∈ activeLabels entry t, ‖ext t i‖) =
      fun t => ∑ i, (Ici (entry i)).indicator (fun s => ‖ext s i‖) t := by
    funext t
    simp only [activeLabels, Finset.sum_filter, Set.indicator_apply, mem_Ici]
  have hmeasE : Measurable fun t => ∑ i ∈ activeLabels entry t, ‖ext t i‖ := by
    rw [heq]
    exact Finset.measurable_sum _ fun i _ => (hmeas i).indicator measurableSet_Ici
  have hgint : Integrable (fun t => ∑ i, ∑ j, ‖G i j t‖) (volume.restrict (Icc a b)) := by
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact ((hG i j).norm).continuousOn.integrableOn_compact isCompact_Icc
  refine hgint.mono' hmeasE.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => norm_nonneg (ext t i))).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [hext t i]
  refine (norm_sum_le (Finset.univ : Finset (Fin N)) _).trans ?_
  exact Finset.sum_le_sum fun j _ => norm_indicator_le_norm_self _ _

end ChaosF.Proofs
