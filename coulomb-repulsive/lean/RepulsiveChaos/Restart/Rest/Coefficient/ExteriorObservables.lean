module
public import RepulsiveChaos.Restart.Rest.Coefficient.ExteriorCap
public import RepulsiveChaos.Step.Rest.ExteriorSquareTest
public import RepulsiveChaos.Step.Rest.ReferenceJointBadLength
public import RepulsiveChaos.Step.Rest.IntegratedRowSelection
public import RepulsiveChaos.Restart.Rest.Canonical.Confidence

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Joint clamped exterior row for an arbitrary prescribed source class. -/
theorem exteriorRow_continuousJ {T pad Cd cd δ σ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {N : ℕ} (hN : 1≤N)
    (hσ : 0<σ) (hσ' : σ<1) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (d : ℝ)
    (J : Finset (Fin N)) (i : Fin N) :
    Continuous (fun q : ℝ × Config N => exteriorStepRow χ δ σ d f (tpClamp T q.1) q.2 J i) := by
  unfold exteriorStepRow
  apply continuous_finsetSum
  intro j _
  have h := outer_forceRow_joint (δ:=δ) (σ:=σ) hf hN hσ hσ' i j
  have hr := (coreForce_bound (coreRadius_pos hN δ) hσ hσ').1
  have hx : Continuous (fun q : ℝ × Config N => (q.2 i).1-(q.2 j).1) :=
    (continuous_fst.comp ((continuous_apply i).comp continuous_snd)).sub
      (continuous_fst.comp ((continuous_apply j).comp continuous_snd))
  have hc : Continuous (fun q : ℝ × Config N => χ (‖(q.2 i).1-(q.2 j).1‖/(d/4))) :=
    hχ.smooth.continuous.comp (hx.norm.div_const _)
  exact h.sub ((hc.smul (hr.comp hx)).const_smul (charge N))

theorem exteriorRow_capJ {T pad Cd cd δ σ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {N : ℕ} (hN : 2≤N)
    (hδ : 0<δ) (hσ : 0<σ) (hσ' : σ<1) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (d : ℝ)
    (t : ℝ) (ht : t∈Icc 0 T) (Z : Config N) (J : Finset (Fin N)) (i : Fin N) :
    ‖exteriorStepRow χ δ σ d f t Z J i‖≤(N:ℝ)^2+2*Cd := by
  let F := J.filter (fun j=>j≠i)
  let K := fun x => StepRest.smallExteriorKernel χ (coreRadius δ N) σ d x
  have hq : 0≤charge N := by unfold charge;positivity
  have hN' : (2:ℝ)≤N := by exact_mod_cast hN
  have hn : (0:ℝ)<N := by linarith
  have hmass : (F.card:ℝ)*((N:ℝ)-1)⁻¹≤2 := by
    have hc : (F.card:ℝ)≤N := by exact_mod_cast F.card_le_univ.trans_eq (Fintype.card_fin N)
    rw [← div_eq_mul_inv,div_le_iff₀ (by linarith)]
    linarith
  have he : exteriorStepRow χ δ σ d f t Z J i=
      (∑ j∈F,charge N • K ((Z i).1-(Z j).1))-
      ((F.card:ℝ)*((N:ℝ)-1)⁻¹) • E f t (Z i).1 := by
    unfold exteriorStepRow
    have hh (j : Fin N) (hj : j∈F) :
        forceRow δ σ f t Z i j-charge N • radialForce χ (coreForce (coreRadius δ N) σ) (d/4) ((Z i).1-(Z j).1)=
          charge N • K ((Z i).1-(Z j).1)-((N:ℝ)-1)⁻¹ • E f t (Z i).1 := by
      unfold forceRow K StepRest.smallExteriorKernel
      rw [if_neg (Ne.symm (Finset.mem_filter.mp hj).2),smul_sub]
      abel
    change (∑ j∈F,_) = _
    rw [Finset.sum_congr rfl hh,Finset.sum_sub_distrib,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_smul,Real.norm_of_nonneg hq]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (Finset.subset_univ J)) (fun _ _ _ => by positivity)).trans ?_
    exact (StepRest.exteriorAbsRow_cap (by omega) χ hχ δ σ d hδ hσ hσ' Z i).2
  · rw [norm_smul,Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (by linarith)))]
    exact mul_le_mul hmass (E_norm_le hf (stop_padded hf ht) _) (norm_nonneg _) (by norm_num)

end RepulsiveChaos.RestartRest
