module

public import RieszChaos.ProofsB.Cut.SwcMixBasicMoments
public import RieszChaos.ProofsB.S5.SharpScale.SharpRemainderMoment

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory Finset S5Additive
open scoped ENNReal

theorem cut_swc_mix_velocity_sum (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C ≥ 0, ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T,
      let V (Z : Config N) := (∑ i : Fin N, (1+‖velocity (Z i)‖))^2
      Integrable V (productLaw (D.F N) s N) ∧
        (∫ Z, V Z ∂productLaw (D.F N) s N) ≤ C*(N:ℝ)^2 := by
  obtain ⟨C,hC,H⟩ := cut_swc_mix_velocity_moment D hm
  refine ⟨C,hC,?_⟩
  intro N hN s hs V
  let μ := vlasovMeasure (D.F N) s
  let ρ := productLaw (D.F N) s N
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  let q := fun z : Phase => (1+‖velocity z‖)^2
  have hq : Measurable q := (measurable_const.add measurable_snd.norm).pow_const _
  have hqi : Integrable q μ := by
    refine ⟨hq.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    exact (H N hN s hs).trans_lt ENNReal.ofReal_lt_top
  have hqb : (∫ z, q z ∂μ) ≤ C := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hqi.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hC (H N hN s hs)
  have hEval (i : Fin N) := measurePreserving_eval (fun _ : Fin N => μ) i
  have hqi' (i : Fin N) : Integrable (fun Z : Config N => q (Z i)) ρ :=
    (hEval i).integrable_comp_of_integrable hqi
  let U := fun Z : Config N => (N:ℝ)*∑ i : Fin N, q (Z i)
  have hUi : Integrable U ρ := (integrable_finsetSum _ fun i _ => hqi' i).const_mul _
  have hVU (Z : Config N) : V Z ≤ U Z := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun i => 1+‖velocity (Z i)‖)
    simpa [V,U,q] using h
  have hVm : Measurable V := (measurable_productLaw_sum_one_add_velocity (N := N)).pow_const _
  have hVI : Integrable V ρ :=
    hUi.mono' hVm.aestronglyMeasurable (ae_of_all _ fun Z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hVU Z)
  refine ⟨hVI,(integral_mono hVI hUi hVU).trans ?_⟩
  unfold U
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hqi' i)]
  have hi (i : Fin N) : (∫ Z : Config N, q (Z i) ∂ρ) ≤ C := by
    have he := integral_comp_eval (μ := fun _ : Fin N => μ) (i := i)
      (f := q) hqi.aestronglyMeasurable
    exact he.trans_le hqb
  calc
    _ ≤ (N:ℝ) * ∑ _ : Fin N, C := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => hi i) (Nat.cast_nonneg N)
    _ = _ := by simp [nsmul_eq_mul]; ring

end RieszChaos.ProofsB
