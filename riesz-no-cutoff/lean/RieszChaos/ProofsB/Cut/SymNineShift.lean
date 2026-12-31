module
public import RieszChaos.ProofsB.Cut.SymRegResidual
public import RieszChaos.ProofsB.Mid.MidL1Assembly

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set Filter Finset MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 660000 in
theorem cut_sym_nine_shift (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R)
    (H : ∀ m, cut_sym_shift_part D R m)
    (η : ℝ) (hη : 0 < η) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ z ∈ cut_coul_midpoint_window, ∀ s ∈ Icc 0 D.T,
      let V := cut_sym_e2_raw D R (expScalesCoulomb z) (N:=N) s
      Integrable V (productLaw D.g s N) ∧ configL1Norm D.g s V ≤
        C*(N:ℝ)^η*|midRawResidualScale (expScalesCoulomb z) N| := by
  choose C hC HC using fun m => H m η hη
  refine ⟨∑ m, C m,sum_nonneg fun m _ => hC m,?_⟩
  let hsc : ShellMidScaleData cut_coul_midpoint_window expScalesCoulomb := shellMidScaleDataCoulomb
  filter_upwards [Filter.eventually_all.mpr HC,mid_physical_scales_eventually hsc]
    with N hh ha z hz s hs V
  let a := expScalesCoulomb z
  let W (m : Fin 11) := cut_sym_part D R (N:=N) a s m
  let B (m : Fin 11) := ENNReal.ofReal (C m*(N:ℝ)^η*|midRawResidualScale a N|)
  let U := fun X => ∑ m, W m X
  have he : V =ᵐ[productLaw D.g s N] U := cut_sym_e2_raw_ae D R h a (ha z hz) hs
  have hW : ∀ m, Measurable (W m) := fun m => (hh m z hz s hs).1
  have hU : Measurable U := Finset.measurable_sum _ fun m _ => hW m
  have ht := mid_lintegral_finite_parts (μ:=productLaw D.g s N) U W hW (fun _ => rfl) B
    (fun m => (hh m z hz s hs).2)
  unfold B at ht
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity [hC m]),← sum_mul,← sum_mul] at ht
  have hnn : 0 ≤ (∑ m,C m)*(N:ℝ)^η*|midRawResidualScale a N| :=
    mul_nonneg (mul_nonneg (sum_nonneg fun m _ => hC m) (by positivity)) (abs_nonneg _)
  obtain ⟨hi,hu⟩ := mid_integrable_L1_of_bound U hU.aestronglyMeasurable hnn ht
  refine ⟨hi.congr he.symm,?_⟩
  have hnorm : configL1Norm D.g s V = configL1Norm D.g s U :=
    integral_congr_ae (he.mono fun X hX => congrArg abs hX)
  exact hnorm.trans_le hu

end RieszChaos.ProofsB
