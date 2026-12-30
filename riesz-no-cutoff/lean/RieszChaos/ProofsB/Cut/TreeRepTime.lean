module

public import RieszChaos.ProofsB.Cut.TreeShellMeas

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- Integrate a shell offset with all attached switch factors present. -/
theorem cut_tree_rep_time (D : CutTrial) (n N : ℕ) (s : ℝ)
    (hN : 1 ≤ N) (hs : s ∈ Icc 0 D.T) (i j : Fin N) (hij : i ≠ j)
    (μ : Measure (Config N)) [SFinite μ] (W : Config N → ℝ≥0∞) (hW : Measurable W)
    (r : ℝ) (B : ℝ≥0∞) :
    let h := signH D.row N
    (∀ u ∈ Icc 0 h, (∫⁻ Z, ENNReal.ofReal (cut_tree_shell_raw D n N s i j r u Z) * W Z ∂μ) ≤ B) →
    (∫⁻ Z, ENNReal.ofReal (∫ u in (0:ℝ)..h, cut_tree_shell_raw D n N s i j r u Z) * W Z ∂μ) ≤
      ENNReal.ofReal h * B := by
  intro h H
  have hh : 0 ≤ h := (signH_pos D.row hN).le
  let ν := (volume : Measure ℝ).restrict (Ioc 0 h)
  let F := cut_tree_shell_raw D n N s i j r
  have hF := cut_tree_shell_raw_meas D n N s i j r hN
  have hnn (u : ℝ) (Z : Config N) : 0 ≤ F u Z := by
    dsimp [F,cut_tree_shell_raw]
    split <;> positivity
  have hI (Z : Config N) : Integrable (F · Z) ν := by
    have hc := (cut_triple_raw_continuousOn D n N hN s hs i j hij Z
      (cut_triple_symbol_continuous D N hN)).abs
    have hi : IntervalIntegrable (fun t => |cut_raw D n N s i j t Z|) volume 0 h :=
      ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hh])
    refine hi.1.mono' (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    refine ae_of_all _ fun u => ?_
    rw [Real.norm_of_nonneg (hnn u Z)]
    dsimp [F,cut_tree_shell_raw]
    split <;> simp
  have hG : Measurable (fun p : Config N × ℝ => ENNReal.ofReal (F p.2 p.1) * W p.1) :=
    (hF.comp measurable_swap).ennreal_ofReal.mul (hW.comp measurable_fst)
  calc
    _ = ∫⁻ Z, ∫⁻ u, ENNReal.ofReal (F u Z) * W Z ∂ν ∂μ := by
      apply lintegral_congr
      intro Z
      rw [intervalIntegral.integral_of_le hh,
        ofReal_integral_eq_lintegral_ofReal (hI Z) (ae_of_all _ fun u => hnn u Z)]
      exact (lintegral_mul_const _ ((hF.comp (measurable_id.prodMk
        (measurable_const (a := Z)))).ennreal_ofReal)).symm
    _ = ∫⁻ u, ∫⁻ Z, ENNReal.ofReal (F u Z) * W Z ∂μ ∂ν :=
      lintegral_lintegral_swap hG.aemeasurable
    _ ≤ ∫⁻ _u, B ∂ν := lintegral_mono_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => H u (Ioc_subset_Icc_self hu))
    _ = _ := by rw [lintegral_const]; simp [ν,Real.volume_Ioc, max_eq_left hh,mul_comm]

end RieszChaos.ProofsB
