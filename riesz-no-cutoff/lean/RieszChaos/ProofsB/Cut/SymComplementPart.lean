module
public import RieszChaos.ProofsB.Mid.MidN3Final

public import RieszChaos.ProofsB.Cut.MixComplementMeasurable
public import RieszChaos.ProofsB.Cut.SymComplementEval
public import RieszChaos.ProofsB.Cut.SymComplementRows
public import RieszChaos.ProofsB.Mid.MidOuterKernelJoint
public import RieszChaos.ProofsB.Cut.MixShiftMeas
public import RieszChaos.ProofsB.Cut.MixJetCanonicalOuter
public import RieszChaos.ProofsB.Mid.MidOuterForceUniform

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.N2 RieszChaos.Proofs Set MeasureTheory Filter Finset
open scoped ENNReal InnerProductSpace

set_option maxHeartbeats 785000 in
theorem cut_sym_complement_part_of_rows (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R)
    (hsc : ShellMidScaleData cut_coul_midpoint_window expScalesCoulomb) (sourceJ : Bool)
    (hN6 : ∀ η : ℝ, 0 < η → ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ z ∈ cut_coul_midpoint_window, ∀ s ∈ Icc 0 D.T,
      (∫⁻ X : Config N, ENNReal.ofReal |cut_sym_complement_inner D R (expScalesCoulomb z) s sourceJ X|
        ∂productLaw D.g s N) ≤ ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (expScalesCoulomb z) N|))
    (hN7 : ∀ η : ℝ, 0 < η → ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ z ∈ cut_coul_midpoint_window, ∀ s ∈ Icc 0 D.T,
      midRawL2 D.g s (cut_sym_complement_outer D R (N:=N) (expScalesCoulomb z) s sourceJ)
        ≤ C*(N:ℝ)^η*|midRawResidualScale (expScalesCoulomb z) N|)
    (hrows : cut_sym_complement_outer_rows (K := cut_coul_midpoint_window) expScalesCoulomb D R sourceJ) :
    cut_sym_shift_part D R (if sourceJ then 5 else 4) := by
  intro η hη
  obtain ⟨C₁,hC₁,H₁⟩ := hN6 η hη
  obtain ⟨C₂,hC₂,H₂⟩ := hN7 η hη
  obtain ⟨Cg,hCg,HG⟩ := hrows 1 one_pos
  refine ⟨C₁+C₂,add_nonneg hC₁ hC₂,?_⟩
  filter_upwards [H₁,H₂,HG,mid_physical_scales_eventually hsc,hsc.positive_lengths,
    eventually_ge_atTop (1:ℕ)] with N H₁ H₂ HG Hsc hp hN z hz s hs
  obtain ⟨_,_,_,hc,hcB,hν,hL,hL1⟩ := Hsc z hz
  obtain ⟨_,_,_,_,_,he,_⟩ := hp z hz
  obtain ⟨hgm,_,_,_,⟨B,_,hB,_,hgb,_,_⟩,_⟩ := HG z hz s hs
  let μ := vlasovMeasure D.g s
  let _ : IsProbabilityMeasure μ := h.base.isProbabilityMeasure_vlasovMeasure h.frame (profileTimeInterval_subset hs)
  let a := expScalesCoulomb z
  let p := cut_sym_p D R N (a.r N) (a.h N) s
  let g (i j : Phase) := midRieszCLM (midMarkedGradient p sourceJ i j)
  let A := n2A 2 D.g D.χ (a.B N) (a.c N) (a.nu N) (a.L N) s D.flow.Φ
  let I := midInnerForce 2 (a.e N) μ
  let O := midOuterForce 2 (a.e N) μ
  let V := cut_sym_complement_inner D R (N:=N) a s sourceJ
  let W := cut_sym_complement_outer D R (N:=N) a s sourceJ
  have hAm : Measurable (Function.uncurry A) := mid_N2_A_measurable h.frame hs hL.le hL1 D.hχ hc (hc.trans_le hcB) hν
  obtain ⟨hIm,hOm⟩ := mid_force_split_measurable 2 (a.e N) μ
  obtain ⟨hVm,hWm⟩ := cut_mix_complement_measurable (N:=N) sourceJ A g I O hAm hgm hIm hOm
  change Measurable V at hVm
  change Measurable W at hWm
  have heq : cut_sym_part D R (N:=N) a s (if sourceJ then 5 else 4) =
      V+W := funext (cut_sym_complement_eq D R h a (profileTimeInterval_subset hs) sourceJ)
  let T := 2*Real.sqrt ((a.e N)^(-(2*(2:ℝ))))
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hOb (i k : Phase) : ‖O i k‖ ≤ T :=
    mid_outer_force_uniform (by norm_num : (0:ℝ) ≤ 2) he i k
  have hWB (Z : Config N) : |W Z| ≤ ((N:ℝ)^2)⁻¹*∑ q : Fin 4 → Fin N, (2*B*T) := by
    unfold W cut_sym_complement_outer
    rw [abs_mul,abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [Real.norm_eq_abs]
    unfold beTuple
    split_ifs
    · exact mid_outer_kernel_bound N A g O sourceJ hB hT hgb hOb _ _ _ _
    · simp only [abs_zero]
      positivity
  have hW₂ := cut_mix_complement_outer_lintegral W hWm (by positivity)
    (by positivity : 0 ≤ C₂*(N:ℝ)^η*|midRawResidualScale a N|) hWB (H₂ z hz s hs)
  change Measurable _ ∧ _
  rw [heq]
  refine ⟨hVm.add hWm,?_⟩
  let law := productLaw D.g s N
  have habs (Z : Config N) : ENNReal.ofReal |(V+W) Z| ≤ ENNReal.ofReal |V Z| + ENNReal.ofReal |W Z| := by
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
  calc
    _ ≤ ∫⁻ Z, (ENNReal.ofReal |V Z| + ENNReal.ofReal |W Z|) ∂law := lintegral_mono habs
    _ ≤ _ := by
      rw [lintegral_add_left hVm.abs.ennreal_ofReal]
      have H := add_le_add (H₁ z hz s hs) hW₂
      refine H.trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end RieszChaos.ProofsB
