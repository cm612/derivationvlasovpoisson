module

public import RieszChaos.ProofsB.Cut.MixComplementMeasurable
public import RieszChaos.ProofsB.Cut.MixComplementN6
public import RieszChaos.ProofsB.Cut.MixShiftMeas
public import RieszChaos.ProofsB.Cut.MixJetCanonicalOuter
public import RieszChaos.ProofsB.Mid.MidOuterForceUniform

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.N2 RieszChaos.Proofs Set MeasureTheory Filter Finset
open scoped ENNReal InnerProductSpace

set_option maxHeartbeats 785000 in
theorem cut_mix_complement_part_of_N7 (D : CutTrial) {K : Set ℝ} {sc : ℝ → MidScales}
    (hsc : ShellMidScaleData K sc) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hα₂ : D.α ≤ 2) (hdα : ∀ z ∈ K, (sc z).d ≤ 2-D.α) (sourceJ : Bool)
    (hN7 : ∀ η : ℝ, 0 < η → ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, ∀ s ∈ Icc 0 D.T,
      midRawL2 (D.F N) s (midPhysicalComplementOuter (N:=N) D.α D.T (D.F N) D.flow.Φ
        D.χ (sc z) s sourceJ) ≤ C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) :
    cut_mix_shift_part D K sc (if sourceJ then 5 else 4) := by
  intro η hη
  obtain ⟨C₁,hC₁,H₁⟩ := cut_mix_complement_N6 hsc D hm ha hα₂ hdα sourceJ η hη
  obtain ⟨C₂,hC₂,H₂⟩ := hN7 η hη
  obtain ⟨Cg,hCg,HG⟩ := cut_mix_canonical_outer_rows D hsc hm ha hα₂ hdα sourceJ 1 one_pos
  refine ⟨C₁+C₂,add_nonneg hC₁ hC₂,?_⟩
  filter_upwards [H₁,H₂,HG,mid_physical_scales_eventually hsc,hsc.positive_lengths,
    eventually_ge_atTop (1:ℕ)] with N H₁ H₂ HG Hsc hp hN z hz s hs
  obtain ⟨_,_,_,hc,hcB,hν,hL,hL1⟩ := Hsc z hz
  obtain ⟨_,_,_,_,_,he,_⟩ := hp z hz
  obtain ⟨hgm,_,_,_,⟨B,_,hB,_,hgb,_,_⟩,_⟩ := HG z hz s hs
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  let a := sc z
  let p := shlP D.T (a.h N) D.α D.χ (a.r N) (D.F N) D.flow.Φ s
  let g (i j : Phase) := midRieszCLM (midMarkedGradient p sourceJ i j)
  let A := n2A D.α (D.F N) D.χ (a.B N) (a.c N) (a.nu N) (a.L N) s D.flow.Φ
  let I := midInnerForce D.α (a.e N) μ
  let O := midOuterForce D.α (a.e N) μ
  let V := midPhysicalComplementInner (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ a s sourceJ
  let W := midPhysicalComplementOuter (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ a s sourceJ
  have hAm : Measurable (Function.uncurry A) := cut_mix_shift_A_meas D hm hN hc hcB hν hL.le hL1 hs
  obtain ⟨hIm,hOm⟩ := mid_force_split_measurable D.α (a.e N) μ
  obtain ⟨hVm,hWm⟩ := cut_mix_complement_measurable (N:=N) sourceJ A g I O hAm hgm hIm hOm
  change Measurable V at hVm
  change Measurable W at hWm
  have heq : midPhysicalE2Part (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ a s (if sourceJ then 5 else 4) =
      V+W := funext (cut_mix_complement_eval D hm hN a hs sourceJ)
  let T := 2*Real.sqrt ((a.e N)^(-(2*D.α)))
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hOb (i k : Phase) : ‖O i k‖ ≤ T :=
    mid_outer_force_uniform (by linarith [D.hα.one_lt]) he i k
  have hWB (Z : Config N) : |W Z| ≤ ((N:ℝ)^2)⁻¹*∑ q : Fin 4 → Fin N, (2*B*T) := by
    unfold W midPhysicalComplementOuter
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
  let law := productLaw (D.F N) s N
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
