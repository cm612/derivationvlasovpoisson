module
public import RieszChaos.ProofsB.Mid.MidQuadStatFacts
public import RieszChaos.ProofsB.Mid.MidOuterKernelJoint
public import RieszChaos.ProofsB.Mid.MidOuterForceUniform
public import RieszChaos.ProofsB.Mid.MidN3Final
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory Finset Set
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000
/-- Legitimacy of both actual complementary contributions from
fixed-scale measurability and boundedness of the marked gradient. -/
theorem mid_physical_complement_facts {N : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {a : MidScales} (hsc : MidPhysicalScales a N)
    {s : ℝ} (hs : s∈Icc (0:ℝ) T) (he : 0<a.e N) (sourceJ : Bool)
    (hgm : Measurable (Function.uncurry (fun i j=>midRieszCLM (midMarkedGradient (shlP T (a.h N) α χ (a.r N) f Φ s) sourceJ i j))))
    {Q : ℝ} (hQ : 0 ≤ Q) (hgb : ∀ i j,‖midRieszCLM (midMarkedGradient (shlP T (a.h N) α χ (a.r N) f Φ s) sourceJ i j)‖ ≤ Q) :
    let I := midPhysicalComplementInner (N:=N) α T f Φ χ a s sourceJ
    let O := midPhysicalComplementOuter (N:=N) α T f Φ χ a s sourceJ
    Measurable I ∧ Measurable O ∧ Integrable (fun X=>O X^2) (productLaw f s N) := by
  intro I O
  obtain ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  let g (i j : Phase) := midRieszCLM (midMarkedGradient (shlP T (a.h N) α χ (a.r N) f Φ s) sourceJ i j)
  let A := n2A α f χ (a.B N) (a.c N) (a.nu N) (a.L N) s Φ
  let FI := midInnerForce α (a.e N) (vlasovMeasure f s)
  let FO := midOuterForce α (a.e N) (vlasovMeasure f s)
  have hAm := mid_N2_A_measurable hframe hs hL.le hL1 hχ hc (hc.trans_le hcB) hν
  obtain ⟨hIm,hOm⟩ := mid_force_split_measurable α (a.e N) (vlasovMeasure f s)
  have hVI := mid_outer_kernel_joint N A g FI sourceJ hAm hgm hIm
  have hVO := mid_outer_kernel_joint N A g FO sourceJ hAm hgm hOm
  let μ := productLaw f s N
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := hb.isProbabilityMeasure_vlasovMeasure hframe ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_productLaw (hb.isProbabilityMeasure_vlasovMeasure hframe ⟨hs.1,by linarith [hs.2]⟩)
  have hFB (i m : Phase) : ‖FO i m‖ ≤ 2*Real.sqrt ((a.e N)^(-(2*α))) :=
    mid_outer_force_uniform (by linarith [hα.1]) he _ _
  let VI := midOuterKernel N A g FI sourceJ
  let VO := midOuterKernel N A g FO sourceJ
  have hi := mid_grouped_quad_measurable (N:=N) VI hVI
  have ho := mid_quad_stat_measurable (N:=N) VO hVO
  have hbnd (i j k m : Phase) : |VO i j k m| ≤ 2*Q*(2*Real.sqrt ((a.e N)^(-(2*α)))) :=
    mid_outer_kernel_bound N A g FO sourceJ hQ (by positivity) hgb hFB i j k m
  have hO2 := mid_quad_stat_integrable (N:=N) (μ:=μ) VO hVO (by positivity) hbnd
  exact ⟨hi,ho,hO2⟩
end RieszChaos.ProofsB
