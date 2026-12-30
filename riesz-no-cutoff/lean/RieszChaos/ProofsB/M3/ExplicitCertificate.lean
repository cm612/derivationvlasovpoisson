module
public import RieszChaos.ProofsB.M3.ExplicitGate
public import RieszChaos.ProofsB.M3.ExplicitRaw
public import RieszChaos.ProofsB.M3.Correction
public import RieszChaos.ProofsB.Mid.MidCertificateEventual
public import RieszChaos.ProofsB.Mid.MidPhysicalFixedActual
public import RieszChaos.ProofsB.Mid.MidPhysicalZEvaluate
public import RieszChaos.ProofsB.Mid.MidUniformRawL2
public import RieszChaos.ProofsB.Mid.MidUniformTActual
public import RieszChaos.ProofsB.Mid.MidUniformPFirst
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped Topology ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 790000 in
/-- Conditional physical certificate retaining both the cutoff formula and
the common threshold for all shell parameters. Based on MidPhysicalCertificate. -/
theorem mthree_explicit_certificate {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hα2 : α   ≤   2) (hdα : ∀ z∈K,(sc z).d   ≤   2-α)
    (hb : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N,IsRieszParticleFlow α (S N))
    (hZ : UniformShellTimeStarBound K T
      (fun z N s=>midRawL2 f s (fun X : Config N=>
        (N:ℝ)⁻¹*midTripleSum (fun i j k=>
          shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s ((X i).1,(X i).2+(N:ℝ)⁻¹•n2A α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) ((sc z).L N) s Φ (X i) (X k)) (X j)-
          shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s (X i) (X j))))
      (fun z N=>(sc z).L N*midU (sc z) N))
    (hW : UniformShellTimeStarBound K T (fun z N s=>midRawL2 f s (midPhysicalW (N:=N) α T f Φ χ (sc z) s))
      (fun z N=>midTNormScale (sc z) N))
    (hE₂ : ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,Integrable (fun X=>
      particleTransportDerivative T (S N) (midPhysicalZ α T f Φ χ (sc z)) s X-midPhysicalW α T f Φ χ (sc z) s X) (productLaw f s N))
    (hR : UniformShellTimeStarBound K T
      (fun z N s=>configL1Norm f s (fun X=>particleTransportDerivative T (S N) (midPhysicalP α T f Φ χ (sc z)) s X+
        pairKernelAverage (shellSymmetrisedKernel α χ ((sc z).r N) f s) X+midPhysicalW α T f Φ χ (sc z) s X)+
        configL1Norm f s (fun X=>particleTransportDerivative T (S N) (midPhysicalZ α T f Φ χ (sc z)) s X-midPhysicalW α T f Φ χ (sc z) s X))
      (fun z N=>midRawResidualScale (sc z) N)) :
    ∃ N₀ : ℕ, (∀ N ≥ N₀, ∀ z ∈ K, MidPhysicalScales (sc z) N) ∧
      mthree_result α T f K sc χ S (fun z N =>
        mthree_correction (N := N) N₀ hsc.delta α T f Φ χ (sc z)) := by
  let P (z : ℝ) (N : ℕ) := midPhysicalP (N:=N) α T f Φ χ (sc z)
  let Z (z : ℝ) (N : ℕ) := midPhysicalZ (N:=N) α T f Φ χ (sc z)
  let W (z : ℝ) (N : ℕ) := midPhysicalW (N:=N) α T f Φ χ (sc z)
  have Hsc := mid_physical_scales_eventually hsc
  have Hfixed : ∀ᶠ N : ℕ in atTop,∀ z∈K,MidPhysicalFixed α T f χ (sc z) (S N) (P z N) (Z z N) (W z N) := by
    filter_upwards [Hsc,hE₂] with N hh hi z hz
    exact mid_physical_fixed_actual hα hb.toBaseProfile hframe hχ (hh z hz) (hS N) (hi z hz)
  have HB (z : ℝ) (_ : z∈K) (N : ℕ) (s : ℝ) (hs : s∈Icc (0:ℝ) T) :
      let B := fun X : Config N=>pairKernelAverage (shellSymmetrisedKernel α χ ((sc z).r N) f s) X
      Measurable B ∧ Integrable B (productLaw f s N) ∧ Integrable (fun X=>B X^2) (productLaw f s N) := by
    intro B
    obtain ⟨hBm,hB2⟩ := mid_raw_B_integrable (N:=N) (r:=(sc z).r N) hα hb.toBaseProfile hframe hχ hs
    haveI : IsProbabilityMeasure (productLaw f s N) := isProbabilityMeasure_productLaw
      (hb.toBaseProfile.isProbabilityMeasure_vlasovMeasure hframe ⟨hs.1,by linarith [hs.2]⟩)
    exact ⟨hBm,MemLp.integrable (by norm_num : (1:ℝ≥0∞)  ≤  2) ((memLp_two_iff_integrable_sq hBm.aestronglyMeasurable).mpr hB2),hB2⟩
  have HB2 := mid_uniform_B_actual hsc hα hα2 hdα hb.toBaseProfile hframe hχ
    (Filter.Eventually.of_forall (fun N z hz s hs=>⟨(HB z hz N s hs).1.aestronglyMeasurable,(HB z hz N s hs).2.2⟩))
  have HP := mid_uniform_P_first hsc hα.1 hα2 hdα hb.toBaseProfile hframe hχ
  have HZ : UniformShellTimeStarBound K T (fun z N s=>midRawL2 f s (Z z N s)) (fun z N=>(sc z).L N*midU (sc z) N) := by
    intro η hη
    obtain ⟨C,hC,H⟩ := hZ η hη
    refine ⟨C,hC,?_⟩
    filter_upwards [H,Hsc] with N hh ha z hz s hs
    have he := funext (mid_physical_Z_evaluate hα hb.toBaseProfile hframe hχ (ha z hz) hs)
    change ‖midRawL2 f s (midPhysicalZ α T f Φ χ (sc z) s)‖  ≤  _
    rw [he]
    exact hh z hz s hs
  have Hpt (a : ℝ) (ha : 0<a) : ∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      (productLaw f s N).real {X | midCutoffLam hsc.delta N/2 < |P z N s X|}  ≤  C*(N:ℝ)^(-a) := by
    obtain ⟨C,hC,H⟩ := mid_uniform_P_tail hsc hα.1 hα2 hdα hb.toBaseProfile hframe hχ a ha
    refine ⟨C,hC,?_⟩
    filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N hh hn z hz s hs
    unfold P midPhysicalP midCutoffLam
    have he : max N 1=N := max_eq_left hn
    simpa [he] using hh z hz s hs
  obtain ⟨N₀, hN, raw, hp, hz⟩ := mthree_explicit_gate P Z W Hsc Hfixed HB HP HZ HB2 hW Hpt hR
  have h := mthree_explicit_raw hb hframe K sc hsc χ S hS raw
  rw [hp, hz] at h
  exact ⟨N₀, hN, h⟩
end RieszChaos.ProofsB
