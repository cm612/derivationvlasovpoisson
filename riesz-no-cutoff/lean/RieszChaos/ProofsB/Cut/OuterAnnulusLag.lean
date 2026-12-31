module

public import RieszChaos.ProofsB.Cut.OuterAnnulusBounded
public import RieszChaos.ProofsB.MshSSC

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs

local instance : ContinuousSMul ℝ Phase := Prod.continuousSMul
local instance : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul

set_option maxHeartbeats 550000 in
/-- Exact transport identity for the full annulus primitive. -/
theorem cut_outer_annulus_lag {α T h : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hh : 0 < h) (χ : ℝ → ℝ) (hχ : SmoothCutoff χ) (a r : ℝ) (ha : 0 < a) (har : a ≤ r)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    :
    TransportDifferentiable T S (fun t W =>
        pairKernelAverage (micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ t) W) ∧
    ∀ {s : ℝ}, s ∈ profileTimeInterval T → ∀ {Z : Config N}, IsCollisionFree Z →
      particleTransportDerivative T S (fun t W =>
          pairKernelAverage (micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ t) W) s Z =
        pairKernelAverage (micTriDrift T h (bKernel (cut_annulus_pair α χ a r f)) Φ s) Z +
          (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            (if i < j then micForcePair α f (micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ)
              s Z i j else 0) := by
  have hT : 0 < T := hbase.hT
  have hβc := cut_outer_annulus_continuousOn hα hbase hχ ha har
  have hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => bKernel (cut_annulus_pair α χ a r f) t q.1 q.2) w :=
    fun t ht w => (cut_outer_annulus_hasFDerivAt hα hbase hχ ha har ht w).differentiableAt
  have hβpg := cut_outer_annulus_fderiv_continuousOn hα hbase hχ ha har
  have hprob : ∀ t ∈ profileTimeInterval T, IsProbabilityMeasure (vlasovMeasure f t) :=
    fun t ht => msh_mass hbase hframe ht
  obtain ⟨C,hC0,hC⟩ := cut_outer_annulus_bounded hα hbase hχ ha har
  let β := bKernel (cut_annulus_pair α χ a r f)
  have hSym (t : ℝ) (x y : Phase) : β t x y = β t y x :=
    add_comm (cut_annulus_pair α χ a r f t x y) (cut_annulus_pair α χ a r f t y x)
  have hfub (t : ℝ) (ht : t ∈ profileTimeInterval T) (z : Phase) :
      Integrable (fun q : Phase × ℝ => (1-q.2/h)*β (micClamp T (t+q.2))
        (Φ (micClamp T (t+q.2)) t z) (Φ (micClamp T (t+q.2)) t q.1))
        ((vlasovMeasure f t).prod (volume.restrict (Ioc (0:ℝ) h))) := by
    let : IsProbabilityMeasure (vlasovMeasure f t) := hprob t ht
    exact msh_fubini_integrable (β := β) hT hframe hh hβc hC ht z
  have hl := mic_shell_lag (β := β) hT hframe hh hS hprob hSym hβc hβd
    (fun t ht => cut_outer_annulus_centred hα hbase hχ ha har ht)
    hfub
    (fun t ht w => msh_micTri_differentiableAt hT hframe hh hβc hβd hβpg ht w)
    (msh_micTri_fderiv_continuousOn hT hframe hh hβc hβd hβpg)
  exact ⟨hl.2.2.1, fun {s} hs {Z} hZ => hl.2.2.2 hs hZ⟩


theorem cut_outer_annulus_ssc {α T h : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N} (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) (hh : 0 < h) (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (a r : ℝ) (ha : 0 < a) (har : a ≤ r) (hS : IsRieszParticleFlow α S) :
    SmoothSymmetricCorrection T S (mshPClamp (N := N) T h (bKernel (cut_annulus_pair α χ a r f)) Φ) := by
  have hT : 0 < T := hbase.hT
  have hβc := cut_outer_annulus_continuousOn hα hbase hχ ha har
  have hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => bKernel (cut_annulus_pair α χ a r f) t q.1 q.2) w :=
    fun t ht w => (cut_outer_annulus_hasFDerivAt hα hbase hχ ha har ht w).differentiableAt
  have hβpg := cut_outer_annulus_fderiv_continuousOn hα hbase hχ ha har
  obtain ⟨C, hC0, hCb⟩ := cut_outer_annulus_bounded hα hbase hχ ha har
  have hTr := (cut_outer_annulus_lag hα hbase hframe hh χ hχ a r ha har hS).1
  refine
    { measurable := msh_mshPClamp_measurable (h := h) hT hframe hβc
      bounded := msh_mshPClamp_bounded hT hframe hh hC0 hCb
      transport := msh_mshPClamp_transport (α := α) (f := f) (Φ := Φ) (h := h) hT hTr
      smooth := msh_mshPClamp_smooth hα hbase hframe hh hβc hβd hβpg
      symmetric := ?_ }
  intro s σ Z
  unfold mshPClamp
  exact msh_pairAvg_perm (micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ (micClamp T s))
    (fun x y => msh_micTri_symm (T := T) (h := h) (α := α) (f := f) (Φ := Φ)
      (β := bKernel (cut_annulus_pair α χ a r f)) (fun t z z' => add_comm (cut_annulus_pair α χ a r f t z z') (cut_annulus_pair α χ a r f t z' z)) (micClamp T s) x y) Z σ


end RieszChaos.ProofsB
