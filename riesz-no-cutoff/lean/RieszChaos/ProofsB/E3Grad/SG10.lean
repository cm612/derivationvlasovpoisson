module

public import RieszChaos.ProofsB.E3Grad.SG9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

set_option maxHeartbeats 790000 in
lemma m6CanonP_contDiff_phase (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N) (s t : ℝ) :
    ContDiff ℝ 1 (fun p : Phase × Phase => m6CanonP hb hΦ N s t p.1 p.2) := by
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hΦfields : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  have hN0 : N ≠ 0 := by omega
  have hRs : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  let Tx : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) :=
    m6TX hb hΦ N
  obtain ⟨M, hM0, hM⟩ := m6TX_exists_bound hb hΦ hN
  have hK : WKernel (vlasovMeasure f 0)
      (fun r z z' => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ
        (kpProj 0 T0 r) z z') :=
    m6W hf hΦfields hT0 hχ hRs
  have hcd := kp11_kp10P_contDiff (Tx := m6TX hb hΦ N)
    hK (m6TX_cont hb hΦ hN) hM s t
  have heq : (fun p : Phase × Phase => m6CanonP hb hΦ N s t p.1 p.2) =
      fun p => kp10P hK (m6TX hb hΦ N) s t p.1 p.2 := by
    funext p
    dsimp only [m6CanonP]
    rw [dite_eq_right hN0]
  rw [heq]
  exact hcd

end RieszChaos.ProofsB.E3
namespace RieszChaos.ProofsB.E3
variable {μ : Measure Phase}

lemma continuous_partial_fst_measurable
    {F : ℝ × (Phase × Phase) → ℝ} (hF : Continuous F) :
    Measurable (fun q : ℝ × (Phase × Phase) =>
      fderiv ℝ (fun x : Phase => F (q.1, (x, q.2.2))) q.2.1) := by
  let G : (ℝ × (Phase × Phase)) → Phase → ℝ := fun p x => F (p.1, (x, p.2.2))
  have hG : Continuous (Function.uncurry G) := by
    have hmap : Continuous (fun r : (ℝ × (Phase × Phase)) × Phase =>
        ((r.1.1, (r.2, r.1.2.2)) : ℝ × (Phase × Phase))) := by
      have h1 : Continuous (fun r : (ℝ × (Phase × Phase)) × Phase => r.1.1) :=
        continuous_fst.comp continuous_fst
      have h2 : Continuous (fun r : (ℝ × (Phase × Phase)) × Phase => r.2) :=
        continuous_snd
      have h3 : Continuous (fun r : (ℝ × (Phase × Phase)) × Phase => r.1.2.2) :=
        (continuous_snd.comp continuous_snd).comp continuous_fst
      exact h1.prodMk (h2.prodMk h3)
    have h := hF.comp hmap
    change Continuous (fun r : (ℝ × (Phase × Phase)) × Phase =>
      F (r.1.1, (r.2, r.1.2.2)))
    exact h
  have hm := measurable_fderiv_with_param (𝕜 := ℝ) hG
  let φ : ℝ × (Phase × Phase) → ((ℝ × (Phase × Phase)) × Phase) :=
    fun q => (q, q.2.1)
  have hφ : Measurable φ :=
    measurable_id.prodMk (measurable_fst.comp measurable_snd)
  have hcomp := hm.comp hφ
  change Measurable (fun q : ℝ × (Phase × Phase) =>
    fderiv ℝ (fun x : Phase => F (q.1, (x, q.2.2))) q.2.1)
  convert hcomp using 1
  funext q
  rfl

lemma continuous_partial_snd_measurable
    {F : ℝ × (Phase × Phase) → ℝ} (hF : Continuous F) :
    Measurable (fun q : ℝ × (Phase × Phase) =>
      fderiv ℝ (fun x : Phase => F (q.1, (q.2.1, x))) q.2.2) := by
  let G : (ℝ × (Phase × Phase)) → Phase → ℝ := fun p x => F (p.1, (p.2.1, x))
  have hG : Continuous (Function.uncurry G) := by
    have hmap : Continuous (fun r : (ℝ × (Phase × Phase)) × Phase =>
        ((r.1.1, (r.1.2.1, r.2)) : ℝ × (Phase × Phase))) := by
      have h1 : Continuous (fun r : (ℝ × (Phase × Phase)) × Phase => r.1.1) :=
        continuous_fst.comp continuous_fst
      have h2 : Continuous (fun r : (ℝ × (Phase × Phase)) × Phase => r.1.2.1) :=
        (continuous_fst.comp continuous_snd).comp continuous_fst
      have h3 : Continuous (fun r : (ℝ × (Phase × Phase)) × Phase => r.2) :=
        continuous_snd
      exact h1.prodMk (h2.prodMk h3)
    have h := hF.comp hmap
    change Continuous (fun r : (ℝ × (Phase × Phase)) × Phase =>
      F (r.1.1, (r.1.2.1, r.2)))
    exact h
  have hm := measurable_fderiv_with_param (𝕜 := ℝ) hG
  let φ : ℝ × (Phase × Phase) → ((ℝ × (Phase × Phase)) × Phase) :=
    fun q => (q, q.2.2)
  have hφ : Measurable φ :=
    measurable_id.prodMk (measurable_snd.comp measurable_snd)
  have hcomp := hm.comp hφ
  change Measurable (fun q : ℝ × (Phase × Phase) =>
    fderiv ℝ (fun x : Phase => F (q.1, (q.2.1, x))) q.2.2)
  convert hcomp using 1
  funext q
  rfl
