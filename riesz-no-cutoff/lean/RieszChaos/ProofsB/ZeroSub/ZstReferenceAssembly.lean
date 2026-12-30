module

public import RieszChaos.ProofsB.ZeroSub.ZstReferenceCentre
public import RieszChaos.ProofsB.ZeroSub.ZsbLayers
public import RieszChaos.Proofs.RegBackwardData
public import RieszChaos.Main.ProcessData

/-! # Backward data from the regularised propagator and its Hilbert–Schmidt perturbation -/

@[expose] public section

open MeasureTheory Set Filter RieszChaos.Proofs
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

theorem zst_gram_spectral {μ : Measure Phase} {I : Set ℝ} {K : ℝ → Phase → Phase → ℝ}
    {TR : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {UR : ℝ → ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hprop : IsLinearisedPropagator I K TR UR) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (hW : IsHilbertSchmidt (UR t s - 1)) :
    IsSelfAdjoint (-P_R UR s t) ∧ Nonempty (HasSpectralResolution (-P_R UR s t)) := by
  let G := UR t s
  let W := G - 1
  have hGe : G = 1 + W := by simp [W]
  have hB : IsSelfAdjoint (G† ∘L G) := by
    have h := IsSelfAdjoint.star_mul_self G
    rwa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] at h
  have hSa : IsSelfAdjoint (-P_R UR s t) :=
    (IsSelfAdjoint.sub (IsSelfAdjoint.one _) hB).neg
  have he : -P_R UR s t = W + W† + W† ∘L W := by
    change -(1 - G† ∘L G) = _
    rw [show G† ∘L G = (1 + W†) * (1 + W) by
      simp [hGe, ContinuousLinearMap.mul_def]]
    rw [← ContinuousLinearMap.mul_def]
    noncomm_ring
  have hGH : IsHilbertSchmidt (-P_R UR s t) := by
    rw [he]
    exact hl_isHilbertSchmidt_add (hl_isHilbertSchmidt_add hW (ps_isHilbertSchmidt_adjoint W hW))
      (ps_isHilbertSchmidt_comp_left (W†) W hW)
  refine ⟨hSa, exists_spectralResolution_of_quadratic_pos _ hGH hSa ?_⟩
  intro x hx
  have hcomp := hprop.composition s hs t ht s hs
  have hinv : UR s t (UR t s x) = x := by
    have h := congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => L x)
      (hcomp.trans (hprop.identity s hs))
    simpa using h
  have hGx : G x ≠ 0 := fun h => hx (by rw [← hinv, show UR t s x = 0 from h, map_zero])
  have hkey : ⟪x,x⟫_ℝ + ⟪(-P_R UR s t) x,x⟫_ℝ = ‖G x‖ ^ 2 := by
    have hval : (-P_R UR s t) x = (G†) (G x) - x := by simp [P_R, G] <;> abel
    rw [hval, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq (G x)]
    ring
  rw [hkey]
  exact pow_pos (norm_pos_iff.mpr hGx) 2

theorem zst_backward_assemble {α T R : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (D : LinearisedData α T f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    (h0 : (0 : ℝ) ∈ profileTimeInterval T)
    {TR : ℝ → Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)}
    {UR : ℝ → ℝ → Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)}
    (hprop : IsLinearisedPropagator (profileTimeInterval T)
      (regularisedPulledBackKernel α χ R f D.Φ) TR UR)
    (hfix : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      FixesConstants (UR t s) ∧ FixesConstants ((UR t s)†))
    (hHS : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      IsHilbertSchmidt (UR t s - 1)) :
    ∃ Q : ZsbBackwardData D f χ R, Q.TR = TR ∧ Q.UR = UR ∧
      ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
        Measurable (Function.uncurry (Q.P s t)) ∧ IsHilbertSchmidtKernel (vlasovMeasure f 0) (Q.P s t) := by
  classical
  have hspec s hs t ht := zst_gram_spectral hprop hs ht (hHS s hs t ht)
  have hex (s t : ℝ) : ∃ P : Phase → Phase → ℝ, s ∈ profileTimeInterval T →
      t ∈ profileTimeInterval T → Measurable (Function.uncurry P) ∧
      IsHilbertSchmidtKernel (vlasovMeasure f 0) P ∧
      RepresentsIntegralOperator P (P_R UR s t) ∧ (∀ x y, P x y = P y x) ∧
      IsSeparatelyCentredKernel (vlasovMeasure f 0) P := by
    by_cases h : s ∈ profileTimeInterval T ∧ t ∈ profileTimeInterval T
    · obtain ⟨hSa, ⟨r⟩⟩ := hspec s h.1 t h.2
      obtain ⟨K, hm, hK, hr⟩ := zst_spectral_rep r
      have hp : RepresentsIntegralOperator (fun x y => -K x y) (P_R UR s t) := by
        simpa only [neg_neg] using krn_represents_neg hr
      have hc := P_R_killsConstants s t (hfix s h.1 t h.2).1 (hfix s h.1 t h.2).2
      have hS : IsSelfAdjoint (P_R UR s t) := by simpa only [neg_neg] using hSa.neg
      have hm' : Measurable (Function.uncurry (fun x y => -K x y)) := hm.neg
      have hK' : IsHilbertSchmidtKernel (vlasovMeasure f 0) (fun x y => -K x y) := hK.neg
      obtain ⟨P, hP⟩ := zst_rep_centre hS hc hm' hK' hp
      exact ⟨P, fun _ _ => hP⟩
    · exact ⟨fun _ _ => 0, fun hs ht => (h ⟨hs, ht⟩).elim⟩
  choose P hP using hex
  refine ⟨⟨TR, UR, hprop, P, ?_, ?_, ?_, ?_⟩, rfl, rfl, ?_⟩
  · exact fun s hs t ht => (hP s t hs ht).2.2.1
  · exact fun s hs t ht => (hP s t hs ht).2.2.2.1
  · exact fun s hs t ht => (hP s t hs ht).2.2.2.2
  · exact fun t ht => (hspec 0 h0 t ht).2.some
  · exact fun s hs t ht => ⟨(hP s t hs ht).1, (hP s t hs ht).2.1⟩

#print axioms zst_gram_spectral
#print axioms zst_backward_assemble

end RieszChaos.ProofsB
