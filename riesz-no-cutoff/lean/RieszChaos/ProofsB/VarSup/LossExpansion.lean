module

public import RieszChaos.ProofsB.VarSup.DysonRep
public import RieszChaos.ProofsB.VarSup.FrameGenerator
public import RieszChaos.ProofsB.VarSup.OpFlow
public import RieszChaos.ProofsB.UniformPulledBack
public import RieszChaos.Proofs.Centring
public import RieszChaos.Main.ProcessData

/-! # The signed expansion on the whole profile interval -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set RieszChaos.Proofs
open scoped ENNReal

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

private theorem varSup_loss_neg {μ : Measure Phase} {K : Phase → Phase → ℝ}
    {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (h : RepresentsIntegralOperator K A) :
    RepresentsIntegralOperator (fun x y => -K x y) (-A) := by
  intro a
  filter_upwards [h a, Lp.coeFn_neg (A a)] with x hx hn
  change (-(A a) : Lp ℝ 2 μ) x = _
  rw [hn]
  change -((A a : Phase → ℝ) x) = _
  rw [hx]
  simp only [neg_mul, integral_neg]

private theorem varSup_loss_pair {μ : Measure Phase} {K G : Phase → Phase → ℝ}
    {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {R : ℝ≥0∞}
    (hR : R < ⊤)
    (hrow : ∀ x, (∫⁻ z, ‖K x z‖ₑ ∂μ) ≤ R)
    (hcol : ∀ z, (∫⁻ x, ‖K x z‖ₑ ∂μ) ≤ R)
    (h : RepresentsIntegralOperator K A) (hm : Measurable (Function.uncurry G))
    (he : ∀ x z, G x z = -K x z) :
    VarSupUniform μ K R ∧ VarSupUniform μ G R ∧ RepresentsIntegralOperator G (-A) := by
  have hg : G = fun x z => -K x z := funext fun x => funext (he x)
  rw [hg] at hm ⊢
  have hk : Measurable (Function.uncurry K) := by
    change Measurable (fun p : Phase × Phase => -K p.1 p.2) at hm
    have hh : Measurable (fun p : Phase × Phase => -(-K p.1 p.2)) := hm.neg
    change Measurable (fun p : Phase × Phase => K p.1 p.2)
    simpa only [neg_neg] using hh
  refine ⟨⟨hk,hR,hrow,hcol⟩, ⟨hm,hR,fun x => ?_,fun z => ?_⟩, varSup_loss_neg h⟩
  · simpa only [eNorm_neg] using hrow x
  · simpa only [eNorm_neg] using hcol z

private theorem varSup_loss_slice {G : ℝ → Phase → Phase → ℝ}
    (h : Measurable (fun p : ℝ × Phase × Phase => G p.1 p.2.1 p.2.2)) (s : ℝ) :
    Measurable (Function.uncurry (G s)) :=
  h.comp (show Measurable (fun p : Phase × Phase => (s,p)) from measurable_const.prodMk measurable_id)

/-- Schur control of the signed generator throughout the profile interval. -/
theorem varSup_loss_uniform (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    (D : LinearisedData α T f) :
    ∃ R : ℝ≥0∞, R < ⊤ ∧ ∀ s ∈ profileTimeInterval T,
      VarSupUniform (vlasovMeasure f 0) (pulledBackKernel α f D.Φ s) R ∧
      VarSupUniform (vlasovMeasure f 0) (varSupGenerator α T f D.Φ s) R ∧
      RepresentsIntegralOperator (varSupGenerator α T f D.Φ s) (-(D.Tfam s)) := by
  obtain ⟨R,hR,hbound⟩ := pulledBackKernel_uniform_schur hf.toC2 hα D.frame
  refine ⟨R,hR,?_⟩
  intro s hs
  have hm : Measurable (Function.uncurry (varSupGenerator α T f D.Φ s)) :=
    varSup_loss_slice (G := varSupGenerator α T f D.Φ) (varSupGenerator_meas hf D.frame hα) s
  exact varSup_loss_pair (K := pulledBackKernel α f D.Φ s)
    (G := varSupGenerator α T f D.Φ s) (A := D.Tfam s) hR (fun x => (hbound s hs x).1) (hbound s hs (0 : Phase)).2
    (D.propagator.represents s hs) hm
    (varSupGenerator_eq (α := α) (f := f) (Φ := D.Φ) hs)

/-- Every nonconstant term of the propagator is represented by its signed
time-ordered kernel, including at horizons beyond a short visit interval. -/
theorem varSup_loss_expansion (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let μ := vlasovMeasure f 0
    let K := varSupGenerator α T f D.Φ
    ∃ B : ℕ → VarSupOp μ, Summable (fun n => ‖B n‖) ∧
      D.Ufam t 0 = 1 + ∑' n, B n ∧
      ∀ n, (∃ R, VarSupUniform μ (varSupSignedDyson μ K n t) R) ∧
        RepresentsIntegralOperator (varSupSignedDyson μ K n t) (B n) := by
  intro μ K
  let : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  obtain ⟨R,_,hu⟩ := varSup_loss_uniform hf hα D
  let P : LinearisedPropagatorData α T f := {
    Φ := D.Φ
    Tfam := D.Tfam
    Ufam := D.Ufam
    frame := D.frame
    T_continuous := D.T_continuous
    propagator := D.propagator
    kernel_centred := fun _ hs => pulledBackKernel_separatelyCentred_proof D.frame
      (fun _ hr => linearisedKernel_separatelyCentred_proof hf.toC2 hα hr) hs
    kernel_schur := fun s hs => (hu s hs).1.schur }
  obtain ⟨A,hA,he,hU⟩ := varSup_op_flow hf P
  have hsub (s : ℝ) (hs : s ∈ Icc 0 T) : s ∈ profileTimeInterval T :=
    ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨hsum,hexp⟩ := hU t (hsub t ht)
  refine ⟨fun n => pr_dyson A 0 (n+1) t, hsum, hexp, ?_⟩
  intro n
  obtain ⟨S,hS⟩ := varSup_dyson_rep (δ := T) (R := R) A K hA
    (varSupGenerator_meas hf D.frame hα) (fun s hs => by
      rw [he s (hsub s hs)]
      exact (hu s (hsub s hs)).2) n
  exact ⟨⟨S,(hS t ht).1⟩,(hS t ht).2⟩

end RieszChaos.ProofsB
