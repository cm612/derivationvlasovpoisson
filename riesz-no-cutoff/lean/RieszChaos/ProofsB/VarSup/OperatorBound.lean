module

public import RieszChaos.ProofsB.VarSup.GeneratorRep
public import RieszChaos.ProofsB.VarSup.DysonRep
public import RieszChaos.ProofsB.VarSup.SeriesBound
public import RieszChaos.ProofsB.VarSup.OpFlow

/-! # The Hilbert–Schmidt remainder of the supercritical Vlasov propagator -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Proofs
open scoped ENNReal InnerProduct

theorem varSup_operator_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (D : LinearisedPropagatorData α T f) (hα : 2 < α ∧ α < 3) :
    ∃ δ ∈ Ioc 0 T, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 δ,
      let V := (D.Ufam t 0)† * D.Ufam t 0 - 1 + J_t D.Tfam t
      ∃ hv : IsHilbertSchmidt V, hsNormSq V hv ≤ M := by
  let μ := vlasovMeasure f 0
  let : IsProbabilityMeasure μ := isProbabilityMeasure_vlasovMeasure_zero hf
  obtain ⟨A,ha,heq,hflow⟩ := varSup_op_flow hf D
  obtain ⟨w,hw,R,hrep⟩ := varSup_generator_rep hf D hα A heq
  obtain ⟨C,hC,hgen⟩ := varSup_generator_bound hf D.Φ
  obtain ⟨u,hu,hfin⟩ := varSup_frame_majorant hf D.frame hα C hC
  obtain ⟨v,hv,S,_,hrows⟩ := varSup_frame_rows hf D.frame hα
  let δ := min (min u v) w
  have hδ : δ ∈ Ioc 0 T := ⟨lt_min (lt_min hu.1 hv.1) hw.1,
    (min_le_right _ _).trans hw.2⟩
  have hdw : δ ≤ w := min_le_right _ _
  have hdu : δ ≤ u := (min_le_left _ _).trans (min_le_left _ _)
  have hdv : δ ≤ v := (min_le_left _ _).trans (min_le_right _ _)
  let G := varSupMajorant μ (varSupP (varSupFrameKernel α T D.Φ) δ) C
  refine ⟨δ,hδ,(∫⁻ p : Phase × Phase, G p.1 p.2 ^ 2 ∂μ.prod μ).toReal,
    ENNReal.toReal_nonneg,?_⟩
  intro t ht
  have htw := ht.2.trans hdw
  have hi (s) (hs : s ∈ Icc 0 t) : s ∈ profileTimeInterval T :=
    ⟨hs.1,by linarith [hs.2,hw.2]⟩
  obtain ⟨hs,he⟩ := hflow t (hi t ⟨ht.1,le_rfl⟩)
  let K := varSupGenerator α T f D.Φ
  have hm := varSupGenerator_meas hf D.frame ⟨by linarith [hα.1],hα.2⟩
  let B := fun n => pr_dyson A 0 (n+1) t
  have hb (n) : (∃ r, VarSupUniform μ (varSupSignedDyson μ K n t) r) ∧
      RepresentsIntegralOperator (varSupSignedDyson μ K n t) (B n) := by
    obtain ⟨r,h⟩ := varSup_dyson_rep A K ha hm hrep n
    exact ⟨⟨r,(h t ⟨ht.1,htw⟩).1⟩,(h t ⟨ht.1,htw⟩).2⟩
  have hfirst : B 0 + (B 0)† = -J_t D.Tfam t :=
    varSup_op_first A D.Tfam ht.1 ha (fun s hs => heq s (hi s hs))
  dsimp only
  rw [he, ← sub_neg_eq_add, ← hfirst]
  refine varSup_series_bound (hrows δ ⟨hδ.1.le,hdv⟩) ht K hm C hC ?_
    (hfin δ ⟨hδ.1,hdu⟩) B hs (fun n => (hb n).1) (fun n => (hb n).2)
  intro s h x z
  unfold K
  have hi' : s ∈ profileTimeInterval T := ⟨h.1,by linarith [h.2,hδ.2]⟩
  rw [varSupGenerator_eq hi', abs_neg]
  exact hgen s hi' x z

end RieszChaos.ProofsB
