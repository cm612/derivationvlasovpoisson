module

public import RieszChaos.ProofsB.VarSup.GeneratorRep
public import RieszChaos.ProofsB.VarSup.DysonRep
public import RieszChaos.ProofsB.VarSup.SeriesHS
public import RieszChaos.ProofsB.VarSup.OpFlow

/-! # The Hilbert–Schmidt remainder of the supercritical Vlasov propagator -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Proofs
open scoped ENNReal InnerProduct

theorem varSup_operator_HS {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (D : LinearisedPropagatorData α T f) (hα : 2 < α ∧ α < 3) :
    ∃ δ ∈ Ioc 0 T, ∀ t ∈ Ioc 0 δ,
      IsHilbertSchmidt ((D.Ufam t 0)† * D.Ufam t 0 - 1 + J_t D.Tfam t) := by
  let μ := vlasovMeasure f 0
  let : IsProbabilityMeasure μ := isProbabilityMeasure_vlasovMeasure_zero hf
  obtain ⟨A,ha,heq,hflow⟩ := varSup_op_flow hf D
  obtain ⟨w,hw,R,hrep⟩ := varSup_generator_rep hf D hα A heq
  obtain ⟨C,hC,hgen⟩ := varSup_generator_bound hf D.Φ
  obtain ⟨u,hu,hfin⟩ := varSup_frame_majorant hf D.frame hα C hC
  obtain ⟨v,hv,S,_,hrows⟩ := varSup_frame_rows hf D.frame hα
  refine ⟨min (min u v) w, ⟨lt_min (lt_min hu.1 hv.1) hw.1,
    (min_le_right _ _).trans hw.2⟩, ?_⟩
  intro t ht
  obtain ⟨htuv,htw⟩ := le_min_iff.mp ht.2
  obtain ⟨htu,htv⟩ := le_min_iff.mp htuv
  have hi (s) (hs : s ∈ Icc 0 t) : s ∈ profileTimeInterval T :=
    ⟨hs.1,by linarith [hs.2,hw.2]⟩
  obtain ⟨hs,he⟩ := hflow t (hi t ⟨ht.1.le,le_rfl⟩)
  let K := varSupGenerator α T f D.Φ
  have hm := varSupGenerator_meas hf D.frame ⟨by linarith [hα.1],hα.2⟩
  let B := fun n => pr_dyson A 0 (n+1) t
  have hb (n) : (∃ r, VarSupUniform μ (varSupSignedDyson μ K n t) r) ∧
      RepresentsIntegralOperator (varSupSignedDyson μ K n t) (B n) := by
    obtain ⟨r,h⟩ := varSup_dyson_rep A K ha hm hrep n
    exact ⟨⟨r,(h t ⟨ht.1.le,htw⟩).1⟩,(h t ⟨ht.1.le,htw⟩).2⟩
  have hfirst : B 0 + (B 0)† = -J_t D.Tfam t :=
    varSup_op_first A D.Tfam ht.1.le ha (fun s hs => heq s (hi s hs))
  rw [he, ← sub_neg_eq_add, ← hfirst]
  refine varSup_series_HS (hrows t ⟨ht.1.le,htv⟩) ht.1.le K hm C hC ?_
    (hfin t ⟨ht.1,htu⟩) B hs (fun n => (hb n).1) (fun n => (hb n).2)
  intro s h x z
  unfold K
  rw [varSupGenerator_eq (hi s h), abs_neg]
  exact hgen s (hi s h) x z

end RieszChaos.ProofsB
