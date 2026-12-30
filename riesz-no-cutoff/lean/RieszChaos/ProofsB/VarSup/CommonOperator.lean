module

public import RieszChaos.ProofsB.VarSup.CommonRows
public import RieszChaos.ProofsB.VarSup.CommonGenerator
public import RieszChaos.ProofsB.VarSup.CommonMajorant
public import RieszChaos.ProofsB.VarSup.DysonRep
public import RieszChaos.ProofsB.VarSup.SeriesBound
public import RieszChaos.ProofsB.VarSup.OpFlow

/-! # The covariance remainder uniformly over profiles and observation times -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Proofs
open scoped ENNReal InnerProduct

/-- The time window and the norm bound depend only on the prescribed constants.
In particular both are fixed before choosing the profile and its propagator. -/
theorem varSup_common_operator {α T : ℝ} (hα : 2 < α ∧ α < 3) (hT : 0 < T)
    (L H E S : ℝ) (hL : 0 ≤ L) (hH : 0 ≤ H) (hE : 0 ≤ E) (hS : 0 ≤ S) :
    ∃ δ ∈ Ioc 0 T, ∃ M : ℝ, 0 ≤ M ∧ ∀ {f : ℝ → Phase → ℝ},
      BaseProfile α T f → ∀ D : LinearisedPropagatorData α T f,
      (∀ s ∈ profileTimeInterval T, ∀ x y : Phase,
        ‖rieszField α f s (position x) - rieszField α f s (position y)‖ ≤ L * phaseDist x y) →
      (∀ s ∈ profileTimeInterval T, ∀ z, japaneseBracket z ^ 8 * ‖f s z‖ ≤ H) →
      (∀ s ∈ profileTimeInterval T, ∀ z : Phase, ‖rieszField α f s (position z)‖ ≤ E) →
      (∀ s ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f s z‖ ≤ S) →
      ∀ t ∈ Icc 0 δ,
        let V := (D.Ufam t 0)† * D.Ufam t 0 - 1 + J_t D.Tfam t
        ∃ hv : IsHilbertSchmidt V, hsNormSq V hv ≤ M := by
  obtain ⟨τ,hτ,R,hR,hrows⟩ := varSup_common_rows hα hT L H hL hH
  obtain ⟨C,hC,hgen⟩ := varSup_common_generator (T := T) hα E S hE hS
  obtain ⟨δ,hd,M,hM,hbnd⟩ := varSup_common_majorant hα hτ.1 C R hC hR
  have hδ : δ ∈ Ioc 0 T := ⟨hd.1,hd.2.trans hτ.2⟩
  refine ⟨δ,hδ,M.toReal,ENNReal.toReal_nonneg,?_⟩
  intro f hf D hlip hdec hfield hscore t ht
  let μ := vlasovMeasure f 0
  let : IsProbabilityMeasure μ := isProbabilityMeasure_vlasovMeasure_zero hf
  obtain ⟨A,ha,heq,hflow⟩ := varSup_op_flow hf D
  have hrow := hrows hf D.frame hlip hdec δ ⟨hd.1.le,hd.2⟩
  have hg := hgen hf D hfield hscore A heq hδ hR hrow
  have hfin := hbnd μ (varSupFrameKernel α T D.Φ) hrow
  have hi (s) (hs : s ∈ Icc 0 t) : s ∈ profileTimeInterval T :=
    ⟨hs.1,by linarith [hs.2,ht.2,hδ.2]⟩
  obtain ⟨hs,he⟩ := hflow t (hi t ⟨ht.1,le_rfl⟩)
  let K := varSupGenerator α T f D.Φ
  have hm := varSupGenerator_meas hf D.frame ⟨by linarith [hα.1],hα.2⟩
  let B := fun n => pr_dyson A 0 (n+1) t
  have hb (n) : (∃ r, VarSupUniform μ (varSupSignedDyson μ K n t) r) ∧
      RepresentsIntegralOperator (varSupSignedDyson μ K n t) (B n) := by
    obtain ⟨r,h⟩ := varSup_dyson_rep A K ha hm (fun s h => (hg s h).2) n
    exact ⟨⟨r,(h t ht).1⟩,(h t ht).2⟩
  have hfirst : B 0 + (B 0)† = -J_t D.Tfam t :=
    varSup_op_first A D.Tfam ht.1 ha (fun s hs => heq s (hi s hs))
  dsimp only
  rw [he, ← sub_neg_eq_add, ← hfirst]
  obtain ⟨hv,hv'⟩ := varSup_series_bound hrow ht K hm C hC (fun s h => (hg s h).1)
    (hfin.trans_lt hM) B hs (fun n => (hb n).1) (fun n => (hb n).2)
  exact ⟨hv,hv'.trans (ENNReal.toReal_mono hM.ne hfin)⟩

end RieszChaos.ProofsB
