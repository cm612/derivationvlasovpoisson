module

public import RieszChaos.ProofsB.VarSup.LocalRows
public import RieszChaos.ProofsB.VarSup.LocalGenerator
public import RieszChaos.ProofsB.VarSup.CommonMajorant
public import RieszChaos.ProofsB.VarSup.DysonRep
public import RieszChaos.ProofsB.VarSup.SeriesBound
public import RieszChaos.ProofsB.VarSup.LocalFlow

/-! # The covariance remainder uniformly over profiles and observation times -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Proofs
open scoped ENNReal InnerProduct

/-- Analytic estimates on the actual lifetime of the local profile.
Writing T = τ − 1 allows any positive lifetime τ. -/
structure VarSupLocal (α T L H E S : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  prob : IsProbabilityMeasure (vlasovMeasure f 0)
  pos : ∀ s ∈ profileTimeInterval T, ∀ z, 0 < f s z
  scorec : ContinuousOn (fun p : ℝ × Phase => velocityScore f p.1 p.2)
    (profileTimeInterval T ×ˢ Set.univ)
  fieldc : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
    (profileTimeInterval T ×ˢ Set.univ)
  lip : ∀ s ∈ profileTimeInterval T, ∀ x y : Phase,
    ‖rieszField α f s (position x) - rieszField α f s (position y)‖ ≤ L * phaseDist x y
  decay : ∀ s ∈ profileTimeInterval T, ∀ z, japaneseBracket z ^ 8 * ‖f s z‖ ≤ H
  field : ∀ s ∈ profileTimeInterval T, ∀ z : Phase, ‖rieszField α f s (position z)‖ ≤ E
  score : ∀ s ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f s z‖ ≤ S

/-- Simultaneous short-time covariance and uniform kernel bounds. -/
theorem varSup_local_operator {α T : ℝ} (hα : 2 < α ∧ α < 3) (hT : 0 < T+1)
    (L H E S : ℝ) (hL : 0 ≤ L) (hH : 0 ≤ H) (hE : 0 ≤ E) (hS : 0 ≤ S) :
    ∃ δ ∈ Ioc 0 (T+1), ∃ M : ℝ, 0 ≤ M ∧ ∀ {f : ℝ → Phase → ℝ},
      VarSupLocal α T L H E S f → ∀ D : LinearisedPropagatorData α T f,
      ∀ t ∈ Icc 0 δ,
        (∃ R : ℝ≥0∞, ∀ s ∈ Icc 0 t,
          VarSupUniform (vlasovMeasure f 0) (varSupGenerator α T f D.Φ s) R) ∧
        let V := (D.Ufam t 0)† * D.Ufam t 0 - 1 + J_t D.Tfam t
        ∃ hv : IsHilbertSchmidt V, hsNormSq V hv ≤ M := by
  obtain ⟨τ,hτ,R,hR,hrows⟩ := varSup_local_rows hα hT L H hL hH
  obtain ⟨C,hC,hgen⟩ := varSup_local_generator (T := T) hα E S hE hS
  obtain ⟨δ,hd,M,hM,hbnd⟩ := varSup_common_majorant hα hτ.1 C R hC hR
  have hδ : δ ∈ Ioc 0 (T+1) := ⟨hd.1,hd.2.trans hτ.2⟩
  refine ⟨δ,hδ,M.toReal,ENNReal.toReal_nonneg,?_⟩
  intro f hf D t ht
  let μ := vlasovMeasure f 0
  let : IsProbabilityMeasure μ := hf.prob
  obtain ⟨A,ha,heq,hflow⟩ := varSup_local_flow hT.le D
  have hrow := hrows hf.pos D.frame hf.lip hf.decay δ ⟨hd.1.le,hd.2⟩
  have hg := hgen hf.scorec hf.fieldc D hf.field hf.score A heq hδ hR hrow
  refine ⟨⟨C*R,fun s hs => (hg s ⟨hs.1,hs.2.trans ht.2⟩).2.1⟩,?_⟩
  have hfin := hbnd μ (varSupFrameKernel α T D.Φ) hrow
  have hi (s) (hs : s ∈ Icc 0 t) : s ∈ profileTimeInterval T :=
    ⟨hs.1,by linarith [hs.2,ht.2,hδ.2]⟩
  obtain ⟨hs,he⟩ := hflow t (hi t ⟨ht.1,le_rfl⟩)
  let K := varSupGenerator α T f D.Φ
  have hm := varSup_local_generator_meas hT.le D.frame hf.scorec hf.fieldc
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
