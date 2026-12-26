module
public import RieszChaos.ProofsB.Mid.MidTripleBounded
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
/-- Actual shifted pair derivative evaluation against a three-mark
force. The Boolean distinguishes a difference from the shifted
derivative itself. -/
noncomputable def midShiftedEval (N : ℕ) (A : Phase→Phase→Pos) (g : Phase→Phase→(Pos→L[ℝ]ℝ))
    (U : Phase→Phase→Phase→Pos) (diff : Bool) (i j k : Phase) : ℝ :=
  (g (i.1,i.2+(N:ℝ)⁻¹•A i k) j-if diff then g i j else 0) (U i j k)
/-- Measurability of every shifted evaluation (both cases). -/
theorem mid_shifted_eval_measurable {N : ℕ} (A : Phase→Phase→Pos) (g : Phase→Phase→(Pos→L[ℝ]ℝ))
    (U : Phase→Phase→Phase→Pos) (diff : Bool)
    (hAm : Measurable (Function.uncurry A)) (hgm : Measurable (Function.uncurry g))
    (hUm : Measurable (fun q : Phase×Phase×Phase=>U q.1 q.2.1 q.2.2)) :
    Measurable (fun q : Phase×Phase×Phase=>midShiftedEval N A g U diff q.1 q.2.1 q.2.2) := by
  have hmap : Measurable (fun q : Phase×Phase×Phase=>(q.1.1,q.1.2+(N:ℝ)⁻¹•A q.1 q.2.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.add ((measurable_const (a:=(N:ℝ)⁻¹)).smul (hAm.comp (measurable_fst.prodMk measurable_snd.snd))))
  have h1 : Measurable (fun q : Phase×Phase×Phase=>g (q.1.1,q.1.2+(N:ℝ)⁻¹•A q.1 q.2.2) q.2.1) :=
    hgm.comp (hmap.prodMk measurable_snd.fst)
  have h0 : Measurable (fun q : Phase×Phase×Phase=>g q.1 q.2.1) := hgm.comp (measurable_fst.prodMk measurable_snd.fst)
  cases diff <;> simp only [midShiftedEval,Bool.false_eq_true,if_false,if_true,sub_zero]
  · exact (continuous_fst.clm_apply continuous_snd).measurable.comp (h1.prodMk hUm)
  · exact (continuous_fst.clm_apply continuous_snd).measurable.comp ((h1.sub h0).prodMk hUm)
/-- Normalized sum measurability for any actual three-mark kernel. -/
theorem mid_shifted_sum_measurable {N : ℕ} (V : Phase→Phase→Phase→ℝ)
    (hVm : Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2)) :
    Measurable (fun X : Config N=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V (X i) (X j) (X k))) := by
  have hV (i j k : Fin N) : Measurable (fun X : Config N=>V (X i) (X j) (X k)) := by
    change Measurable ((fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) ∘ (fun X : Config N=>(X i,X j,X k)))
    exact hVm.comp ((measurable_pi_apply i).prodMk ((measurable_pi_apply j).prodMk (measurable_pi_apply k)))
  unfold midTripleSum
  exact measurable_const.mul (Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _ (fun j _=>Finset.measurable_sum _ (fun k _=>by split_ifs; exact hV i j k; exact measurable_const))))
/-- Square integrability of a normalized shifted sum from crude
fixed-scale bounds. -/
theorem mid_shifted_sum_integrable {N : ℕ} {μ : Measure (Config N)} [IsFiniteMeasure μ]
    (V : Phase→Phase→Phase→ℝ)
    (hVm : Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2))
    {C : ℝ} (hC : 0 ≤ C) (hVb : ∀ i j k,|V i j k| ≤ C) :
    let F := fun X : Config N=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V (X i) (X j) (X k))
    Integrable F μ ∧ Integrable (fun X=>F X^2) μ := by
  intro F
  have hV (i j k : Fin N) : Measurable (fun X : Config N=>V (X i) (X j) (X k)) := by
    change Measurable ((fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) ∘ (fun X : Config N=>(X i,X j,X k)))
    exact hVm.comp ((measurable_pi_apply i).prodMk ((measurable_pi_apply j).prodMk (measurable_pi_apply k)))
  exact (mid_triple_bounded (μ:=μ) (fun i j k X=>V (X i) (X j) (X k)) hV hC (fun i j k X=>hVb _ _ _) _).2.2
end RieszChaos.ProofsB
