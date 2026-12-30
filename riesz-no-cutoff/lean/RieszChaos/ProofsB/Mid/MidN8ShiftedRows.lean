module
public import RieszChaos.ProofsB.Mid.MidN8MarkedCoefficient
public import RieszChaos.ProofsB.Mid.MidN8ConditionalForceActual
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
/-- On three marks the actual shift is fixed when integrating j.
Both the ordinary and force-weighted primitive row apply with no
density ratio and no velocity restriction. -/
theorem mid_N8_shifted_rows {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ}
    (α : ℝ) (A : Phase→Phase→Pos) (g : Phase→Phase→(Pos→L[ℝ] ℝ))
    (hAm : Measurable (Function.uncurry A)) (hgm : Measurable (Function.uncurry g))
    (D W : ℝ≥0∞)
    (hD : ∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂μ≤D)
    (hW : ∀ i (x : Pos),∫⁻ j,ENNReal.ofReal (‖g i j‖*‖rieszKernel α (x-position j)‖) ∂μ≤W) :
    let G (i j k : Phase) := ENNReal.ofReal ‖g (i.1,i.2+(N:ℝ)⁻¹•A i k) j‖
    let G' (srcK : Bool) (i j k : Phase) :=
      G i j k*ENNReal.ofReal ‖rieszKernel α (position (if srcK then k else i)-position j)‖
    Measurable (fun q : Phase×Phase×Phase=>G q.1 q.2.1 q.2.2) ∧
    (∀ i k,∫⁻ j,G i j k ∂μ≤D) ∧
    (∀ srcK,Measurable (fun q : Phase×Phase×Phase=>G' srcK q.1 q.2.1 q.2.2)) ∧
    (∀ srcK i k,∫⁻ j,G' srcK i j k ∂μ≤W) := by
  intro G G'
  have hm : Measurable (fun q : Phase×Phase×Phase=>(q.1.1,q.1.2+(N:ℝ)⁻¹•A q.1 q.2.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.add ((measurable_const (a:=(N:ℝ)⁻¹)).smul (hAm.comp (measurable_fst.prodMk measurable_snd.snd))))
  have hGm : Measurable (fun q : Phase×Phase×Phase=>G q.1 q.2.1 q.2.2) :=
    (hgm.comp (hm.prodMk measurable_snd.fst)).norm.ennreal_ofReal
  refine ⟨hGm,fun i k=>hD (i.1,i.2+(N:ℝ)⁻¹•A i k),?_,?_⟩
  · intro srcK
    have hpos : Measurable (fun q : Phase×Phase×Phase=>position (if srcK then q.2.2 else q.1)-position q.2.1) := by
      cases srcK
      · exact measurable_fst.fst.sub measurable_snd.fst.fst
      · exact measurable_snd.snd.fst.sub measurable_snd.fst.fst
    exact hGm.mul ((pr_rieszKernel_measurable α).comp hpos).norm.ennreal_ofReal
  · intro srcK i k
    unfold G' G
    simp_rw [←ENNReal.ofReal_mul (norm_nonneg _)]
    exact hW (i.1,i.2+(N:ℝ)⁻¹•A i k) (position (if srcK then k else i))
end RieszChaos.ProofsB
