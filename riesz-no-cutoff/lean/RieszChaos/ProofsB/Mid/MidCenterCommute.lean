module

public import RieszChaos.ProofsB.Mid.MidModeMoment

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X : Type} [MeasurableSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]
    (μ : Measure X) [IsProbabilityMeasure μ]

/-- Linearity of a coordinate projection on bounded measurable kernels. -/
theorem midP_sub (a : ι) (V W : (ι→X)→ℝ) (hmV : Measurable V) (hmW : Measurable W)
    {B D : ℝ} (hbV : ∀ z,|V z|≤B) (hbW : ∀ z,|W z|≤D) :
    midP μ a (V-W)=midP μ a V-midP μ a W := by
  funext z
  have hI (f : (ι→X)→ℝ) (hf : Measurable f) (L : ℝ) (hL : ∀ y,|f y|≤L) :
      Integrable (fun x=>f (Function.update z a x)) μ :=
    (integrable_const L).mono' (hf.comp (measurable_update z)).aestronglyMeasurable
      (ae_of_all _ fun x=>by simpa [Real.norm_eq_abs] using hL (Function.update z a x))
  exact integral_sub (hI V hmV B hbV) (hI W hmW D hbW)

/-- Centering and projecting commute, so all distinct-coordinate
operations preserve the already imposed conditional-mean constraints. -/
theorem midP_midC_comm (a b : ι) (V : (ι→X)→ℝ) (hm : Measurable V)
    {B : ℝ} (hb : ∀ z,|V z|≤B) :
    midP μ a (midC μ b V)=midC μ b (midP μ a V) := by
  obtain ⟨hPm,hPb,_,_⟩ := midP_basic μ b V hm hb
  unfold midC
  rw [midP_sub μ a V (midP μ b V) hm hPm hb hPb, midP_comm μ a b V hm hb]

end RieszChaos.ProofsB
