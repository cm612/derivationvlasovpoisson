module

public import RieszChaos.ProofsB.InfoGram.FiniteBackgroundTruncations

/-! # Joint continuity follows from a uniform logarithmic comparison -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter
open scoped Topology

theorem fixed_oscillatory_joint {Ω : Type*} [TopologicalSpace Ω]
    (b : Ω→CbSmoothProfile) (hb : Continuous b)
    (f : Ω→Phase→ℝ) (hp : ∀ p z,0<f p z) (hf : ∀ p,Continuous (f p))
    (hLog : ∀ p q z,|Real.log (f p z)-Real.log (f q z)| ≤ 4*cbSmoothSeminorm 0 (b p-b q)) :
    Continuous (fun p : Ω×Phase=>f p.1 p.2) := by
  let l (q : Ω×Phase) := Real.log (f q.1 q.2)
  have hL : Continuous l := by
    rw [continuous_iff_continuousAt]
    intro p
    let r (q : Ω×Phase) := 4*cbSmoothSeminorm 0 (b q.1-b p.1)+
      |Real.log (f p.1 q.2)-Real.log (f p.1 p.2)|
    have hr : Continuous r := by
      have h₁ : Continuous (fun q : Ω×Phase=>cbSmoothSeminorm 0 (b q.1-b p.1)) := (cbSmoothSeminorm_continuous 0).comp ((hb.comp continuous_fst).sub continuous_const)
      have h₂ : Continuous (fun q : Ω×Phase=>Real.log (f p.1 q.2)) := ((hf p.1).log (fun z=>(hp p.1 z).ne')).comp continuous_snd
      exact (h₁.const_mul _).add (h₂.sub continuous_const).abs
    have hr₀ : r p=0 := by simp [r,cbSmoothSeminorm_zero]
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall fun q=>?_)
      (by simpa only [hr₀] using (hr.continuousAt (x:=p)).tendsto)
    exact (abs_sub_le (l q) (Real.log (f p.1 q.2)) (l p)).trans
      (add_le_add (hLog q.1 p.1 q.2) le_rfl)
  exact (Real.continuous_exp.comp hL).congr (fun q=>Real.exp_log (hp q.1 q.2))

end RieszChaos.ProofsB
