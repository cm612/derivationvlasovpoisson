module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped Topology

/-- The frozen displacement inherits twice the time length times the
supremum of the prefix impulse, including its actual derivative at
both endpoints. Only continuity on an open neighbourhood of the step
is needed, not a global extension of the reference flow. -/
theorem cur_receiver_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] {f : ℝ→E} {l r a b h B : ℝ}
    (hf : ContinuousOn f (Ioo l r)) (hab : a≤b) (hwin : Icc a b⊆Ioo l r)
    (hh : 0≤h) (hlen : b-a≤h)
    (hprefix : ∀ t∈Icc a b,‖∫ u in a..t,f u‖≤B) :
    ∀ t∈Icc a b,‖∫ u in a..t,(t-u) • f u‖+
      h*‖deriv (fun q=>∫ u in a..q,(q-u) • f u) t‖≤2*h*B := by
  let g := fun u : ℝ=>u • f u
  let X := fun t : ℝ=>∫ u in a..t,(t-u) • f u
  let V := fun t : ℝ=>∫ u in a..t,f u
  have hg : ContinuousOn g (Ioo l r) := continuousOn_id.smul hf
  have hd (t : ℝ) (ht : t∈Ioo l r) : HasDerivAt X (V t) t := by
    have ha : a∈Ioo l r := hwin ⟨le_rfl,hab⟩
    have hsub {q : ℝ} (hq : q∈Ioo l r) : uIcc a q⊆Ioo l r := by
      intro z hz
      rw [mem_uIcc] at hz
      rcases hz with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> exact ⟨by linarith [ha.1,hq.1],by linarith [ha.2,hq.2]⟩
    have he : X =ᶠ[𝓝 t] fun q=>q • V q-∫ u in a..q,g u := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with q hq
      unfold X V
      simp_rw [sub_smul]
      change (∫ u in a..q,q • f u-g u)=_
      have hqI : IntervalIntegrable (fun u=>q • f u) volume a q :=
        (((continuousOn_const.smul hf).mono (hsub hq)).intervalIntegrable)
      rw [intervalIntegral.integral_sub hqI ((hg.mono (hsub hq)).intervalIntegrable),intervalIntegral.integral_smul]
    have h₁ : HasDerivAt V (f t) t := intervalIntegral.integral_hasDerivAt_right
      ((hf.mono (hsub ht)).intervalIntegrable) (hf.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hf.continuousAt (isOpen_Ioo.mem_nhds ht))
    have h₂ := intervalIntegral.integral_hasDerivAt_right ((hg.mono (hsub ht)).intervalIntegrable)
      (hg.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hg.continuousAt (isOpen_Ioo.mem_nhds ht))
    have hD := ((hasDerivAt_id t).smul h₁).sub h₂
    change HasDerivAt (fun q=>q • V q-∫ u in a..q,g u) (t • f t+(1:ℝ) • V t-g t) t at hD
    have hD' : HasDerivAt (fun q=>q • V q-∫ u in a..q,g u) (V t) t := by
      simpa only [g,id_eq,one_smul,add_sub_cancel_left] using hD
    exact hD'.congr_of_eventuallyEq he
  intro t ht
  have hX : ‖X t‖≤h*B := by
    have hz : X a=0 := by simp [X]
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht=>(hd t (hwin ht)).hasDerivWithinAt) hprefix (convex_Icc a b) ⟨le_rfl,hab⟩ ht
    rw [hz,sub_zero,Real.norm_of_nonneg (sub_nonneg.mpr ht.1)] at H
    have hB : 0≤B := (norm_nonneg _).trans (hprefix a ⟨le_rfl,hab⟩)
    exact H.trans ((mul_le_mul_of_nonneg_left (show t-a≤h by linarith [ht.2]) hB).trans_eq (by ring))
  change ‖X t‖+h*‖deriv X t‖≤_
  rw [(hd t (hwin ht)).deriv]
  linarith [mul_le_mul_of_nonneg_left (hprefix t ht) hh]

end ChaosF.Proofs
