module
public import RieszChaos.ProofsB.Mid.MidN8ForceActual
public import RieszChaos.ProofsB.Mid.MidPhysicalCommonMajorant
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
/-- The actual outer mutual force is velocity-invariant and its
pointwise bound is needed only for the full projection. -/
theorem mid_mutual_outer_facts {α B d : ℝ} (hα : 1<α) (hB : 0<B) (hB1 : B≤1) (hdα : α≤2-d) :
    let U (i k : Phase) := ind_Kout α B (position i-position k)
    Measurable (Function.uncurry U) ∧
    (∀ i k,‖U i k‖≤B^(-2+d)) ∧
    (∀ i k,‖U i k‖≤‖rieszKernel α (position i-position k)‖) ∧
    (∀ i k,‖U i k‖=‖U k i‖) ∧
    (∀ (i k : Phase) (a b : Pos), U (i.1,i.2+a) (k.1,k.2+b)=U i k) := by
  intro U
  have hUm : Measurable (Function.uncurry U) := by
    have hm : Measurable (fun q : Phase×Phase=>position q.1-position q.2) := measurable_fst.fst.sub measurable_snd.fst
    have hk := (pr_rieszKernel_measurable α).comp hm
    exact hk.sub (hk.ite (measurableSet_le hm.norm measurable_const) measurable_const)
  refine ⟨hUm,?_,?_,?_,?_⟩
  · intro i k
    unfold U
    have H := indeb_kout_sq α B hB (position i-position k)
    have hsq : ‖ind_Kout α B (position i-position k)‖^2≤(B^(-2+d))^2 := by
      rw [H]
      split_ifs with h
      · have h₁ := Real.rpow_le_rpow_of_nonpos hB h.le (by linarith : -(2*α)≤0)
        have h₂ := Real.rpow_le_rpow_of_exponent_ge hB hB1 (by linarith : 2*(-2+d)≤-(2*α))
        exact h₁.trans (h₂.trans_eq (by rw [←Real.rpow_natCast,←Real.rpow_mul hB.le]; congr 1; norm_num; ring))
      · positivity
    have hh := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (by positivity)] at hh
  · intro i k
    unfold U ind_Kout ind_Kin
    split_ifs <;> simp
  · intro i k
    unfold U
    have hneg : position i-position k=-(position k-position i) := by abel
    rw [hneg]
    unfold ind_Kout ind_Kin
    rw [norm_neg,rieszKernel_neg]
    split_ifs <;> simp
  · intro i k a b
    rfl
end RieszChaos.ProofsB
