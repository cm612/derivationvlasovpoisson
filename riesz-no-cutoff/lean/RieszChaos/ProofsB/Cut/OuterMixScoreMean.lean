module

public import RieszChaos.ProofsB.Cut.OuterMixScoreMoment
public import RieszChaos.ProofsB.Cut.OuterMixScoreSSC
public import RieszChaos.ProofsB.Cut.OuterMixResidual
public import RieszChaos.ProofsB.Cut.OuterMixTarget

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

theorem cut_bounded_observable_integrable {N : ℕ} {T s : ℝ} {S : ℝ → Config N → Config N}
    {P : ConfigObservable N} (hP : BoundedTransportCorrection T S P)
    (hs : s ∈ profileTimeInterval T) {μ : Measure (Config N)} [IsFiniteMeasure μ] :
    Integrable (P s) μ := by
  have hm : Measurable (P s) := hP.measurable.comp (show Measurable
    (fun X : Config N => (s,X)) from measurable_const.prodMk measurable_id)
  obtain ⟨B,hB,HB⟩ := hP.bounded
  exact (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ fun X => by
    rw [Real.norm_eq_abs]
    exact HB s hs X)

set_option maxHeartbeats 580000 in
theorem cut_outer_soft_primitive_integrable (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hα : D.α ≤ 2) {N : ℕ} (hN : 1 ≤ N) {a r h s : ℝ}
    (hA : 0 < a) (hAR : a ≤ r) (hra : r ≤ 2*a) (hr₁ : r ≤ 1) (hh : 0 < h)
    (hs : s ∈ profileTimeInterval D.T) :
    Integrable (mshPClamp (N := N) D.T h (bKernel (cut_outer_soft_pair D N a r)) D.flow.Φ s)
      (productLaw (D.F N) s N) := by
  let q := bKernel (cut_outer_soft_pair D N a r)
  let P : ConfigObservable N := mshPClamp D.T h q D.flow.Φ
  obtain ⟨B,hB,HB⟩ := cut_outer_mix_soft_cap D hm hα hN hA hAR hra hr₁
  let _ : IsProbabilityMeasure (productLaw (D.F N) s N) :=
    isProbabilityMeasure_productLaw (D.prob N hN s hs)
  have hcap : ∀ t ∈ profileTimeInterval D.T, ∀ z w, |q t z w| ≤ B :=
    fun t ht z w => (Real.norm_eq_abs _).symm.trans_le (HB t ht z w)
  have hP : SmoothSymmetricCorrection D.T (D.S N) P :=
    cut_outer_mix_soft_ssc D hm ha hN hA hAR hh hB hcap
  exact cut_bounded_observable_integrable hP.toBoundedTransportCorrection hs

set_option maxHeartbeats 740000 in
set_option backward.isDefEq.respectTransparency false in
theorem cut_outer_soft_mean_bound (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hα : D.α ≤ maxSubcriticalAlpha) (hc : cut_outer_soft_center_at D) :
    ∃ H > 0, ∃ C ≥ 0, ∀ N ≥ 1, ∀ a r h s : ℝ,
      0 < a → a ≤ r → r ≤ 2*a → r ≤ h → h ≤ H → s ∈ Icc 0 D.T →
      let V := pairKernelAverage (N := N) (cut_outer_soft_mean D N a r h s)
      Integrable (mshPClamp (N:=N) D.T h (bKernel (cut_outer_soft_pair D N a r)) D.flow.Φ s)
        (productLaw (D.F N) s N) ∧
      Integrable V (productLaw (D.F N) s N) ∧
        configL1Norm (D.F N) s V ≤ C*h^(-(1/2:ℝ))*r^cut_outer_mix_d := by
  have hα₂ : D.α ≤ 2 := hα.trans (by norm_num [maxSubcriticalAlpha])
  have hd : (73:ℝ)/1000 ≤ 2-D.α := by unfold maxSubcriticalAlpha at hα; linarith
  obtain ⟨H,hH,hH₁,C,hC,HM⟩ := cut_outer_mix_soft_moment D hm ha hc hα₂
    (by norm_num : 0 < (1:ℝ)/5000) 1 le_rfl
  refine ⟨H,hH,C,hC,?_⟩
  intro N hN a r h s hA hAR hra hrh hh hs V
  have hr := hA.trans_le hAR
  obtain ⟨hI,hL,_⟩ := HM N hN (73/1000) (by norm_num) hd (by norm_num) a r h s hA hAR hra hrh hh hs
  have hPI := cut_outer_soft_primitive_integrable D hm ha hα₂ hN hA hAR hra
    (hrh.trans (hh.trans hH₁)) (hr.trans_le hrh) (profileTimeInterval_subset hs)
  refine ⟨hPI,hI,?_⟩
  change (∫ X, |V X| ∂productLaw (D.F N) s N) ≤ _
  have eq : C*r^(-(1/5000:ℝ))*h^(-(1/2:ℝ))*r^((73:ℝ)/1000) =
      C*h^(-(1/2:ℝ))*r^cut_outer_mix_d := by
    calc
      _ = C*h^(-(1/2:ℝ))*(r^(-(1/5000:ℝ))*r^((73:ℝ)/1000)) := by ring
      _ = _ := by rw [← Real.rpow_add hr]; congr 2 <;> norm_num [cut_outer_mix_d]
  exact hL.trans_eq eq

end RieszChaos.ProofsB
