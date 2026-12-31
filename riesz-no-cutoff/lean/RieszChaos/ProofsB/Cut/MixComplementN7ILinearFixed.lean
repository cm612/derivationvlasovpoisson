module

public import RieszChaos.ProofsB.Cut.MixComplementIBP
public import RieszChaos.ProofsB.Cut.NineTransfer
public import RieszChaos.ProofsB.Mid.MidN7ILinearRow

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos MeasureTheory Set
open scoped InnerProductSpace BigOperators

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 710000 in
theorem cut_mix_complement_N7_i_linear_fixed {f : ℝ → Phase → ℝ} {s K : ℝ}
    (S : cut_nine_slice f s K) (A g : Phase → Phase → Pos) (F : Phase → Phase → Phase → Pos)
    (hAm : Measurable (Function.uncurry A)) (hgm : Measurable (Function.uncurry g))
    (hFm : Measurable (fun q : Phase×Phase×Phase=>F q.1 q.2.1 q.2.2))
    (hAd : ∀ x : Pos, ∀ k, Differentiable ℝ (fun v : Pos => A (x,v) k))
    (hgd : ∀ x : Pos, ∀ j, Differentiable ℝ (fun v : Pos => g (x,v) j))
    (hADm : Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => A (q.1.1,v) q.2) q.1.2))
    (hDgm : Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => g (q.1.1,v) q.2) q.1.2))
    (hFv : ∀ j m : Phase, ∀ x v w : Pos, F (x,v) j m = F (x,w) j m)
    (k : Phase) {MA Q E G T R : ℝ} (hMA : 0 ≤ MA) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (hG : 0 ≤ G) (hT : 0 ≤ T) (hF : 0 ≤ R)
    (hAb : ∀ i, ‖A i k‖ ≤ MA)
    (hADb : ∀ i : Phase, ‖fderiv ℝ (fun v : Pos => A (i.1,v) k) i.2‖ ≤ MA)
    (hgb : ∀ i j, ‖g i j‖ ≤ Q)
    (hDgb : ∀ i j : Phase, ‖fderiv ℝ (fun v : Pos => g (i.1,v) j) i.2‖ ≤ Q)
    (hFb : ∀ i j m, ‖F i j m‖ ≤ E)
    (hgr : ∀ i, ∫ j,‖g i j‖^2 ∂vlasovMeasure f s ≤ G^2)
    (hFr : ∀ i j, ∫ m,‖F i j m‖^2 ∂vlasovMeasure f s ≤ R^2)
    (hWr : (∫ i,|midVelocityTransfer f s (fun z => A z k) i| ∂vlasovMeasure f s) ≤ T) :
    let μ := vlasovMeasure f s
    (∫ q : Phase×Phase,(∫ i,⟪fderiv ℝ (fun v : Pos=>g (i.1,v) q.1) i.2 (A i k),F i q.1 q.2⟫_ℝ ∂μ)^2 ∂(μ.prod μ))≤(T*G*R)^2 := by
  intro μ
  let _ : IsProbabilityMeasure μ := S.prob
  let W (i : Phase) := midVelocityTransfer f s (fun z => A z k) i
  have hWm : Measurable W := by
    have hmap : Measurable (fun i : Phase => (i,k)) := measurable_id.prodMk measurable_const
    have hUA : Measurable (fun z : Phase => A z k) := hAm.comp hmap
    have hUD : Measurable (fun z : Phase => fderiv ℝ (fun v : Pos => A (z.1,v) k) z.2) :=
      hADm.comp hmap
    unfold W midVelocityTransfer
    refine (Finset.measurable_sum _ fun j _ => ?_).neg
    have hscore : Measurable (fun z : Phase => ⟪velocityScore f s z,midVelocityBasis j⟫_ℝ) :=
      S.meas.inner measurable_const
    have hU : Measurable (fun z : Phase => ⟪midVelocityBasis j,A z k⟫_ℝ) :=
      measurable_const.inner hUA
    have hD : Measurable (fun z : Phase => fderiv ℝ (fun v : Pos => A (z.1,v) k) z.2
        (midVelocityBasis j)) := (continuous_id.clm_apply continuous_const).measurable.comp hUD
    exact (hscore.mul hU).add (measurable_const.inner hD)
  let WB := 3*(K+1)*(MA+MA)
  have hcoeff : 0 ≤ 3*(K+1) := by positivity [S.nonneg]
  have hWB : 0 ≤ WB := mul_nonneg hcoeff (add_nonneg hMA hMA)
  have hWb (i : Phase) : |W i| ≤ WB :=
    (cut_nine_velocity_transfer_bound S (fun z => A z k) i).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hAb i) (hADb i)) hcoeff)
  have hIBP (j m : Phase) : (∫ i,⟪fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2 (A i k),F i j m⟫_ℝ ∂μ)=
      ∫ i,W i*⟪g i j,F i j m⟫_ℝ ∂μ := by
    have hmapJ : Measurable (fun i : Phase=>(i,j)) := measurable_id.prodMk measurable_const
    have hmapK : Measurable (fun i : Phase=>(i,k)) := measurable_id.prodMk measurable_const
    have hmapF : Measurable (fun i : Phase=>(i,j,m)) := measurable_id.prodMk measurable_const
    have hgm' : Measurable (fun i=>g i j) := by
      change Measurable (Function.uncurry g ∘ (fun i : Phase=>(i,j)))
      exact hgm.comp hmapJ
    have hAm' : Measurable (fun i=>A i k) := by
      change Measurable (Function.uncurry A ∘ (fun i : Phase=>(i,k)))
      exact hAm.comp hmapK
    have hFm' : Measurable (fun i=>F i j m) := by
      change Measurable ((fun q : Phase×Phase×Phase=>F q.1 q.2.1 q.2.2) ∘ (fun i : Phase=>(i,j,m)))
      exact hFm.comp hmapF
    have hDgm' : Measurable (fun z : Phase=>fderiv ℝ (fun v : Pos=>g (z.1,v) j) z.2) := by
      change Measurable ((fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2) ∘ (fun z : Phase=>(z,j)))
      exact hDgm.comp hmapJ
    have hADm' : Measurable (fun z : Phase=>fderiv ℝ (fun v : Pos=>A (z.1,v) k) z.2) := by
      change Measurable ((fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>A (q.1.1,v) q.2) q.1.2) ∘ (fun z : Phase=>(z,k)))
      exact hADm.comp hmapK
    exact cut_mix_complement_N7_linear_ibp S (fun z=>g z j) (fun z=>A z k) (fun z=>F z j m)
      (fun x=>hgd x j) (fun x=>hAd x k)
      (hFv j m) hgm' hAm' hFm' hDgm' hADm' hQ hMA hE
      (fun z=>hgb z j) (fun z=>hDgb z j) hAb hADb (fun z=>hFb z j m)
  simp_rw [hIBP]
  have H := mid_N7_i_linear_row (μ:=μ) W g F hWm hgm hFm hWB hQ hE
    hT hG hF
    hWb hgb hFb hWr hgr hFr
  exact H

end RieszChaos.ProofsB
