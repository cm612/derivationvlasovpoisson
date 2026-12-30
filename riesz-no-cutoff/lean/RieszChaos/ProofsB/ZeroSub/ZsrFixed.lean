module

public import RieszChaos.ProofsB.ZeroSub.ZsrCorrection
public import RieszChaos.ProofsB.ZeroSub.ZsrMixed
public import RieszChaos.ProofsB.ZeroSub.ZsrTime

/-! # Fixed-scale regularity of the backward kernel -/
@[expose] public section

open Set MeasureTheory Filter
open scoped Topology

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

set_option maxHeartbeats 600000 in
/-- The four fixed-cutoff bounds on the backward kernel and its jets follow
from weighted estimates on the correction and its terminal derivative. -/
theorem zsr_fixed_jets {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : ℝ → Phase → Phase → ℝ} (hK : GlobalKernel μ K)
    {G : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hGc : Continuous G)
    {M : ℝ} (hM : ∀ r, ‖G r‖ ≤ M)
    {w : Phase → ℝ} (hw : Integrable (fun z => w z ^ 2) μ) (hw0 : ∀ z, 0 ≤ w z)
    {C C₀ L : ℝ} (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    {s t : ℝ} (hst : |t - s| < L)
    (hb : ∀ (r : ℝ), |r-s| ≤ L → ∀ (x : Phase × Phase),
      |kpC hK G r s x.1 x.2| ≤ C * w x.1 * w x.2 ∧
      ‖fderiv ℝ (fun y : Phase × Phase => kpC hK G r s y.1 y.2) x‖ ≤ C * w x.1 * w x.2 ∧
      |zsrTerminalC hK G s r x| ≤ C * w x.1 * w x.2 ∧
      ‖fderiv ℝ (zsrTerminalC hK G s r) x‖ ≤ C * w x.1 * w x.2)
    (hb₀ : ∀ (x : Phase × Phase),
      |kpC hK G t s x.1 x.2| ≤ C₀ ∧
      ‖fderiv ℝ (fun y : Phase × Phase => kpC hK G t s y.1 y.2) x‖ ≤ C₀ ∧
      |zsrTerminalC hK G s t x| ≤ C₀ ∧ ‖fderiv ℝ (zsrTerminalC hK G s t) x‖ ≤ C₀)
    {I : Set ℝ} (hI : UniqueDiffWithinAt ℝ I t) :
    let P := kp10P hK G
    let J := fun x : Phase × Phase => derivWithin (fun r => P s r x.1 x.2) I t
    ContDiff ℝ 1 (Function.uncurry (P s t)) ∧ ContDiff ℝ 1 J ∧ ∀ z y,
      DifferentiableWithinAt ℝ (fun r => P r t z y) I s ∧
      DifferentiableWithinAt ℝ (fun r => P s r z y) I t ∧
      |P s t z y| + ‖fderiv ℝ (Function.uncurry (P s t)) (z,y)‖ +
        |J (z,y)| + ‖fderiv ℝ J (z,y)‖ ≤
          (16 * C + 17 * C ^ 2 * ∫ z, w z ^ 2 ∂μ) * w z * w y := by
  dsimp only
  let a : Phase × Phase → ℝ := fun x => kpC hK G t s x.1 x.2
  let b := zsrTerminalC hK G s t
  have ha : ContDiff ℝ 1 a := kpC_contDiff hK hGc hM t s
  have hbd : ContDiff ℝ 1 b := zsr_terminalC_contDiff hK hGc hM s t
  have hm := zsr_mixed_contDiff_le (μ := μ) ha hbd hw hw0 hC hC hC₀ hC₀
    (fun x => (hb₀ x).1) (fun x => (hb₀ x).2.2.1)
    (fun x => (hb₀ x).2.1) (fun x => (hb₀ x).2.2.2)
    (fun x => (hb t hst.le x).1) (fun x => (hb t hst.le x).2.2.1)
    (fun x => (hb t hst.le x).2.1) (fun x => (hb t hst.le x).2.2.2)
  have hn : {r : ℝ | |r-s| ≤ L} ∈ 𝓝 t := by
    have hs : {r : ℝ | |r-s| < L} ∈ 𝓝 t :=
      (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds hst
    exact mem_of_superset hs (fun r hr => by
      change |r - s| ≤ L
      exact le_of_lt (show |r - s| < L from hr))
  have htime (z y : Phase) := zsr_hasDerivAt_composed
    (c := fun r z y => kpC hK G r s z y) (d := fun r z y => zsrTerminalC hK G s r (z,y))
    hn hw hw0 hC hC (fun r hr z y => (hb r hr (z,y)).1)
    (fun r hr z y => (hb r hr (z,y)).2.2.1)
    (fun r _ y => (kp10_w_cont hK hGc hM r s y).aestronglyMeasurable)
    (fun y => (hbd.continuous.comp (f := fun z : Phase => (z,y)) (by fun_prop)).aestronglyMeasurable)
    (fun r _ z y => zsr_terminalC_hasDerivAt hK hGc hM s r (z,y)) z y
  have hJ : (fun x : Phase × Phase => derivWithin (fun r => kp10P hK G s r x.1 x.2) I t) =
      zsrMixed μ a b := funext fun x => (htime x.1 x.2).1.hasDerivWithinAt.derivWithin hI
  rw [hJ]
  refine ⟨kp11_kp10P_contDiff hK hGc hM s t, hm.1, fun z y => ?_⟩
  refine ⟨(kp11_kp10P_differentiable_s hK hGc hM t s z y).differentiableWithinAt,
    (htime z y).1.differentiableAt.differentiableWithinAt, ?_⟩
  have hv := zsr_kp10P_le hK
    (fun z y => by
      refine (abs_add_le _ _).trans (le_trans (add_le_add (hb t hst.le (z,y)).1
        (hb t hst.le (y,z)).1) ?_)
      change C * w z * w y + C * w y * w z ≤ 2 * C * w z * w y
      rw [show C * w y * w z = C * w z * w y by ring]
      ring_nf
      exact le_rfl)
    (zsr_kpC_columnPairing_le hK hw hw0 hC (fun z y => (hb t hst.le (z,y)).1)) z y
  have hj := zsr_fderiv_composed_le (μ := μ) ha hw hw0 hC hC hC₀ hC₀
    (fun x => (hb₀ x).1) (fun x => (hb₀ x).2.1)
    (fun x => (hb t hst.le x).1) (fun x => (hb t hst.le x).2.1) (z,y)
  have hj' : ‖fderiv ℝ (Function.uncurry (kp10P hK G s t)) (z,y)‖ ≤
      (2 * C + 2 * C * C * ∫ v, w v ^ 2 ∂μ) * w z * w y := hj
  have ht' : |zsrMixed μ a b (z,y)| ≤
      (2 * C + 2 * C * C * ∫ v, w v ^ 2 ∂μ) * w z * w y := (htime z y).2
  have he : derivWithin (fun r => kp10P hK G s r z y) I t = zsrMixed μ a b (z,y) :=
    congrFun hJ (z,y)
  rw [he]
  convert (add_le_add (add_le_add (add_le_add hv hj') ht') (hm.2 (z,y))) using 1
  change _ = (2 * C + C ^ 2 * ∫ v, w v ^ 2 ∂μ) * w z * w y +
    (2 * C + 2 * C * C * ∫ v, w v ^ 2 ∂μ) * w z * w y +
    (2 * C + 2 * C * C * ∫ v, w v ^ 2 ∂μ) * w z * w y +
    (10 * C + 12 * C * C * ∫ v, w v ^ 2 ∂μ) * w z * w y
  ring

#print axioms zsr_fixed_jets

end RieszChaos.ProofsB
