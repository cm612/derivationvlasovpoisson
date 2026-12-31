module
public import RieszChaos.ProofsB.Cut.SymRegCenter
public import RieszChaos.ProofsB.Cut.SubMixtureBounded
@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

set_option maxHeartbeats 700000 in
theorem cut_sym_B_integrable (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R)
    (N : ℕ) {r s : ℝ} (hr : 0 < r) (hs : s ∈ Icc 0 D.T) :
    let B := pairKernelAverage (N := N) (cut_sym_Q D R N r s)
    let μ := productLaw D.g s N
    Measurable B ∧ Integrable B μ ∧ Integrable (fun X => B X^2) μ := by
  intro B μ
  have hs' := profileTimeInterval_subset hs
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_productLaw
    (h.base.isProbabilityMeasure_vlasovMeasure h.frame hs')
  let q := cut_sym_Q D R N r s
  obtain ⟨hQ,C,E,hC,hE,HB⟩ := cut_sym_Q_reg D R h N hr
  have hq : Continuous (Function.uncurry q) := by
    let L (w : Phase×Phase) : ℝ×Phase×Phase := (s,w)
    have hL : Continuous L := continuous_const.prodMk continuous_id
    have he : Function.uncurry q = (Function.uncurry
        (fun t (w : Phase×Phase) => cut_sym_Q D R N r (micClamp D.T t) w.1 w.2)) ∘ L := by
      funext w
      change cut_sym_Q D R N r s w.1 w.2 = cut_sym_Q D R N r (micClamp D.T s) w.1 w.2
      rw [micClamp_of_mem hs']
    rw [he]
    exact hQ.cont.comp hL
  have hb (z w : Phase) : |q z w| ≤ C := by
    simpa only [q,micClamp_of_mem hs',Real.norm_eq_abs] using (HB s (z,w)).1
  exact cut_sub_pair_integrable (μ:=μ) q hq hC hb

end RieszChaos.ProofsB
