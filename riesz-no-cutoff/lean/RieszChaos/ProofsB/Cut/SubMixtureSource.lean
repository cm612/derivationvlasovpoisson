module

public import RieszChaos.ProofsB.Cut.SubMixturePrimitive
public import RieszChaos.ProofsB.Cut.SubMixtureBounded
public import RieszChaos.ProofsB.Cut.MixJetCanonical

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set

set_option maxHeartbeats 610000 in
theorem cut_sub_mix_source_integrable (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    {N : ℕ} (hN : 2 ≤ N) {r s : ℝ} (hr : 0 < r) (hs : s ∈ Icc 0 D.T) :
    let B := pairKernelAverage (N := N) (shellSymmetrisedKernel D.α D.χ r (D.F N) s)
    let μ := productLaw (D.F N) s N
    Measurable B ∧ Integrable B μ ∧ Integrable (fun X => B X^2) μ := by
  intro B μ
  have hN' : 1 ≤ N := by omega
  have hs' := profileTimeInterval_subset hs
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_productLaw (D.prob N hN' s hs')
  let q := shellSymmetrisedKernel D.α D.χ r (D.F N) s
  have hβ := cut_sub_mix_shell_param D hm ha hN' hr
  have hq : Continuous (Function.uncurry q) := by
    have h := hβ.cont.comp (continuous_const.prodMk continuous_id :
      Continuous (fun p : Phase × Phase => (s,p)))
    change Continuous (fun p : Phase × Phase => shellSymmetrisedKernel D.α D.χ r (D.F N) s p.1 p.2)
    simpa only [Function.comp_def,Function.uncurry,micClamp_of_mem hs'] using h
  obtain ⟨C,hC,HC⟩ := cut_mix_flow_shell_jets D hm ha
    (cut_mix_canonical_field_jet D hm (m := 4) (by omega))
    (cut_mix_canonical_score_jet D hm ha 3 one_pos)
  let K := C*(N:ℝ)^(1:ℝ)
  let M := K*(r^(-D.α)+r^(3-D.α))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hb (z w : Phase) : |q z w| ≤ M := by
    have hp := (HC N hN r hr s hs 0 (by constructor <;> norm_num) z.1 w.1).2 0 (by omega) (z.2,w.2)
    have H : |q z w| ≤ K*(r^(-D.α)*(if ‖z.1-w.1‖ ≤ 2*r then 1 else 0)+r^(3-D.α)) := by
      simpa only [q,K,add_zero,D.frame.characteristics.identity s hs',Prod.mk.eta,Real.norm_eq_abs,
        norm_iteratedFDeriv_zero,pow_zero,mul_one] using hp
    have hmul : r^(-D.α)*(if ‖z.1-w.1‖ ≤ 2*r then 1 else 0) ≤ r^(-D.α) :=
      mul_le_of_le_one_right (Real.rpow_nonneg hr.le _) (by split_ifs <;> norm_num)
    exact H.trans (mul_le_mul_of_nonneg_left (add_le_add hmul le_rfl) hK)
  exact cut_sub_pair_integrable (μ := μ) q hq hM hb

end RieszChaos.ProofsB
