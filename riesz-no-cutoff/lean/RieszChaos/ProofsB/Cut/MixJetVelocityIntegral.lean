module

public import RieszChaos.ProofsB.M3.Advected
public import RieszChaos.ProofsB.M3.MajorTime
public import RieszChaos.ProofsB.M3.IntegralPrimitive
public import RieszChaos.ProofsB.M3.IntegralMeasurable
public import RieszChaos.ProofsB.Cut.MixJetMeas

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter

theorem cut_mix_major_integrable (D : CutTrial) {C r h : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r) (hh : 0 ≤ h) (s : ℝ)
    (x y : Phase) (k : ℕ) :
    IntervalIntegrable (mthree_major D.α C r D.flow.Φ s x y k) volume 0 h := by
  classical
  let X := fun u => (D.flow.Φ (s+u) s x).1
  let Y := fun u => (D.flow.Φ (s+u) s y).1
  have hX : Measurable X := (D.flow.measurable.comp
    (((measurable_const.add measurable_id).prodMk measurable_const).prodMk measurable_const)).fst
  have hY : Measurable Y := (D.flow.measurable.comp
    (((measurable_const.add measurable_id).prodMk measurable_const).prodMk measurable_const)).fst
  have hI : Measurable (fun u => if ‖X u-Y u‖ ≤ 2*r then (1:ℝ) else 0) :=
    Measurable.piecewise (measurableSet_le (hX.sub hY).norm measurable_const)
      measurable_const measurable_const
  have hM : Measurable (mthree_major D.α C r D.flow.Φ s x y k) := by
    unfold mthree_major
    exact (measurable_const.mul (((measurable_const.add measurable_id).div_const r).pow_const k)).mul
      ((measurable_const.mul hI).add measurable_const)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh]
  have hA : IntegrableOn (fun _ : ℝ => mthree_cap D.α C r h k) (Ioc 0 h) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine hA.mono' hM.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_of_nonneg (mthree_major_nonneg hC hr hu.1.le _ _ _ _ _ _)]
  exact mthree_major_le hC hr (Ioc_subset_Icc_self hu) _ _ _ _ _ _

set_option maxHeartbeats 250000 in
/-- Conditional on the transported shell jet estimate, take all three derivatives
of the triangular primitive and of the drift average in the pair of velocities. -/
theorem cut_mix_velocity_integrals (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    (hd : ∀ t ∈ profileTimeInterval D.T, Differentiable ℝ (Real.log ∘ D.F N t))
    {C r h s : ℝ} (hC : 0 ≤ C)
    (hvel : mthree_velocity_bound D.α D.T (D.F N) D.flow.Φ D.χ C)
    (hr : 0 < r) (hrh : r ≤ h) (hh1 : h ≤ 1) (hs : s ∈ Icc 0 D.T) (x y : Pos) :
    let p := fun q : Pos × Pos => shlP D.T h D.α D.χ r (D.F N) D.flow.Φ s (x,q.1) (y,q.2)
    let d := fun q : Pos × Pos =>
      micTriDrift D.T h (shellSymmetrisedKernel D.α D.χ r (D.F N)) D.flow.Φ s (x,q.1) (y,q.2)
    let B := fun k u (q : Pos × Pos) => mthree_major D.α C r D.flow.Φ s (x,q.1) (y,q.2) k u
    (ContDiff ℝ 3 p ∧ ∀ q, ∀ k ≤ 3, ‖iteratedFDeriv ℝ k p q‖ ≤ ∫ u in 0..h, B k u q) ∧
    (ContDiff ℝ 3 d ∧ ∀ q, ∀ k ≤ 3, ‖iteratedFDeriv ℝ k d q‖ ≤
      h⁻¹ * (∫ u in 0..h, B k u q) + B k 0 q) := by
  intro p d B
  let F := fun u (q : Pos × Pos) => mthree_advected D.T D.α D.χ r (D.F N) D.flow.Φ s u (x,q.1) (y,q.2)
  have hh := hr.trans_le hrh
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  have hm0 :=
    (cut_mix_advected_shell_meas D hm hN hd hr s).comp
      (show Measurable (fun q : ℝ × Pos × Pos => (q.1,(x,q.2.1),(y,q.2.2))) by fun_prop)
  have hm : Measurable (Function.uncurry F) := hm0
  have hF : ∀ u ∈ Icc 0 h, ContDiff ℝ (3 : ℕ) (F u) := fun u hu =>
    (hvel r hr s hs u ⟨hu.1, hu.2.trans hh1⟩ x y).1
  have hFm := mthree_interval_integral_measurable_jets (F := F) (n := 3) hh.le hm hF
  have hB : ∀ u ∈ Icc 0 h, ∀ q, ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (F u) q‖ ≤ B k u q :=
    fun u hu q k hk => (hvel r hr s hs u ⟨hu.1, hu.2.trans hh1⟩ x y).2 k hk q
  have hBA : ∀ u ∈ Icc 0 h, ∀ q, ∀ k ≤ 3, B k u q ≤ mthree_cap D.α C r h k :=
    fun u hu q k _ => mthree_major_le hC hr hu D.α D.flow.Φ s (x,q.1) (y,q.2) k
  have hBi : ∀ q, ∀ k ≤ 3, IntervalIntegrable (fun u => B k u q) volume 0 h :=
    fun q k _ => cut_mix_major_integrable D hC hr hh.le s (x,q.1) (y,q.2) k
  have hzero (q : Pos × Pos) :
      F 0 q = shellSymmetrisedKernel D.α D.χ r (D.F N) s (x,q.1) (y,q.2) := by
    unfold F mthree_advected
    rw [add_zero, micClamp_of_mem hs', D.flow.characteristic.identity s hs',
      D.flow.characteristic.identity s hs']
  have hp := mthree_triangular_integral_jets (n := 3) (F := F) (B := B)
    (A := mthree_cap D.α C r h) hF hFm hB hBA hBi hh
  have hd := mthree_drift_integral_jets (n := 3) (F := F) (B := B)
    (A := mthree_cap D.α C r h) hF hFm hB hBA hBi hh.le
  have heqp : p = fun q => ∫ u in (0:ℝ)..h, (1 - u / h) • F u q := by
    funext q
    simp only [p, shlP, micTriKernel, F, mthree_advected, smul_eq_mul]
  have heqd : d = fun q => h⁻¹ • (∫ u in (0:ℝ)..h, F u q) - F 0 q := by
    funext q
    rw [hzero]
    rfl
  rw [heqp, heqd]
  exact ⟨hp,hd⟩

end RieszChaos.ProofsB
