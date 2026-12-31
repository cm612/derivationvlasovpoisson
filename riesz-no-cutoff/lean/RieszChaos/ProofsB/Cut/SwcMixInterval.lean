module

public import RieszChaos.ProofsB.Cut.SwcInterval
public import RieszChaos.ProofsB.Cut.SwcMixSoft
public import RieszChaos.ProofsB.Cut.SwcMixCrudeMoment

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set S11
open scoped BigOperators ENNReal

theorem cut_swc_mix_joint_X_meas (D : CutTrial)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ profileTimeInterval D.T)
    (i j : Fin N) : Measurable (cut_swc_joint_X D n s i j) := by
  let Δ (Z : Config N) (k : Fin N) :=
    ((0 : Pos), S10.newtonAccel D.α N Z k - rieszField D.α D.g s (position (Z k)))
  have hΔ : Measurable Δ := by
    apply measurable_pi_iff.mpr
    intro k
    have hfield : Measurable (fun Z : Config N => rieszField D.α D.g s (position (Z k))) :=
      (cut_swc_mix_field_meas D hs).comp
        (measurable_fst.comp (measurable_pi_apply k))
    exact measurable_const.prodMk ((S10.measurable_newtonAccel N k).sub hfield)
  have hd : Continuous (fderiv ℝ (cutSwitch D.χ D.row i j)) :=
    (cut_moving_switch D hN i j).continuous_fderiv (by norm_num)
  have happly : Continuous (fun p : (Config N →L[ℝ] ℝ) × Config N => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have hD : Measurable (fun Z : Config N => fderiv ℝ (cutSwitch D.χ D.row i j) Z (Δ Z)) :=
    happly.measurable.comp (hd.measurable.prodMk hΔ)
  exact ((cut_swc_joint_coeff_meas D n hN s i j).mul (hD.comp measurable_snd)).abs

theorem cut_swc_mix_joint_edge_meas (D : CutTrial)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ Icc 0 D.T)
    (i j : Fin N) (e : Fin N × Bool) : Measurable (cut_swc_joint_edge D n s i j e) := by
  let l := cut_twoVisitMark i j e.2
  have hpair : Measurable (fun Z : Config N => (Z l,Z e.1)) :=
    (measurable_pi_apply l).prodMk (measurable_pi_apply e.1)
  have hG := ((cut_switch_first_derivative_measurable D.hχ D.row hN).comp hpair).norm
  have hd (k : Fin N) : Measurable (fun Z : Config N =>
      ‖S10.newtonAccel D.α N Z k-rieszField D.α D.g s (position (Z k))‖) :=
    ((S10.measurable_newtonAccel N k).sub ((cut_swc_mix_field_meas D (profileTimeInterval_subset hs)).comp
      (measurable_fst.comp (measurable_pi_apply k)))).norm
  have hF := (hd l).add (hd e.1)
  exact ((cut_swc_joint_coeff_meas D n hN s i j).abs.mul (hG.comp measurable_snd)).mul
    (hF.comp measurable_snd)

set_option maxHeartbeats 650000 in
/-- Interval integrability for every edge and for the true switch derivative
under a common integrable configuration envelope. -/
theorem cut_swc_mix_interval_of_majorant (D : CutTrial)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ Icc 0 D.T) (i j : Fin N)
    (K : Config N → ℝ) (hK : Integrable K (productLaw (D.F N) s N))
    (hmajor : ∀ (e : Fin N × Bool) (u : ℝ), u ∈ Icc 0 (signH D.row N) →
      ∀ Z, cut_swc_edge D n s i j e u Z ≤ K Z) :
    let h := signH D.row N
    let μ := productLaw (D.F N) s N
    let X (u : ℝ) (Z : Config N) :=
      |cutEta D.χ D.row N u * cut_raw D n N s i j u Z *
        fderiv ℝ (cutSwitch D.χ D.row i j) Z (fun k =>
          ((0 : Pos), S10.newtonAccel D.α N Z k - rieszField D.α D.g s (position (Z k))))|
    IntervalIntegrable (fun u => ∫ Z, X u Z ∂μ) volume 0 h ∧
    ∀ e : Fin N × Bool,
      (∀ u ∈ Icc 0 h, Integrable (cut_swc_edge D n s i j e u) μ) ∧
      IntervalIntegrable (fun u => ∫ Z, cut_swc_edge D n s i j e u Z ∂μ) volume 0 h := by
  intro h μ X
  have hh : 0 ≤ h := (signH_pos D.row hN).le
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs'
  let : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  constructor
  · let S := cut_twoVisitFactors i j
    have hbound (u : ℝ) (hu : u ∈ Icc 0 h) (Z : Config N) :
        ‖X u Z‖ ≤ (S.card : ℝ)*K Z := by
      unfold X
      rw [Real.norm_eq_abs, abs_abs, abs_mul]
      calc
        _ ≤ ∑ e ∈ S, cut_swc_edge D n s i j e u Z := by
          refine (mul_le_mul_of_nonneg_left (cut_swc_newton_derivative D hN s i j Z)
            (abs_nonneg _)).trans_eq ?_
          unfold S
          rw [Finset.mul_sum]
          rfl
        _ ≤ ∑ _e ∈ S, K Z := Finset.sum_le_sum fun e _ => hmajor e u hu Z
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul] <;> ring
    exact (cut_swc_integrable_of_dominated hh (cut_swc_mix_joint_X_meas D n hN s hs' i j)
      (hK.const_mul (S.card : ℝ)) (fun u hu Z => by
        unfold X cut_swc_joint_X
        rw [cut_swc_joint_coeff_eq D n hN s i j hu.1 Z]) hbound).2
  · intro e
    exact cut_swc_integrable_of_dominated hh (cut_swc_mix_joint_edge_meas D n hN s hs i j e)
      hK (fun u hu Z => cut_swc_joint_edge_eq D n hN s i j e hu.1 Z)
      (fun u hu Z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by unfold cut_swc_edge; positivity)]
        exact hmajor e u hu Z)

set_option maxHeartbeats 650000 in
/-- Interval integrability of the true switch derivative and of each edge
for an ordinary-score trial. The bound is uniform over every offset. -/
theorem cut_swc_mix_interval (D : CutTrial)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    {B : ℝ} (hB : 0 ≤ B) (HB : ∀ t ∈ profileTimeInterval D.T, ∀ z, ‖D.a N t z‖ ≤ B)
    (hsmall : signA D.row N + 2*signRstar D.row N ≤ 1)
    (s : ℝ) (hs : s ∈ Icc 0 D.T)
    (hH : Integrable (crudeH D.α) (productLaw (D.F N) s N)) (i j : Fin N) :
    let h := signH D.row N
    let μ := productLaw (D.F N) s N
    let X (u : ℝ) (Z : Config N) :=
      |cutEta D.χ D.row N u * cut_raw D n N s i j u Z *
        fderiv ℝ (cutSwitch D.χ D.row i j) Z (fun k =>
          ((0 : Pos), S10.newtonAccel D.α N Z k - rieszField D.α D.g s (position (Z k))))|
    IntervalIntegrable (fun u => ∫ Z, X u Z ∂μ) volume 0 h ∧
    ∀ e : Fin N × Bool,
      (∀ u ∈ Icc 0 h, Integrable (cut_swc_edge D n s i j e u) μ) ∧
      IntervalIntegrable (fun u => ∫ Z, cut_swc_edge D n s i j e u Z ∂μ) volume 0 h := by
  intro h μ X
  have hh : 0 ≤ h := (signH_pos D.row hN).le
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs'
  let : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  obtain ⟨A,hA,HA⟩ := cut_swc_edge_crude D
  obtain ⟨E,hE,HE⟩ := (cut_path_trial D).field_boundedLipschitz.bounded
  let Q := A*(2*B)*(1+E)*(signm D.row N / signB D.row N)*
    (signA D.row N)^(-2+(D.row.d:ℝ))
  have hmajor (e : Fin N × Bool) (u : ℝ) (hu : u ∈ Icc 0 h) (Z : Config N) :
      cut_swc_edge D n s i j e u Z ≤ Q * crudeH D.α Z := by
    refine HA n N hN hsmall s i j e hu.1 Z (by positivity) hE (fun x => HE s hs' (x,0)) ?_
    intro zi zj
    have ht := flowClamp_mem D.hT (s+u)
    exact (norm_sub_le _ _).trans (by linarith only [HB _ ht zi,HB _ ht zj])
  exact cut_swc_mix_interval_of_majorant D n hN s hs i j _ (hH.const_mul Q) hmajor

end RieszChaos.ProofsB
