module

public import RieszChaos.ProofsB.Cut.SwcJoint
public import RieszChaos.ProofsB.Cut.SwcDominated
public import RieszChaos.ProofsB.S11.GoodComplement.Moments
public import RieszChaos.ProofsB.S10.OneRow.M1UniformDeltaMoment
public import RieszChaos.ProofsB.S11.Weighted.KernelDefs

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter S11
open scoped BigOperators

set_option maxHeartbeats 650000 in
/-- Interval integrability for every edge and for the true switch derivative
under a common integrable configuration envelope. -/
theorem cut_swc_interval_of_majorant (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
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
    exact (cut_swc_integrable_of_dominated hh (cut_swc_joint_X_meas D hf n hN s hs' i j)
      (hK.const_mul (S.card : ℝ)) (fun u hu Z => by
        unfold X cut_swc_joint_X
        rw [cut_swc_joint_coeff_eq D n hN s i j hu.1 Z]) hbound).2
  · intro e
    exact cut_swc_integrable_of_dominated hh (cut_swc_joint_edge_meas D hf n hN s hs i j e)
      hK (fun u hu Z => cut_swc_joint_edge_eq D n hN s i j e hu.1 Z)
      (fun u hu Z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by unfold cut_swc_edge; positivity)]
        exact hmajor e u hu Z)

set_option maxHeartbeats 650000 in
/-- Interval integrability of the true switch derivative and of each edge
for an ordinary-score trial. The bound is uniform over every offset. -/
theorem cut_swc_score_interval (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) (ha : ∀ N, D.a N = velocityScore D.g)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (hsmall : signA D.row N + 2*signRstar D.row N ≤ 1)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) (i j : Fin N) :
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
  obtain ⟨B,hB,HB⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨E,hE,HE⟩ := indd_field_bound_uniform D.hα hf D.frame
  obtain ⟨_,_,_,HM⟩ := exists_productLaw_crudeH_rpow43_le hf D.hα
    (by linarith [D.hd,predictionRow_d_nonneg D.hrow])
  let Q := A*(2*B)*(1+E)*(signm D.row N / signB D.row N)*
    (signA D.row N)^(-2+(D.row.d:ℝ))
  have hH : Integrable (crudeH D.α) μ := by simpa [μ,hF N] using (HM s hs N hN).2
  have hmajor (e : Fin N × Bool) (u : ℝ) (hu : u ∈ Icc 0 h) (Z : Config N) :
      cut_swc_edge D n s i j e u Z ≤ Q * crudeH D.α Z := by
    refine HA n N hN hsmall s i j e hu.1 Z (by positivity) hE (HE s hs') ?_
    intro zi zj
    rw [ha N]
    have ht := flowClamp_mem D.hT (s+u)
    exact (norm_sub_le _ _).trans (by linarith only [HB _ ht zi,HB _ ht zj])
  exact cut_swc_interval_of_majorant D hf n hN s hs i j _ (hH.const_mul Q) hmajor

end RieszChaos.ProofsB
