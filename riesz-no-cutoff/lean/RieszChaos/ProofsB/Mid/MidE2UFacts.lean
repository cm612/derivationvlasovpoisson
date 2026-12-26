module
public import RieszChaos.ProofsB.Mid.MidE2SmallEval
public import RieszChaos.ProofsB.Mid.MidShiftedTripleFacts
public import RieszChaos.ProofsB.Mid.MidUniformN4Actual
public import RieszChaos.ProofsB.Mid.MidPartL2Conversion
public import RieszChaos.ProofsB.Mid.MidShiftedUFacts
public import RieszChaos.ProofsB.Mid.MidPhysicalZero
public import RieszChaos.ProofsB.Mid.MidL1Assembly
public import RieszChaos.ProofsB.Mid.MidResidualScalePositive
public import RieszChaos.ProofsB.Mid.MidPhysicalData
public import RieszChaos.ProofsB.N2.N2Scales
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 512
/-- Fixed-scale measurable and square-integrable physical impulse
part, from crude boundedness of g and LU. -/
theorem mid_E2_U_fixed_facts {N : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a : MidScales} (hsc : MidPhysicalScales a N) {s : ℝ} (hs : s∈Icc (0:ℝ) T)
    (hgm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>shlP T (a.h N) α χ (a.r N) f Φ s (q.1.1,v) q.2) q.1.2))
    {P : ℝ} (hP : 0 ≤ P) (hgb : ∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>shlP T (a.h N) α χ (a.r N) f Φ s (i.1,v) j) i.2‖ ≤ P) :
    let V := midPhysicalE2Part (N:=N) α T f Φ χ a s 2
    Measurable V ∧ Integrable V (productLaw f s N) ∧ Integrable (fun X=>V X^2) (productLaw f s N) := by
  intro V
  obtain ⟨hr,hhp,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  have hB : 0<a.B N := hc.trans_le hcB
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := productLaw f s N
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_productLaw (hb.isProbabilityMeasure_vlasovMeasure hframe hs')
  obtain ⟨Cβ,hCβ,Hβ⟩ := mid_impulse_uniform hα.1 hb hframe hχ
  let p := shlP T (a.h N) α χ (a.r N) f Φ s
  let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
  let A := n2A α f χ (a.B N) (a.c N) (a.nu N) (a.L N) s Φ
  let U (i k : Phase) := (a.L N)⁻¹•n2LU α f χ (a.B N) (a.c N) (a.nu N) (a.L N) s Φ i k
  let W (i j k : Phase) := midShiftedEval N A g (fun i _ k=>U i k) false i j k
  have hAm := mid_N2_A_measurable hframe hs hL.le hL1 hχ hc hB hν
  have hUfm : Measurable (Function.uncurry U) := by
    have H := (mid_impulse_joint_measurable hα.1 hb hframe hχ hs hL hL1 hc hcB hν (fun _=>1) measurable_const (fun _ _=>by norm_num)).1
    simp only [one_smul] at H
    exact (measurable_const (a:=(a.L N)⁻¹)).smul H
  have hUb (i k : Phase) : ‖U i k‖  ≤  2*a.c N^(-α) := by
    have H := (Hβ s hs _ hL hL1 _ _ _ hc hcB hν (fun _=>1) measurable_const (fun _ _=>by norm_num) i k).1
    simp only [one_smul] at H
    unfold U
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL)]
    exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by field_simp [hL.ne'])
  have heV : V=fun X=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>midShiftedEval N A g (fun i _ k=>U i k) false (X i) (X j) (X k)) := by
    funext X
    exact (mid_E2_U_eval α T f Φ χ a s X).trans (by simp only [midShiftedEval,Bool.false_eq_true,if_false,sub_zero]; rfl)
  rw [heV]
  exact mid_shifted_U_fixed g A U hgm hAm hUfm hP (by positivity : 0 ≤ 2*a.c N^(-α)) hgb hUb

end RieszChaos.ProofsB
