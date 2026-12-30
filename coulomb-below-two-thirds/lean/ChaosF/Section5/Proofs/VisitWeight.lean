module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.VisitTime
public import ChaosF.Section3.Proofs.VisitOne
public import RepulsiveChaos.Likelihood.PrimitiveProof

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical Filter
open scoped ENNReal
open ChaosF.S3

/-- A globally measurable visit integrand, extending the characteristic
paths by clamping only the time variable to the admitted interval. -/
noncomputable def visitG (E : Env) (t τ r _v ell A : ℝ) (z z' : Phase) (u : ℝ) : ℝ :=
  let X := E.φ (t+RepulsiveChaos.tpClamp τ u) t z
  let Y := E.φ (t+RepulsiveChaos.tpClamp τ u) t z'
  if ‖X.1-Y.1‖ ≤ A*r then ell+min 1 (r+‖X.2-Y.2‖) else 0

lemma visitG_measurable {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {t τ : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ paddedWindow E.T pad)
    (hwin : ∀ u ∈ Icc 0 τ, t+u ∈ paddedWindow E.T pad)
    (r v ell A : ℝ) : Measurable (fun p : (Phase×Phase)×ℝ => visitG E t τ r v ell A p.1.1 p.1.2 p.2) := by
  have hφ : Continuous (fun p : ℝ×Phase => E.φ (t+RepulsiveChaos.tpClamp τ p.1) t p.2) :=
    hE.flow.joint_continuous.comp_continuous
      ((continuous_const.add ((RepulsiveChaos.tpClamp_continuous τ).comp continuous_fst)).prodMk
        (continuous_const.prodMk continuous_snd))
      (fun p => ⟨hwin _ (RepulsiveChaos.tpClamp_mem hτ p.1),ht,Set.mem_univ _⟩)
  have hX : Measurable (fun p : (Phase×Phase)×ℝ => E.φ (t+RepulsiveChaos.tpClamp τ p.2) t p.1.1) :=
    hφ.measurable.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have hY : Measurable (fun p : (Phase×Phase)×ℝ => E.φ (t+RepulsiveChaos.tpClamp τ p.2) t p.1.2) :=
    hφ.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  dsimp only [visitG]
  exact Measurable.ite (measurableSet_le (hX.fst.sub hY.fst).norm measurable_const)
    (measurable_const.add (measurable_const.min (measurable_const.add (hX.snd.sub hY.snd).norm))) measurable_const

lemma visitG_bounds (E : Env) (t τ r v ell A : ℝ) (hr : 0 ≤ r) (he0 : 0 ≤ ell) (he1 : ell ≤ 1)
    (z z' : Phase) (u : ℝ) : 0 ≤ visitG E t τ r v ell A z z' u ∧ visitG E t τ r v ell A z z' u ≤ 2 := by
  dsimp only [visitG]
  split
  · exact ⟨add_nonneg he0 (le_min zero_le_one (by positivity)),by linarith [min_le_left (1:ℝ) (r+‖(E.φ (t+RepulsiveChaos.tpClamp τ u) t z).2-(E.φ (t+RepulsiveChaos.tpClamp τ u) t z').2‖)]⟩
  · norm_num

set_option backward.isDefEq.respectTransparency false in

/-- Mark-law average of the integrand at one time, bounded by the
position-ball mass, no restriction on either absolute velocity. -/
lemma visitG_mean {E : Env} {pad Cf cf t τ : ℝ} (hE : E.Good pad Cf cf)
    (ht : t ∈ Icc 0 E.T) (hτ : 0 ≤ τ) (hτpad : τ ≤ pad/2)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-cf*‖v‖)) ≤ ENNReal.ofReal M)
    (r v ell A : ℝ) (hr : 0 ≤ r) (hA : 0 ≤ A) (he0 : 0 ≤ ell) (he1 : ell ≤ 1)
    (z : Phase) (u : ℝ) :
    (∫ z', visitG E t τ r v ell A z z' u ∂(RepulsiveChaos.markLaw E.f t)) ≤
      2*Cf*M*sp_C0*A^3*r^3 := by
  let s := RepulsiveChaos.tpClamp τ u
  have hs : s ∈ Icc 0 τ := RepulsiveChaos.tpClamp_mem hτ u
  have hpad := hE.data.pad_pos
  have htW : t ∈ paddedWindow E.T pad := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hwin (u' : ℝ) (hu' : u' ∈ Icc 0 τ) : t+u' ∈ paddedWindow E.T pad :=
    ⟨by linarith [ht.1,hu'.1],by linarith [ht.2,hu'.2]⟩
  let μ := RepulsiveChaos.markLaw E.f t
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t htW).1
  let S := {z' : Phase | ‖(ref E.φ t s z').1 - (ref E.φ t s z).1‖ ≤ A*r}
  have hm : MeasurableSet S := measurableSet_le
    (((sp_cont E.T pad E.f E.φ hE.flow (t+s) t (hwin s hs) htW).measurable.fst.sub measurable_const).norm) measurable_const
  have hmass : μ S ≤ ENNReal.ofReal (Cf*M*(sp_C0*(A*r)^3)) :=
    vp_box_marg E.T pad Cf cf E.f hE.data E.φ hE.flow hpad hE.data.T_pos t ht s
      ⟨by linarith [hs.1,ht.1],by linarith [hs.2,ht.2]⟩ _ _ (mul_nonneg hA hr) M hM0 hM
  have hY : Measurable (E.φ (t+s) t) :=
    (sp_cont E.T pad E.f E.φ hE.flow (t+s) t (hwin s hs) htW).measurable
  have hgM : Measurable (fun z' : Phase => visitG E t τ r v ell A z z' u) := by
    dsimp only [visitG]
    exact Measurable.ite (measurableSet_le (measurable_const.sub hY.fst).norm measurable_const)
      (measurable_const.add (measurable_const.min (measurable_const.add (measurable_const.sub hY.snd).norm))) measurable_const
  have hgI : Integrable (fun z' => visitG E t τ r v ell A z z' u) μ := by
    refine (integrable_const (c:=2) (μ:=μ)).mono' hgM.aestronglyMeasurable ?_
    filter_upwards [] with z'
    rw [Real.norm_eq_abs,abs_of_nonneg (visitG_bounds E t τ r v ell A hr he0 he1 z z' u).1]
    exact (visitG_bounds E t τ r v ell A hr he0 he1 z z' u).2
  have hI : Integrable (S.indicator fun _ => (2:ℝ)) μ := (integrable_const _).indicator hm
  calc
    _ ≤ ∫ z', S.indicator (fun _ => (2:ℝ)) z' ∂μ := by
      apply integral_mono hgI hI
      intro z'
      by_cases hz : z' ∈ S
      · rw [Set.indicator_of_mem hz]
        exact (visitG_bounds E t τ r v ell A hr he0 he1 z z' u).2
      · rw [Set.indicator_of_notMem hz]
        dsimp only [visitG]
        have hnot : ¬ ‖(E.φ (t+s) t z).1-(E.φ (t+s) t z').1‖ ≤ A*r := by
          simpa [S,ref,norm_sub_rev] using hz
        exact le_of_eq (if_neg hnot)
    _ = 2*(μ S).toReal := by rw [integral_indicator hm,setIntegral_const,smul_eq_mul,Measure.real_def]; ring
    _ ≤ _ := by
      have hle := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hmass
      have hCf := hE.data.C_pos.le
      rw [ENNReal.toReal_ofReal (by exact mul_nonneg (mul_nonneg hCf hM0) (mul_nonneg sp_C0_nonneg (pow_nonneg (mul_nonneg hA hr) 3)))] at hle
      calc
        _ ≤ 2*(Cf*M*(sp_C0*(A*r)^3)) := mul_le_mul_of_nonneg_left hle (by norm_num)
        _ = _ := by ring

end ChaosF.Proofs
