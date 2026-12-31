module

public import RieszChaos.ProofsB.Cut.SubMixtureAssemble
public import RieszChaos.ProofsB.M3.JointCutoff
public import RieszChaos.ProofsB.Mid.MidPhysicalData
public import RieszChaos.ProofsB.Cut.NineFixed
public import RieszChaos.ProofsB.Mid.MidChosenObservable

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

noncomputable def cut_sub_mix_lambda (N : ℕ) :=
  midCutoffLam shellMidScaleDataSubcritical.delta N

/-- The same joint or separate N9 cutoff as in the ordinary proof,
with the untruncated observables formed under the mixture law. -/
noncomputable def cut_sub_mix_truncated (P Z : ℝ → (N : ℕ) → ConfigObservable N)
    (z : ℝ) (N : ℕ) : ConfigObservable N :=
  mthree_cutoff (midSourceB (expScalesSubcritical z) N)
    (midSourceT (expScalesSubcritical z) N) (cut_sub_mix_lambda N) (P z N) (Z z N)

noncomputable def cut_sub_mix_B (D : CutTrial) (z : ℝ) (N : ℕ) (s : ℝ) (X : Config N) : ℝ :=
  pairKernelAverage (cut_sub_mix_midpoint_kernel D z N s) X

/-- The fixed-scale N9 step needs no equality between the sampling
density and the generating profile. -/
theorem cut_sub_mix_n9_fixed (D : CutTrial) {N : ℕ} (hN : 1 ≤ N)
    (z : ℝ) (P Z : ℝ → (N : ℕ) → ConfigObservable N) (W : ℝ → (N : ℕ) → ℝ → Config N → ℝ)
    (hPs : ContDiffOn ℝ 1 (Function.uncurry (P z N))
      (profileTimeInterval D.T ×ˢ (univ : Set (Config N))))
    (hZs : ContDiffOn ℝ 1 (Function.uncurry (Z z N))
      (profileTimeInterval D.T ×ˢ (univ : Set (Config N))))
    (hfixed : cut_nine_fixed D.T (D.F N) (cut_sub_mix_midpoint_kernel D z N) (D.S N)
      (P z N) (Z z N) (W z N)) (s : ℝ) (hs : s ∈ Icc 0 D.T)
    (hBm : AEStronglyMeasurable (cut_sub_mix_B D z N s) (productLaw (D.F N) s N))
    (hB2 : Integrable (fun X => cut_sub_mix_B D z N s X^2) (productLaw (D.F N) s N)) :
    let sc := expScalesSubcritical z
    let Q := cut_sub_mix_midpoint_kernel D z N
    let B := cut_sub_mix_B D z N s
    let μ := productLaw (D.F N) s N
    let b := midRawL2 (D.F N) s B
    let w := midRawL2 (D.F N) s (W z N s)
    let a := midRawL2 (D.F N) s (Z z N s)
    let t := μ.real {X | cut_sub_mix_lambda N/2 < |P z N s X|}
    let E₁ := fun X => particleTransportDerivative D.T (D.S N) (P z N) s X + B X + W z N s X
    let E₂ := fun X => particleTransportDerivative D.T (D.S N) (Z z N) s X - W z N s X
    SmoothSymmetricCorrection D.T (D.S N) (cut_sub_mix_truncated P Z z N) ∧
    MicroIntegrable D.T (D.F N) (D.S N) (cut_sub_mix_truncated P Z z N) Q s ∧
    midResidualL1 D.T (D.F N) (D.S N) (cut_sub_mix_truncated P Z z N) Q s ≤
      configL1Norm (D.F N) s E₁ + configL1Norm (D.F N) s E₂ +
      (b+w)*Real.sqrt t + (if midSourceB sc N ≤ midSourceT sc N then b else w)*
        (2*a/cut_sub_mix_lambda N) := by
  classical
  intro sc Q B μ b w a t E₁ E₂
  have hs' := profileTimeInterval_subset hs
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs'
  let : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hLam : 0 < cut_sub_mix_lambda N := midCutoffLam_pos _ _
  have hZm : Measurable (Z z N s) := hfixed.measZ.comp (measurable_const.prodMk measurable_id)
  have hZrow : (∫ X, Z z N s X^2 ∂μ) = a^2 := by
    unfold a midRawL2
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hδZ := mid_tail_second (μ := μ) (Z z N s) hZm (hfixed.intZ2 s hs)
    (div_pos hLam (by norm_num : (0:ℝ) < 2)) hZrow.le
  have hδZ' : μ.real {X | cut_sub_mix_lambda N/2 < |Z z N s X|} ≤ (2*a/cut_sub_mix_lambda N)^2 := by
    refine hδZ.trans_eq ?_
    ring
  have hBrow : (∫ X, B X^2 ∂μ) = b^2 := by
    unfold b midRawL2
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hWrow : (∫ X, W z N s X^2 ∂μ) = w^2 := by
    unfold w midRawL2
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have HC := mid_chosen_observable (D.hS N) D.hT (P z N) (Z z N) Q
    hfixed.measP hfixed.measZ hfixed.tdP hfixed.tdZ hfixed.symP hfixed.symZ hLam hs'
    (D.meas N hN s hs') (W z N s) (hfixed.intP s hs) (hfixed.intZ s hs) (hfixed.measW s hs)
    hBm (hfixed.intE₁ s hs) (hfixed.intE₂ s hs) hB2 (hfixed.intW2 s hs)
    hb hw hBrow.le hWrow.le (show _ ≤ t from le_rfl) hδZ'
    (midSourceB sc N ≤ midSourceT sc N)
  have hratio : 0 ≤ 2*a/cut_sub_mix_lambda N := by positivity
  have hSmooth : ContDiffOn ℝ 1 (Function.uncurry (cut_sub_mix_truncated P Z z N))
      (profileTimeInterval D.T ×ˢ (univ : Set (Config N))) :=
    mthree_cutoff_smooth _ _ _ hPs hZs
  refine ⟨⟨⟨HC.2.1,⟨4*cut_sub_mix_lambda N,by positivity,fun t _ X => HC.2.2.2.1 t X⟩,
    HC.2.2.1⟩,hSmooth,HC.1⟩,HC.2.2.2.2.1,?_⟩
  simpa only [Real.sqrt_sq hratio,midResidualL1,cut_sub_mix_truncated,mthree_cutoff,E₁,E₂,B,cut_sub_mix_B,Q] using HC.2.2.2.2.2.2

end RieszChaos.ProofsB
