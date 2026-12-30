module

public import RieszChaos.ProofsB.VarSup.FractionCLT
public import RieszChaos.Infra.Isonormal
public import RieszChaos.Infra.CentredL2

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace ProbabilityTheory Topology

namespace RieszChaos.ProofsB

/-- The normalized empirical sum of an L² coordinate on the initial sample. -/
noncomputable def varSupProcSum {μ : Measure Phase} (x : Lp ℝ 2 μ)
    {n : ℕ} (z : Config n) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ i, x (z i)

/-- Any finite collection of centered coordinates of the initial sample
converges jointly to the corresponding isonormal coordinates. -/
theorem varSup_process_clt {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {W : Lp ℝ 2 μ → Ω → ℝ} (hW : IsonormalProcess ν W)
    {d : ℕ} (a : Fin d → Lp ℝ 2 μ) (ha : ∀ i, integralCLM₂ μ (a i) = 0) :
    letI : ∀ n, IsProbabilityMeasure (productMeasure μ n) := fun n =>
      inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ)))
    TendstoInDistribution (fun (n : ℕ) (z : Config n) i => varSupProcSum (a i) z)
      atTop (fun ω i => W (a i) ω) (fun n => productMeasure μ n) ν := by
  have : ∀ n, IsProbabilityMeasure (productMeasure μ n) := fun n =>
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ)))
  let v (z : Phase) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => a i z)
  have hv : Measurable v :=
    (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun i => (Lp.stronglyMeasurable (a i)).measurable)
  have hv2 : MemLp v 2 μ := MemLp.of_eval_piLp fun i => (Lp.memLp (a i))
  have hmean (i : Fin d) : (∫ z, a i z ∂μ) = 0 := by
    rw [← integralCLM₂_apply, ha i]
  have hz : (∫ z, v z ∂μ) = 0 := by
    apply PiLp.ext
    intro i
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
    change L (∫ z, v z ∂μ) = 0
    rw [← L.integral_comp_comm (hv2.integrable (by norm_num))]
    exact hmean i
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => ⟪a i, a j⟫_ℝ
  have hcov (i j : Fin d) : cov[(v · i), (v · j); μ] = M i j := by
    change cov[(a i : Phase → ℝ), (a j : Phase → ℝ); μ] = ⟪a i, a j⟫_ℝ
    rw [covariance_eq_sub (Lp.memLp (a i)) (Lp.memLp (a j)), hmean i, zero_mul, sub_zero, L2.inner_def]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change a i z * a j z = ⟪a i z, a j z⟫_ℝ
      rw [RCLike.inner_apply]
      simp [mul_comm]
  have hCLT := varSup_fraction_clt v hv hv2 hz M hcov
  let Y (ω : Ω) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => W (a i) ω)
  have hCLTY : TendstoInDistribution
      (fun (n : ℕ) (z : Config n) => (Real.sqrt n)⁻¹ • ∑ i, v (z i))
        atTop Y (fun n => productMeasure μ n) ν := by
    refine ⟨hCLT.forall_aemeasurable, (hW.measurable_joint a).aemeasurable, ?_⟩
    change Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) _
      atTop (𝓝 (ν.map Y).toProbabilityMeasure)
    have htarget : (ν.map Y).toProbabilityMeasure =
        ((multivariateGaussian 0 M).map id).toProbabilityMeasure := by
      apply Subtype.ext
      change ν.map Y = (multivariateGaussian 0 M).map id
      rw [Measure.map_id]
      exact hW.joint_law a
    rw [htarget]
    exact hCLT.tendsto
  let L := EuclideanSpace.equiv (Fin d) ℝ
  have h := TendstoInDistribution.continuous_comp L.continuous hCLTY
  have hsum : (fun (n : ℕ) (z : Config n) => L ((Real.sqrt n)⁻¹ • ∑ i, v (z i))) =
      (fun (n : ℕ) (z : Config n) i => varSupProcSum (a i) z) := by
    funext n z i
    let e : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
    change e ((Real.sqrt n)⁻¹ • ∑ j, v (z j)) = varSupProcSum (a i) z
    rw [map_smul, map_sum]
    rfl
  change TendstoInDistribution
    (fun (n : ℕ) (z : Config n) => L ((Real.sqrt n)⁻¹ • ∑ i, v (z i)))
      atTop (fun ω i => W (a i) ω) (fun n => productMeasure μ n) ν at h
  rwa [hsum] at h

end RieszChaos.ProofsB
