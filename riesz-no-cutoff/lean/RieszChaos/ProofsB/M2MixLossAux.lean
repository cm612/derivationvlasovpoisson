module

public import RieszChaos.ProofsB.M2MajorantIntegral
public import RieszChaos.ProofsB.M2WeightedProduct
public import RieszChaos.ProofsB.M2MixLaw
public import RieszChaos.ProofsB.GaussianLossCorrected

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators
open scoped Matrix.Norms.L2Operator

namespace RieszChaos.ProofsB.Mixture

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB PathLossMixture

noncomputable section

/-- The smooth upper majorant is `1`-Lipschitz up to the constant `K1` in the
norm-weighted sense used by the weighted replacement lemma. -/
lemma majorant_energy_lipschitz {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ)
    (hS1 : 1 ≤ gaussPLMatrixEnergy B)
    {K1 : ℝ} (hK1 : ∀ x : ℝ, |iteratedDeriv 1 gaussCutoff x| ≤ K1) :
    ∀ x y : Euc l,
      |gaussCutoff (quadU B B.trace (gaussPLMatrixEnergy B) x) -
          gaussCutoff (quadU B B.trace (gaussPLMatrixEnergy B) y)| ≤
        K1 * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  intro x y
  set S : ℝ := gaussPLMatrixEnergy B with hSdef
  have hS1' : 1 ≤ S := by rw [hSdef]; exact hS1
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS1'
  have hK10 : 0 ≤ K1 := le_trans (abs_nonneg _) (hK1 0)
  have hB_le : ‖B‖ ≤ Real.sqrt S := by
    rw [hSdef]
    have h := opNorm_toEuclideanCLM_le_sqrt_energy B
    -- `‖B‖` is the L2 operator norm and agrees with `toEuclideanCLM`
    have hnorm_eq : ‖B‖ = ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B‖ := rfl
    rw [hnorm_eq]
    simpa [gaussPLMatrixEnergy] using h
  have hsqrt_le_S : Real.sqrt S ≤ S :=
    (Real.sqrt_le_self_iff).2 (Or.inr hS1')
  have hratio : (K1 / S) * ‖B‖ ≤ K1 := by
    have hcoef0 : 0 ≤ K1 / S := div_nonneg hK10 hSpos.le
    calc (K1 / S) * ‖B‖ ≤ (K1 / S) * Real.sqrt S :=
          mul_le_mul_of_nonneg_left hB_le hcoef0
      _ ≤ (K1 / S) * S :=
          mul_le_mul_of_nonneg_left hsqrt_le_S hcoef0
      _ = K1 := by field_simp [hSpos.ne']
  have hlip := gaussCutoff_quadU_lipschitz B (c := B.trace) (δ := S) hSpos hK1 x y
  have hprod_nonneg : 0 ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := by positivity
  calc |gaussCutoff (quadU B B.trace S x) - gaussCutoff (quadU B B.trace S y)|
      ≤ (K1 / S) * ‖B‖ * ‖x - y‖ * (‖x‖ + ‖y‖) := hlip
    _ = ((K1 / S) * ‖B‖) * (‖x - y‖ * (‖x‖ + ‖y‖)) := by ring
    _ ≤ K1 * (‖x - y‖ * (‖x‖ + ‖y‖)) :=
        mul_le_mul_of_nonneg_right hratio hprod_nonneg
    _ = K1 * (‖x‖ + ‖y‖) * ‖x - y‖ := by ring

/-- The mixture quadratic upper event is bounded by the integral of the smooth
majorant under a product measure. -/
lemma event_real_le_majorant_integral {l n : ℕ}
    (B : Matrix (Fin l) (Fin l) ℝ) (hS1 : 1 ≤ gaussPLMatrixEnergy B)
    (μ : Measure (Euc l)) [IsProbabilityMeasure μ] (s : ℝ) :
    (Measure.pi (fun _ : Fin (n + 1) => μ)).real
        {x : Fin (n + 1) → Euc l |
          gaussPLMatrixEnergy B / 3 <
            ProofsB.euclidQuad B (sumNorm_v3 n s x)} ≤
      ∫ x : Fin (n + 1) → Euc l,
        gaussCutoff (quadU B B.trace (gaussPLMatrixEnergy B)
          (sumNorm_v3 n s x)) ∂(Measure.pi (fun _ : Fin (n + 1) => μ)) := by
  classical
  set S : ℝ := gaussPLMatrixEnergy B with hSdef
  have hS1' : 1 ≤ S := by rw [hSdef]; exact hS1
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS1'
  have hSne : S ≠ 0 := hSpos.ne'
  let eventZ : Set (Fin (n + 1) → Euc l) :=
    {x | S / 3 < ProofsB.euclidQuad B (sumNorm_v3 n s x)}
  have hmeasZ : MeasurableSet eventZ := by
    have hm : Measurable (fun x : Fin (n + 1) → Euc l =>
        ProofsB.euclidQuad B (sumNorm_v3 n s x)) :=
      (ProofsB.measurable_euclidQuad B).comp (measurable_sumNorm s)
    exact measurableSet_lt measurable_const hm
  let f : Euc l → ℝ := fun y => gaussCutoff (quadU B B.trace S y)
  have hf_cont : Continuous f := majorant_continuous B B.trace S
  have hf_bdd : ∀ y, |f y| ≤ 1 := majorant_abs_le_one B B.trace S
  have hf_nonneg : ∀ y, 0 ≤ f y := fun y => gaussCutoff_nonneg _
  have hf_one : ∀ y : Euc l, S / 3 < ProofsB.euclidQuad B y → f y = 1 := by
    intro y hy
    apply gaussCutoff_eq_one
    rw [quadU_trace_eq B hSne y]
    have h1 : (S / 3) / S < ProofsB.euclidQuad B y / S :=
      div_lt_div_of_pos_right hy hSpos
    have h2 : (S / 3) / S = 1 / 3 := by field_simp [hSne]
    linarith
  refine measureReal_le_integral_of_eq_one (μ := Measure.pi (fun _ : Fin (n + 1) => μ))
    hmeasZ ?_ ?_ ?_ ?_
  · exact (hf_cont.measurable.comp (measurable_sumNorm s)).aestronglyMeasurable
  · intro x; exact hf_bdd _
  · intro x; exact hf_nonneg _
  · intro x hx
    exact hf_one (sumNorm_v3 n s x) hx

/-- The `W`-pushforward one-particle law has second moment bounded by
`l * A^2`, from the `C_b^0` bound `|φ_a| ≤ A`. -/
lemma mixtureWLaw_second_moment_le {T : ℝ} {f : ℝ → Phase → ℝ}
    {W : Phase → ℝ} (D : LinearisedPropagatorData 2 T f)
    {τ : ℝ} (hτ : τ ∈ profileTimeInterval T)
    {l : ℕ} (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    {A : ℝ} (hA0 : 0 ≤ A)
    (hCb0 : ∀ a : Fin l, IsCbBound 3 (φ a) A)
    (hWprob : IsProbabilityMeasure (oneParticleMeasure W)) :
    let μW : Measure (Euc l) :=
      (oneParticleMeasure W).map (fun z : Phase => testVec φ (D.Φ 0 τ z))
    Integrable (fun z : Euc l => ‖z‖ ^ 2) μW ∧
      (∫ z : Euc l, ‖z‖ ^ 2 ∂μW) ≤ (l : ℝ) * A ^ 2 := by
  classical
  intro μW
  let L : Phase → Euc l := fun z => testVec φ (D.Φ 0 τ z)
  have hΦmeas : Measurable (D.Φ 0 τ) :=
    (D.frame.pushes_measure_backward τ hτ).measurable
  have hL_meas : Measurable L :=
    (measurable_testVec φ hφ).comp hΦmeas
  have hvec : ∀ u : Phase, ‖testVec φ u‖ ^ 2 ≤ (l : ℝ) * A ^ 2 := by
    intro u
    have hsquare : ‖testVec φ u‖ ^ 2 = ∑ a : Fin l, (φ a u) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [testVec, WithLp.ofLp_toLp]
    rw [hsquare]
    calc ∑ a : Fin l, (φ a u) ^ 2 ≤ ∑ _a : Fin l, A ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hb := (hCb0 a).bound 0 (Nat.zero_le 3) u
          have hb' : |φ a u| ≤ A := by
            simpa [iteratedFDeriv_zero_eq_comp, Real.norm_eq_abs] using hb
          have hsq := pow_le_pow_left₀ (abs_nonneg (φ a u)) hb' 2
          simpa [sq_abs] using hsq
      _ = (l : ℝ) * A ^ 2 := by simp
  have hpt : ∀ w : Phase, ‖L w‖ ^ 2 ≤ (l : ℝ) * A ^ 2 := fun w => hvec (D.Φ 0 τ w)
  have hcomp_int : Integrable (fun w : Phase => ‖L w‖ ^ 2) (oneParticleMeasure W) := by
    refine Integrable.of_bound (hL_meas.norm.pow_const 2).aestronglyMeasurable
      ((l : ℝ) * A ^ 2) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt w
  have hg_meas : AEStronglyMeasurable (fun z : Euc l => ‖z‖ ^ 2) μW :=
    (continuous_norm.pow 2).aestronglyMeasurable
  have hint : Integrable (fun z : Euc l => ‖z‖ ^ 2) μW := by
    refine (integrable_map_measure hg_meas hL_meas.aemeasurable).2 ?_
    simpa [μW, L, Function.comp_def] using hcomp_int
  have hval : (∫ z : Euc l, ‖z‖ ^ 2 ∂μW) =
      ∫ w : Phase, ‖L w‖ ^ 2 ∂(oneParticleMeasure W) := by
    dsimp [μW]
    exact integral_map hL_meas.aemeasurable hg_meas
  refine ⟨hint, ?_⟩
  rw [hval]
  have hconst_int : Integrable (fun _ : Phase => (l : ℝ) * A ^ 2)
      (oneParticleMeasure W) := integrable_const _
  have hle := integral_mono hcomp_int hconst_int hpt
  have hconst_val : (∫ _ : Phase, (l : ℝ) * A ^ 2 ∂(oneParticleMeasure W)) =
      (l : ℝ) * A ^ 2 := by
    rw [integral_const, probReal_univ, one_smul]
  exact hle.trans_eq hconst_val

end

end RieszChaos.ProofsB.Mixture
