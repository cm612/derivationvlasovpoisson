module

public import RieszChaos.ProofsB.SoftReverse.Sde5Push

/-! # Symmetrisation of the pair projection (prefix `sde5_`, P3 part 3)

`sde5P μ W Q a b = ∫ Q(ζ,a) W(ζ,b) dμ(ζ)`; for symmetric `Q`, `sdeTQ μ W s Q (a,b) = P(a,b) + P(b,a)`,
and `indeT q = -pairKernelAverage (sdeTQ μ W s Q)` for the pair projection `q` of `P3`. -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform RieszChaos.ProofsB.E4Inc

/-- The kernel `P(a,b) = ∫ Q(ζ,a) W(ζ,b) dμ(ζ)`. -/
noncomputable def sde5P (μ : Measure Phase) (W : Phase → Phase → ℝ) (Q : Phase → Phase → ℝ)
    (a b : Phase) : ℝ :=
  ∫ ζ, Q ζ a * W ζ b ∂μ

/-- A bounded measurable function is integrable on a finite measure. -/
lemma sde5_integrable_of_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) : Integrable f μ :=
  Integrable.mono' (integrable_const M) hf.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hM z)

/-- The symmetrised kernel of `sdeTQ` is `P(a,b) + P(b,a)` for symmetric `Q`. -/
lemma sde5_sdeTQ_eq {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ}
    (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQv : ∀ z w : Phase, |Q z w| ≤ MQ)
    (hsymm : ∀ z w : Phase, Q z w = Q w z) (a b : Phase) :
    sdeTQ (vlasovMeasure g 0) (sdyW χ d g Φ) s Q a b
      = sde5P (vlasovMeasure g 0) (sdyW χ d g Φ s) Q a b
        + sde5P (vlasovMeasure g 0) (sdyW χ d g Φ s) Q b a := by
  have hprob : IsProbabilityMeasure (vlasovMeasure g 0) :=
    hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hMQ : 0 ≤ MQ := (abs_nonneg _).trans (hQv 0 0)
  have hWb : ∀ z z' : Phase, |sdyW χ d g Φ s z z'| ≤ C * (C * (1 / d ^ 2) + C) := fun z z' =>
    by
      have := sde5_regLin_bound hD hs (Φ s 0 z) (Φ s 0 z')
      exact (Real.norm_eq_abs _).symm.le.trans this
  have hQm : ∀ c : Phase, Measurable (fun z : Phase => Q z c) := fun c => by
    have h2 : Continuous (fun z : Phase => ((z, c) : Phase × Phase)) := by fun_prop
    have h3 := (hQ.continuous.comp h2).measurable
    exact h3
  have hQc : ∀ c : Phase, Measurable (fun z : Phase => Q c z) := fun c => by
    have h2 : Continuous (fun z : Phase => ((c, z) : Phase × Phase)) := by fun_prop
    have h3 := (hQ.continuous.comp h2).measurable
    exact h3
  have hWm : ∀ c : Phase, Measurable (fun z : Phase => sdyW χ d g Φ s z c) := fun c => by
    have hm1 : Measurable (fun z : Phase => ((Φ s 0 z, Φ s 0 c) : Phase × Phase)) := by
      have h0 : Measurable (fun z : Phase => Φ s 0 z) :=
        (sdk_flow_contDiff hD hs).continuous.measurable
      exact h0.prodMk measurable_const
    have h3 := (sde5_regLin_measurable hD hs).comp hm1
    exact h3
  have hI1 : ∀ c e : Phase, Integrable (fun w => sdyW χ d g Φ s w c * Q w e) (vlasovMeasure g 0) :=
    fun c e => sde5_integrable_of_bdd ((hWm c).mul (hQm e)) (M := C * (C * (1 / d ^ 2) + C) * MQ)
      (fun z => by
        rw [abs_mul]
        exact mul_le_mul (hWb z c) ((hQv z e)) (abs_nonneg _) (by positivity))
  have hI2 : ∀ c e : Phase, Integrable (fun w => Q c w * sdyW χ d g Φ s w e) (vlasovMeasure g 0) :=
    fun c e => sde5_integrable_of_bdd ((hQc c).mul (hWm e)) (M := MQ * (C * (C * (1 / d ^ 2) + C)))
      (fun z => by
        rw [abs_mul]
        exact mul_le_mul (hQv c z) (hWb z e) (abs_nonneg _) hMQ)
  unfold sdeTQ sde5P
  rw [integral_add (hI1 a b) (hI2 a b)]
  have e1 : ∫ w, sdyW χ d g Φ s w a * Q w b ∂(vlasovMeasure g 0)
      = ∫ ζ, Q ζ b * sdyW χ d g Φ s ζ a ∂(vlasovMeasure g 0) :=
    integral_congr_ae (Filter.Eventually.of_forall fun w => mul_comm _ _)
  have e2 : ∫ w, Q a w * sdyW χ d g Φ s w b ∂(vlasovMeasure g 0)
      = ∫ ζ, Q ζ a * sdyW χ d g Φ s ζ b ∂(vlasovMeasure g 0) :=
    integral_congr_ae (Filter.Eventually.of_forall fun w => by dsimp only; rw [hsymm a w])
  rw [e1, e2, add_comm]

end RieszChaos.ProofsB
