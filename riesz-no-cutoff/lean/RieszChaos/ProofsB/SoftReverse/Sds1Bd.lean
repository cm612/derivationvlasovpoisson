module

public import RieszChaos.ProofsB.SoftReverse.Sds1Cont
public import RieszChaos.ProofsB.SoftReverse.Sde3Bound
public import RieszChaos.ProofsB.SoftReverse.SdkBound
public import RieszChaos.ProofsB.SoftReverse.SdkWk2

/-! # Bounds, integrability and the lintegral form of `sdeErr` (prefix `sds1_`, step F3 cont.)

* `sds1_W_cont`, `sds1_W_bdd`: the kernel `W_s = sdyW` is continuous and bounded at `s ∈ [0,T]`;
* `sds1_sdeErr_bdd`: `sdeErr s Q` is bounded uniformly in the configuration `ξ`;
* `sds1_sdeErr_sq_int`: its square is integrable for the product law;
* `sds1_lintegral_sq_le`: the square-root of the second moment controls the lintegral. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- The kernel `W_s = sdyW χ d g Φ s` is jointly continuous in `(z,z')` for `s ∈ [0,T]`. -/
lemma sds1_W_cont {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    Continuous (fun p : Phase × Phase => sdyW χ d g Φ s p.1 p.2) := by
  have hmap : ContinuousOn (fun p : Phase × Phase => ((s, p) : ℝ × (Phase × Phase)))
      (univ : Set (Phase × Phase)) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have h := (sdk_W_jointCont hD).comp hmap (fun p _ => Set.mk_mem_prod hs (mem_univ _))
  rw [continuousOn_univ] at h
  exact h

/-- Uniform bound of the kernel `W_s = sdyW χ d g Φ s` at `s ∈ [0,T]`. -/
lemma sds1_W_bdd {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    ∃ B : ℝ, ∀ a b : Phase, |sdyW χ d g Φ s a b| ≤ B :=
  ⟨(sdk_W_bound C).choose / d ^ 2 , fun a b =>
    ((sdk_W_bound C).choose_spec.2 d T χ g Φ hD s hs a b).2⟩

/-- A bound of `sdeErr s Q` uniform in the configuration (for a bounded `C¹` kernel `Q`). -/
lemma sds1_sdeErr_bdd {N : ℕ} {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T)
    {μ : Measure Phase} [IsProbabilityMeasure μ] {W : ℝ → Phase → Phase → ℝ} {B : ℝ}
    (hWB : ∀ a b, |W s a b| ≤ B) (hB0 : 0 ≤ B)
    {Q : Phase → Phase → ℝ} (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2))
    {M : ℝ} (hQB : ∀ a b, |Q a b| ≤ M) (hM0 : 0 ≤ M)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ a b : Phase, ‖fderiv ℝ (fun p : Phase × Phase => Q p.1 p.2) (a, b)‖ ≤ L) :
    ∃ K : ℝ, ∀ ξ : Config N, |sdeErr χ d g Φ μ W s Q ξ| ≤ K := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hK1 : 0 ≤ C * (C * (1 / d ^ 2) + C) :=
    mul_nonneg hC0 (add_nonneg (mul_nonneg hC0 (by positivity)) hC0)
  have hK2 : 0 ≤ C * C := mul_nonneg hC0 hC0
  have hdiff : Differentiable ℝ (fun p : Phase × Phase => Q p.1 p.2) := hQ.differentiable one_ne_zero
  have hDnorm : ∀ a b : Phase, ‖sdeD1 Q a b‖ ≤ L := fun a b =>
    sde3_sdeD1_norm_le Q hdiff a b (hL a b)
  have key : ∀ (a b v : Phase), ‖sdeD1 Q a b v‖ ≤ ‖sdeD1 Q a b‖ * ‖v‖ :=
    fun a b v => ContinuousLinearMap.le_opNorm _ _
  refine ⟨((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ((N : ℝ) * ((N : ℝ) * (L * (C * (C * (1 / d ^ 2) + C))))))
      + ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ((N : ℝ) * (L * (C * C))))
      + (N : ℝ) * (B * M + M * B) + M * B, fun ξ => ?_⟩
  have hT1 : ∀ i j k : Fin N, |sdeD1 Q (ξ i) (ξ j) (sdeK χ d g Φ s (ξ i) (ξ k))|
      ≤ L * (C * (C * (1 / d ^ 2) + C)) := by
    intro i j k
    rw [← Real.norm_eq_abs]
    exact (key _ _ _).trans (mul_le_mul (hDnorm _ _) (sds1_sdeK_norm_le hD hs _ _) (norm_nonneg _) hL0)
  have hT2 : ∀ i j : Fin N, |sdeD1 Q (ξ i) (ξ j) (sdeE χ d g Φ s (ξ i))| ≤ L * (C * C) := by
    intro i j
    rw [← Real.norm_eq_abs]
    exact (key _ _ _).trans (mul_le_mul (hDnorm _ _) (sds1_sdeE_norm_le hD hs _) (norm_nonneg _) hL0)
  have S1 := sde3_triple_le (N := N) (fun i j k => sdeD1 Q (ξ i) (ξ j) (sdeK χ d g Φ s (ξ i) (ξ k)))
    hT1 (mul_nonneg hL0 hK1)
  have S2 := sde3_double_le (N := N) (fun i j => sdeD1 Q (ξ i) (ξ j) (sdeE χ d g Φ s (ξ i)))
    hT2 (mul_nonneg hL0 hK2)
  have hTQb : ∀ a b : Phase, |sdeTQ μ W s Q a b| ≤ B * M + M * B := by
    intro a b
    unfold sdeTQ
    refine sde3_abs_integral_le μ (fun w => ?_)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (sds1_abs_mul_le (hWB w a) (hQB w b)) (sds1_abs_mul_le (hQB a w) (hWB w b))
  have P := sde3_abs_pKA_le (sdeTQ μ W s Q) ξ (add_nonneg (mul_nonneg hB0 hM0) (mul_nonneg hM0 hB0)) hTQb
  have hin : ∀ z : Phase, |∫ z', Q z z' * W s z z' ∂μ| ≤ M * B := fun z =>
    sde3_abs_integral_le μ (fun z' => by
      rw [abs_mul]
      exact sds1_abs_mul_le (hQB z z') (hWB z z'))
  have I := sde3_abs_integral_le μ hin
  unfold sdeErr
  have hA : (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
  have b1 := mul_le_mul_of_nonneg_left S1 hA
  have b2 := mul_le_mul_of_nonneg_left S2 hA
  have e1 := abs_le.1 (show |((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      ∑ k ∈ Finset.univ.erase i, sdeD1 Q (ξ i) (ξ j) (sdeK χ d g Φ s (ξ i) (ξ k))| ≤
      ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ((N : ℝ) * ((N : ℝ) * (L * (C * (C * (1 / d ^ 2) + C)))))) by
    rw [abs_mul, abs_of_nonneg hA]
    exact b1)
  have e2 := abs_le.1 (show |((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      sdeD1 Q (ξ i) (ξ j) (sdeE χ d g Φ s (ξ i))| ≤
      ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ((N : ℝ) * (L * (C * C)))) by
    rw [abs_mul, abs_of_nonneg hA]
    exact b2)
  have e3 := abs_le.1 P
  have e4 := abs_le.1 I
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
  · linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]

/-- The square of `sdeErr s Q` is integrable for the product law. -/
lemma sds1_sdeErr_sq_int {N : ℕ} {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : ℝ → Phase → Phase → ℝ} {s : ℝ} {Q : Phase → Phase → ℝ}
    (hc : Continuous (fun ξ : Config N => sdeErr χ d g Φ μ W s Q ξ)) {K : ℝ}
    (hK : ∀ ξ : Config N, |sdeErr χ d g Φ μ W s Q ξ| ≤ K) :
    Integrable (fun ξ : Config N => (sdeErr χ d g Φ μ W s Q ξ) ^ 2)
      (Measure.pi fun _ : Fin N => μ) := by
  refine Integrable.of_bound (hc.pow 2).measurable.aestronglyMeasurable (K ^ 2)
    (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hK ξ) 2

/-- The second moment bound turns into a bound on the lintegral of the squared error. -/
lemma sds1_lintegral_sq_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf : Integrable (fun x => (f x) ^ 2) ν) {X : ℝ}
    (hX : Real.sqrt (∫ x, (f x) ^ 2 ∂ν) ≤ X) :
    (∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂ν) ≤ ENNReal.ofReal (X ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun x => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h0 : 0 ≤ ∫ x, (f x) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  calc ∫ x, (f x) ^ 2 ∂ν = (Real.sqrt (∫ x, (f x) ^ 2 ∂ν)) ^ 2 := (Real.sq_sqrt h0).symm
    _ ≤ X ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hX 2

end RieszChaos.ProofsB
