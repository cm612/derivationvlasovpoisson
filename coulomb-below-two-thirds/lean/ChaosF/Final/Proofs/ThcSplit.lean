module

public import ChaosF.Final.Proofs.ThcA
public import ChaosF.Final.Proofs.ThbR

/-! # Thermal part, item (3): splitting of the score sum.

For `ThermalData gamma` the score is `score f = A^b + gamma v` (`thc_A`), so the score sum splits as
`scoreSumS (score f) = scoreSumS (thc_A gamma f) + gamma * scoreSumS (fun _ z => z.2)`, and the second sum is the
`q sum_{i<j}` of the doubly centred kernel of `thb_vK = <v - v', K_eps(x - x')>`.  The splitting is linear: the centring is
linear in the kernel, the kernels are continuous, the first one bounded and the second one dominated by the speed. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos

/-- A measurable function dominated by an affine function of the speed is integrable. -/
lemma thc_int_of_speed {μ : Measure Phase} [IsFiniteMeasure μ] (hv : Integrable (fun z : Phase => ‖z.2‖) μ)
    {g : Phase → ℝ} (hg : Measurable g) (B₁ B₂ : ℝ) (hb : ∀ z, ‖g z‖ ≤ B₁ + B₂ * ‖z.2‖) : Integrable g μ :=
  Integrable.mono' ((integrable_const B₁).add (hv.const_mul B₂)) hg.aestronglyMeasurable
    (Filter.Eventually.of_forall hb)

/-- A continuous function bounded on the phase space is integrable for a finite measure. -/
lemma thc_int_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ}
    (hg : Measurable g) {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B) : Integrable g μ :=
  (integrable_const B).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)

/-- The kernel `<v - v', K_eps(x - x')>` is continuous. -/
lemma thc_vK_cont {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun p : Phase × Phase => thb_vK ζ ε p.1 p.2) := by
  unfold thb_vK
  refine Continuous.inner ?_ ?_
  · fun_prop
  · exact (thb_coreForce_continuous hζ hε).comp (by fun_prop)

/-- The kernel `<v - v', K_eps(x - x')>` is bounded by the speeds. -/
lemma thc_vK_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (z z' : Phase) :
    ‖thb_vK ζ ε z z'‖ ≤ (2 * (ε⁻¹ * ε⁻¹)) * ‖z.2‖ + (2 * (ε⁻¹ * ε⁻¹)) * ‖z'.2‖ := by
  unfold thb_vK
  have hK : ‖coreForce ζ ε (z.1 - z'.1)‖ ≤ 2 * (ε⁻¹ * ε⁻¹) := thb_coreForce_le hζ hε _
  have h1 := norm_inner_le_norm (𝕜 := ℝ) (z.2 - z'.2) (coreForce ζ ε (z.1 - z'.1))
  have h2 := norm_sub_le z.2 z'.2
  have hM : 0 ≤ 2 * (ε⁻¹ * ε⁻¹) := by positivity
  calc ‖inner ℝ (z.2 - z'.2) (coreForce ζ ε (z.1 - z'.1))‖
      ≤ ‖z.2 - z'.2‖ * ‖coreForce ζ ε (z.1 - z'.1)‖ := h1
    _ ≤ (‖z.2‖ + ‖z'.2‖) * (2 * (ε⁻¹ * ε⁻¹)) := mul_le_mul h2 hK (norm_nonneg _) (by positivity)
    _ = (2 * (ε⁻¹ * ε⁻¹)) * ‖z.2‖ + (2 * (ε⁻¹ * ε⁻¹)) * ‖z'.2‖ := by ring

/-- The thermal kernel `<A(z) - A(z'), K_eps(x - x')>` is continuous and bounded. -/
lemma thc_pairA_cont {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Continuous (fun p : Phase × Phase => pairS (thc_A γ f) (coreForce ζ ε) t p.1 p.2) := by
  have hA := (thc_vel hf).continuous_slice ht
  unfold pairS
  exact Continuous.inner ((hA.comp continuous_fst).sub (hA.comp continuous_snd))
    ((thb_coreForce_continuous hζ hε).comp (by fun_prop))

lemma thc_pairA_bound {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z z' : Phase) :
    ‖pairS (thc_A γ f) (coreForce ζ ε) t z z'‖ ≤ (2 * C) * (2 * (ε⁻¹ * ε⁻¹)) := by
  unfold pairS
  have hA := thc_vel hf
  have hK : ‖coreForce ζ ε (z.1 - z'.1)‖ ≤ 2 * (ε⁻¹ * ε⁻¹) := thb_coreForce_le hζ hε _
  have h1 := norm_inner_le_norm (𝕜 := ℝ) (thc_A γ f t z - thc_A γ f t z') (coreForce ζ ε (z.1 - z'.1))
  have h2 : ‖thc_A γ f t z - thc_A γ f t z'‖ ≤ C + C := (norm_sub_le _ _).trans (add_le_add (hA.norm_le ht z) (hA.norm_le ht z'))
  calc ‖inner ℝ (thc_A γ f t z - thc_A γ f t z') (coreForce ζ ε (z.1 - z'.1))‖
      ≤ ‖thc_A γ f t z - thc_A γ f t z'‖ * ‖coreForce ζ ε (z.1 - z'.1)‖ := h1
    _ ≤ (C + C) * (2 * (ε⁻¹ * ε⁻¹)) := mul_le_mul h2 hK (norm_nonneg _) (by linarith [hf.C_pos])
    _ = (2 * C) * (2 * (ε⁻¹ * ε⁻¹)) := by ring

/-- Integrability of a bounded continuous kernel: the product and the two families of slices. -/
lemma thc_kernel_int {μ : Measure Phase} [IsFiniteMeasure μ] (U : Phase → Phase → ℝ)
    (hUc : Continuous (fun p : Phase × Phase => U p.1 p.2)) {B : ℝ} (hUb : ∀ z z', ‖U z z'‖ ≤ B) :
    Integrable (fun p : Phase × Phase => U p.1 p.2) (μ.prod μ) ∧ (∀ z, Integrable (U z) μ) ∧
      (∀ z', Integrable (fun a => U a z') μ) := by
  refine ⟨thc_int_of_bdd hUc.measurable (fun p => hUb p.1 p.2), fun z => ?_, fun z' => ?_⟩
  · exact thc_int_of_bdd (g := U z) (hUc.comp (continuous_const.prodMk continuous_id)).measurable
      (fun a => hUb z a)
  · exact thc_int_of_bdd (g := fun a => U a z') (hUc.comp (continuous_id.prodMk continuous_const)).measurable
      (fun a => hUb a z')

/-- Integrability of a continuous kernel dominated by the speeds: the slices. -/
lemma thc_kernel_int_speed {μ : Measure Phase} [IsFiniteMeasure μ] (hv : Integrable (fun z : Phase => ‖z.2‖) μ)
    (V : Phase → Phase → ℝ) (hVc : Continuous (fun p : Phase × Phase => V p.1 p.2)) {M : ℝ}
    (hVb : ∀ z z', ‖V z z'‖ ≤ M * ‖z.2‖ + M * ‖z'.2‖) :
    (∀ z, Integrable (V z) μ) ∧ (∀ z', Integrable (fun a => V a z') μ) := by
  refine ⟨fun z => ?_, fun z' => ?_⟩
  · exact thc_int_of_speed hv (g := V z) (hVc.comp (continuous_const.prodMk continuous_id)).measurable
      (M * ‖z.2‖) M (fun a => by have := hVb z a; linarith)
  · exact thc_int_of_speed hv (g := fun a => V a z') (hVc.comp (continuous_id.prodMk continuous_const)).measurable
      (M * ‖z'.2‖) M (fun a => by have := hVb a z'; linarith)

/-- Linearity of the double centring of a kernel `U + gamma V` (integrability of the slices and of the kernels). -/
lemma thc_centre_add {μ : Measure Phase} [IsProbabilityMeasure μ] (γ : ℝ) (U V : Phase → Phase → ℝ)
    (hU : Integrable (fun p : Phase × Phase => U p.1 p.2) (μ.prod μ))
    (hV : Integrable (fun p : Phase × Phase => V p.1 p.2) (μ.prod μ))
    (hUs : ∀ z, Integrable (U z) μ) (hUr : ∀ z', Integrable (fun a => U a z') μ)
    (hVs : ∀ z, Integrable (V z) μ) (hVr : ∀ z', Integrable (fun a => V a z') μ) (z z' : Phase) :
    centreKernel μ (fun a b => U a b + γ * V a b) z z' = centreKernel μ U z z' + γ * centreKernel μ V z z' := by
  unfold centreKernel
  dsimp only
  have h1 : (∫ a, (U z a + γ * V z a) ∂μ) = (∫ a, U z a ∂μ) + γ * ∫ a, V z a ∂μ := by
    rw [integral_add (hUs z) ((hVs z).const_mul γ), integral_const_mul]
  have h2 : (∫ a, (U a z' + γ * V a z') ∂μ) = (∫ a, U a z' ∂μ) + γ * ∫ a, V a z' ∂μ := by
    rw [integral_add (hUr z') ((hVr z').const_mul γ), integral_const_mul]
  have hin : ∀ a, (∫ b, (U a b + γ * V a b) ∂μ) = (∫ b, U a b ∂μ) + γ * ∫ b, V a b ∂μ := by
    intro a
    rw [integral_add (hUs a) ((hVs a).const_mul γ), integral_const_mul]
  have h3 : (∫ a, ∫ b, (U a b + γ * V a b) ∂μ ∂μ) = (∫ a, ∫ b, U a b ∂μ ∂μ) + γ * ∫ a, ∫ b, V a b ∂μ ∂μ := by
    rw [show (fun a => ∫ b, (U a b + γ * V a b) ∂μ) = fun a => (∫ b, U a b ∂μ) + γ * ∫ b, V a b ∂μ from funext hin]
    rw [integral_add hU.integral_prod_left (hV.integral_prod_left.const_mul γ), integral_const_mul]
  rw [h1, h2, h3]
  ring

/-- The thermal pair kernel splits: `pairS (score f) = pairS (thc_A) + gamma <v - v', K(x - x')>`. -/
lemma thc_pair_split (γ : ℝ) (f : ℝ → Phase → ℝ) (K : Pos → Pos) (t : ℝ) (z z' : Phase) :
    pairS (score f) K t z z' = pairS (thc_A γ f) K t z z' + γ * inner ℝ (z.2 - z'.2) (K (z.1 - z'.1)) := by
  unfold pairS
  have h : score f t z - score f t z' = (thc_A γ f t z - thc_A γ f t z') + γ • (z.2 - z'.2) := by
    rw [thc_A_eq_sub, thc_A_eq_sub]
    simp only [smul_sub]
    abel
  rw [h, inner_add_left, real_inner_smul_left]

set_option maxHeartbeats 800000 in
/-- Item (3): the score sum of a thermal datum splits into the `A^b` sum and `gamma` times the velocity sum. -/
theorem thc_split {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ paddedWindow T pad) {N : ℕ} (Z : Config N) :
    scoreSumS (score f) f (coreForce ζ ε) t Z =
      scoreSumS (thc_A γ f) f (coreForce ζ ε) t Z + γ * scoreSumS (fun _ z => z.2) f (coreForce ζ ε) t Z := by
  have := thb_markLaw_prob hf.toDensData ht
  have hUc := thc_pairA_cont hf hζ hε ht
  have hVc := thc_vK_cont hζ hε
  obtain ⟨hU, hUs, hUr⟩ := thc_kernel_int (μ := markLaw f t) (pairS (thc_A γ f) (coreForce ζ ε) t) hUc
    (B := (2 * C) * (2 * (ε⁻¹ * ε⁻¹))) (fun z z' => thc_pairA_bound hf hζ hε ht z z')
  obtain ⟨hVs, hVr⟩ := thc_kernel_int_speed (thb_vel_integrable hf.toDensData ht) (thb_vK ζ ε) hVc
    (M := 2 * (ε⁻¹ * ε⁻¹)) (fun z z' => thc_vK_bound hζ hε z z')
  have hV : Integrable (fun p : Phase × Phase => thb_vK ζ ε p.1 p.2) ((markLaw f t).prod (markLaw f t)) :=
    thb_vK_integrable hf.toDensData hζ hε ht
  have hcen : ∀ z z', centredS (score f) f (coreForce ζ ε) t z z' =
      centreKernel (markLaw f t) (pairS (thc_A γ f) (coreForce ζ ε) t) z z' +
        γ * centreKernel (markLaw f t) (thb_vK ζ ε) z z' := by
    intro z z'
    have hp : pairS (score f) (coreForce ζ ε) t =
        fun a b => pairS (thc_A γ f) (coreForce ζ ε) t a b + γ * thb_vK ζ ε a b := by
      funext a b
      exact thc_pair_split γ f (coreForce ζ ε) t a b
    show centreKernel (markLaw f t) (pairS (score f) (coreForce ζ ε) t) z z' = _
    rw [hp]
    exact thc_centre_add γ _ _ hU hV hUs hUr hVs hVr z z'
  have hsum : pairSum Finset.univ (centredS (score f) f (coreForce ζ ε) t) Z =
      pairSum Finset.univ (centreKernel (markLaw f t) (pairS (thc_A γ f) (coreForce ζ ε) t)) Z +
        γ * pairSum Finset.univ (centreKernel (markLaw f t) (thb_vK ζ ε)) Z := by
    unfold pairSum
    simp only [hcen, Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold scoreSumS
  rw [hsum]
  show charge N * _ = charge N * pairSum Finset.univ (centreKernel (markLaw f t) (pairS (thc_A γ f) (coreForce ζ ε) t)) Z +
    γ * (charge N * pairSum Finset.univ (centreKernel (markLaw f t) (thb_vK ζ ε)) Z)
  ring

end ChaosF
