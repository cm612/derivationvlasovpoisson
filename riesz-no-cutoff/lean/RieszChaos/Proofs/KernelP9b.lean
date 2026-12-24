module

public import RieszChaos.Proofs.KernelP9

/-!
# The kernel of `U(t,s) - 1` (step 1, continued): `kpC_represents`
-/

@[expose] public section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-- The inner time integral `∫ r' in s..r, kpB r r' z w`. -/
noncomputable def kp9I (hK : GlobalKernel μ Kx) (Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (s : ℝ) (z : Phase) (r : ℝ) (w : Phase) : ℝ :=
  ∫ r' in s..r, kpB hK Tx r r' z w

lemma kp9I_cont (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s : ℝ) (z : Phase) :
    Continuous (fun p : ℝ × Phase => kp9I hK Tx s z p.1 p.2) := by
  have hF : Continuous (fun q : (ℝ × Phase) × ℝ => kpB hK Tx q.1.1 q.2 z q.1.2) :=
    (kpB_continuous hK hTc hM).comp (f := fun q : (ℝ × Phase) × ℝ => (q.1.1, q.2, z, q.1.2))
      (by fun_prop)
  exact kp7_cont_var (F := fun y x => kpB hK Tx y.1 x z y.2) hF continuous_const continuous_fst

lemma kp9I_bound (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) {s t : ℝ} {Bk : ℝ} (hBk0 : 0 ≤ Bk)
    (hBk : ∀ r ∈ uIcc s t, ∀ r' ∈ uIcc s t, ∀ z w : Phase, |kpB hK Tx r r' z w| ≤ Bk)
    {r : ℝ} (hr : r ∈ uIcc s t) (z w : Phase) :
    |kp9I hK Tx s z r w| ≤ Bk * |t - s| := by
  have hs : s ∈ uIcc s t := left_mem_uIcc
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := s) (b := r) (C := Bk) (f := fun r' => kpB hK Tx r r' z w)
    (fun x hx => by
      rw [Real.norm_eq_abs]
      exact hBk r hr x (uIoc_subset_uIcc.trans (uIcc_subset_uIcc hs hr) hx) z w)
  rw [Real.norm_eq_abs] at h1
  unfold kp9I
  refine le_trans h1 ?_
  exact mul_le_mul_of_nonneg_left (kp9_abs_sub_uIcc hr hs) hBk0


/-- `B_φ(r) = ∫ r' in s..r, ∫ w, φ w * kpB r r' z w` equals `∫ w, φ w * kp9I s z r w`. -/
lemma kp9_B_eq (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (φ : Lp ℝ 2 μ) {s t r : ℝ}
    (z : Phase) (hr : r ∈ uIcc s t) :
    ∫ r' in s..r, ∫ w, (φ : Phase → ℝ) w * kpB hK Tx r r' z w ∂μ
      = ∫ w, (φ : Phase → ℝ) w * kp9I hK Tx s z r w ∂μ := by
  obtain ⟨Bk, hBk0, hBk⟩ := kp9_kpB_bound hK hTc hM s t
  have hcont : Continuous (fun p : ℝ × Phase => kpB hK Tx r p.1 z p.2) :=
    (kpB_continuous hK hTc hM).comp (f := fun p : ℝ × Phase => (r, p.1, z, p.2)) (by fun_prop)
  have hm : AEStronglyMeasurable
      (fun p : ℝ × Phase => (φ : Phase → ℝ) p.2 * kpB hK Tx r p.1 z p.2)
      ((volume.restrict (uIoc s r)).prod μ) :=
    (Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (uIoc s r)) (ν := μ)) |>.mul
      hcont.aestronglyMeasurable
  have hg0 : Integrable (fun w => |(φ : Phase → ℝ) w| * Bk) μ :=
    ((Lp.memLp φ).integrable one_le_two).abs.mul_const Bk
  have hb : ∀ x ∈ uIoc s r, ∀ w,
      |(φ : Phase → ℝ) w * kpB hK Tx r x z w| ≤ |(φ : Phase → ℝ) w| * Bk := by
    intro x hx w
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (hBk r hr x (uIoc_subset_uIcc.trans (uIcc_subset_uIcc (left_mem_uIcc) hr) hx) z w)
      (abs_nonneg _)
  have hF := kp9_fubini (μ := μ) (a := s) (b := r)
    (F := fun x w => (φ : Phase → ℝ) w * kpB hK Tx r x z w) hm hg0 hb
  beta_reduce at hF
  rw [hF]
  simp only [kp9I, intervalIntegral.integral_const_mul]

/-! ### The Fubini identities and the representation theorem -/

lemma kp9_int_mul_left {X : Phase → ℝ} (hX : Continuous X) {C : ℝ} (hC : ∀ w, |X w| ≤ C)
    (φ : Lp ℝ 2 μ) : Integrable (fun w => (φ : Phase → ℝ) w * X w) μ := by
  refine Integrable.mono' (((Lp.memLp φ).integrable one_le_two).norm.mul_const C)
    ((Lp.aestronglyMeasurable φ).mul hX.aestronglyMeasurable) (ae_of_all _ fun w => ?_)
  rw [norm_mul, Real.norm_eq_abs (X w)]
  exact mul_le_mul_of_nonneg_left (hC w) (norm_nonneg _)

/-- The pairing of `φ` with `r ↦ ∫ r' in s..r, kpB r r' z ·` is integrable in `r`
on `uIcc s t`, by Fubini. -/
lemma kp9_G_int (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s t : ℝ) (z : Phase)
    (φ : Lp ℝ 2 μ) :
    IntervalIntegrable (fun r => ∫ w, (φ : Phase → ℝ) w * kp9I hK Tx s z r w ∂μ) volume s t := by
  obtain ⟨Bk, hBk0, hBk⟩ := kp9_kpB_bound hK hTc hM s t
  have hcont := kp9I_cont hK hTc hM s z
  have hm : AEStronglyMeasurable
      (fun p : ℝ × Phase => (φ : Phase → ℝ) p.2 * kp9I hK Tx s z p.1 p.2)
      ((volume.restrict (uIoc s t)).prod μ) :=
    (Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (uIoc s t)) (ν := μ)) |>.mul
      hcont.aestronglyMeasurable
  have hg0 : Integrable (fun w => |(φ : Phase → ℝ) w| * (Bk * |t - s|)) μ :=
    ((Lp.memLp φ).integrable one_le_two).abs.mul_const _
  have hb : ∀ x ∈ uIoc s t, ∀ w,
      |(φ : Phase → ℝ) w * kp9I hK Tx s z x w| ≤ |(φ : Phase → ℝ) w| * (Bk * |t - s|) := by
    intro x hx w
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (kp9I_bound hK hTc hM hBk0 hBk (uIoc_subset_uIcc hx) z w) (abs_nonneg _)
  have hi := kp9_integrable_uIoc (F := fun r w => (φ : Phase → ℝ) w * kp9I hK Tx s z r w)
    hm hg0 hb
  exact intervalIntegrable_iff.2 hi.integral_prod_left

lemma kp9_A_eq (hK : GlobalKernel μ Kx) (z : Phase) (φ : Lp ℝ 2 μ) (s t : ℝ) :
    ∫ r in s..t, inner ℝ (kpSec hK r z) φ
      = ∫ w, (φ : Phase → ℝ) w * (∫ r in s..t, Kx r z w) ∂μ := by
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  have e1 : ∫ r in s..t, inner ℝ (kpSec hK r z) φ
      = ∫ r in s..t, ∫ w, Kx r z w * (φ : Phase → ℝ) w ∂μ :=
    intervalIntegral.integral_congr (fun r _ => kp_inner_sec hK r z φ)
  have hcont : Continuous (fun p : ℝ × Phase => Kx p.1 z p.2) :=
    hK.cont.comp (f := fun p : ℝ × Phase => (p.1, z, p.2)) (by fun_prop)
  have hm : AEStronglyMeasurable (fun p : ℝ × Phase => Kx p.1 z p.2 * (φ : Phase → ℝ) p.2)
      ((volume.restrict (uIoc s t)).prod μ) :=
    hcont.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (uIoc s t)) (ν := μ)))
  have hg0 : Integrable (fun w => CK * |(φ : Phase → ℝ) w|) μ :=
    ((Lp.memLp φ).integrable one_le_two).abs.const_mul CK
  have hb : ∀ x ∈ uIoc s t, ∀ w, |Kx x z w * (φ : Phase → ℝ) w| ≤ CK * |(φ : Phase → ℝ) w| := by
    intro x _ w
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hCK x z w) (abs_nonneg _)
  have hF := kp9_fubini (μ := μ) (F := fun x w => Kx x z w * (φ : Phase → ℝ) w) hm hg0 hb
  beta_reduce at hF
  rw [e1, hF]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with w
  rw [intervalIntegral.integral_mul_const, mul_comm]

lemma kp9_G_eq (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s t : ℝ) (z : Phase)
    (φ : Lp ℝ 2 μ) :
    ∫ r in s..t, ∫ w, (φ : Phase → ℝ) w * kp9I hK Tx s z r w ∂μ
      = ∫ w, (φ : Phase → ℝ) w * (∫ r in s..t, kp9I hK Tx s z r w) ∂μ := by
  obtain ⟨Bk, hBk0, hBk⟩ := kp9_kpB_bound hK hTc hM s t
  have hcont := kp9I_cont hK hTc hM s z
  have hm : AEStronglyMeasurable
      (fun p : ℝ × Phase => (φ : Phase → ℝ) p.2 * kp9I hK Tx s z p.1 p.2)
      ((volume.restrict (uIoc s t)).prod μ) :=
    (Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (uIoc s t)) (ν := μ)) |>.mul
      hcont.aestronglyMeasurable
  have hg0 : Integrable (fun w => |(φ : Phase → ℝ) w| * (Bk * |t - s|)) μ :=
    ((Lp.memLp φ).integrable one_le_two).abs.mul_const _
  have hb : ∀ x ∈ uIoc s t, ∀ w,
      |(φ : Phase → ℝ) w * kp9I hK Tx s z x w| ≤ |(φ : Phase → ℝ) w| * (Bk * |t - s|) := by
    intro x hx w
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (kp9I_bound hK hTc hM hBk0 hBk (uIoc_subset_uIcc hx) z w) (abs_nonneg _)
  have hF := kp9_fubini (μ := μ)
    (F := fun r w => (φ : Phase → ℝ) w * kp9I hK Tx s z r w) hm hg0 hb
  beta_reduce at hF
  rw [hF]
  simp only [intervalIntegral.integral_const_mul]

lemma kp9_int_X1 (hK : GlobalKernel μ Kx) (z : Phase) (φ : Lp ℝ 2 μ) (s t : ℝ) :
    Integrable (fun w => (φ : Phase → ℝ) w * (∫ r in s..t, Kx r z w)) μ := by
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  have hc : Continuous (fun w => ∫ r in s..t, Kx r z w) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun w r => Kx r z w)
      (hK.cont.comp (f := fun p : Phase × ℝ => (p.2, z, p.1)) (by fun_prop)) s t
  refine kp9_int_mul_left hc (C := CK * |t - s|) (fun w => ?_) φ
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun r _ => by rw [Real.norm_eq_abs]; exact hCK r z w)

lemma kp9_int_X2 (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (z : Phase) (φ : Lp ℝ 2 μ) (s t : ℝ) :
    Integrable (fun w => (φ : Phase → ℝ) w * (∫ r in s..t, kp9I hK Tx s z r w)) μ := by
  obtain ⟨Bk, hBk0, hBk⟩ := kp9_kpB_bound hK hTc hM s t
  have hc : Continuous (fun w => ∫ r in s..t, kp9I hK Tx s z r w) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun w r => kp9I hK Tx s z r w)
      ((kp9I_cont hK hTc hM s z).comp (continuous_snd.prodMk continuous_fst)) s t
  refine kp9_int_mul_left hc (C := (Bk * |t - s|) * |t - s|) (fun w => ?_) φ
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun r hr => by
      rw [Real.norm_eq_abs]
      exact kp9I_bound hK hTc hM hBk0 hBk (uIoc_subset_uIcc hr) z w)

/-- **Step 1.** The kernel `kpC` represents `U(t,s) - 1`. -/
theorem kpC_represents (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r)) (t s : ℝ) :
    RepresentsIntegralOperator (kpC hK Tx t s) (pr_U Tx t s - 1) := by
  intro φ
  have hgc : Continuous (fun r => pr_U Tx r s φ) :=
    ((kp_pr_U_cont hTc hM).comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have hA : ∀ᵐ z ∂μ, ((∫ r in s..t, Tx r (pr_U Tx r s φ) : Lp ℝ 2 μ) : Phase → ℝ) z
      = ∫ r in s..t, inner ℝ (kpSec hK r z) (pr_U Tx r s φ) :=
    kp9_pointwise_interval hK hTc hR hgc s t
  have hB : (pr_U Tx t s - 1) φ = -(∫ r in s..t, Tx r (pr_U Tx r s φ)) := by
    rw [kp9_sub_apply, kp9_one_apply, kp9_integral_eq hTc hM t s φ]
    abel
  have hC : ∀ᵐ z ∂μ, (((pr_U Tx t s - 1) φ : Lp ℝ 2 μ) : Phase → ℝ) z
      = -(∫ r in s..t, inner ℝ (kpSec hK r z) (pr_U Tx r s φ)) := by
    filter_upwards [Lp.coeFn_neg (∫ r in s..t, Tx r (pr_U Tx r s φ)), hA] with z h1 h2
    rw [hB, h1, Pi.neg_apply, h2]
  filter_upwards [hC] with z hz
  rw [hz]
  have hsec : ∀ r ∈ uIcc s t, inner ℝ (kpSec hK r z) (pr_U Tx r s φ)
      = inner ℝ (kpSec hK r z) φ - ∫ w, (φ : Phase → ℝ) w * kp9I hK Tx s z r w ∂μ := by
    intro r hr
    rw [kp9_sec_pair hK hTc hM hR r s z φ, kp9_B_eq hK hTc hM φ z hr, kp_inner_sec hK r z φ]
  have hAint : IntervalIntegrable (fun r => inner ℝ (kpSec hK r z) φ) volume s t :=
    (((kp_sec_cont hK).comp (continuous_id.prodMk continuous_const)).inner
      continuous_const).intervalIntegrable s t
  rw [intervalIntegral.integral_congr hsec,
    intervalIntegral.integral_sub hAint (kp9_G_int hK hTc hM s t z φ), kp9_A_eq hK z φ s t,
    kp9_G_eq hK hTc hM s t z φ]
  have hpt : ∀ y, kpC hK Tx t s z y * (φ : Phase → ℝ) y
      = -((φ : Phase → ℝ) y * (∫ r in s..t, Kx r z y))
        + (φ : Phase → ℝ) y * (∫ r in s..t, kp9I hK Tx s z r y) := by
    intro y
    simp only [kpC, kp9I]
    ring
  have hI1 : Integrable (fun w => -((φ : Phase → ℝ) w * ∫ r in s..t, Kx r z w)) μ :=
    (kp9_int_X1 hK z φ s t).neg
  rw [MeasureTheory.integral_congr_ae (ae_of_all _ hpt),
    MeasureTheory.integral_add hI1 (kp9_int_X2 hK hTc hM z φ s t),
    MeasureTheory.integral_neg]
  ring

end RieszChaos.Proofs

end
