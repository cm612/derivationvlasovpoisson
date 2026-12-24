module

public import RieszChaos.Proofs.BeStaticData

/-!
# Pair estimates for the static error (FILE 3)

`L²` bound for the long-range pair kernel `⟪g, K^b - 2E⟫` and `L¹` bound for the short-range pair
kernel `⟪g, K^s⟫`, both from the standing data `BsData`.
-/

@[expose] public section

open MeasureTheory Finset

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X]

/-- Square of a finite sum of square-integrable functions is integrable. -/
theorem bs_sum_sq_integrable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (f : ι → Ω → ℝ) (hmeas : ∀ i, AEStronglyMeasurable (f i) P)
    (hf : ∀ i, Integrable (fun ω => f i ω ^ 2) P) :
    Integrable (fun ω => (∑ i, f i ω) ^ 2) P := by
  have hI : Integrable (fun ω => ∑ i, f i ω ^ 2) P := integrable_finsetSum _ fun i _ => hf i
  have hb : Integrable (fun ω => ((Fintype.card ι : ℕ) : ℝ) * ∑ i, f i ω ^ 2) P := hI.const_mul _
  refine Integrable.mono' hb ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · have hs : AEStronglyMeasurable (∑ i, f i) P :=
      Finset.aestronglyMeasurable_sum _ fun i _ => hmeas i
    refine (hs.pow 2).congr (Filter.Eventually.of_forall fun ω => ?_)
    simp [Finset.sum_apply]
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset ι)) (fun _ => (1 : ℝ))
      (fun i => f i ω)
    simpa using this

variable {μ : Measure X} [IsProbabilityMeasure μ] {δ : ℝ}

/-- Pointwise bound of the long-range pair kernel `⟪g, K^b - 2E⟫` by `2 Cg² (|K^b|² + 4 Ce²)`. -/
theorem bsMB_sq_le (S : BsData μ δ) (x y : X) :
    (inner ℝ (S.g x y) (S.Kf x y - S.Ks x y - (2 : ℝ) • S.E x)) ^ 2
      ≤ 2 * S.Cg ^ 2 * (‖S.Kf x y - S.Ks x y‖ ^ 2 + 4 * S.Ce ^ 2) := by
  set v := S.Kf x y - S.Ks x y - (2 : ℝ) • S.E x with hv
  have h1 : |inner ℝ (S.g x y) v| ≤ S.Cg * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (S.hgB x y) (norm_nonneg _))
  have hvn : ‖v‖ ≤ ‖S.Kf x y - S.Ks x y‖ + 2 * ‖S.E x‖ := by
    rw [hv]
    calc ‖S.Kf x y - S.Ks x y - (2 : ℝ) • S.E x‖
        ≤ ‖S.Kf x y - S.Ks x y‖ + ‖(2 : ℝ) • S.E x‖ := norm_sub_le _ _
      _ = ‖S.Kf x y - S.Ks x y‖ + 2 * ‖S.E x‖ := by
          rw [norm_smul]; norm_num
  have hE : ‖S.E x‖ ≤ S.Ce := S.hEB x
  have hK := norm_nonneg (S.Kf x y - S.Ks x y)
  have hEn := norm_nonneg (S.E x)
  have hsq : ‖v‖ ^ 2 ≤ 2 * ‖S.Kf x y - S.Ks x y‖ ^ 2 + 8 * S.Ce ^ 2 := by
    have h2 : ‖v‖ ^ 2 ≤ (‖S.Kf x y - S.Ks x y‖ + 2 * ‖S.E x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hvn 2
    nlinarith [sq_nonneg (‖S.Kf x y - S.Ks x y‖ - 2 * ‖S.E x‖), mul_le_mul hE hE hEn (le_trans hEn hE)]
  have hsq2 : (inner ℝ (S.g x y) v) ^ 2 ≤ (S.Cg * ‖v‖) ^ 2 := by
    have := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
    nlinarith [sq_abs (inner ℝ (S.g x y) v), abs_nonneg (inner ℝ (S.g x y) v)]
  calc (inner ℝ (S.g x y) v) ^ 2 ≤ (S.Cg * ‖v‖) ^ 2 := hsq2
    _ = S.Cg ^ 2 * ‖v‖ ^ 2 := by ring
    _ ≤ S.Cg ^ 2 * (2 * ‖S.Kf x y - S.Ks x y‖ ^ 2 + 8 * S.Ce ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = 2 * S.Cg ^ 2 * (‖S.Kf x y - S.Ks x y‖ ^ 2 + 4 * S.Ce ^ 2) := by ring


/-- Nonnegative `F` on the product with `∫ F(x,·) ≤ c` for all `x` has `∫ F ≤ c`. -/
theorem bs_prod_integral_le {F : X × X → ℝ} (hF : Integrable F (μ.prod μ))
    (hF0 : ∀ q, 0 ≤ F q) {c : ℝ} (hc : ∀ x, ∫ z, F (x, z) ∂μ ≤ c) :
    ∫ q, F q ∂(μ.prod μ) ≤ c := by
  rw [integral_prod _ hF]
  calc ∫ x, ∫ z, F (x, z) ∂μ ∂μ ≤ ∫ _x, c ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => integral_nonneg fun z => hF0 _)
          (integrable_const c) (Filter.Eventually.of_forall hc)
    _ = c := by simp

/-- Measurability of the real inner product of two measurable `Pos`-valued maps. -/
theorem bs_measurable_inner {Y : Type*} [MeasurableSpace Y] {f h : Y → Pos} (hf : Measurable f)
    (hh : Measurable h) : Measurable (fun y => inner ℝ (f y) (h y)) :=
  (continuous_inner.measurable).comp (hf.prodMk hh)

/-- Measurability of the long-range pair kernel. -/
theorem bsMB_measurable (S : BsData μ δ) :
    Measurable (fun p : X × X => inner ℝ (S.g p.1 p.2)
      (S.Kf p.1 p.2 - S.Ks p.1 p.2 - (2 : ℝ) • S.E p.1)) := by
  have hE : Measurable (fun p : X × X => S.E p.1) := S.hmeas_E.comp measurable_fst
  exact bs_measurable_inner S.hmeas_g ((S.hmeas_Kf.sub S.hmeas_Ks).sub (hE.const_smul (2 : ℝ)))

/-- Integrated `L²` bound for the long-range pair kernel:
`∫∫ ⟪g, K^b - 2E⟫² ≤ 2 Cg² (B/δ + 4 Ce²)`. -/
theorem bsMB_L2 (S : BsData μ δ) :
    ∫ q, (inner ℝ (S.g q.1 q.2) (S.Kf q.1 q.2 - S.Ks q.1 q.2 - (2 : ℝ) • S.E q.1)) ^ 2
        ∂(μ.prod μ)
      ≤ 2 * S.Cg ^ 2 * (S.B / δ + 4 * S.Ce ^ 2) := by
  have hup : Integrable (fun q : X × X => 2 * S.Cg ^ 2 * (‖S.Kf q.1 q.2 - S.Ks q.1 q.2‖ ^ 2
      + 4 * S.Ce ^ 2)) (μ.prod μ) :=
    (S.hKb_prod.add (integrable_const _)).const_mul _
  have hmono : ∫ q, (inner ℝ (S.g q.1 q.2) (S.Kf q.1 q.2 - S.Ks q.1 q.2 - (2 : ℝ) • S.E q.1)) ^ 2
        ∂(μ.prod μ)
      ≤ ∫ q, 2 * S.Cg ^ 2 * (‖S.Kf q.1 q.2 - S.Ks q.1 q.2‖ ^ 2 + 4 * S.Ce ^ 2) ∂(μ.prod μ) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun q => sq_nonneg _) hup
      (Filter.Eventually.of_forall fun q => bsMB_sq_le S q.1 q.2)
  have hkb : ∫ q, ‖S.Kf q.1 q.2 - S.Ks q.1 q.2‖ ^ 2 ∂(μ.prod μ) ≤ S.B / δ :=
    bs_prod_integral_le S.hKb_prod (fun q => sq_nonneg _)
      (fun x => S.hrow_b x)
  have heq : ∫ q, 2 * S.Cg ^ 2 * (‖S.Kf q.1 q.2 - S.Ks q.1 q.2‖ ^ 2 + 4 * S.Ce ^ 2) ∂(μ.prod μ)
      = 2 * S.Cg ^ 2 * (∫ q, ‖S.Kf q.1 q.2 - S.Ks q.1 q.2‖ ^ 2 ∂(μ.prod μ) + 4 * S.Ce ^ 2) := by
    rw [integral_const_mul, integral_add S.hKb_prod (integrable_const _), integral_const]
    simp
  have hnn : 0 ≤ S.Cg := S.hCg0
  calc _ ≤ _ := hmono
    _ = _ := heq
    _ ≤ 2 * S.Cg ^ 2 * (S.B / δ + 4 * S.Ce ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith

/-- The crude `L¹` bound of the short-range pair kernel `⟪g, K^s⟫`:
`∫ |⟪g, K^s⟫| ≤ Cg A δ`. -/
theorem bsMS_abs_le (S : BsData μ δ) :
    ∫ q, |inner ℝ (S.g q.1 q.2) (S.Ks q.1 q.2)| ∂(μ.prod μ) ≤ S.Cg * (S.A * δ) := by
  have hup : Integrable (fun q : X × X => S.Cg * ‖S.Ks q.1 q.2‖) (μ.prod μ) :=
    S.hKs_prod.norm.const_mul _
  have h1 : ∫ q, |inner ℝ (S.g q.1 q.2) (S.Ks q.1 q.2)| ∂(μ.prod μ)
      ≤ ∫ q, S.Cg * ‖S.Ks q.1 q.2‖ ∂(μ.prod μ) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun q => abs_nonneg _) hup
      (Filter.Eventually.of_forall fun q =>
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (S.hgB _ _) (norm_nonneg _)))
  have h2 : ∫ q, ‖S.Ks q.1 q.2‖ ∂(μ.prod μ) ≤ S.A * δ :=
    bs_prod_integral_le S.hKs_prod.norm (fun q => norm_nonneg _) (fun x => S.hrow_s x)
  rw [integral_const_mul] at h1
  calc _ ≤ _ := h1
    _ ≤ S.Cg * (S.A * δ) := mul_le_mul_of_nonneg_left h2 S.hCg0


/-- `L¹` bound of a centred pair sum from the FILE 1 second-moment bound:
`E|∑_{i≠j}(m - M)| ≤ √(4 N³ ∫∫ m²)`. -/
theorem bs_pair_centred_L1 {N : ℕ} {m : X → X → ℝ}
    (hm : Measurable (fun p : X × X => m p.1 p.2))
    (hm2 : Integrable (fun p : X × X => m p.1 p.2 ^ 2) (μ.prod μ)) :
    ∫ ω, |∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then m (ω i) (ω j) - ∫ x, ∫ y, m x y ∂μ ∂μ else 0|
      ∂(Measure.pi fun _ : Fin N => μ)
      ≤ Real.sqrt (4 * (N : ℝ) ^ 3 * ∫ q, m q.1 q.2 ^ 2 ∂(μ.prod μ)) := by
  set M := ∫ x, ∫ y, m x y ∂μ ∂μ with hM
  have hm1 : Integrable (fun q : X × X => m q.1 q.2) (μ.prod μ) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hm2) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    show ‖m q.1 q.2‖ ≤ 1 + m q.1 q.2 ^ 2
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|m q.1 q.2| - 1), sq_abs (m q.1 q.2), abs_nonneg (m q.1 q.2)]
  have hGm : Integrable (fun q : X × X => (m q.1 q.2 - M) ^ 2) (μ.prod μ) := by
    refine Integrable.mono' ((hm2.const_mul 2).add (integrable_const (2 * M ^ 2)))
      ((hm.sub measurable_const).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    show ‖(m q.1 q.2 - M) ^ 2‖ ≤ 2 * m q.1 q.2 ^ 2 + 2 * M ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (m q.1 q.2 + M)]
  have hG1 : Integrable (fun q : X × X => m q.1 q.2 - M) (μ.prod μ) :=
    hm1.sub (integrable_const M)
  -- the summands indexed by ordered pairs
  set f : Fin N × Fin N → (Fin N → X) → ℝ :=
    fun p ω => if p.1 ≠ p.2 then m (ω p.1) (ω p.2) - M else 0 with hf
  have hfm : ∀ p, Measurable (f p) := by
    intro p
    by_cases hpq : p.1 ≠ p.2
    · have hpair : Measurable (fun ω : Fin N → X => (ω p.1, ω p.2)) :=
        (measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)
      have : f p = fun ω => m (ω p.1) (ω p.2) - M := by
        funext ω; simp [hf, hpq]
      rw [this]
      exact (hm.comp hpair).sub measurable_const
    · have : f p = fun _ => 0 := by
        funext ω; simp [hf, hpq]
      rw [this]
      exact measurable_const
  have hfI : ∀ p, Integrable (fun ω => f p ω) (Measure.pi fun _ : Fin N => μ) := by
    intro p
    by_cases hpq : p.1 ≠ p.2
    · have := be_integrable_pair (μ := μ) hpq (G := fun q : X × X => m q.1 q.2 - M) (hm.sub measurable_const) hG1
      refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp [hf, hpq]
    · have : f p = fun _ => 0 := by
        funext ω; simp [hf, hpq]
      rw [this]; exact integrable_const _
  have hfI2 : ∀ p, Integrable (fun ω => f p ω ^ 2) (Measure.pi fun _ : Fin N => μ) := by
    intro p
    by_cases hpq : p.1 ≠ p.2
    · have := be_integrable_pair (μ := μ) hpq (G := fun q : X × X => (m q.1 q.2 - M) ^ 2)
        ((hm.sub measurable_const).pow_const 2) hGm
      refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp [hf, hpq]
    · have : (fun ω => f p ω ^ 2) = fun _ => 0 := by
        funext ω; simp [hf, hpq]
      rw [this]; exact integrable_const _
  have hsum_eq : ∀ ω : Fin N → X, ∑ i : Fin N, ∑ j : Fin N,
      (if i ≠ j then m (ω i) (ω j) - M else 0) = ∑ p : Fin N × Fin N, f p ω := by
    intro ω
    rw [Fintype.sum_prod_type]
  simp_rw [hsum_eq]
  have hI1 : Integrable (fun ω => ∑ p : Fin N × Fin N, f p ω) (Measure.pi fun _ : Fin N => μ) :=
    integrable_finsetSum _ fun p _ => hfI p
  have hI2 : Integrable (fun ω => (∑ p : Fin N × Fin N, f p ω) ^ 2)
      (Measure.pi fun _ : Fin N => μ) :=
    bs_sum_sq_integrable (fun p ω => f p ω) (fun p => (hfI p).aestronglyMeasurable) hfI2
  have hsq := bs_integral_abs_le_sqrt hI1 hI2
  have hbound : ∫ ω, (∑ p : Fin N × Fin N, f p ω) ^ 2 ∂(Measure.pi fun _ : Fin N => μ)
      ≤ 4 * (N : ℝ) ^ 3 * ∫ q, m q.1 q.2 ^ 2 ∂(μ.prod μ) := by
    have := be_pair_mean_sq_le (μ := μ) (N := N) hm hm2
    rw [← integral_prod _ hm2] at this
    have hc : ∀ ω : Fin N → X, (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then m (ω i) (ω j) - M else 0) ^ 2 = (∑ p : Fin N × Fin N, f p ω) ^ 2 := by
      intro ω; rw [hsum_eq]
    rw [← hM] at this
    simp_rw [hc] at this
    exact this
  calc _ ≤ Real.sqrt (∫ ω, (∑ p : Fin N × Fin N, f p ω) ^ 2 ∂(Measure.pi fun _ : Fin N => μ)) := hsq
    _ ≤ _ := Real.sqrt_le_sqrt hbound

end RieszChaos.Proofs
