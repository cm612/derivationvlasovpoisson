module

public import RieszChaos.Proofs.BeStaticSums
public import RieszChaos.Proofs.BeStaticPhi2
public import RieszChaos.Proofs.BeStaticHS
public import RieszChaos.Proofs.BeStaticEst

/-!
# Expectation bounds for the pieces of the static error (FILE 3)

Bounds on `∫|Ta|`, `∫|Tb|`, `∫|Td|`, `∫|Te|`, `∫|Tf|` in terms of the data constants.
-/

@[expose] public section

open MeasureTheory Finset

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {δ : ℝ}

/-- Long-range pair kernel `⟪g, Kb - 2E⟫`. -/
noncomputable def bsMBf (S : BsData μ δ) (x y : X) : ℝ :=
  inner ℝ (S.g x y) (S.Kf x y - S.Ks x y - (2 : ℝ) • S.E x)

/-- Short-range pair kernel `⟪g, Ks⟫`. -/
noncomputable def bsMSf (S : BsData μ δ) (x y : X) : ℝ := inner ℝ (S.g x y) (S.Ks x y)

theorem bs_bdd_pair_int {F : X × X → ℝ} (hF : Measurable F) {C : ℝ} (hb : ∀ q, |F q| ≤ C) :
    Integrable F (μ.prod μ) :=
  Integrable.mono' (integrable_const C) hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hb q)

theorem bsMBf_sq_int (S : BsData μ δ) :
    Integrable (fun p : X × X => bsMBf S p.1 p.2 ^ 2) (μ.prod μ) :=
  Integrable.mono' ((S.hKb_prod.add (integrable_const (4 * S.Ce ^ 2))).const_mul (2 * S.Cg ^ 2))
    ((bsMB_measurable S).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by
      show ‖bsMBf S p.1 p.2 ^ 2‖ ≤ 2 * S.Cg ^ 2 * (‖S.Kf p.1 p.2 - S.Ks p.1 p.2‖ ^ 2 + 4 * S.Ce ^ 2)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact bsMB_sq_le S p.1 p.2)

theorem bsMBf_int (S : BsData μ δ) : Integrable (fun p : X × X => bsMBf S p.1 p.2) (μ.prod μ) :=
  Integrable.mono' ((integrable_const (1 : ℝ)).add (bsMBf_sq_int S)) (bsMB_measurable S).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by
      show ‖bsMBf S p.1 p.2‖ ≤ 1 + bsMBf S p.1 p.2 ^ 2
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|bsMBf S p.1 p.2| - 1 / 2), sq_abs (bsMBf S p.1 p.2)])

theorem bsMSf_int (S : BsData μ δ) : Integrable (fun p : X × X => bsMSf S p.1 p.2) (μ.prod μ) :=
  Integrable.mono' (S.hKs_prod.norm.const_mul S.Cg) (bs_measurable_inner S.hmeas_g S.hmeas_Ks).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (S.hgB _ _) (norm_nonneg _)))

/-- `E|Ta| ≤ √(4 N³ · 2Cg²(B/δ + 4Ce²))`. -/
theorem bs_Ta_bound (S : BsData μ δ) (N : ℕ) :
    ∫ ω : Fin N → X, |∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then bsMBf S (ω i) (ω j) - ∫ x, ∫ y, bsMBf S x y ∂μ ∂μ else 0|
      ∂(Measure.pi fun _ : Fin N => μ)
      ≤ Real.sqrt (4 * (N : ℝ) ^ 3 * (2 * S.Cg ^ 2 * (S.B / δ + 4 * S.Ce ^ 2))) := by
  refine (bs_pair_centred_L1 (N := N) (m := bsMBf S) (bsMB_measurable S) (bsMBf_sq_int S)).trans ?_
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact bsMB_L2 S

/-- `E|Tb| ≤ 2 Cg A δ` up to the factor `N²/N² = 1`. -/
theorem bs_Tb_bound (S : BsData μ δ) (N : ℕ) :
    ∫ ω : Fin N → X, |∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then bsMSf S (ω i) (ω j) - ∫ x, ∫ y, bsMSf S x y ∂μ ∂μ else 0|
      ∂(Measure.pi fun _ : Fin N => μ)
      ≤ (N : ℝ) ^ 2 * (2 * (S.Cg * (S.A * δ))) := by
  have hI := bsMSf_int S
  have hMs : |∫ x, ∫ y, bsMSf S x y ∂μ ∂μ| ≤ S.Cg * (S.A * δ) := by
    rw [← integral_prod _ hI]
    exact (abs_integral_le_integral_abs).trans (bsMS_abs_le S)
  refine (bs_pair_L1 (μ := μ) (N := N) (m := bsMSf S) (bs_measurable_inner S.hmeas_g S.hmeas_Ks) hI
    (∫ x, ∫ y, bsMSf S x y ∂μ ∂μ)).trans ?_
  have h1 : ∫ q, |bsMSf S q.1 q.2| ∂(μ.prod μ) ≤ S.Cg * (S.A * δ) := bsMS_abs_le S
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
  nlinarith [abs_nonneg (∫ x, ∫ y, bsMSf S x y ∂μ ∂μ)]


/-- `E|Td| ≤ √(4 N³ · (Cg · 2 A δ)²)` for the centred averaged short-range kernel. -/
theorem bs_Td_bound (S : BsData μ δ) (N : ℕ) :
    ∫ ω : Fin N → X, |∑ j : Fin N, ∑ k : Fin N, if j ≠ k then bsHS S (ω j) (ω k) else 0|
      ∂(Measure.pi fun _ : Fin N => μ)
      ≤ Real.sqrt (4 * (N : ℝ) ^ 3 * (S.Cg * (2 * (S.A * δ))) ^ 2) := by
  have h0 : ∫ x, ∫ y, bsHS S x y ∂μ ∂μ = 0 := by simp only [bsHS_cent_k, integral_zero]
  have h := bs_pair_centred_L1 (N := N) (m := bsHS S) (bsHS_meas S) (bsHS_sq_int S)
  simp only [h0, sub_zero] at h
  refine h.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have hpt : ∀ q : X × X, bsHS S q.1 q.2 ^ 2 ≤ (S.Cg * (2 * (S.A * δ))) ^ 2 := fun q => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (bsHS_abs_le S q.1 q.2) 2
  have := integral_mono (bsHS_sq_int S) (integrable_const ((S.Cg * (2 * (S.A * δ))) ^ 2)) hpt
  simpa using this

/-- `E|Tf| ≤ √(4 N³ · Cq²)` for the centred off-diagonal `QT` sum. -/
theorem bs_Tf_bound (S : BsData μ δ) (N : ℕ) :
    ∫ ω : Fin N → X, |∑ j : Fin N, ∑ k : Fin N, if j ≠ k then S.QT (ω j) (ω k) else 0|
      ∂(Measure.pi fun _ : Fin N => μ)
      ≤ Real.sqrt (4 * (N : ℝ) ^ 3 * S.Cq ^ 2) := by
  have h0 : ∫ x, ∫ y, S.QT x y ∂μ ∂μ = 0 := by simp only [S.hQT_c1, integral_zero]
  have hsq : Integrable (fun p : X × X => S.QT p.1 p.2 ^ 2) (μ.prod μ) :=
    bs_bdd_pair_int (S.hmeas_QT.pow_const 2) (C := S.Cq ^ 2) fun q => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (abs_le.mp (S.hQTB _ _)).1 (abs_le.mp (S.hQTB _ _)).2
  have h := bs_pair_centred_L1 (N := N) (m := S.QT) S.hmeas_QT hsq
  simp only [h0, sub_zero] at h
  refine h.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have hpt : ∀ q : X × X, S.QT q.1 q.2 ^ 2 ≤ S.Cq ^ 2 := fun q =>
    sq_le_sq' (abs_le.mp (S.hQTB _ _)).1 (abs_le.mp (S.hQTB _ _)).2
  have := integral_mono hsq (integrable_const (S.Cq ^ 2)) hpt
  simpa using this

theorem bsPhiB_sq_int_triple (S : BsData μ δ) :
    Integrable (fun q : X × (X × X) => bsPhiB S q.1 q.2.1 q.2.2 ^ 2) (μ.prod (μ.prod μ)) := by
  have hsqm : Measurable (fun p : X × X => ‖bsLb S p.1 p.2‖ ^ 2) := (bsLb_meas_pair S).norm.pow_const 2
  have hI1 : Integrable (fun q : X × (X × X) => ‖bsLb S q.1 q.2.2‖ ^ 2) (μ.prod (μ.prod μ)) :=
    bs_integrable_triple_of_pair (G := fun x z => ‖bsLb S x z‖ ^ 2) hsqm (bsLb_prod_sq_int S)
  have hMm : Measurable (fun p : X × X => bsMz S p.2) := (bsMz_meas S).comp measurable_snd
  have hI2 : Integrable (fun q : X × (X × X) => bsMz S q.2.2) (μ.prod (μ.prod μ)) :=
    bs_integrable_triple_of_pair (G := fun _ z => bsMz S z) hMm ((bsMz_int S).comp_snd μ)
  have hD : Integrable (fun q : X × (X × X) => 2 * S.Cg ^ 2 * (‖bsLb S q.1 q.2.2‖ ^ 2 + bsMz S q.2.2))
      (μ.prod (μ.prod μ)) := (hI1.add hI2).const_mul _
  have hm : Measurable (fun q : X × (X × X) => bsPhiB S q.1 q.2.1 q.2.2 ^ 2) :=
    (((bsHBt_meas S).sub ((bsHB_meas S).comp measurable_snd)).pow_const 2)
  exact Integrable.mono' hD hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact bsPhiB_sq_le S q.1 q.2.1 q.2.2)

theorem bsPhiB_int_triple (S : BsData μ δ) :
    Integrable (fun q : X × (X × X) => bsPhiB S q.1 q.2.1 q.2.2) (μ.prod (μ.prod μ)) := by
  have hm : Measurable (fun q : X × (X × X) => bsPhiB S q.1 q.2.1 q.2.2) :=
    (bsHBt_meas S).sub ((bsHB_meas S).comp measurable_snd)
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add (bsPhiB_sq_int_triple S)) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => ?_)
  show ‖bsPhiB S q.1 q.2.1 q.2.2‖ ≤ 1 + bsPhiB S q.1 q.2.1 q.2.2 ^ 2
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|bsPhiB S q.1 q.2.1 q.2.2| - 1 / 2), sq_abs (bsPhiB S q.1 q.2.1 q.2.2)]

/-- Square-sum bound for the centred triple kernel. -/
theorem bsPhiB_sumsq_le (S : BsData μ δ) (N : ℕ) :
    ∫ ω : Fin N → X, (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then bsPhiB S (ω i) (ω j) (ω k) else 0) ^ 2
      ∂(Measure.pi fun _ : Fin N => μ)
      ≤ 6 * (N : ℝ) ^ 3 * (16 * S.Cg ^ 2 * (S.B / δ)) := by
  have hG : Measurable (fun q : X × (X × X) => bsPhiB S q.1 q.2.1 q.2.2) :=
    (bsHBt_meas S).sub ((bsHB_meas S).comp measurable_snd)
  have hsq := be_triple_sum_sq_le (μ := μ) (N := N) (h := bsPhiB S) hG (bsPhiB_sq_int_triple S)
    (bsPhiB_cent_x S) (bsPhiB_cent_y S) (bsPhiB_cent_z S)
  have hL2 := bsPhiB_triple_L2 S
  calc _ ≤ 6 * (N : ℝ) ^ 3 * ∫ q, bsPhiB S q.1 q.2.1 q.2.2 ^ 2 ∂(μ.prod (μ.prod μ)) := hsq
    _ ≤ 6 * (N : ℝ) ^ 3 * (16 * S.Cg ^ 2 * (S.B / δ)) :=
        mul_le_mul_of_nonneg_left hL2 (by positivity)

/-- `E|Te| ≤ √(6 N³ · 16 Cg² B/δ)` for the distinct triple sum of the centred `φB`. -/
theorem bs_Te_bound (S : BsData μ δ) (N : ℕ) :
    ∫ ω : Fin N → X, |∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then bsPhiB S (ω i) (ω j) (ω k) else 0|
      ∂(Measure.pi fun _ : Fin N => μ)
      ≤ Real.sqrt (6 * (N : ℝ) ^ 3 * (16 * S.Cg ^ 2 * (S.B / δ))) := by
  have hG : Measurable (fun q : X × (X × X) => bsPhiB S q.1 q.2.1 q.2.2) :=
    (bsHBt_meas S).sub ((bsHB_meas S).comp measurable_snd)
  have hI := bs_integrable_triple_sum (μ := μ) (N := N) hG (bsPhiB_int_triple S)
  have hI2 := bs_integrable_triple_sum_sq (μ := μ) (N := N) hG (bsPhiB_sq_int_triple S)
  have hJ := bs_integral_abs_le_sqrt hI hI2
  exact hJ.trans (Real.sqrt_le_sqrt (bsPhiB_sumsq_le S N))

end RieszChaos.Proofs
