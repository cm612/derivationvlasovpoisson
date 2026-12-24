module

public import RieszChaos.Proofs.BeStaticFinal
public import RieszChaos.Proofs.BeStaticNum
public import RieszChaos.Proofs.BeStaticSums
public import RieszChaos.Proofs.BeStaticComp

/-!
# `L¹` bound for the static error functional (FILE 3, final assembly)

`bsErr S N` is the error functional `𝓔`; `bs_error_L1` bounds `∫ |𝓔|` by the explicit
expression in `√N` and `√δ`, from `bs_identity` and the six term bounds.
-/

@[expose] public section

open MeasureTheory Finset

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {δ : ℝ}

/-- The error functional `𝓔` on the sample `ω`. -/
noncomputable def bsErr (S : BsData μ δ) (N : ℕ) (ω : Fin N → X) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * ((∑ i : Fin N, ∑ j : Fin N,
      if i ≠ j then bsMSf S (ω i) (ω j) + bsMBf S (ω i) (ω j) else 0)
    + ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then
        inner ℝ (S.g (ω i) (ω j)) (bsLs S (ω i) (ω k)) + bsHBt S (ω i) (ω j) (ω k) else 0)
    + S.P0 + (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ k : Fin N,
      if j ≠ k then S.QT (ω j) (ω k) else 0

noncomputable def bsX1 (S : BsData μ δ) (N : ℕ) (ω : Fin N → X) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then bsMSf S (ω i) (ω j) - ∫ x, ∫ y, bsMSf S x y ∂μ ∂μ else 0

noncomputable def bsX2 (S : BsData μ δ) (N : ℕ) (ω : Fin N → X) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then bsMBf S (ω i) (ω j) - ∫ x, ∫ y, bsMBf S x y ∂μ ∂μ else 0

noncomputable def bsX4 (S : BsData μ δ) (N : ℕ) (ω : Fin N → X) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
    if i ≠ j ∧ i ≠ k ∧ j ≠ k then bsPhiB S (ω i) (ω j) (ω k) else 0

noncomputable def bsX5 (S : BsData μ δ) (N : ℕ) (ω : Fin N → X) : ℝ :=
  ∑ j : Fin N, ∑ k : Fin N, if j ≠ k then bsHS S (ω j) (ω k) else 0

noncomputable def bsX6 (S : BsData μ δ) (N : ℕ) (ω : Fin N → X) : ℝ :=
  ∑ j : Fin N, ∑ k : Fin N, if j ≠ k then S.QT (ω j) (ω k) else 0

/-- The error functional equals the decomposition of `bs_identity`. -/
theorem bs_err_eq (S : BsData μ δ) (N : ℕ) (hN : 2 ≤ N) (ω : Fin N → X) :
    bsErr S N ω = ((N : ℝ) ^ 2)⁻¹ * bsX1 S N ω + ((N : ℝ) ^ 2)⁻¹ * bsX2 S N ω
      + ((N : ℝ) ^ 2)⁻¹ * bsTcF S N ω + ((N : ℝ) ^ 2)⁻¹ * bsX4 S N ω
      - ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) - 2) * bsX5 S N ω
      + 2 * ((N : ℝ) ^ 2)⁻¹ * bsX6 S N ω + S.P0 / N := by
  have h := bs_identity hN (fun i j => bsMSf S (ω i) (ω j)) (fun i j => bsMBf S (ω i) (ω j))
    (fun i j k => inner ℝ (S.g (ω i) (ω j)) (bsLs S (ω i) (ω k)))
    (fun i j k => bsHBt S (ω i) (ω j) (ω k))
    (fun j k => bsHS S (ω j) (ω k)) (fun j k => bsHB S (ω j) (ω k))
    (fun j k => S.QT (ω j) (ω k))
    (∫ x, ∫ y, bsMSf S x y ∂μ ∂μ) (∫ x, ∫ y, bsMBf S x y ∂μ ∂μ) S.P0
    (bs_hMM S) (fun j k => bsHS_add_HB S (ω j) (ω k))
  unfold bsErr bsX1 bsX2 bsX4 bsX5 bsX6 bsTcF
  unfold bsPhiB
  rw [h]

theorem be_abs_comb (p1 p2 p3 p4 p5 p6 q : ℝ) :
    |p1 + p2 + p3 + p4 - p5 + p6 + q| ≤ |p1| + |p2| + |p3| + |p4| + |p5| + |p6| + |q| := by
  have h1 := abs_add_le (p1 + p2 + p3 + p4 - p5 + p6) q
  have h2 := abs_add_le (p1 + p2 + p3 + p4 - p5) p6
  have h3 := abs_sub (p1 + p2 + p3 + p4) p5
  have h4 := abs_add_le (p1 + p2 + p3) p4
  have h5 := abs_add_le (p1 + p2) p3
  have h6 := abs_add_le p1 p2
  linarith

/-- The pointwise majorant of `|𝓔|`. -/
noncomputable def bsBnd (S : BsData μ δ) (N : ℕ) (ω : Fin N → X) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * |bsX1 S N ω| + ((N : ℝ) ^ 2)⁻¹ * |bsX2 S N ω|
    + ((N : ℝ) ^ 2)⁻¹ * |bsTcF S N ω| + ((N : ℝ) ^ 2)⁻¹ * |bsX4 S N ω|
    + (((N : ℝ) ^ 2)⁻¹ * (N : ℝ)) * |bsX5 S N ω| + (2 * ((N : ℝ) ^ 2)⁻¹) * |bsX6 S N ω|
    + |S.P0| / (N : ℝ)

theorem be_pt_bound (S : BsData μ δ) (N : ℕ) (hN : 2 ≤ N) (ω : Fin N → X) :
    |bsErr S N ω| ≤ bsBnd S N ω := by
  rw [bs_err_eq S N hN ω]
  unfold bsBnd
  refine (be_abs_comb _ _ _ _ _ _ _).trans ?_
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hc : 0 ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
  have hN2 : (0 : ℝ) ≤ (N : ℝ) - 2 := by linarith
  have e1 : |((N : ℝ) ^ 2)⁻¹ * bsX1 S N ω| = ((N : ℝ) ^ 2)⁻¹ * |bsX1 S N ω| := by
    rw [abs_mul, abs_of_nonneg hc]
  have e2 : |((N : ℝ) ^ 2)⁻¹ * bsX2 S N ω| = ((N : ℝ) ^ 2)⁻¹ * |bsX2 S N ω| := by
    rw [abs_mul, abs_of_nonneg hc]
  have e3 : |((N : ℝ) ^ 2)⁻¹ * bsTcF S N ω| = ((N : ℝ) ^ 2)⁻¹ * |bsTcF S N ω| := by
    rw [abs_mul, abs_of_nonneg hc]
  have e4 : |((N : ℝ) ^ 2)⁻¹ * bsX4 S N ω| = ((N : ℝ) ^ 2)⁻¹ * |bsX4 S N ω| := by
    rw [abs_mul, abs_of_nonneg hc]
  have e5 : |((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) - 2) * bsX5 S N ω|
      ≤ (((N : ℝ) ^ 2)⁻¹ * (N : ℝ)) * |bsX5 S N ω| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hN2]
    nlinarith [mul_nonneg (mul_nonneg hc (abs_nonneg (bsX5 S N ω))) (by norm_num : (0 : ℝ) ≤ 2)]
  have e6 : |2 * ((N : ℝ) ^ 2)⁻¹ * bsX6 S N ω| = (2 * ((N : ℝ) ^ 2)⁻¹) * |bsX6 S N ω| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((N : ℝ) ^ 2)⁻¹)]
  have e7 : |S.P0 / (N : ℝ)| = |S.P0| / (N : ℝ) := by
    rw [abs_div, abs_of_nonneg (by linarith : (0 : ℝ) ≤ N)]
  linarith [e1, e2, e3, e4, e5, e6, e7]

theorem be_M_term (M Cq N : ℝ) (hM : |M| ≤ Cq) (hCq : 0 ≤ Cq) (hN : 1 ≤ N) :
    |M| / N ≤ Cq * (1 / √N) := by
  have hN0 : 0 < N := by linarith
  have h1 := be_sqrt_N_ge_one N hN
  have hs0 : 0 < √N := Real.sqrt_pos.mpr hN0
  have hsq : √N * √N = N := Real.mul_self_sqrt hN0.le
  rw [div_le_iff₀ hN0]
  calc |M| ≤ Cq := hM
    _ ≤ Cq * √N := le_mul_of_one_le_right hCq h1
    _ = Cq * (1 / √N) * (√N * √N) := by field_simp
    _ = Cq * (1 / √N) * N := by rw [hsq]

theorem bs_X1_int (S : BsData μ δ) (N : ℕ) :
    Integrable (bsX1 S N) (Measure.pi fun _ : Fin N => μ) :=
  bs_integrable_pair_sum (m := fun x y => bsMSf S x y - ∫ x', ∫ y', bsMSf S x' y' ∂μ ∂μ)
    ((bs_measurable_inner S.hmeas_g S.hmeas_Ks).sub measurable_const)
    ((bsMSf_int S).sub (integrable_const _))

theorem bs_X2_int (S : BsData μ δ) (N : ℕ) :
    Integrable (bsX2 S N) (Measure.pi fun _ : Fin N => μ) :=
  bs_integrable_pair_sum (m := fun x y => bsMBf S x y - ∫ x', ∫ y', bsMBf S x' y' ∂μ ∂μ)
    ((bsMB_measurable S).sub measurable_const)
    ((bsMBf_int S).sub (integrable_const _))

theorem bs_X3_int (S : BsData μ δ) (N : ℕ) :
    Integrable (bsTcF S N) (Measure.pi fun _ : Fin N => μ) :=
  (integrable_finsetSum Finset.univ (fun c _ => bs_Tc_int S N c)).congr
    (Filter.Eventually.of_forall fun ω => (bs_Tc_split S N ω).symm)

theorem bs_X4_int (S : BsData μ δ) (N : ℕ) :
    Integrable (bsX4 S N) (Measure.pi fun _ : Fin N => μ) :=
  bs_integrable_triple_sum (G := fun q : X × (X × X) => bsPhiB S q.1 q.2.1 q.2.2)
    ((bsHBt_meas S).sub ((bsHB_meas S).comp measurable_snd)) (bsPhiB_int_triple S)

theorem bs_X5_int (S : BsData μ δ) (N : ℕ) :
    Integrable (bsX5 S N) (Measure.pi fun _ : Fin N => μ) :=
  bs_integrable_pair_sum (m := fun x y => bsHS S x y) (bsHS_meas S)
    (bs_bdd_pair_int (bsHS_meas S) (C := S.Cg * (2 * (S.A * δ))) (fun q => bsHS_abs_le S q.1 q.2))

theorem bs_X6_int (S : BsData μ δ) (N : ℕ) :
    Integrable (bsX6 S N) (Measure.pi fun _ : Fin N => μ) :=
  bs_integrable_pair_sum (m := fun x y => S.QT x y) S.hmeas_QT
    (bs_bdd_pair_int S.hmeas_QT (C := S.Cq) (fun q => S.hQTB _ _))

theorem bs_Bnd_parts (S : BsData μ δ) (N : ℕ) :
    Integrable (fun ω : Fin N → X => ((N : ℝ) ^ 2)⁻¹ * |bsX1 S N ω|) (Measure.pi fun _ : Fin N => μ)
      ∧ Integrable (fun ω : Fin N → X => ((N : ℝ) ^ 2)⁻¹ * |bsX2 S N ω|) (Measure.pi fun _ : Fin N => μ)
      ∧ Integrable (fun ω : Fin N → X => ((N : ℝ) ^ 2)⁻¹ * |bsTcF S N ω|) (Measure.pi fun _ : Fin N => μ)
      ∧ Integrable (fun ω : Fin N → X => ((N : ℝ) ^ 2)⁻¹ * |bsX4 S N ω|) (Measure.pi fun _ : Fin N => μ)
      ∧ Integrable (fun ω : Fin N → X => (((N : ℝ) ^ 2)⁻¹ * (N : ℝ)) * |bsX5 S N ω|)
          (Measure.pi fun _ : Fin N => μ)
      ∧ Integrable (fun ω : Fin N → X => (2 * ((N : ℝ) ^ 2)⁻¹) * |bsX6 S N ω|)
          (Measure.pi fun _ : Fin N => μ) :=
  ⟨(bs_X1_int S N).abs.const_mul _, (bs_X2_int S N).abs.const_mul _,
    (bs_X3_int S N).abs.const_mul _, (bs_X4_int S N).abs.const_mul _,
    (bs_X5_int S N).abs.const_mul _, (bs_X6_int S N).abs.const_mul _⟩

theorem bs_Bnd_int (S : BsData μ δ) (N : ℕ) :
    Integrable (bsBnd S N) (Measure.pi fun _ : Fin N => μ) := by
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := bs_Bnd_parts S N
  have j7 : Integrable (fun _ : Fin N → X => |S.P0| / (N : ℝ))
      (Measure.pi fun _ : Fin N => μ) := integrable_const _
  exact (((((j1.add j2).add j3).add j4).add j5).add j6).add j7

theorem bs_Bnd_integral (S : BsData μ δ) (N : ℕ) :
    ∫ ω, bsBnd S N ω ∂(Measure.pi fun _ : Fin N => μ)
      = ((N : ℝ) ^ 2)⁻¹ * ∫ ω, |bsX1 S N ω| ∂(Measure.pi fun _ : Fin N => μ)
        + ((N : ℝ) ^ 2)⁻¹ * ∫ ω, |bsX2 S N ω| ∂(Measure.pi fun _ : Fin N => μ)
        + ((N : ℝ) ^ 2)⁻¹ * ∫ ω, |bsTcF S N ω| ∂(Measure.pi fun _ : Fin N => μ)
        + ((N : ℝ) ^ 2)⁻¹ * ∫ ω, |bsX4 S N ω| ∂(Measure.pi fun _ : Fin N => μ)
        + (((N : ℝ) ^ 2)⁻¹ * (N : ℝ)) * ∫ ω, |bsX5 S N ω| ∂(Measure.pi fun _ : Fin N => μ)
        + (2 * ((N : ℝ) ^ 2)⁻¹) * ∫ ω, |bsX6 S N ω| ∂(Measure.pi fun _ : Fin N => μ)
        + |S.P0| / (N : ℝ) := by
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := bs_Bnd_parts S N
  have j7 : Integrable (fun _ : Fin N → X => |S.P0| / (N : ℝ))
      (Measure.pi fun _ : Fin N => μ) := integrable_const _
  have P2 : Integrable (fun ω : Fin N → X => ((N : ℝ) ^ 2)⁻¹ * |bsX1 S N ω|
      + ((N : ℝ) ^ 2)⁻¹ * |bsX2 S N ω|) (Measure.pi fun _ : Fin N => μ) := j1.add j2
  have P3 : Integrable (fun ω : Fin N → X => ((N : ℝ) ^ 2)⁻¹ * |bsX1 S N ω|
      + ((N : ℝ) ^ 2)⁻¹ * |bsX2 S N ω| + ((N : ℝ) ^ 2)⁻¹ * |bsTcF S N ω|)
      (Measure.pi fun _ : Fin N => μ) := P2.add j3
  have P4 : Integrable (fun ω : Fin N → X => ((N : ℝ) ^ 2)⁻¹ * |bsX1 S N ω|
      + ((N : ℝ) ^ 2)⁻¹ * |bsX2 S N ω| + ((N : ℝ) ^ 2)⁻¹ * |bsTcF S N ω|
      + ((N : ℝ) ^ 2)⁻¹ * |bsX4 S N ω|) (Measure.pi fun _ : Fin N => μ) := P3.add j4
  have P5 : Integrable (fun ω : Fin N → X => ((N : ℝ) ^ 2)⁻¹ * |bsX1 S N ω|
      + ((N : ℝ) ^ 2)⁻¹ * |bsX2 S N ω| + ((N : ℝ) ^ 2)⁻¹ * |bsTcF S N ω|
      + ((N : ℝ) ^ 2)⁻¹ * |bsX4 S N ω| + (((N : ℝ) ^ 2)⁻¹ * (N : ℝ)) * |bsX5 S N ω|)
      (Measure.pi fun _ : Fin N => μ) := P4.add j5
  have P6 : Integrable (fun ω : Fin N → X => ((N : ℝ) ^ 2)⁻¹ * |bsX1 S N ω|
      + ((N : ℝ) ^ 2)⁻¹ * |bsX2 S N ω| + ((N : ℝ) ^ 2)⁻¹ * |bsTcF S N ω|
      + ((N : ℝ) ^ 2)⁻¹ * |bsX4 S N ω| + (((N : ℝ) ^ 2)⁻¹ * (N : ℝ)) * |bsX5 S N ω|
      + (2 * ((N : ℝ) ^ 2)⁻¹) * |bsX6 S N ω|) (Measure.pi fun _ : Fin N => μ) := P5.add j6
  unfold bsBnd
  rw [integral_add P6 j7, integral_add P5 j6, integral_add P4 j5, integral_add P3 j4,
    integral_add P2 j3, integral_add j1 j2]
  simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, mul_one]
  ring

/-- `L¹` bound for the static error functional `𝓔`, with explicit dependence on `N` and `δ`. -/
theorem bs_error_L1 (S : BsData μ δ) (N : ℕ) (hN : 2 ≤ N) :
    ∫ ω, |bsErr S N ω| ∂(Measure.pi fun _ : Fin N => μ) ≤
      (2 * √(2 * S.Cg ^ 2 * (S.B + 4 * S.Ce ^ 2)) + √(96 * S.Cg ^ 2 * S.B))
        * (1 / √(N : ℝ) * (1 / √δ))
      + (2 * S.Cg * S.A + 6 * S.Cg * S.A + 4 * S.Cg * S.A) * (√(N : ℝ) * δ)
      + (4 * S.Cq + S.Cq) * (1 / √(N : ℝ)) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hc : 0 ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
  have hcN : 0 ≤ ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) := by positivity
  have hδ0 : 0 < δ := S.hδ0
  have hmono := integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _)
    (bs_Bnd_int S N) (Filter.Eventually.of_forall fun ω => be_pt_bound S N hN ω)
  rw [bs_Bnd_integral S N] at hmono
  -- term bounds
  have b1 : ∫ ω, |bsX1 S N ω| ∂(Measure.pi fun _ : Fin N => μ)
      ≤ (N : ℝ) ^ 2 * (2 * (S.Cg * (S.A * δ))) := bs_Tb_bound S N
  have b2 : ∫ ω, |bsX2 S N ω| ∂(Measure.pi fun _ : Fin N => μ)
      ≤ √(4 * (N : ℝ) ^ 3 * (2 * S.Cg ^ 2 * (S.B / δ + 4 * S.Ce ^ 2))) := bs_Ta_bound S N
  have b3 : ∫ ω, |bsTcF S N ω| ∂(Measure.pi fun _ : Fin N => μ)
      ≤ 3 * ((N : ℝ) ^ 2 * (S.Cg * √(N : ℝ) * (2 * (S.A * δ)))) := bs_Tc_bound S N
  have b4 : ∫ ω, |bsX4 S N ω| ∂(Measure.pi fun _ : Fin N => μ)
      ≤ √(6 * (N : ℝ) ^ 3 * (16 * S.Cg ^ 2 * (S.B / δ))) := bs_Te_bound S N
  have b5 : ∫ ω, |bsX5 S N ω| ∂(Measure.pi fun _ : Fin N => μ)
      ≤ √(4 * (N : ℝ) ^ 3 * (S.Cg * (2 * (S.A * δ))) ^ 2) := bs_Td_bound S N
  have b6 : ∫ ω, |bsX6 S N ω| ∂(Measure.pi fun _ : Fin N => μ)
      ≤ √(4 * (N : ℝ) ^ 3 * S.Cq ^ 2) := bs_Tf_bound S N
  have hM := be_M_term _ _ _ S.hP0B S.hCq0 hN1
  have t1 := be_tA1 (N : ℝ) δ S.Cg S.A hN1 hδ0.le S.hCg0 S.hA0
  have t2 := be_tA2 (N : ℝ) δ S.B S.Ce S.Cg hN1 hδ0 S.hδ1 S.hB0
  have t3 := be_tA3 (N : ℝ) δ S.Cg S.A hN1
  have t4 := be_tA4 (N : ℝ) δ S.B S.Cg hN1 hδ0 S.hB0
  have t5 := be_tA5 (N : ℝ) δ S.Cg S.A hN1 hδ0.le S.hCg0 S.hA0
  have t6 := be_tA6 (N : ℝ) S.Cq hN1 S.hCq0
  have h1 := mul_le_mul_of_nonneg_left b1 hc
  have h2 := mul_le_mul_of_nonneg_left b2 hc
  have h3 := mul_le_mul_of_nonneg_left b3 hc
  have h4 := mul_le_mul_of_nonneg_left b4 hc
  have h5 := mul_le_mul_of_nonneg_left b5 hcN
  have h6 := mul_le_mul_of_nonneg_left b6 (by positivity : (0 : ℝ) ≤ 2 * ((N : ℝ) ^ 2)⁻¹)
  have e5 : (((N : ℝ) ^ 2)⁻¹ * (N : ℝ)) * √(4 * (N : ℝ) ^ 3 * (S.Cg * (2 * (S.A * δ))) ^ 2)
      = ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * √(4 * (N : ℝ) ^ 3 * (S.Cg * (2 * (S.A * δ))) ^ 2)) := by ring
  have e6 : (2 * ((N : ℝ) ^ 2)⁻¹) * √(4 * (N : ℝ) ^ 3 * S.Cq ^ 2)
      = ((N : ℝ) ^ 2)⁻¹ * (2 * √(4 * (N : ℝ) ^ 3 * S.Cq ^ 2)) := by ring
  have e3 : ((N : ℝ) ^ 2)⁻¹ * (3 * ((N : ℝ) ^ 2 * (S.Cg * √(N : ℝ) * (2 * (S.A * δ)))))
      = 3 * (((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) ^ 2 * (S.Cg * √(N : ℝ) * (2 * (S.A * δ))))) := by ring
  have hR : 0 ≤ 1 / √(N : ℝ) * (1 / √δ) := by
    have : 0 ≤ 1 / √(N : ℝ) := one_div_nonneg.mpr (Real.sqrt_nonneg _)
    have : 0 ≤ 1 / √δ := one_div_nonneg.mpr (Real.sqrt_nonneg _)
    positivity
  linarith [hmono, h1, h2, h3, h4, h5, h6, e5, e6, e3, t1, t2, t3, t4, t5, t6, hM]

end RieszChaos.Proofs
