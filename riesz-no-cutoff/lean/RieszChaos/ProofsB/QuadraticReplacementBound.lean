module

public import RieszChaos.ProofsB.QuadraticReplacementBase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix Real Complex
open scoped InnerProductSpace RealInnerProductSpace NNReal Topology

namespace RieszChaos.PathLossMixture

noncomputable section

variable {l : ℕ}

lemma integrable_inner_sq_of_norm2 {μ : Measure (Euc l)} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ) (v : Euc l) :
    Integrable (fun z : Euc l => (⟪v, z⟫_ℝ) ^ 2) μ := by
  have hmeas : AEStronglyMeasurable (fun z : Euc l => (⟪v, z⟫_ℝ) ^ 2) μ := by
    have hc : Continuous (fun z : Euc l => (⟪v, z⟫_ℝ) ^ 2) := by fun_prop
    exact hc.aestronglyMeasurable
  refine Integrable.mono' (h2.const_mul (‖v‖ ^ 2)) hmeas ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : |⟪v, z⟫_ℝ| ≤ ‖v‖ * ‖z‖ := abs_real_inner_le_norm v z
  have h2' := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at h2'
  calc (⟪v, z⟫_ℝ) ^ 2 ≤ ‖v‖ ^ 2 * ‖z‖ ^ 2 := by
        simpa [mul_pow] using h2'
    _ = ‖v‖ ^ 2 * ‖z‖ ^ 2 := rfl

lemma integrable_matQuad_of_norm2 {μ : Measure (Euc l)} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ)
    {B : Matrix (Fin l) (Fin l) ℝ} {CB : ℝ} (_hCB : 0 ≤ CB)
    (hBop : ∀ x : Euc l,
      ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B x‖ ≤ CB * ‖x‖) :
    Integrable (fun z : Euc l => matQuad B z) μ := by
  have hmeas : AEStronglyMeasurable (fun z : Euc l => matQuad B z) μ := by
    have hc : Continuous (fun z : Euc l => matQuad B z) := by
      unfold matQuad
      fun_prop
    exact hc.aestronglyMeasurable
  refine Integrable.mono' (h2.const_mul CB) hmeas ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  have hinner := abs_real_inner_le_norm z (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B z)
  have hzB := hBop z
  calc |matQuad B z| ≤ ‖z‖ * ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B z‖ := by
        simpa [matQuad, real_inner_comm] using hinner
    _ ≤ ‖z‖ * (CB * ‖z‖) := mul_le_mul_of_nonneg_left hzB (norm_nonneg z)
    _ = CB * ‖z‖ ^ 2 := by ring

lemma quadEll_integral_eq {μZ μG : Measure (Euc l)}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μG]
    (h2Z : Integrable (fun z : Euc l => ‖z‖ ^ 2) μZ)
    (h2G : Integrable (fun z : Euc l => ‖z‖ ^ 2) μG)
    (hmean : ∀ a : Fin l, ∫ z : Euc l, z a ∂μZ = ∫ z : Euc l, z a ∂μG)
    (B : Matrix (Fin l) (Fin l) ℝ) (ψ : ℝ → ℝ) (c δ : ℝ) (A : Euc l) :
    ∫ z : Euc l, quadEll B ψ c δ A z ∂μZ =
      ∫ z : Euc l, quadEll B ψ c δ A z ∂μG := by
  have hrew : ∀ z : Euc l, quadEll B ψ c δ A z =
      (iteratedDeriv 1 ψ (quadU B c δ A) * (2 / δ)) *
        ⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A, z⟫_ℝ := by
    intro z
    unfold quadEll
    ring
  simp_rw [hrew]
  rw [integral_const_mul, integral_const_mul,
    integral_inner_eq_of_coord_means h2Z h2G hmean]

lemma quadQ_integral_eq {μZ μG : Measure (Euc l)}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μG]
    (h2Z : Integrable (fun z : Euc l => ‖z‖ ^ 2) μZ)
    (h2G : Integrable (fun z : Euc l => ‖z‖ ^ 2) μG)
    (_hmean : ∀ a : Fin l, ∫ z : Euc l, z a ∂μZ = ∫ z : Euc l, z a ∂μG)
    (hsecond : ∀ a b : Fin l,
      ∫ z : Euc l, z a * z b ∂μZ = ∫ z : Euc l, z a * z b ∂μG)
    {B : Matrix (Fin l) (Fin l) ℝ} {CB : ℝ} (hCBnn : 0 ≤ CB)
    (hCB : ∀ x : Euc l,
      ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B x‖ ≤ CB * ‖x‖)
    (ψ : ℝ → ℝ) (c δ : ℝ) (hδ : δ ≠ 0) (A : Euc l) :
    ∫ z : Euc l, quadQ B ψ c δ A z ∂μZ =
      ∫ z : Euc l, quadQ B ψ c δ A z ∂μG := by
  let v : Euc l := Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A
  have hrew : ∀ z : Euc l, quadQ B ψ c δ A z =
      ((1 / 2 : ℝ) * iteratedDeriv 2 ψ (quadU B c δ A) * (2 / δ) ^ 2) * (⟪v, z⟫_ℝ) ^ 2 +
        (iteratedDeriv 1 ψ (quadU B c δ A) / δ) * matQuad B z := by
    intro z
    unfold quadQ
    change (1 / 2 : ℝ) * iteratedDeriv 2 ψ (quadU B c δ A) *
        (2 * ⟪v, z⟫_ℝ / δ) ^ 2 +
      iteratedDeriv 1 ψ (quadU B c δ A) * (matQuad B z / δ) = _
    field_simp [hδ]
  simp_rw [hrew]
  have hsqZ := integrable_inner_sq_of_norm2 h2Z v
  have hsqG := integrable_inner_sq_of_norm2 h2G v
  have hqZ := integrable_matQuad_of_norm2 h2Z hCBnn hCB
  have hqG := integrable_matQuad_of_norm2 h2G hCBnn hCB
  have hint1Z : Integrable (fun z : Euc l =>
      ((1 / 2 : ℝ) * iteratedDeriv 2 ψ (quadU B c δ A) * (2 / δ) ^ 2) * (⟪v, z⟫_ℝ) ^ 2) μZ :=
    hsqZ.const_mul _
  have hint1G : Integrable (fun z : Euc l =>
      ((1 / 2 : ℝ) * iteratedDeriv 2 ψ (quadU B c δ A) * (2 / δ) ^ 2) * (⟪v, z⟫_ℝ) ^ 2) μG :=
    hsqG.const_mul _
  have hint2Z : Integrable (fun z : Euc l =>
      (iteratedDeriv 1 ψ (quadU B c δ A) / δ) * matQuad B z) μZ :=
    hqZ.const_mul _
  have hint2G : Integrable (fun z : Euc l =>
      (iteratedDeriv 1 ψ (quadU B c δ A) / δ) * matQuad B z) μG :=
    hqG.const_mul _
  rw [integral_add hint1Z hint2Z, integral_add hint1G hint2G]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [integral_inner_sq_eq_of_second h2Z h2G hsecond v,
    integral_matQuad_eq_of_second h2Z h2G hsecond B]

end
end RieszChaos.PathLossMixture


namespace RieszChaos.PathLossMixture

noncomputable section

variable {l : ℕ}

lemma integrable_inner_of_norm2_const {μ : Measure (Euc l)} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ) (v : Euc l) :
    Integrable (fun z : Euc l => ⟪v, z⟫_ℝ) μ := by
  have hmeas : AEStronglyMeasurable (fun z : Euc l => ⟪v, z⟫_ℝ) μ := by
    have hc : Continuous (fun z : Euc l => ⟪v, z⟫_ℝ) := by fun_prop
    exact hc.aestronglyMeasurable
  have hbd : Integrable (fun z : Euc l => ‖v‖ * (1 + ‖z‖ ^ 2)) μ :=
    ((integrable_const 1).add h2).const_mul ‖v‖
  refine Integrable.mono' hbd hmeas ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  have h := abs_real_inner_le_norm v z
  have hz : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by
    nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
  calc |⟪v, z⟫_ℝ| ≤ ‖v‖ * ‖z‖ := h
    _ ≤ ‖v‖ * (1 + ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hz (norm_nonneg v)

lemma integrable_quadEll_of_norm2 {μ : Measure (Euc l)} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ)
    (B : Matrix (Fin l) (Fin l) ℝ) (ψ : ℝ → ℝ) (c δ : ℝ) (A : Euc l) :
    Integrable (fun z : Euc l => quadEll B ψ c δ A z) μ := by
  have hrew : (fun z : Euc l => quadEll B ψ c δ A z) =
      fun z => (iteratedDeriv 1 ψ (quadU B c δ A) * (2 / δ)) *
        ⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A, z⟫_ℝ := by
    funext z; unfold quadEll; ring
  rw [hrew]
  exact (integrable_inner_of_norm2_const h2 _).const_mul _

lemma integrable_quadQ_of_norm2 {μ : Measure (Euc l)} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ)
    {B : Matrix (Fin l) (Fin l) ℝ} {CB : ℝ} (hCBnn : 0 ≤ CB)
    (hCB : ∀ x : Euc l,
      ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B x‖ ≤ CB * ‖x‖)
    (ψ : ℝ → ℝ) (c δ : ℝ) (hδ : δ ≠ 0) (A : Euc l) :
    Integrable (fun z : Euc l => quadQ B ψ c δ A z) μ := by
  let v : Euc l := Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A
  have hrew : (fun z : Euc l => quadQ B ψ c δ A z) =
      fun z => ((1 / 2 : ℝ) * iteratedDeriv 2 ψ (quadU B c δ A) * (2 / δ) ^ 2) *
          (⟪v, z⟫_ℝ) ^ 2 +
        (iteratedDeriv 1 ψ (quadU B c δ A) / δ) * matQuad B z := by
    funext z
    unfold quadQ
    change (1 / 2 : ℝ) * iteratedDeriv 2 ψ (quadU B c δ A) *
        (2 * ⟪v, z⟫_ℝ / δ) ^ 2 +
      iteratedDeriv 1 ψ (quadU B c δ A) * (matQuad B z / δ) = _
    field_simp [hδ]
  rw [hrew]
  exact (integrable_inner_sq_of_norm2 h2 v).const_mul _ |>.add
    ((integrable_matQuad_of_norm2 h2 hCBnn hCB).const_mul _)

theorem psi_quadratic_replacement_bound
    (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (hs2 : s ^ 2 = ((n + 1 : ℕ) : ℝ)⁻¹)
    (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    (c d : ℝ) (hd : 0 < d)
    {CB : ℝ} (hCBnn : 0 ≤ CB)
    (hCBop : ∀ x : Euc l,
      ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B x‖ ≤ CB * ‖x‖)
    {μZ μG : Measure (Euc l)} [IsProbabilityMeasure μZ] [IsProbabilityMeasure μG]
    (h2Z : Integrable (fun z : Euc l => ‖z‖ ^ 2) μZ)
    (h2G : Integrable (fun z : Euc l => ‖z‖ ^ 2) μG)
    (h4Z : Integrable (fun z : Euc l => ‖z‖ ^ 4) μZ)
    (h4G : Integrable (fun z : Euc l => ‖z‖ ^ 4) μG)
    (h6Z : Integrable (fun z : Euc l => ‖z‖ ^ 6) μZ)
    (h6G : Integrable (fun z : Euc l => ‖z‖ ^ 6) μG)
    (hmeanZ : ∀ a : Fin l, ∫ z : Euc l, z a ∂μZ = 0)
    (hmeanG : ∀ a : Fin l, ∫ z : Euc l, z a ∂μG = 0)
    (hsecond : ∀ a b : Fin l,
      ∫ z : Euc l, z a * z b ∂μZ = ∫ z : Euc l, z a * z b ∂μG)
    {M2 M4 M6 : ℝ} (hM2nn : 0 ≤ M2) (hM4nn : 0 ≤ M4) (hM6nn : 0 ≤ M6)
    (hM2Z : (∫ z : Euc l, ‖z‖ ^ 2 ∂μZ) ≤ M2)
    (hM4Z : (∫ z : Euc l, ‖z‖ ^ 4 ∂μZ) ≤ M4)
    (hM6Z : (∫ z : Euc l, ‖z‖ ^ 6 ∂μZ) ≤ M6)
    (hM2G : (∫ z : Euc l, ‖z‖ ^ 2 ∂μG) ≤ M2)
    (hM4G : (∫ z : Euc l, ‖z‖ ^ 4 ∂μG) ≤ M4)
    (hM6G : (∫ z : Euc l, ‖z‖ ^ 6 ∂μG) ≤ M6)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψ_bdd : ∀ y : ℝ, |ψ y| ≤ 1)
    {K2 K3 : ℝ} (hK2nn : 0 ≤ K2) (hK3nn : 0 ≤ K3)
    (hK2 : ∀ x : ℝ, |iteratedDeriv 2 ψ x| ≤ K2)
    (hK3 : ∀ x : ℝ, |iteratedDeriv 3 ψ x| ≤ K3) :
    |(∫ x : Fin (n + 1) → Euc l,
        ψ (quadU B c d (sumNorm_v3 n s x))
          ∂(Measure.pi (fun _ : Fin (n + 1) => μZ))) -
      (∫ x : Fin (n + 1) → Euc l,
        ψ (quadU B c d (sumNorm_v3 n s x))
          ∂(Measure.pi (fun _ : Fin (n + 1) => μG)))| ≤
      ((n : ℝ) + 1) *
        (2 * ((8 * K3 * CB ^ 3 / d ^ 3) *
            (4 * (((M4 + 3 * M2 ^ 2) ^ (3 / 4 : ℝ)) *
                (M4 ^ (3 / 4 : ℝ) * s ^ 3)) + 4 * (M6 * s ^ 6)) +
          (12 * K2 * CB ^ 2 / d ^ 2) *
            (((M4 + 3 * M2 ^ 2) ^ (1 / 4 : ℝ)) *
                (M4 ^ (3 / 4 : ℝ) * s ^ 3) + M4 * s ^ 4))) := by
  classical
  let f : Euc l → ℝ := fun x => ψ (quadU B c d x)
  have hfcont : Continuous f := by
    have hcontU : Continuous (fun x : Euc l => quadU B c d x) := by
      unfold quadU matQuad
      fun_prop
    exact hψ.continuous.comp hcontU
  have hfb : ∀ x : Euc l, |f x| ≤ 1 := by
    intro x
    exact hψ_bdd (quadU B c d x)
  have hcenterZ : ∫ z : Euc l, z ∂μZ = 0 :=
    center_eq_zero_of_coord_means h2Z hmeanZ
  have hcenterG : ∫ z : Euc l, z ∂μG = 0 :=
    center_eq_zero_of_coord_means h2G hmeanG
  have hℓ : ∀ A : Euc l,
      (∫ z : Euc l, quadEll B ψ c d A z ∂μZ) =
        ∫ z : Euc l, quadEll B ψ c d A z ∂μG := by
    intro A
    exact quadEll_integral_eq h2Z h2G (fun a => by rw [hmeanZ a, hmeanG a]) B ψ c d A
  have hq : ∀ A : Euc l,
      (∫ z : Euc l, quadQ B ψ c d A z ∂μZ) =
        ∫ z : Euc l, quadQ B ψ c d A z ∂μG := by
    intro A
    exact quadQ_integral_eq h2Z h2G (fun a => by rw [hmeanZ a, hmeanG a])
      hsecond hCBnn hCBop ψ c d hd.ne' A
  have hintℓZ : ∀ A : Euc l, Integrable (fun z : Euc l => quadEll B ψ c d A z) μZ :=
    fun A => integrable_quadEll_of_norm2 h2Z B ψ c d A
  have hintℓG : ∀ A : Euc l, Integrable (fun z : Euc l => quadEll B ψ c d A z) μG :=
    fun A => integrable_quadEll_of_norm2 h2G B ψ c d A
  have hintqZ : ∀ A : Euc l, Integrable (fun z : Euc l => quadQ B ψ c d A z) μZ :=
    fun A => integrable_quadQ_of_norm2 h2Z hCBnn hCBop ψ c d hd.ne' A
  have hintqG : ∀ A : Euc l, Integrable (fun z : Euc l => quadQ B ψ c d A z) μG :=
    fun A => integrable_quadQ_of_norm2 h2G hCBnn hCBop ψ c d hd.ne' A
  have hC1nn : 0 ≤ 8 * K3 * CB ^ 3 / d ^ 3 := by positivity
  have hC2nn : 0 ≤ 12 * K2 * CB ^ 2 / d ^ 2 := by positivity
  have hTaylor : ∀ A z : Euc l,
      |f (A + s • z) - f A - s * quadEll B ψ c d A z - s ^ 2 * quadQ B ψ c d A z| ≤
        (8 * K3 * CB ^ 3 / d ^ 3) * (‖A‖ + ‖s • z‖) ^ 3 * ‖s • z‖ ^ 3 +
          (12 * K2 * CB ^ 2 / d ^ 2) * (‖A‖ + ‖s • z‖) * ‖s • z‖ ^ 3 := by
    intro A z
    have h := quadratic_taylor_bound (B := B) hB (ψ := ψ) hψ (c := c) (δ := d)
      (CB := CB) (K2 := K2) (K3 := K3) (s := s) hd hCBnn hCBop hK2 hK3 A z
    simpa [f] using h
  have hmain := product_replacement_v3 n s hs hs2 hcenterZ hcenterG
    h2Z h4Z h6Z h2G h4G h6G hM2nn hM4nn hM6nn
    hM2Z hM4Z hM6Z hM2G hM4G hM6G hfcont hfb
    hℓ hq hintℓZ hintℓG hintqZ hintqG hC1nn hC2nn hTaylor
  simpa [f] using hmain


theorem cos_quadratic_replacement_bound
    (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (hs2 : s ^ 2 = ((n + 1 : ℕ) : ℝ)⁻¹)
    (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    (c d : ℝ) (hd : 0 < d)
    {CB : ℝ} (hCBnn : 0 ≤ CB)
    (hCBop : ∀ x : Euc l,
      ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B x‖ ≤ CB * ‖x‖)
    {μZ μG : Measure (Euc l)} [IsProbabilityMeasure μZ] [IsProbabilityMeasure μG]
    (h2Z : Integrable (fun z : Euc l => ‖z‖ ^ 2) μZ)
    (h2G : Integrable (fun z : Euc l => ‖z‖ ^ 2) μG)
    (h4Z : Integrable (fun z : Euc l => ‖z‖ ^ 4) μZ)
    (h4G : Integrable (fun z : Euc l => ‖z‖ ^ 4) μG)
    (h6Z : Integrable (fun z : Euc l => ‖z‖ ^ 6) μZ)
    (h6G : Integrable (fun z : Euc l => ‖z‖ ^ 6) μG)
    (hmeanZ : ∀ a : Fin l, ∫ z : Euc l, z a ∂μZ = 0)
    (hmeanG : ∀ a : Fin l, ∫ z : Euc l, z a ∂μG = 0)
    (hsecond : ∀ a b : Fin l,
      ∫ z : Euc l, z a * z b ∂μZ = ∫ z : Euc l, z a * z b ∂μG)
    {M2 M4 M6 : ℝ} (hM2nn : 0 ≤ M2) (hM4nn : 0 ≤ M4) (hM6nn : 0 ≤ M6)
    (hM2Z : (∫ z : Euc l, ‖z‖ ^ 2 ∂μZ) ≤ M2)
    (hM4Z : (∫ z : Euc l, ‖z‖ ^ 4 ∂μZ) ≤ M4)
    (hM6Z : (∫ z : Euc l, ‖z‖ ^ 6 ∂μZ) ≤ M6)
    (hM2G : (∫ z : Euc l, ‖z‖ ^ 2 ∂μG) ≤ M2)
    (hM4G : (∫ z : Euc l, ‖z‖ ^ 4 ∂μG) ≤ M4)
    (hM6G : (∫ z : Euc l, ‖z‖ ^ 6 ∂μG) ≤ M6)
    (t : ℝ) :
    |(∫ x : Fin (n + 1) → Euc l,
        Real.cos (t * quadU B c d (sumNorm_v3 n s x))
          ∂(Measure.pi (fun _ : Fin (n + 1) => μZ))) -
      (∫ x : Fin (n + 1) → Euc l,
        Real.cos (t * quadU B c d (sumNorm_v3 n s x))
          ∂(Measure.pi (fun _ : Fin (n + 1) => μG)))| ≤
      ((n : ℝ) + 1) *
        (2 * ((8 * |t| ^ 3 * CB ^ 3 / d ^ 3) *
            (4 * (((M4 + 3 * M2 ^ 2) ^ (3 / 4 : ℝ)) *
                (M4 ^ (3 / 4 : ℝ) * s ^ 3)) + 4 * (M6 * s ^ 6)) +
          (12 * t ^ 2 * CB ^ 2 / d ^ 2) *
            (((M4 + 3 * M2 ^ 2) ^ (1 / 4 : ℝ)) *
                (M4 ^ (3 / 4 : ℝ) * s ^ 3) + M4 * s ^ 4))) := by
  have h := psi_quadratic_replacement_bound n s hs hs2 B hB c d hd hCBnn hCBop
    h2Z h2G h4Z h4G h6Z h6G hmeanZ hmeanG hsecond hM2nn hM4nn hM6nn
    hM2Z hM4Z hM6Z hM2G hM4G hM6G (fun y => Real.cos (t * y))
    (cos_mul_contDiff t) (fun y => Real.abs_cos_le_one (t * y))
    (by positivity : 0 ≤ t ^ 2) (by positivity : 0 ≤ |t| ^ 3)
    (abs_iteratedDeriv_two_cos_mul_le t) (abs_iteratedDeriv_three_cos_mul_le t)
  simpa [mul_comm] using h

theorem sin_quadratic_replacement_bound
    (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (hs2 : s ^ 2 = ((n + 1 : ℕ) : ℝ)⁻¹)
    (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    (c d : ℝ) (hd : 0 < d)
    {CB : ℝ} (hCBnn : 0 ≤ CB)
    (hCBop : ∀ x : Euc l,
      ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B x‖ ≤ CB * ‖x‖)
    {μZ μG : Measure (Euc l)} [IsProbabilityMeasure μZ] [IsProbabilityMeasure μG]
    (h2Z : Integrable (fun z : Euc l => ‖z‖ ^ 2) μZ)
    (h2G : Integrable (fun z : Euc l => ‖z‖ ^ 2) μG)
    (h4Z : Integrable (fun z : Euc l => ‖z‖ ^ 4) μZ)
    (h4G : Integrable (fun z : Euc l => ‖z‖ ^ 4) μG)
    (h6Z : Integrable (fun z : Euc l => ‖z‖ ^ 6) μZ)
    (h6G : Integrable (fun z : Euc l => ‖z‖ ^ 6) μG)
    (hmeanZ : ∀ a : Fin l, ∫ z : Euc l, z a ∂μZ = 0)
    (hmeanG : ∀ a : Fin l, ∫ z : Euc l, z a ∂μG = 0)
    (hsecond : ∀ a b : Fin l,
      ∫ z : Euc l, z a * z b ∂μZ = ∫ z : Euc l, z a * z b ∂μG)
    {M2 M4 M6 : ℝ} (hM2nn : 0 ≤ M2) (hM4nn : 0 ≤ M4) (hM6nn : 0 ≤ M6)
    (hM2Z : (∫ z : Euc l, ‖z‖ ^ 2 ∂μZ) ≤ M2)
    (hM4Z : (∫ z : Euc l, ‖z‖ ^ 4 ∂μZ) ≤ M4)
    (hM6Z : (∫ z : Euc l, ‖z‖ ^ 6 ∂μZ) ≤ M6)
    (hM2G : (∫ z : Euc l, ‖z‖ ^ 2 ∂μG) ≤ M2)
    (hM4G : (∫ z : Euc l, ‖z‖ ^ 4 ∂μG) ≤ M4)
    (hM6G : (∫ z : Euc l, ‖z‖ ^ 6 ∂μG) ≤ M6)
    (t : ℝ) :
    |(∫ x : Fin (n + 1) → Euc l,
        Real.sin (t * quadU B c d (sumNorm_v3 n s x))
          ∂(Measure.pi (fun _ : Fin (n + 1) => μZ))) -
      (∫ x : Fin (n + 1) → Euc l,
        Real.sin (t * quadU B c d (sumNorm_v3 n s x))
          ∂(Measure.pi (fun _ : Fin (n + 1) => μG)))| ≤
      ((n : ℝ) + 1) *
        (2 * ((8 * |t| ^ 3 * CB ^ 3 / d ^ 3) *
            (4 * (((M4 + 3 * M2 ^ 2) ^ (3 / 4 : ℝ)) *
                (M4 ^ (3 / 4 : ℝ) * s ^ 3)) + 4 * (M6 * s ^ 6)) +
          (12 * t ^ 2 * CB ^ 2 / d ^ 2) *
            (((M4 + 3 * M2 ^ 2) ^ (1 / 4 : ℝ)) *
                (M4 ^ (3 / 4 : ℝ) * s ^ 3) + M4 * s ^ 4))) := by
  have h := psi_quadratic_replacement_bound n s hs hs2 B hB c d hd hCBnn hCBop
    h2Z h2G h4Z h4G h6Z h6G hmeanZ hmeanG hsecond hM2nn hM4nn hM6nn
    hM2Z hM4Z hM6Z hM2G hM4G hM6G (fun y => Real.sin (t * y))
    (sin_mul_contDiff t) (fun y => Real.abs_sin_le_one (t * y))
    (by positivity : 0 ≤ t ^ 2) (by positivity : 0 ≤ |t| ^ 3)
    (abs_iteratedDeriv_two_sin_mul_le t) (abs_iteratedDeriv_three_sin_mul_le t)
  simpa [mul_comm] using h

end
end RieszChaos.PathLossMixture
