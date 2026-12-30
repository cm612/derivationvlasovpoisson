module

public import RieszChaos.ProofsB.Lead.CovE
public import RieszChaos.ProofsB.Lead.CovEig
public import RieszChaos.ProofsB.Lead.MasFour

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped InnerProductSpace

universe u

/-- `∑ a_i⁴ ≤ (∑ a_i²)²` for nonnegative summable `f = a²`. -/
lemma cov_sum_sq {ι : Type*} (f : ι → ℝ) (hf0 : ∀ i, 0 ≤ f i) (hs : Summable f) :
    Summable (fun i => f i ^ 2) ∧ ∑' i, f i ^ 2 ≤ (∑' i, f i) ^ 2 := by
  set S := ∑' i, f i with hS
  have hle : ∀ i, f i ≤ S := fun i => hs.le_tsum i (fun j _ => hf0 j)
  have hfS : ∀ i, f i ^ 2 ≤ S * f i := by
    intro i
    have := mul_le_mul_of_nonneg_right (hle i) (hf0 i)
    nlinarith
  have hsumSf : Summable (fun i => S * f i) := hs.mul_left S
  have hsq : Summable (fun i => f i ^ 2) :=
    Summable.of_nonneg_of_le (fun i => sq_nonneg _) hfS hsumSf
  refine ⟨hsq, ?_⟩
  calc ∑' i, f i ^ 2 ≤ ∑' i, S * f i := hsq.tsum_le_tsum hfS hsumSf
    _ = S * S := by rw [tsum_mul_left]
    _ = S ^ 2 := by ring

/-- `(x + y)⁴ ≤ 8 (x⁴ + y⁴)`. -/
lemma cov_two_pow4 (x y : ℝ) : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have h2 : ((x + y) ^ 2) ^ 2 ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2), h2]

/-- `(x + y + z)⁴ ≤ 64 (x⁴ + y⁴ + z⁴)`. -/
lemma cov_three_pow4 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x + y + z) ^ 4 ≤ 64 * (x ^ 4 + y ^ 4 + z ^ 4) := by
  have h1 := cov_two_pow4 x y
  have h2 := cov_two_pow4 (x + y) z
  nlinarith [h1, h2, pow_nonneg hz 4, pow_nonneg hx 4, pow_nonneg hy 4]

/-- Decomposition of `famA` on vectors: `A x = X x + X† x + X† (X x)` with `X = U_t - 1`. -/
lemma cov_famA_apply {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (U : ℝ → H →L[ℝ] H) (t : ℝ) (x : H) :
    famA U t x = (U t - 1) x + ContinuousLinearMap.adjoint (U t - 1) x +
      ContinuousLinearMap.adjoint (U t - 1) ((U t - 1) x) := by
  unfold famA
  simp [map_sub, ContinuousLinearMap.adjoint_one]

/-- Pointwise eigenvalue bound, abstract form (no unfolding of `famA`/`famJ`). -/
lemma cov_pt_abstract {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A J X Xa : H →L[ℝ] H) (M : ℝ) (hM : 0 ≤ M)
    (hXa_n : ‖Xa‖ ≤ M + 1) (μ : ℝ) (x : H) (hx : ‖x‖ = 1) (hJx : J x = μ • x)
    (hAx : A x = X x + Xa x + Xa (X x)) :
    μ ^ 4 ≤ 64 * ‖(A + J) x‖ ^ 4 + 64 * ‖Xa x‖ ^ 4 + 64 * (M + 2) ^ 4 * ‖X x‖ ^ 4 := by
  have hmu : |μ| = ‖J x‖ := by
    rw [hJx, norm_smul, hx, mul_one, Real.norm_eq_abs]
  have hJe : J x = (A + J) x - A x := by
    show J x = (A x + J x) - A x
    abel
  have hA1 : ‖A x‖ ≤ ‖X x‖ + ‖Xa x‖ + (M + 1) * ‖X x‖ := by
    rw [hAx]
    have h2 : ‖Xa (X x)‖ ≤ (M + 1) * ‖X x‖ :=
      (Xa.le_opNorm (X x)).trans (mul_le_mul_of_nonneg_right hXa_n (norm_nonneg _))
    have h3 := norm_add_le (X x + Xa x) (Xa (X x))
    have h4 := norm_add_le (X x) (Xa x)
    linarith
  have hJ1 : ‖J x‖ ≤ ‖(A + J) x‖ + ‖A x‖ := by
    rw [hJe]
    exact norm_sub_le ((A + J) x) (A x)
  have hsplit : (M + 2) * ‖X x‖ = ‖X x‖ + (M + 1) * ‖X x‖ := by ring
  have hmu2 : |μ| ≤ ‖(A + J) x‖ + ‖Xa x‖ + (M + 2) * ‖X x‖ := by
    rw [hmu, hsplit]
    linarith [hJ1, hA1]
  have hpow4 : μ ^ 4 = |μ| ^ 4 := (Even.pow_abs ⟨2, rfl⟩ μ).symm
  have hcube := pow_le_pow_left₀ (abs_nonneg μ) hmu2 4
  have hfin := cov_three_pow4 ‖(A + J) x‖ ‖Xa x‖ ((M + 2) * ‖X x‖)
    (norm_nonneg _) (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))
  rw [mul_pow] at hfin
  rw [hpow4]
  linarith [hcube, hfin]

/-- Part (2b): the `ℓ⁴` sum of the eigenvalues of `J_t` is `≤ C₀ t⁴` in any eigenbasis. -/
theorem cov_quad {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T U : ℝ → H →L[ℝ] H} {τ M K w : ℝ} (F : LeadFamily T U τ M K w)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) {ι : Type u} (e : HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (he : ∀ i, famJ T t (e i) = μ i • e i) :
    Summable (fun i => μ i ^ 4) ∧
      ∑' i, μ i ^ 4 ≤ (64 * 81 * M ^ 12 + 64 * M ^ 4 + 64 * (M + 2) ^ 4 * M ^ 4) * t ^ 4 := by
  obtain ⟨hE, hEb⟩ := cov_E_hs F ht0 htτ
  have hmem : t ∈ Icc (0:ℝ) τ := ⟨ht0, htτ⟩
  have hM : 0 ≤ M := by linarith [F.one_le]
  have htM : t ≤ M := htτ.trans F.tau_le
  obtain ⟨hX, hXb⟩ := F.X_four t hmem
  obtain ⟨hXa, hXab⟩ := F.X_four_adj t hmem
  have hUn : ‖U t - 1‖ ≤ M + 1 := by
    have h1 := norm_sub_le (U t) (1 : H →L[ℝ] H)
    have h2 : ‖(1 : H →L[ℝ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h3 := F.U_bd t hmem
    linarith
  have hadjn : ‖ContinuousLinearMap.adjoint (U t - 1)‖ ≤ M + 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact hUn
  have hpt : ∀ i, μ i ^ 4 ≤ 64 * ‖(famA U t + famJ T t) (e i)‖ ^ 4 +
      64 * ‖ContinuousLinearMap.adjoint (U t - 1) (e i)‖ ^ 4 +
      64 * (M + 2) ^ 4 * ‖(U t - 1) (e i)‖ ^ 4 := fun i =>
    cov_pt_abstract (famA U t) (famJ T t) (U t - 1) (ContinuousLinearMap.adjoint (U t - 1)) M hM
      hadjn (μ i) (e i) (e.orthonormal.1 i) (he i) (cov_famA_apply U t (e i))
  have hnn : ∀ i, 0 ≤ μ i ^ 4 := fun i => by positivity
  have hEf : Summable fun i => ‖(famA U t + famJ T t) (e i)‖ ^ 2 :=
    ps_IsHilbertSchmidt_summable_along hE e
  have htot : ∑' i, ‖(famA U t + famJ T t) (e i)‖ ^ 2 = hsNorm (famA U t + famJ T t) hE ^ 2 :=
    (hsNorm_sq_eq_tsum_basis e hE).symm
  have hEsq' : Summable (fun i => ‖(famA U t + famJ T t) (e i)‖ ^ 4) ∧
      ∑' i, ‖(famA U t + famJ T t) (e i)‖ ^ 4 ≤ hsNorm (famA U t + famJ T t) hE ^ 4 := by
    obtain ⟨h1, h2⟩ := cov_sum_sq (fun i => ‖(famA U t + famJ T t) (e i)‖ ^ 2)
      (fun i => sq_nonneg _) hEf
    refine ⟨?_, ?_⟩
    · simpa only [← pow_mul] using h1
    · calc ∑' i, ‖(famA U t + famJ T t) (e i)‖ ^ 4
          = ∑' i, (‖(famA U t + famJ T t) (e i)‖ ^ 2) ^ 2 := tsum_congr (fun i => by ring)
        _ ≤ (∑' i, ‖(famA U t + famJ T t) (e i)‖ ^ 2) ^ 2 := h2
        _ = hsNorm (famA U t + famJ T t) hE ^ 4 := by rw [htot]; ring
  have hE_bd : ∑' i, ‖(famA U t + famJ T t) (e i)‖ ^ 4 ≤ (3 * M ^ 2 * t ^ 2) ^ 4 :=
    hEsq'.2.trans (pow_le_pow_left₀ (hsNorm_nonneg _ _) hEb 4)
  have hXa4 := mas_four_sum e hXa
  have hX4 := mas_four_sum e hX
  have hXa_bd : ∑' i, ‖ContinuousLinearMap.adjoint (U t - 1) (e i)‖ ^ 4 ≤ (M * t) ^ 4 :=
    hXa4.2.trans (pow_le_pow_left₀ (schatten4Norm_nonneg _ _) hXab 4)
  have hX_bd : ∑' i, ‖(U t - 1) (e i)‖ ^ 4 ≤ (M * t) ^ 4 :=
    hX4.2.trans (pow_le_pow_left₀ (schatten4Norm_nonneg _ _) hXb 4)
  have hg : Summable (fun i => 64 * ‖(famA U t + famJ T t) (e i)‖ ^ 4 +
      64 * ‖ContinuousLinearMap.adjoint (U t - 1) (e i)‖ ^ 4 +
      64 * (M + 2) ^ 4 * ‖(U t - 1) (e i)‖ ^ 4) :=
    ((hEsq'.1.mul_left 64).add (hXa4.1.mul_left 64)).add (hX4.1.mul_left (64 * (M + 2) ^ 4))
  have hμ4 : Summable (fun i => μ i ^ 4) := Summable.of_nonneg_of_le hnn hpt hg
  refine ⟨hμ4, ?_⟩
  have hle := hμ4.tsum_le_tsum hpt hg
  have hgsum : ∑' i, (64 * ‖(famA U t + famJ T t) (e i)‖ ^ 4 +
      64 * ‖ContinuousLinearMap.adjoint (U t - 1) (e i)‖ ^ 4 +
      64 * (M + 2) ^ 4 * ‖(U t - 1) (e i)‖ ^ 4) =
      64 * (∑' i, ‖(famA U t + famJ T t) (e i)‖ ^ 4) +
      64 * (∑' i, ‖ContinuousLinearMap.adjoint (U t - 1) (e i)‖ ^ 4) +
      64 * (M + 2) ^ 4 * (∑' i, ‖(U t - 1) (e i)‖ ^ 4) := by
    rw [Summable.tsum_add ((hEsq'.1.mul_left 64).add (hXa4.1.mul_left 64)) (hX4.1.mul_left _),
      Summable.tsum_add (hEsq'.1.mul_left 64) (hXa4.1.mul_left 64), tsum_mul_left, tsum_mul_left,
      tsum_mul_left]
  have ht4 : t ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ ht0 htM 4
  have hkey : t ^ 8 ≤ M ^ 4 * t ^ 4 := by
    calc t ^ 8 = t ^ 4 * t ^ 4 := by ring
      _ ≤ M ^ 4 * t ^ 4 := mul_le_mul_of_nonneg_right ht4 (pow_nonneg ht0 4)
  have hk : (3 * M ^ 2 * t ^ 2) ^ 4 ≤ 81 * M ^ 12 * t ^ 4 := by
    calc (3 * M ^ 2 * t ^ 2) ^ 4 = 81 * M ^ 8 * t ^ 8 := by ring
      _ ≤ 81 * M ^ 8 * (M ^ 4 * t ^ 4) := mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = 81 * M ^ 12 * t ^ 4 := by ring
  have hm : (M * t) ^ 4 = M ^ 4 * t ^ 4 := by ring
  have h1 : 64 * (∑' i, ‖(famA U t + famJ T t) (e i)‖ ^ 4) ≤ 64 * (81 * M ^ 12 * t ^ 4) := by
    have := hE_bd.trans hk
    linarith
  have h2 : 64 * (∑' i, ‖ContinuousLinearMap.adjoint (U t - 1) (e i)‖ ^ 4) ≤
      64 * (M ^ 4 * t ^ 4) := by
    rw [← hm]; linarith [hXa_bd]
  have h3 : 64 * (M + 2) ^ 4 * (∑' i, ‖(U t - 1) (e i)‖ ^ 4) ≤
      64 * (M + 2) ^ 4 * (M ^ 4 * t ^ 4) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← hm]; exact hX_bd
  have hfinal : 64 * (81 * M ^ 12 * t ^ 4) + 64 * (M ^ 4 * t ^ 4) +
      64 * (M + 2) ^ 4 * (M ^ 4 * t ^ 4) =
      (64 * 81 * M ^ 12 + 64 * M ^ 4 + 64 * (M + 2) ^ 4 * M ^ 4) * t ^ 4 := by ring
  calc ∑' i, μ i ^ 4 ≤ _ := hle
    _ = _ := hgsum
    _ ≤ _ := by linarith [h1, h2, h3, hfinal]

end RieszChaos.ProofsB
