module

public import RieszChaos.ProofsB.Lead.CovInner

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

universe u

/-- The constant `c₁ = (64·81 M¹² + 64 M⁴ + 64 (M+2)⁴ M⁴)^{1/4}`. -/
lemma cov_c1 (M : ℝ) : ∃ c1 : ℝ, 0 ≤ c1 ∧
    c1 ^ 4 = 64 * 81 * M ^ 12 + 64 * M ^ 4 + 64 * (M + 2) ^ 4 * M ^ 4 := by
  have hC0 : 0 ≤ 64 * 81 * M ^ 12 + 64 * M ^ 4 + 64 * (M + 2) ^ 4 * M ^ 4 := by positivity
  refine ⟨Real.sqrt (Real.sqrt (64 * 81 * M ^ 12 + 64 * M ^ 4 + 64 * (M + 2) ^ 4 * M ^ 4)),
    Real.sqrt_nonneg _, ?_⟩
  have h1 := Real.sq_sqrt (Real.sqrt_nonneg (64 * 81 * M ^ 12 + 64 * M ^ 4 + 64 * (M + 2) ^ 4 * M ^ 4))
  have h2 := Real.sq_sqrt hC0
  calc _ = (Real.sqrt (Real.sqrt (64 * 81 * M ^ 12 + 64 * M ^ 4 + 64 * (M + 2) ^ 4 * M ^ 4)) ^ 2) ^ 2 := by
        ring
    _ = _ := by rw [h1, h2]

/-- Polarisation: the HS inner product along any basis is determined by the HS norms. -/
lemma cov_polar {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} (b : HilbertBasis ι ℝ H) {U V : H →L[ℝ] H} (hU : IsHilbertSchmidt U)
    (hV : IsHilbertSchmidt V) (hUV : IsHilbertSchmidt (U + V)) :
    hsInner b U V = (hsNorm (U + V) hUV ^ 2 - hsNorm U hU ^ 2 - hsNorm V hV ^ 2) / 2 := by
  rw [hsNorm_sq_eq_tsum_basis b hUV, hsNorm_sq_eq_tsum_basis b hU, hsNorm_sq_eq_tsum_basis b hV]
  have hfun : ∀ i, ‖(U + V) (b i)‖ ^ 2 =
      ‖U (b i)‖ ^ 2 + 2 * ⟪U (b i), V (b i)⟫_ℝ + ‖V (b i)‖ ^ 2 := by
    intro i
    rw [show (U + V) (b i) = U (b i) + V (b i) from rfl, norm_add_sq_real]
  have s1 : Summable fun i => ‖U (b i)‖ ^ 2 := ps_IsHilbertSchmidt_summable_along hU b
  have s2 : Summable fun i => ‖V (b i)‖ ^ 2 := ps_IsHilbertSchmidt_summable_along hV b
  have s3 : Summable fun i => ⟪U (b i), V (b i)⟫_ℝ := hsInner_summable b hU hV
  have hsum_eq : ∑' i, (‖U (b i)‖ ^ 2 + 2 * ⟪U (b i), V (b i)⟫_ℝ + ‖V (b i)‖ ^ 2) =
      ∑' i, ‖U (b i)‖ ^ 2 + 2 * ∑' i, ⟪U (b i), V (b i)⟫_ℝ + ∑' i, ‖V (b i)‖ ^ 2 := by
    rw [Summable.tsum_add (s1.add (s3.mul_left 2)) s2, Summable.tsum_add s1 (s3.mul_left 2),
      tsum_mul_left]
  rw [tsum_congr hfun, hsum_eq]
  unfold hsInner
  ring

/-- Basis independence of the HS inner product. -/
lemma cov_hsInner_basis_indep {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ι ι' : Type*} (b : HilbertBasis ι ℝ H) (b' : HilbertBasis ι' ℝ H)
    {U V : H →L[ℝ] H} (hU : IsHilbertSchmidt U) (hV : IsHilbertSchmidt V)
    (hUV : IsHilbertSchmidt (U + V)) : hsInner b U V = hsInner b' U V := by
  rw [cov_polar b hU hV hUV, cov_polar b' hU hV hUV]

/-- A uniform bound on finite partial sums bounds a summable series. -/
lemma cov_tsum_bound {ι : Type*} (f : ι → ℝ) (hf : Summable f) (B : ℝ)
    (h : ∀ G : Finset ι, |∑ i ∈ G, f i| ≤ B) : |∑' i, f i| ≤ B := by
  have hlim : Tendsto (fun G : Finset ι => |∑ i ∈ G, f i|) atTop (𝓝 |∑' i, f i|) :=
    (continuous_abs.tendsto _).comp hf.hasSum
  exact le_of_tendsto hlim (Eventually.of_forall h)

/-- Pairing along an eigenbasis of `J`. -/
lemma cov_E_eigen {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} (e : HilbertBasis ι ℝ H) (μ : ι → ℝ) (E J : H →L[ℝ] H)
    (he : ∀ i, J (e i) = μ i • e i) : hsInner e E J = ∑' i, μ i * ⟪E (e i), e i⟫_ℝ := by
  unfold hsInner
  refine tsum_congr (fun i => ?_)
  rw [he i, inner_smul_right]

/-- Algebraic identity `⟪(L + L† + X†X) x, x⟫ = 2⟪L x, x⟫ + ‖X x‖²`. -/
lemma cov_inner_identity {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (L X : H →L[ℝ] H) (x : H) :
    ⟪((L + ContinuousLinearMap.adjoint L) + ContinuousLinearMap.adjoint X ∘L X) x, x⟫_ℝ =
      2 * ⟪L x, x⟫_ℝ + ⟪X x, X x⟫_ℝ := by
  rw [show ((L + ContinuousLinearMap.adjoint L) + ContinuousLinearMap.adjoint X ∘L X) x =
      (L x + ContinuousLinearMap.adjoint L x) + ContinuousLinearMap.adjoint X (X x) from rfl,
    inner_add_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm (L x) x]
  ring

/-- Part (2) of the Cov remainder, with a basis `b` arbitrary (`C` depends only on `M`). -/
theorem cov_part2 {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T U : ℝ → H →L[ℝ] H} {τ M K w : ℝ} (F : LeadFamily T U τ M K w) {t : ℝ}
    (ht0 : 0 ≤ t) (htτ : t ≤ τ) (c1 : ℝ) (hc1nn : 0 ≤ c1)
    (hc1four : c1 ^ 4 = 64 * 81 * M ^ 12 + 64 * M ^ 4 + 64 * (M + 2) ^ 4 * M ^ 4)
    {ι : Type u} (b : HilbertBasis ι ℝ H) (hJ : IsHilbertSchmidt (famJ T t)) :
    |hsInner b (famA U t + famJ T t) (famJ T t)| ≤
      3 * (c1 * M ^ 2 + M ^ 2) * (K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ) := by
  obtain ⟨hE, -⟩ := cov_E_hs F ht0 htτ
  obtain ⟨ι', e, μ, he, hμ2s, hμ2eq⟩ := cov_eig (famJ T t) (cov_famJ_isSelfAdjoint T t) hJ
  have hm0 : 0 ≤ hsNorm (famJ T t) hJ := hsNorm_nonneg _ _
  obtain ⟨hL, hX⟩ := cov_inner_bound F ht0 htτ e μ he hm0 hμ2s hμ2eq.le c1 hc1nn hc1four
  have hX' : 0 ≤ K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ :=
    add_nonneg (mul_nonneg F.K_nonneg (pow_nonneg ht0 3))
      (mul_nonneg (mul_nonneg F.w_nonneg (sq_nonneg t)) hm0)
  have hC2 : 0 ≤ c1 * M ^ 2 + M ^ 2 := add_nonneg (mul_nonneg hc1nn (sq_nonneg _)) (sq_nonneg _)
  have hsumE : Summable (fun i => μ i * ⟪(famA U t + famJ T t) (e i), e i⟫_ℝ) :=
    (hsInner_summable e hE hJ).congr (fun i => by rw [he i, inner_smul_right])
  have hEid : ∀ i, ⟪(famA U t + famJ T t) (e i), e i⟫_ℝ =
      2 * ⟪((U t - 1) + famK T t) (e i), e i⟫_ℝ + ⟪(U t - 1) (e i), (U t - 1) (e i)⟫_ℝ := by
    intro i
    have h := cov_inner_identity ((U t - 1) + famK T t) (U t - 1) (e i)
    rw [← famA_add_famJ T U t] at h
    exact h
  have hsum_split : ∀ G : Finset ι', ∑ i ∈ G, μ i * ⟪(famA U t + famJ T t) (e i), e i⟫_ℝ =
      2 * ∑ i ∈ G, μ i * ⟪((U t - 1) + famK T t) (e i), e i⟫_ℝ +
        ∑ i ∈ G, μ i * ⟪(U t - 1) (e i), (U t - 1) (e i)⟫_ℝ := by
    intro G
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [hEid i]; ring)
  have hbound : ∀ G : Finset ι', |∑ i ∈ G, μ i * ⟪(famA U t + famJ T t) (e i), e i⟫_ℝ| ≤
      3 * (c1 * M ^ 2 + M ^ 2) * (K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ) := by
    intro G
    rw [hsum_split G]
    have h1 := hL G
    have h2 := hX G
    calc |2 * ∑ i ∈ G, μ i * ⟪((U t - 1) + famK T t) (e i), e i⟫_ℝ +
          ∑ i ∈ G, μ i * ⟪(U t - 1) (e i), (U t - 1) (e i)⟫_ℝ|
        ≤ |2 * ∑ i ∈ G, μ i * ⟪((U t - 1) + famK T t) (e i), e i⟫_ℝ| +
          |∑ i ∈ G, μ i * ⟪(U t - 1) (e i), (U t - 1) (e i)⟫_ℝ| := abs_add_le _ _
      _ = 2 * |∑ i ∈ G, μ i * ⟪((U t - 1) + famK T t) (e i), e i⟫_ℝ| +
          |∑ i ∈ G, μ i * ⟪(U t - 1) (e i), (U t - 1) (e i)⟫_ℝ| := by
          rw [abs_mul, abs_two]
      _ ≤ 2 * ((c1 * M ^ 2 + M ^ 2) * (K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ)) +
          (c1 * M ^ 2 + M ^ 2) * (K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ) := by
          linarith
      _ = 3 * (c1 * M ^ 2 + M ^ 2) * (K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ) := by ring
  have hUV : IsHilbertSchmidt (famA U t + famJ T t + famJ T t) :=
    RieszChaos.Proofs.hl_isHilbertSchmidt_add hE hJ
  rw [cov_hsInner_basis_indep b e hE hJ hUV, cov_E_eigen e μ _ _ he]
  exact cov_tsum_bound _ hsumE _ hbound

/-- Lead Cov remainder: the HS bounds (1)-(4) with a constant depending only on `M`. -/
theorem lead_cov_remainder {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T U : ℝ → H →L[ℝ] H) (τ K w : ℝ) (F : LeadFamily T U τ M K w) (t : ℝ), t ∈ Icc (0:ℝ) τ →
      (∃ hE : IsHilbertSchmidt (famA U t + famJ T t), hsNorm _ hE ≤ C * t ^ 2) ∧
      (∀ {ι : Type u} (b : HilbertBasis ι ℝ H) (hJ : IsHilbertSchmidt (famJ T t)),
        |hsInner b (famA U t + famJ T t) (famJ T t)| ≤
          C * (K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ)) ∧
      (∀ (hA : IsHilbertSchmidt (famA U t)) (hJ : IsHilbertSchmidt (famJ T t)),
        |hsNorm (famA U t) hA ^ 2 - hsNorm (famJ T t) hJ ^ 2| ≤
          C * (K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ + t ^ 4)) ∧
      (∀ hJ : IsHilbertSchmidt (famJ T t), IsHilbertSchmidt (famA U t)) := by
  obtain ⟨c1, hc1nn, hc1four⟩ := cov_c1 M
  have hC2 : 0 ≤ c1 * M ^ 2 + M ^ 2 := add_nonneg (mul_nonneg hc1nn (sq_nonneg _)) (sq_nonneg _)
  have hM4 : 0 ≤ M ^ 4 := by positivity
  have h9 : 0 ≤ 9 * M ^ 4 := mul_nonneg (by norm_num) hM4
  have h6 : 0 ≤ 6 * (c1 * M ^ 2 + M ^ 2) := mul_nonneg (by norm_num) hC2
  have h3 : 0 ≤ 3 * M ^ 2 := mul_nonneg (by norm_num) (sq_nonneg M)
  refine ⟨9 * M ^ 4 + 6 * (c1 * M ^ 2 + M ^ 2) + 3 * M ^ 2, by linarith, ?_⟩
  intro T U τ K w F t ht
  have ht0 : 0 ≤ t := ht.1
  have htτ : t ≤ τ := ht.2
  have hM : 0 ≤ M := by linarith [F.one_le]
  have hK := F.K_nonneg
  have hw := F.w_nonneg
  obtain ⟨hE, hEb⟩ := cov_E_hs F ht0 htτ
  set Cf : ℝ := 9 * M ^ 4 + 6 * (c1 * M ^ 2 + M ^ 2) + 3 * M ^ 2 with hCf
  have hCf3 : 3 * (c1 * M ^ 2 + M ^ 2) ≤ Cf := by rw [hCf]; linarith
  have hCf6 : 6 * (c1 * M ^ 2 + M ^ 2) ≤ Cf := by rw [hCf]; linarith
  have hCf9 : 9 * M ^ 4 ≤ Cf := by rw [hCf]; linarith
  have hCf3M : 3 * M ^ 2 ≤ Cf := by rw [hCf]; linarith
  have hCfnn : 0 ≤ Cf := by rw [hCf]; linarith
  have part2 : ∀ {ι : Type u} (b : HilbertBasis ι ℝ H) (hJ : IsHilbertSchmidt (famJ T t)),
      |hsInner b (famA U t + famJ T t) (famJ T t)| ≤
        3 * (c1 * M ^ 2 + M ^ 2) * (K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ) := by
    intro ι' b hJ
    exact cov_part2 F ht0 htτ c1 hc1nn hc1four b hJ
  refine ⟨⟨hE, ?_⟩, fun {ι'} b hJ => ?_, ?_, fun hJ => cov_famA_isHilbertSchmidt T U t hE hJ⟩
  · calc hsNorm _ hE ≤ 3 * M ^ 2 * t ^ 2 := hEb
      _ ≤ Cf * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
  · have hX' : 0 ≤ K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ :=
      add_nonneg (mul_nonneg hK (pow_nonneg ht0 3))
        (mul_nonneg (mul_nonneg hw (sq_nonneg t)) (hsNorm_nonneg _ _))
    exact (part2 b hJ).trans (mul_le_mul_of_nonneg_right hCf3 hX')
  · intro hA hJ
    obtain ⟨ι0, b0, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := H)
    have hsq := cov_hsNorm_sub_sq b0 hA hJ hE
    have hX' : 0 ≤ K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ :=
      add_nonneg (mul_nonneg hK (pow_nonneg ht0 3))
        (mul_nonneg (mul_nonneg hw (sq_nonneg t)) (hsNorm_nonneg _ _))
    have hpart := cov_part2 F ht0 htτ c1 hc1nn hc1four b0 hJ
    have hEsq : hsNorm (famA U t + famJ T t) hE ^ 2 ≤ (3 * M ^ 2 * t ^ 2) ^ 2 :=
      pow_le_pow_left₀ (hsNorm_nonneg _ _) hEb 2
    have h9t : hsNorm (famA U t + famJ T t) hE ^ 2 ≤ 9 * M ^ 4 * t ^ 4 := by
      calc _ ≤ (3 * M ^ 2 * t ^ 2) ^ 2 := hEsq
        _ = 9 * M ^ 4 * t ^ 4 := by ring
    have key : hsNorm (famA U t) hA ^ 2 - hsNorm (famJ T t) hJ ^ 2 =
        hsNorm (famA U t + famJ T t) hE ^ 2 - 2 * hsInner b0 (famA U t + famJ T t) (famJ T t) := by
      linarith [hsq]
    rw [key]
    have habs : |hsNorm (famA U t + famJ T t) hE ^ 2 - 2 * hsInner b0 (famA U t + famJ T t) (famJ T t)| ≤
        hsNorm (famA U t + famJ T t) hE ^ 2 + 2 * |hsInner b0 (famA U t + famJ T t) (famJ T t)| := by
      calc _ ≤ |hsNorm (famA U t + famJ T t) hE ^ 2| + |2 * hsInner b0 (famA U t + famJ T t) (famJ T t)| :=
            abs_sub _ _
        _ = hsNorm (famA U t + famJ T t) hE ^ 2 + 2 * |hsInner b0 (famA U t + famJ T t) (famJ T t)| := by
            rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg _)]
    have ht4 : 0 ≤ t ^ 4 := pow_nonneg ht0 4
    have hA1 : 9 * M ^ 4 * t ^ 4 ≤ Cf * t ^ 4 := mul_le_mul_of_nonneg_right hCf9 ht4
    have hA3 : 2 * (3 * (c1 * M ^ 2 + M ^ 2) * (K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ)) ≤
        Cf * (K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ) := by
      calc 2 * (3 * (c1 * M ^ 2 + M ^ 2) * (K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ))
          = (6 * (c1 * M ^ 2 + M ^ 2)) * (K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ) := by ring
        _ ≤ Cf * (K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ) :=
          mul_le_mul_of_nonneg_right hCf6 hX'
    have h2p : 2 * |hsInner b0 (famA U t + famJ T t) (famJ T t)| ≤
        2 * (3 * (c1 * M ^ 2 + M ^ 2) * (K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ)) := by
      linarith [hpart]
    have hsum : hsNorm (famA U t + famJ T t) hE ^ 2 +
        2 * |hsInner b0 (famA U t + famJ T t) (famJ T t)| ≤ Cf * t ^ 4 + Cf * (K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ) := by
      linarith [h9t, hA1, h2p, hA3]
    exact habs.trans (hsum.trans (le_of_eq (by ring)))

end RieszChaos.ProofsB
