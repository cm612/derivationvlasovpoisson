module

public import RieszChaos.ProofsB.Lead.CovPt

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped InnerProductSpace

universe u

/-- Inner product with a fixed vector commutes with the interval integral. -/
lemma cov_inner_int {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : ℝ → H) (w : H) {t : ℝ} (hg : IntervalIntegrable g volume 0 t) :
    ⟪∫ s in (0:ℝ)..t, g s, w⟫_ℝ = ∫ s in (0:ℝ)..t, ⟪g s, w⟫_ℝ := by
  have h := ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ w) hg
  rw [real_inner_comm, show (∫ s in (0:ℝ)..t, ⟪g s, w⟫_ℝ) = ∫ s in (0:ℝ)..t, ⟪w, g s⟫_ℝ from
    intervalIntegral.integral_congr (fun s _ => real_inner_comm _ _)]
  exact h.symm

/-- Finite sum of weighted interval integrals. -/
lemma cov_sum_int {ι : Type*} (G : Finset ι) {t : ℝ} (μ : ι → ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ G, IntervalIntegrable (f i) volume 0 t) :
    ∑ i ∈ G, μ i * ∫ s in (0:ℝ)..t, f i s = ∫ s in (0:ℝ)..t, ∑ i ∈ G, μ i * f i s := by
  rw [intervalIntegral.integral_finsetSum (s := G) (fun i hi => (hf i hi).const_mul (μ i))]
  exact Finset.sum_congr rfl (fun i _ => (intervalIntegral.integral_const_mul _ _).symm)

/-- A constant pointwise bound gives a bound on the interval integral. -/
lemma cov_norm_int_le {t B : ℝ} (ht0 : 0 ≤ t) (F : ℝ → ℝ) (hB : 0 ≤ B)
    (h : ∀ s ∈ Icc (0:ℝ) t, |F s| ≤ B) : |∫ s in (0:ℝ)..t, F s| ≤ B * t := by
  have key := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := B) (f := F)
    (fun s hs => by
      rw [Real.norm_eq_abs]
      have hs' : s ∈ Ioc (0:ℝ) t := by rwa [Set.uIoc_of_le ht0] at hs
      exact h s ⟨hs'.1.le, hs'.2⟩)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht0] at key
  exact key

/-- Continuity of `s ↦ (-(T s ∘ (U s - 1))) x` on `[0,t]`. -/
lemma cov_cont_L {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T U : ℝ → H →L[ℝ] H} {τ M K w : ℝ} (F : LeadFamily T U τ M K w) {t : ℝ} (htτ : t ≤ τ)
    (x : H) : ContinuousOn (fun s => (-(T s ∘L (U s - 1))) x) (Icc (0:ℝ) t) := by
  have hI : Icc (0:ℝ) t ⊆ Icc 0 τ := Icc_subset_Icc le_rfl htτ
  have hUc : ContinuousOn (fun s => U s x) (Icc (0:ℝ) t) := (F.U_cont x).mono hI
  have hTc0 : ContinuousOn T (Icc (0:ℝ) t) := F.T_cont.mono hI
  have hsub : ContinuousOn (fun s => (U s - 1) x) (Icc (0:ℝ) t) := by
    refine (hUc.sub (continuousOn_const (c := x))).congr (fun s _ => ?_)
    simp
  have hTc : ContinuousOn (fun s => T s ((U s - 1) x)) (Icc (0:ℝ) t) :=
    hTc0.clm_apply hsub
  refine (hTc.neg).congr (fun s _ => ?_)
  simp

/-- Continuity of `s ↦ (-(T s ∘ U s)) x` on `[0,t]`. -/
lemma cov_cont_H {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T U : ℝ → H →L[ℝ] H} {τ M K w : ℝ} (F : LeadFamily T U τ M K w) {t : ℝ} (htτ : t ≤ τ)
    (x : H) : ContinuousOn (fun s => (-(T s ∘L U s)) x) (Icc (0:ℝ) t) := by
  have hI : Icc (0:ℝ) t ⊆ Icc 0 τ := Icc_subset_Icc le_rfl htτ
  have hUc : ContinuousOn (fun s => U s x) (Icc (0:ℝ) t) := (F.U_cont x).mono hI
  have hTc0 : ContinuousOn T (Icc (0:ℝ) t) := F.T_cont.mono hI
  refine ((hTc0.clm_apply hUc).neg).congr (fun s _ => ?_)
  simp

/-- Volterra representation `(U_t - 1 + K_t) x = ∫_0^t -(T_s (U_s - 1)) x ds`. -/
lemma cov_L_rep {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T U : ℝ → H →L[ℝ] H} {τ M K w : ℝ} (F : LeadFamily T U τ M K w) {t : ℝ} (ht0 : 0 ≤ t)
    (htτ : t ≤ τ) (x : H) :
    ((U t - 1) + famK T t) x = ∫ s in (0:ℝ)..t, (-(T s ∘L (U s - 1))) x := by
  have hI : Icc (0:ℝ) t ⊆ Icc 0 τ := Icc_subset_Icc le_rfl htτ
  have hTc0 : ContinuousOn T (Icc (0:ℝ) t) := F.T_cont.mono hI
  have hUc : ContinuousOn (fun s => U s x) (Icc (0:ℝ) t) := (F.U_cont x).mono hI
  have hopint : IntervalIntegrable T volume 0 t := hTc0.intervalIntegrable_of_Icc ht0
  have hK : (famK T t) x = ∫ r in (0:ℝ)..t, T r x := by
    unfold famK
    rw [ContinuousLinearMap.intervalIntegral_apply hopint x]
  have hint1 : IntervalIntegrable (fun r => T r x) volume 0 t :=
    (hTc0.clm_apply continuousOn_const).intervalIntegrable_of_Icc ht0
  have hint2 : IntervalIntegrable (fun r => T r (U r x)) volume 0 t :=
    (hTc0.clm_apply hUc).intervalIntegrable_of_Icc ht0
  have hU := F.U_eq t ⟨ht0, htτ⟩ x
  have hR : (fun s => (-(T s ∘L (U s - 1))) x) = fun s => T s x - T s (U s x) := by
    funext s
    simp
  have hLx : ((U t - 1) + famK T t) x = (U t x - x) + famK T t x := by simp
  rw [hLx, hK, hR, intervalIntegral.integral_sub hint1 hint2, hU]
  abel

/-- Representation `(U_t - 1) x = ∫_0^t -(T_s U_s) x ds`. -/
lemma cov_X_rep {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T U : ℝ → H →L[ℝ] H} {τ M K w : ℝ} (F : LeadFamily T U τ M K w) {t : ℝ} (ht0 : 0 ≤ t)
    (htτ : t ≤ τ) (x : H) :
    (U t - 1) x = ∫ s in (0:ℝ)..t, (-(T s ∘L U s)) x := by
  have hU := F.U_eq t ⟨ht0, htτ⟩ x
  have hI : Icc (0:ℝ) t ⊆ Icc 0 τ := Icc_subset_Icc le_rfl htτ
  have hUc : ContinuousOn (fun s => U s x) (Icc (0:ℝ) t) := (F.U_cont x).mono hI
  have hTc0 : ContinuousOn T (Icc (0:ℝ) t) := F.T_cont.mono hI
  have hneg : (∫ s in (0:ℝ)..t, (-(T s ∘L U s)) x) = -∫ s in (0:ℝ)..t, T s (U s x) := by
    rw [← intervalIntegral.integral_neg]
    rfl
  have hX : (U t - 1) x = U t x - x := by simp
  rw [hX, hneg, hU]
  abel

/-- Per-time bound on the `L`-pairing: `|∑_G μ ⟪(T∘X) e, e⟫| ≤ a y K + m w y`. -/
theorem cov_split_L {ι : Type u} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : HilbertBasis ι ℝ H) (μ : ι → ℝ) {m K w a y : ℝ}
    (hm0 : 0 ≤ m) (hμ2s : Summable fun i => μ i ^ 2) (hm : ∑' i, μ i ^ 2 ≤ m ^ 2)
    (ha : 0 ≤ a) (hy : 0 ≤ y) (hμ4 : Summable fun i => μ i ^ 4) (hμa : ∑' i, μ i ^ 4 ≤ a ^ 4)
    (hw : 0 ≤ w)
    (T X P R : H →L[ℝ] H) (hT : T = P + R) (hP : IsHilbertSchmidt P) (hPK : hsNorm P hP ≤ K)
    (hR : IsSchatten4 R) (hRw : schatten4Norm R hR ≤ w)
    (hX : IsSchatten4 X) (hXy : schatten4Norm X hX ≤ y) (G : Finset ι) :
    |∑ i ∈ G, μ i * ⟪(T ∘L X) (e i), e i⟫_ℝ| ≤ a * y * K + m * (w * y) := by
  have hXs := mas_four_sum e hX
  have hXb : ∑' i, ‖X (e i)‖ ^ 4 ≤ y ^ 4 :=
    hXs.2.trans (pow_le_pow_left₀ (schatten4Norm_nonneg _ _) hXy 4)
  have hsplitX : ∀ i, ⟪(T ∘L X) (e i), e i⟫_ℝ =
      ⟪(P ∘L X) (e i), e i⟫_ℝ + ⟪(R ∘L X) (e i), e i⟫_ℝ := by
    intro i
    rw [hT, ContinuousLinearMap.add_comp]
    exact inner_add_left _ _ _
  have hsum_eq : ∑ i ∈ G, μ i * ⟪(T ∘L X) (e i), e i⟫_ℝ =
      ∑ i ∈ G, μ i * ⟪(P ∘L X) (e i), e i⟫_ℝ + ∑ i ∈ G, μ i * ⟪(R ∘L X) (e i), e i⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [hsplitX i]; ring)
  rw [hsum_eq]
  have h1 := cov_pt_P_Y e μ X P hP hμ4 hXs.1 ha hy hμa hXb G
  have h1' := h1.trans (mul_le_mul_of_nonneg_left hPK (mul_nonneg ha hy))
  have h2 := cov_pt_R_Y e μ hm0 hμ2s hm R X hR hX G
  have h2' := h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul hRw hXy (schatten4Norm_nonneg _ _) hw) hm0)
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ a * y * K + m * (w * y) := add_le_add h1' h2'

/-- Per-time bound on the `X`-pairing: `|∑_G μ ⟪(T∘V) e, Z e⟫| ≤ a z M K + m z (w M)`. -/
theorem cov_split_V {ι : Type u} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : HilbertBasis ι ℝ H) (μ : ι → ℝ) {m K w a z Mv : ℝ}
    (hm0 : 0 ≤ m) (hμ2s : Summable fun i => μ i ^ 2) (hm : ∑' i, μ i ^ 2 ≤ m ^ 2)
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hMv : 0 ≤ Mv) (hμ4 : Summable fun i => μ i ^ 4)
    (hμa : ∑' i, μ i ^ 4 ≤ a ^ 4) (hK : 0 ≤ K) (hw : 0 ≤ w)
    (T V P R Z : H →L[ℝ] H) (hT : T = P + R) (hP : IsHilbertSchmidt P) (hPK : hsNorm P hP ≤ K)
    (hR : IsSchatten4 R) (hRw : schatten4Norm R hR ≤ w)
    (hV : ‖V‖ ≤ Mv) (hZs : Summable fun i => ‖Z (e i)‖ ^ 4) {zz : ℝ} (hzb : ∑' i, ‖Z (e i)‖ ^ 4 ≤ zz ^ 4)
    (hzz : zz = z) (G : Finset ι) :
    |∑ i ∈ G, μ i * ⟪(T ∘L V) (e i), Z (e i)⟫_ℝ| ≤ a * z * Mv * K + m * (z * (w * Mv)) := by
  have hsplitV : ∀ i, ⟪(T ∘L V) (e i), Z (e i)⟫_ℝ =
      ⟪(P ∘L V) (e i), Z (e i)⟫_ℝ + ⟪(R ∘L V) (e i), Z (e i)⟫_ℝ := by
    intro i
    rw [hT, ContinuousLinearMap.add_comp]
    exact inner_add_left _ _ _
  have hsum_eq : ∑ i ∈ G, μ i * ⟪(T ∘L V) (e i), Z (e i)⟫_ℝ =
      ∑ i ∈ G, μ i * ⟪(P ∘L V) (e i), Z (e i)⟫_ℝ + ∑ i ∈ G, μ i * ⟪(R ∘L V) (e i), Z (e i)⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [hsplitV i]; ring)
  rw [hsum_eq]
  subst hzz
  have h1 := cov_pt_P_V_Z e μ V P Z hP hμ4 hZs ha hz hμa hzb G
  have hA : a * zz * ‖V‖ * hsNorm P hP ≤ a * zz * Mv * K := by
    have h := mul_le_mul_of_nonneg_left hV (mul_nonneg ha hz)
    exact mul_le_mul h hPK (hsNorm_nonneg _ _) (mul_nonneg (mul_nonneg ha hz) hMv)
  have h2 := cov_pt_R_V_Z e μ hm0 hμ2s hm V R Z hR hZs hz hzb G
  have h2' : m * (zz * (schatten4Norm R hR * ‖V‖)) ≤ m * (zz * (w * Mv)) := by
    apply mul_le_mul_of_nonneg_left _ hm0
    apply mul_le_mul_of_nonneg_left _ hz
    exact mul_le_mul hRw hV (norm_nonneg _) hw
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ a * zz * Mv * K + m * (zz * (w * Mv)) := add_le_add (h1.trans hA) (h2.trans h2')



/-- Elementary constant comparison, first pairing. -/
lemma cov_ineq1 {M K w m t c1 : ℝ} (hM1 : 1 ≤ M) (hK : 0 ≤ K) (hw : 0 ≤ w) (hm : 0 ≤ m)
    (ht : 0 ≤ t) (hc : 0 ≤ c1) :
    (c1 * t * (M * t) * K + m * (w * (M * t))) * t ≤
      (c1 * M ^ 2 + M ^ 2) * (K * t ^ 3 + w * t ^ 2 * m) := by
  have hMM : M ≤ M ^ 2 := by nlinarith
  have f1 : (c1 * K * t ^ 3) * M ≤ (c1 * K * t ^ 3) * M ^ 2 :=
    mul_le_mul_of_nonneg_left hMM (mul_nonneg (mul_nonneg hc hK) (pow_nonneg ht 3))
  have f2 : (m * w * t ^ 2) * M ≤ (m * w * t ^ 2) * M ^ 2 :=
    mul_le_mul_of_nonneg_left hMM (mul_nonneg (mul_nonneg hm hw) (sq_nonneg t))
  have f3 : 0 ≤ c1 * M ^ 2 * (w * t ^ 2 * m) :=
    mul_nonneg (mul_nonneg hc (sq_nonneg M)) (mul_nonneg (mul_nonneg hw (sq_nonneg t)) hm)
  have f4 : 0 ≤ M ^ 2 * (K * t ^ 3) := mul_nonneg (sq_nonneg M) (mul_nonneg hK (pow_nonneg ht 3))
  nlinarith [f1, f2, f3, f4]

/-- Elementary constant comparison, second pairing. -/
lemma cov_ineq2 {M K w m t c1 : ℝ} (hM1 : 1 ≤ M) (hK : 0 ≤ K) (hw : 0 ≤ w) (hm : 0 ≤ m)
    (ht : 0 ≤ t) (hc : 0 ≤ c1) :
    (c1 * t * (M * t) * M * K + m * ((M * t) * (w * M))) * t ≤
      (c1 * M ^ 2 + M ^ 2) * (K * t ^ 3 + w * t ^ 2 * m) := by
  have f3 : 0 ≤ c1 * M ^ 2 * (w * t ^ 2 * m) :=
    mul_nonneg (mul_nonneg hc (sq_nonneg M)) (mul_nonneg (mul_nonneg hw (sq_nonneg t)) hm)
  have f4 : 0 ≤ M ^ 2 * (K * t ^ 3) := mul_nonneg (sq_nonneg M) (mul_nonneg hK (pow_nonneg ht 3))
  nlinarith [f3, f4]

/-- Part (2d): the two finite pairings are bounded by `C (K t³ + w t² m)`, `C = c₁ M² + M²`
with `c₁⁴ = 64·81 M¹² + 64 M⁴ + 64 (M+2)⁴ M⁴`. -/
theorem cov_inner_bound {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T U : ℝ → H →L[ℝ] H} {τ M K w : ℝ} (F : LeadFamily T U τ M K w)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) {ι : Type u} (e : HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (he : ∀ i, famJ T t (e i) = μ i • e i) {m : ℝ} (hm0 : 0 ≤ m)
    (hμ2s : Summable fun i => μ i ^ 2) (hm : ∑' i, μ i ^ 2 ≤ m ^ 2)
    (c1 : ℝ) (hc1nn : 0 ≤ c1)
    (hc1four : c1 ^ 4 = 64 * 81 * M ^ 12 + 64 * M ^ 4 + 64 * (M + 2) ^ 4 * M ^ 4) :
    (∀ G : Finset ι, |∑ i ∈ G, μ i * ⟪((U t - 1) + famK T t) (e i), e i⟫_ℝ| ≤
        (c1 * M ^ 2 + M ^ 2) * (K * t ^ 3 + w * t ^ 2 * m)) ∧
      (∀ G : Finset ι, |∑ i ∈ G, μ i * ⟪(U t - 1) (e i), (U t - 1) (e i)⟫_ℝ| ≤
        (c1 * M ^ 2 + M ^ 2) * (K * t ^ 3 + w * t ^ 2 * m)) := by
  have hmem : t ∈ Icc (0:ℝ) τ := ⟨ht0, htτ⟩
  have hM : 0 ≤ M := by linarith [F.one_le]
  have hM1 : 1 ≤ M := F.one_le
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hK : 0 ≤ K := F.K_nonneg
  have hw : 0 ≤ w := F.w_nonneg
  have hC0 : 0 ≤ 64 * 81 * M ^ 12 + 64 * M ^ 4 + 64 * (M + 2) ^ 4 * M ^ 4 := by positivity
  obtain ⟨hμ4s, hμ4b⟩ := cov_quad F ht0 htτ e μ he
  have hua : ∑' i, μ i ^ 4 ≤ (c1 * t) ^ 4 := by
    rw [mul_pow, hc1four]; exact hμ4b
  have ha : 0 ≤ c1 * t := mul_nonneg hc1nn ht0
  have hMt : 0 ≤ M * t := mul_nonneg hM ht0
  have hCnn : 0 ≤ c1 * M ^ 2 + M ^ 2 := add_nonneg (mul_nonneg hc1nn (sq_nonneg _)) (sq_nonneg _)
  refine ⟨?_, ?_⟩
  · -- the L-pairing
    intro G
    have hcont_i : ∀ i, IntervalIntegrable (fun s => (-(T s ∘L (U s - 1))) (e i)) volume 0 t :=
      fun i => (cov_cont_L F htτ (e i)).intervalIntegrable_of_Icc ht0
    have hcont_ip : ∀ i, IntervalIntegrable
        (fun s => ⟪(-(T s ∘L (U s - 1))) (e i), e i⟫_ℝ) volume 0 t := fun i =>
      ((cov_cont_L F htτ (e i)).inner continuousOn_const).intervalIntegrable_of_Icc ht0
    have hpair : ∀ i, ⟪((U t - 1) + famK T t) (e i), e i⟫_ℝ =
        ∫ s in (0:ℝ)..t, ⟪(-(T s ∘L (U s - 1))) (e i), e i⟫_ℝ := by
      intro i
      have h := cov_inner_int (fun s => (-(T s ∘L (U s - 1))) (e i)) (e i) (hcont_i i)
      rw [← cov_L_rep F ht0 htτ (e i)] at h
      exact h
    have hsum : ∑ i ∈ G, μ i * ⟪((U t - 1) + famK T t) (e i), e i⟫_ℝ =
        ∫ s in (0:ℝ)..t, ∑ i ∈ G, μ i * ⟪(-(T s ∘L (U s - 1))) (e i), e i⟫_ℝ := by
      rw [Finset.sum_congr rfl (fun i _ => by rw [hpair i])]
      exact cov_sum_int G μ (fun i s => ⟪(-(T s ∘L (U s - 1))) (e i), e i⟫_ℝ)
        (fun i _ => hcont_ip i)
    rw [hsum]
    have hB : 0 ≤ c1 * t * (M * t) * K + m * (w * (M * t)) :=
      add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc1nn ht0) hMt) hK)
        (mul_nonneg hm0 (mul_nonneg hw hMt))
    have hpt : ∀ s ∈ Icc (0:ℝ) t, |∑ i ∈ G, μ i * ⟪(-(T s ∘L (U s - 1))) (e i), e i⟫_ℝ| ≤
        c1 * t * (M * t) * K + m * (w * (M * t)) := by
      intro s hs
      have hsτ : s ∈ Icc (0:ℝ) τ := ⟨hs.1, hs.2.trans htτ⟩
      obtain ⟨P, R, hT, ⟨hP, hPK⟩, ⟨hR, hRw⟩⟩ := F.split s hsτ
      obtain ⟨hXs, hXsb⟩ := F.X_four s hsτ
      have hy : schatten4Norm (U s - 1) hXs ≤ M * t :=
        hXsb.trans (mul_le_mul_of_nonneg_left hs.2 hM)
      have key := cov_split_L e μ hm0 hμ2s hm ha hMt hμ4s hua hw (T s) (U s - 1) P R hT hP hPK
        hR hRw hXs hy G
      have hneg : ∑ i ∈ G, μ i * ⟪(-(T s ∘L (U s - 1))) (e i), e i⟫_ℝ =
          -∑ i ∈ G, μ i * ⟪(T s ∘L (U s - 1)) (e i), e i⟫_ℝ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [show ((-(T s ∘L (U s - 1))) (e i)) = -((T s ∘L (U s - 1)) (e i)) from rfl,
          inner_neg_left]
        ring
      rw [hneg, abs_neg]
      exact key
    have hint := cov_norm_int_le ht0 _ hB hpt
    exact hint.trans (cov_ineq1 hM1 hK hw hm0 ht0 hc1nn)
  · -- the X-pairing
    intro G
    have hcont_i : ∀ i, IntervalIntegrable (fun s => (-(T s ∘L U s)) (e i)) volume 0 t :=
      fun i => (cov_cont_H F htτ (e i)).intervalIntegrable_of_Icc ht0
    have hcont_ip : ∀ i, IntervalIntegrable
        (fun s => ⟪(-(T s ∘L U s)) (e i), (U t - 1) (e i)⟫_ℝ) volume 0 t := fun i =>
      ((cov_cont_H F htτ (e i)).inner continuousOn_const).intervalIntegrable_of_Icc ht0
    have hpair : ∀ i, ⟪(U t - 1) (e i), (U t - 1) (e i)⟫_ℝ =
        ∫ s in (0:ℝ)..t, ⟪(-(T s ∘L U s)) (e i), (U t - 1) (e i)⟫_ℝ := by
      intro i
      have h := cov_inner_int (fun s => (-(T s ∘L U s)) (e i)) ((U t - 1) (e i)) (hcont_i i)
      rw [← cov_X_rep F ht0 htτ (e i)] at h
      exact h
    have hsum : ∑ i ∈ G, μ i * ⟪(U t - 1) (e i), (U t - 1) (e i)⟫_ℝ =
        ∫ s in (0:ℝ)..t, ∑ i ∈ G, μ i * ⟪(-(T s ∘L U s)) (e i), (U t - 1) (e i)⟫_ℝ := by
      rw [Finset.sum_congr rfl (fun i _ => by rw [hpair i])]
      exact cov_sum_int G μ (fun i s => ⟪(-(T s ∘L U s)) (e i), (U t - 1) (e i)⟫_ℝ)
        (fun i _ => hcont_ip i)
    rw [hsum]
    have hZ := F.X_four t hmem
    obtain ⟨hXt, hXtb⟩ := hZ
    have hZs : Summable fun i => ‖(U t - 1) (e i)‖ ^ 4 := (mas_four_sum e hXt).1
    have hzb : ∑' i, ‖(U t - 1) (e i)‖ ^ 4 ≤ (M * t) ^ 4 :=
      (mas_four_sum e hXt).2.trans (pow_le_pow_left₀ (schatten4Norm_nonneg _ _) hXtb 4)
    have hB : 0 ≤ c1 * t * (M * t) * M * K + m * ((M * t) * (w * M)) :=
      add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc1nn ht0) hMt) hM) hK)
        (mul_nonneg hm0 (mul_nonneg hMt (mul_nonneg hw hM)))
    have hpt : ∀ s ∈ Icc (0:ℝ) t, |∑ i ∈ G, μ i * ⟪(-(T s ∘L U s)) (e i), (U t - 1) (e i)⟫_ℝ| ≤
        c1 * t * (M * t) * M * K + m * ((M * t) * (w * M)) := by
      intro s hs
      have hsτ : s ∈ Icc (0:ℝ) τ := ⟨hs.1, hs.2.trans htτ⟩
      obtain ⟨P, R, hT, ⟨hP, hPK⟩, ⟨hR, hRw⟩⟩ := F.split s hsτ
      have hV : ‖U s‖ ≤ M := F.U_bd s hsτ
      have key := cov_split_V e μ hm0 hμ2s hm ha hMt hM hμ4s hua hK hw (T s) (U s) P R
        (U t - 1) hT hP hPK hR hRw hV hZs hzb rfl G
      have hneg : ∑ i ∈ G, μ i * ⟪(-(T s ∘L U s)) (e i), (U t - 1) (e i)⟫_ℝ =
          -∑ i ∈ G, μ i * ⟪(T s ∘L U s) (e i), (U t - 1) (e i)⟫_ℝ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [show ((-(T s ∘L U s)) (e i)) = -((T s ∘L U s) (e i)) from rfl, inner_neg_left]
        ring
      rw [hneg, abs_neg]
      calc _ ≤ _ := key
        _ = c1 * t * (M * t) * M * K + m * ((M * t) * (w * M)) := by ring
    have hint := cov_norm_int_le ht0 _ hB hpt
    exact hint.trans (cov_ineq2 hM1 hK hw hm0 ht0 hc1nn)

end RieszChaos.ProofsB
