module

public import RieszChaos.ProofsB.Lead.CovFinal

/-! # Two-time cross pairing `⟨A_v + J_v, J_s⟩` (prefix `sdfc_`, C3a)

Abstract version of the second clause of `lead_cov_remainder`: the pairing is taken in an eigenbasis
of `J_s` (eigen-time `s`), while the evolution is at time `v ≥ s`.  The integration variable runs over
`[0,v]`, the quartic bound of the eigenvalues uses `s`. -/

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

universe u

/-- Elementary constant comparison, first pairing (integrated over `[0,v]`). -/
lemma sdfc_ineq1 {M K w m s v c1 : ℝ} (hM1 : 1 ≤ M) (hK : 0 ≤ K) (hw : 0 ≤ w) (hm : 0 ≤ m)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hc : 0 ≤ c1) :
    (c1 * s * (M * v) * K + m * (w * (M * v))) * v ≤
      (c1 * M ^ 2 + M ^ 2) * (K * s * v ^ 2 + w * v ^ 2 * m) := by
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hX : 0 ≤ K * s * v ^ 2 := by positivity
  have hY : 0 ≤ w * v ^ 2 * m := by positivity
  have e1 : (c1 * s * (M * v) * K + m * (w * (M * v))) * v =
      c1 * M * (K * s * v ^ 2) + M * (w * v ^ 2 * m) := by ring
  rw [e1]
  have h1 : c1 * M * (K * s * v ^ 2) ≤ c1 * M ^ 2 * (K * s * v ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMM hc) hX
  have h2 : M * (w * v ^ 2 * m) ≤ M ^ 2 * (w * v ^ 2 * m) :=
    mul_le_mul_of_nonneg_right hMM hY
  nlinarith [mul_nonneg (mul_nonneg hc (sq_nonneg M)) hY, mul_nonneg (sq_nonneg M) hX]

/-- Elementary constant comparison, second pairing (integrated over `[0,v]`). -/
lemma sdfc_ineq2 {M K w m s v c1 : ℝ} (hM1 : 1 ≤ M) (hK : 0 ≤ K) (hw : 0 ≤ w) (hm : 0 ≤ m)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hc : 0 ≤ c1) :
    (c1 * s * (M * v) * M * K + m * ((M * v) * (w * M))) * v ≤
      (c1 * M ^ 2 + M ^ 2) * (K * s * v ^ 2 + w * v ^ 2 * m) := by
  have hX : 0 ≤ K * s * v ^ 2 := by positivity
  have hY : 0 ≤ w * v ^ 2 * m := by positivity
  have e1 : (c1 * s * (M * v) * M * K + m * ((M * v) * (w * M))) * v =
      c1 * M ^ 2 * (K * s * v ^ 2) + M ^ 2 * (w * v ^ 2 * m) := by ring
  rw [e1]
  nlinarith [mul_nonneg (mul_nonneg hc (sq_nonneg M)) hY, mul_nonneg (sq_nonneg M) hX,
    mul_nonneg (mul_nonneg hc (sq_nonneg M)) hX, mul_nonneg (sq_nonneg M) hY]

/-- Two-time version of `cov_inner_bound`: the eigenbasis `e` of `J_s`, the evolution at time `v`. -/
theorem sdfc_inner_bound {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T U : ℝ → H →L[ℝ] H} {τ M K w : ℝ} (F : LeadFamily T U τ M K w)
    {s v : ℝ} (hs0 : 0 ≤ s) (hsv : s ≤ v) (hvτ : v ≤ τ) {ι : Type u} (e : HilbertBasis ι ℝ H)
    (μ : ι → ℝ) (he : ∀ i, famJ T s (e i) = μ i • e i) {m : ℝ} (hm0 : 0 ≤ m)
    (hμ2s : Summable fun i => μ i ^ 2) (hm : ∑' i, μ i ^ 2 ≤ m ^ 2)
    (c1 : ℝ) (hc1nn : 0 ≤ c1)
    (hc1four : c1 ^ 4 = 64 * 81 * M ^ 12 + 64 * M ^ 4 + 64 * (M + 2) ^ 4 * M ^ 4) :
    (∀ G : Finset ι, |∑ i ∈ G, μ i * ⟪((U v - 1) + famK T v) (e i), e i⟫_ℝ| ≤
        (c1 * M ^ 2 + M ^ 2) * (K * s * v ^ 2 + w * v ^ 2 * m)) ∧
      (∀ G : Finset ι, |∑ i ∈ G, μ i * ⟪(U v - 1) (e i), (U v - 1) (e i)⟫_ℝ| ≤
        (c1 * M ^ 2 + M ^ 2) * (K * s * v ^ 2 + w * v ^ 2 * m)) := by
  have ht0 : 0 ≤ v := hs0.trans hsv
  have hmem : v ∈ Icc (0:ℝ) τ := ⟨ht0, hvτ⟩
  have hM : 0 ≤ M := by linarith [F.one_le]
  have hM1 : 1 ≤ M := F.one_le
  have hK : 0 ≤ K := F.K_nonneg
  have hw : 0 ≤ w := F.w_nonneg
  obtain ⟨hμ4s, hμ4b⟩ := cov_quad F hs0 (hsv.trans hvτ) e μ he
  have hua : ∑' i, μ i ^ 4 ≤ (c1 * s) ^ 4 := by
    rw [mul_pow, hc1four]; exact hμ4b
  have ha : 0 ≤ c1 * s := mul_nonneg hc1nn hs0
  have hMv : 0 ≤ M * v := mul_nonneg hM ht0
  have hCnn : 0 ≤ c1 * M ^ 2 + M ^ 2 := add_nonneg (mul_nonneg hc1nn (sq_nonneg _)) (sq_nonneg _)
  refine ⟨?_, ?_⟩
  · -- the L-pairing
    intro G
    have hcont_i : ∀ i, IntervalIntegrable (fun r => (-(T r ∘L (U r - 1))) (e i)) volume 0 v :=
      fun i => (cov_cont_L F hvτ (e i)).intervalIntegrable_of_Icc ht0
    have hcont_ip : ∀ i, IntervalIntegrable
        (fun r => ⟪(-(T r ∘L (U r - 1))) (e i), e i⟫_ℝ) volume 0 v := fun i =>
      ((cov_cont_L F hvτ (e i)).inner continuousOn_const).intervalIntegrable_of_Icc ht0
    have hpair : ∀ i, ⟪((U v - 1) + famK T v) (e i), e i⟫_ℝ =
        ∫ r in (0:ℝ)..v, ⟪(-(T r ∘L (U r - 1))) (e i), e i⟫_ℝ := by
      intro i
      have h := cov_inner_int (fun r => (-(T r ∘L (U r - 1))) (e i)) (e i) (hcont_i i)
      rw [← cov_L_rep F ht0 hvτ (e i)] at h
      exact h
    have hsum : ∑ i ∈ G, μ i * ⟪((U v - 1) + famK T v) (e i), e i⟫_ℝ =
        ∫ r in (0:ℝ)..v, ∑ i ∈ G, μ i * ⟪(-(T r ∘L (U r - 1))) (e i), e i⟫_ℝ := by
      rw [Finset.sum_congr rfl (fun i _ => by rw [hpair i])]
      exact cov_sum_int G μ (fun i r => ⟪(-(T r ∘L (U r - 1))) (e i), e i⟫_ℝ)
        (fun i _ => hcont_ip i)
    rw [hsum]
    have hB : 0 ≤ c1 * s * (M * v) * K + m * (w * (M * v)) :=
      add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc1nn hs0) hMv) hK)
        (mul_nonneg hm0 (mul_nonneg hw hMv))
    have hpt : ∀ r ∈ Icc (0:ℝ) v, |∑ i ∈ G, μ i * ⟪(-(T r ∘L (U r - 1))) (e i), e i⟫_ℝ| ≤
        c1 * s * (M * v) * K + m * (w * (M * v)) := by
      intro r hr
      have hrτ : r ∈ Icc (0:ℝ) τ := ⟨hr.1, hr.2.trans hvτ⟩
      obtain ⟨P, R, hT, ⟨hP, hPK⟩, ⟨hR, hRw⟩⟩ := F.split r hrτ
      obtain ⟨hXr, hXrb⟩ := F.X_four r hrτ
      have hy : schatten4Norm (U r - 1) hXr ≤ M * v :=
        hXrb.trans (mul_le_mul_of_nonneg_left hr.2 hM)
      have key := cov_split_L e μ hm0 hμ2s hm ha hMv hμ4s hua hw (T r) (U r - 1) P R hT hP hPK
        hR hRw hXr hy G
      have hneg : ∑ i ∈ G, μ i * ⟪(-(T r ∘L (U r - 1))) (e i), e i⟫_ℝ =
          -∑ i ∈ G, μ i * ⟪(T r ∘L (U r - 1)) (e i), e i⟫_ℝ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [show ((-(T r ∘L (U r - 1))) (e i)) = -((T r ∘L (U r - 1)) (e i)) from rfl,
          inner_neg_left]
        ring
      rw [hneg, abs_neg]
      exact key
    have hint := cov_norm_int_le ht0 _ hB hpt
    exact hint.trans (sdfc_ineq1 hM1 hK hw hm0 hs0 ht0 hc1nn)
  · -- the X-pairing
    intro G
    have hcont_i : ∀ i, IntervalIntegrable (fun r => (-(T r ∘L U r)) (e i)) volume 0 v :=
      fun i => (cov_cont_H F hvτ (e i)).intervalIntegrable_of_Icc ht0
    have hcont_ip : ∀ i, IntervalIntegrable
        (fun r => ⟪(-(T r ∘L U r)) (e i), (U v - 1) (e i)⟫_ℝ) volume 0 v := fun i =>
      ((cov_cont_H F hvτ (e i)).inner continuousOn_const).intervalIntegrable_of_Icc ht0
    have hpair : ∀ i, ⟪(U v - 1) (e i), (U v - 1) (e i)⟫_ℝ =
        ∫ r in (0:ℝ)..v, ⟪(-(T r ∘L U r)) (e i), (U v - 1) (e i)⟫_ℝ := by
      intro i
      have h := cov_inner_int (fun r => (-(T r ∘L U r)) (e i)) ((U v - 1) (e i)) (hcont_i i)
      rw [← cov_X_rep F ht0 hvτ (e i)] at h
      exact h
    have hsum : ∑ i ∈ G, μ i * ⟪(U v - 1) (e i), (U v - 1) (e i)⟫_ℝ =
        ∫ r in (0:ℝ)..v, ∑ i ∈ G, μ i * ⟪(-(T r ∘L U r)) (e i), (U v - 1) (e i)⟫_ℝ := by
      rw [Finset.sum_congr rfl (fun i _ => by rw [hpair i])]
      exact cov_sum_int G μ (fun i r => ⟪(-(T r ∘L U r)) (e i), (U v - 1) (e i)⟫_ℝ)
        (fun i _ => hcont_ip i)
    rw [hsum]
    obtain ⟨hXt, hXtb⟩ := F.X_four v hmem
    have hZs : Summable fun i => ‖(U v - 1) (e i)‖ ^ 4 := (mas_four_sum e hXt).1
    have hzb : ∑' i, ‖(U v - 1) (e i)‖ ^ 4 ≤ (M * v) ^ 4 :=
      (mas_four_sum e hXt).2.trans (pow_le_pow_left₀ (schatten4Norm_nonneg _ _) hXtb 4)
    have hB : 0 ≤ c1 * s * (M * v) * M * K + m * ((M * v) * (w * M)) :=
      add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc1nn hs0) hMv) hM) hK)
        (mul_nonneg hm0 (mul_nonneg hMv (mul_nonneg hw hM)))
    have hpt : ∀ r ∈ Icc (0:ℝ) v, |∑ i ∈ G, μ i * ⟪(-(T r ∘L U r)) (e i), (U v - 1) (e i)⟫_ℝ| ≤
        c1 * s * (M * v) * M * K + m * ((M * v) * (w * M)) := by
      intro r hr
      have hrτ : r ∈ Icc (0:ℝ) τ := ⟨hr.1, hr.2.trans hvτ⟩
      obtain ⟨P, R, hT, ⟨hP, hPK⟩, ⟨hR, hRw⟩⟩ := F.split r hrτ
      have hV : ‖U r‖ ≤ M := F.U_bd r hrτ
      have key := cov_split_V e μ hm0 hμ2s hm ha hMv hM hμ4s hua hK hw (T r) (U r) P R
        (U v - 1) hT hP hPK hR hRw hV hZs hzb rfl G
      have hneg : ∑ i ∈ G, μ i * ⟪(-(T r ∘L U r)) (e i), (U v - 1) (e i)⟫_ℝ =
          -∑ i ∈ G, μ i * ⟪(T r ∘L U r) (e i), (U v - 1) (e i)⟫_ℝ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [show ((-(T r ∘L U r)) (e i)) = -((T r ∘L U r) (e i)) from rfl, inner_neg_left]
        ring
      rw [hneg, abs_neg]
      calc _ ≤ _ := key
        _ = c1 * s * (M * v) * M * K + m * ((M * v) * (w * M)) := by ring
    have hint := cov_norm_int_le ht0 _ hB hpt
    exact hint.trans (sdfc_ineq2 hM1 hK hw hm0 hs0 ht0 hc1nn)

/-- C3a: the two-time cross pairing `⟨A_v + J_v, J_s⟩`, with `C` depending only on `M`. -/
theorem sdfc_cross {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T U : ℝ → H →L[ℝ] H) (τ K w : ℝ) (F : LeadFamily T U τ M K w) (s v : ℝ),
      0 ≤ s → s ≤ v → v ≤ τ →
      ∀ {ι : Type u} (b : HilbertBasis ι ℝ H) (hJ : IsHilbertSchmidt (famJ T s)),
        |hsInner b (famA U v + famJ T v) (famJ T s)| ≤
          C * (K * s * v ^ 2 + w * v ^ 2 * hsNorm (famJ T s) hJ) := by
  obtain ⟨c1, hc1nn, hc1four⟩ := cov_c1 M
  have hC2 : 0 ≤ c1 * M ^ 2 + M ^ 2 := add_nonneg (mul_nonneg hc1nn (sq_nonneg _)) (sq_nonneg _)
  refine ⟨3 * (c1 * M ^ 2 + M ^ 2), mul_nonneg (by norm_num) hC2, ?_⟩
  intro T U τ K w F s v hs0 hsv hvτ ι' b hJ
  have hv0 : 0 ≤ v := hs0.trans hsv
  have hm0 : 0 ≤ hsNorm (famJ T s) hJ := hsNorm_nonneg _ _
  obtain ⟨hE, -⟩ := cov_E_hs F hv0 hvτ
  obtain ⟨ι'', e, μ, he, hμ2s, hμ2eq⟩ := cov_eig (famJ T s) (cov_famJ_isSelfAdjoint T s) hJ
  obtain ⟨hL, hX⟩ := sdfc_inner_bound F hs0 hsv hvτ e μ he hm0 hμ2s hμ2eq.le c1 hc1nn hc1four
  have hX' : 0 ≤ K * s * v ^ 2 + w * v ^ 2 * hsNorm (famJ T s) hJ :=
    add_nonneg (mul_nonneg (mul_nonneg F.K_nonneg hs0) (sq_nonneg v))
      (mul_nonneg (mul_nonneg F.w_nonneg (sq_nonneg v)) hm0)
  have hsumE : Summable (fun i => μ i * ⟪(famA U v + famJ T v) (e i), e i⟫_ℝ) :=
    (hsInner_summable e hE hJ).congr (fun i => by rw [he i, inner_smul_right])
  have hEid : ∀ i, ⟪(famA U v + famJ T v) (e i), e i⟫_ℝ =
      2 * ⟪((U v - 1) + famK T v) (e i), e i⟫_ℝ + ⟪(U v - 1) (e i), (U v - 1) (e i)⟫_ℝ := by
    intro i
    have h := cov_inner_identity ((U v - 1) + famK T v) (U v - 1) (e i)
    rw [← famA_add_famJ T U v] at h
    exact h
  have hsum_split : ∀ G : Finset ι'', ∑ i ∈ G, μ i * ⟪(famA U v + famJ T v) (e i), e i⟫_ℝ =
      2 * ∑ i ∈ G, μ i * ⟪((U v - 1) + famK T v) (e i), e i⟫_ℝ +
        ∑ i ∈ G, μ i * ⟪(U v - 1) (e i), (U v - 1) (e i)⟫_ℝ := by
    intro G
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [hEid i]; ring)
  have hbound : ∀ G : Finset ι'', |∑ i ∈ G, μ i * ⟪(famA U v + famJ T v) (e i), e i⟫_ℝ| ≤
      3 * (c1 * M ^ 2 + M ^ 2) * (K * s * v ^ 2 + w * v ^ 2 * hsNorm (famJ T s) hJ) := by
    intro G
    rw [hsum_split G]
    have h1 := hL G
    have h2 := hX G
    calc |2 * ∑ i ∈ G, μ i * ⟪((U v - 1) + famK T v) (e i), e i⟫_ℝ +
          ∑ i ∈ G, μ i * ⟪(U v - 1) (e i), (U v - 1) (e i)⟫_ℝ|
        ≤ |2 * ∑ i ∈ G, μ i * ⟪((U v - 1) + famK T v) (e i), e i⟫_ℝ| +
          |∑ i ∈ G, μ i * ⟪(U v - 1) (e i), (U v - 1) (e i)⟫_ℝ| := abs_add_le _ _
      _ = 2 * |∑ i ∈ G, μ i * ⟪((U v - 1) + famK T v) (e i), e i⟫_ℝ| +
          |∑ i ∈ G, μ i * ⟪(U v - 1) (e i), (U v - 1) (e i)⟫_ℝ| := by
          rw [abs_mul, abs_two]
      _ ≤ 2 * ((c1 * M ^ 2 + M ^ 2) * (K * s * v ^ 2 + w * v ^ 2 * hsNorm (famJ T s) hJ)) +
          (c1 * M ^ 2 + M ^ 2) * (K * s * v ^ 2 + w * v ^ 2 * hsNorm (famJ T s) hJ) := by
          linarith
      _ = 3 * (c1 * M ^ 2 + M ^ 2) * (K * s * v ^ 2 + w * v ^ 2 * hsNorm (famJ T s) hJ) := by ring
  have hUV : IsHilbertSchmidt (famA U v + famJ T v + famJ T s) :=
    RieszChaos.Proofs.hl_isHilbertSchmidt_add hE hJ
  rw [cov_hsInner_basis_indep b e hE hJ hUV, cov_E_eigen e μ _ _ he]
  exact cov_tsum_bound _ hsumE _ hbound

end RieszChaos.ProofsB
