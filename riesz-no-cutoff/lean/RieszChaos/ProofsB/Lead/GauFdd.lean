module

public import RieszChaos.ProofsB.Lead.GauChar
public import RieszChaos.ProofsB.Lead.GauFddA
public import RieszChaos.ProofsB.Lead.PthFdd
public import RieszChaos.ProofsB.Lead.GauSlut

/-! # Finite-dimensional limits of the Gaussian pair (Gau step 2)

`gau_fdd`: the scaled exact-Coulomb observables at finitely many times `g i ∈ [0,T]`
(first block) and initial-layer times `g' j ∈ [0,M]` (second block) converge in
distribution, under the product law `productLaw f 0 N`, to the Gaussian pair of `L`. -/

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped NNReal

namespace RieszChaos.ProofsB

open RieszChaos.ProofsB.E3 RieszChaos.ProofsB.E4Inc

/-! ### Helpers -/

lemma gau_centred_neg {μ : Measure Phase} {K : Phase → Phase → ℝ}
    (hK : IsSeparatelyCentredKernel μ K) :
    IsSeparatelyCentredKernel μ (fun z z' => -K z z') :=
  ⟨fun z => by simp [integral_neg, hK.1 z], fun z' => by simp [integral_neg, hK.2 z']⟩

lemma gau_softCutoff_nonneg (σ : ℝ) (N : ℕ) : 0 ≤ softCutoffScale σ N :=
  Real.rpow_nonneg (Nat.cast_nonneg N) _

/-- `(C/d_N)²/N → 0` for `0 < σ < 1/2`. -/
lemma gau_L_tendsto {σ C : ℝ} (hσ : 0 < σ) (hσ2 : σ < 1 / 2) :
    Tendsto (fun N : ℕ => (C / softCutoffScale σ N) ^ 2 / N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => C ^ 2 * (N : ℝ) ^ (-(1 - 2 * σ))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 - 2 * σ)).comp
      tendsto_natCast_atTop_atTop).const_mul (C ^ 2)
    rw [mul_zero] at this
    exact this
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : (N : ℝ) ^ (2 * σ) = ((N : ℝ) ^ σ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    push_cast
    ring
  have hy : (N : ℝ) ^ (-(1 - 2 * σ)) = ((N : ℝ) ^ σ) ^ 2 / N := by
    rw [show -(1 - 2 * σ) = 2 * σ - 1 by ring, Real.rpow_sub_one hN0.ne', h2]
  have hx : (N : ℝ) ^ (-σ) = ((N : ℝ) ^ σ)⁻¹ := Real.rpow_neg hN0.le σ
  have hxpos : (N : ℝ) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
  unfold softCutoffScale
  rw [hx, hy]
  field_simp <;> ring

lemma gau_tendsto_of_abs (a : ℕ → ℝ) (c : ℝ)
    (h : ∀ ε > 0, ∀ᶠ N in atTop, |a N - c| ≤ ε) : Tendsto a atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with N hN
  rw [Real.dist_eq]
  linarith

lemma gau_iter_mul {μ : Measure Phase} [IsProbabilityMeasure μ] {F G : Phase → Phase → ℝ}
    {c : ℝ} (hF : Measurable (fun p : Phase × Phase => F p.1 p.2))
    (hG : Measurable (fun p : Phase × Phase => G p.1 p.2))
    (hFb : ∀ x y, |F x y| ≤ c) (hGb : ∀ x y, |G x y| ≤ c) (hc : 0 ≤ c) :
    ∫ x, ∫ y, F x y * G x y ∂μ ∂μ = ∫ p, F p.1 p.2 * G p.1 p.2 ∂(μ.prod μ) :=
  gau_integral_iter_prod (hF.mul hG) (fun x y => by
    rw [abs_mul]
    exact mul_le_mul (hFb x y) (hGb x y) (abs_nonneg _) hc)

lemma gau_neg_div_neg_div {a b s ℓ : ℝ} (hs : s * s = ℓ) :
    (-a / s) * (-b / s) = a * b / ℓ := by
  rw [← hs]
  ring

lemma gau_div_ell_le {A ℓ t K : ℝ} (hℓ : 1 ≤ ℓ) (ht : 0 ≤ t) (hA : A ≤ K * (t * (1 + ℓ)))
    (hK : 0 ≤ K) : A / ℓ ≤ 2 * K * t := by
  have hℓ0 : 0 < ℓ := by linarith
  rw [div_le_iff₀ hℓ0]
  nlinarith [mul_nonneg (mul_nonneg hK ht) (by linarith : (0:ℝ) ≤ ℓ - 1)]

lemma gau_inr_le {A ℓ u K : ℝ} (hℓ : 1 ≤ ℓ) (hu : 0 ≤ u) (hA : A ≤ K * ((u / ℓ) * (1 + ℓ)))
    (hK : 0 ≤ K) : A ≤ 2 * K * u := by
  have hℓ0 : 0 < ℓ := by linarith
  have h1 : u / ℓ ≤ u := div_le_self hu hℓ
  have e : u / ℓ * ℓ = u := div_mul_cancel₀ u hℓ0.ne'
  have h2 : (u / ℓ) * (1 + ℓ) ≤ 2 * u := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hK]

lemma gau_mixed_alg (a b s : ℝ) : (-a / s) * (-b) = a * b / s := by ring

lemma gau_mixed_alg' (a b s : ℝ) : (-a) * (-b / s) = b * a / s := by ring

/-- Eventual a.e. equality transfers convergence in distribution, with sample spaces
`Ω n` depending on `n` (the finite-volume configuration spaces). -/
theorem gau_tid_congr_dep {E Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [MeasurableSpace Ω'] [MeasurableSpace E] [TopologicalSpace E]
    [AddCommMonoid E] [OpensMeasurableSpace E] {X Y : ∀ n, Ω n → E} {Z : Ω' → E}
    {μs : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μs n)] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] (hXY : ∀ᶠ n in atTop, X n =ᵐ[μs n] Y n)
    (hYm : ∀ n, AEMeasurable (Y n) (μs n))
    (h : TendstoInDistribution X atTop Z μs μ') :
    TendstoInDistribution Y atTop Z μs μ' where
  forall_aemeasurable := hYm
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := by
    refine h.tendsto.congr' ?_
    filter_upwards [hXY] with n hn
    simp only [Measure.toProbabilityMeasure_inj]
    exact Measure.map_congr hn

/-- Main theorem `gau_fdd`. Hypotheses `hcov_*`, `hG_*`, `hmass_*` are taken as stated. -/
theorem gau_fdd {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {T M : ℝ} (hT : 0 < T) (hTT0 : T ≤ T0) (hM : 0 < M)
    (L : SoftGaussianLimit (softBeta f) (softKappa f) T M)
    (hcov_a : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
      Tendsto (fun N : ℕ =>
        (∫ p, D.ops.Pkernel N 0 t p.1 p.2 * D.ops.Pkernel N 0 u p.1 p.2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) / softLogScale σ N)
        atTop (𝓝 (4 * softBeta f (min t u))))
    (hcov_b : ∀ u ∈ Icc (0 : ℝ) M, ∀ u' ∈ Icc (0 : ℝ) M,
      Tendsto (fun N : ℕ =>
        ∫ p, D.ops.Pkernel N 0 (u / softLogScale σ N) p.1 p.2 *
          D.ops.Pkernel N 0 (u' / softLogScale σ N) p.1 p.2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
        atTop (𝓝 (4 * softKappa f * min u u')))
    (hcov_c : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) M,
      Tendsto (fun N : ℕ =>
        (∫ p, D.ops.Pkernel N 0 t p.1 p.2 *
          D.ops.Pkernel N 0 (u / softLogScale σ N) p.1 p.2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) / Real.sqrt (softLogScale σ N))
        atTop (𝓝 0))
    (hG_tt : ∀ t ∈ Icc (0 : ℝ) T, ∀ t' ∈ Icc (0 : ℝ) T,
      Tendsto (fun N : ℕ => ∫ x, ∫ y,
        (∫ w, (D.ops.Pkernel N 0 t x w / Real.sqrt (softLogScale σ N)) *
          (D.ops.Pkernel N 0 t' w y / Real.sqrt (softLogScale σ N)) ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 0))
    (hG_tu : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) M,
      Tendsto (fun N : ℕ => ∫ x, ∫ y,
        (∫ w, (D.ops.Pkernel N 0 t x w / Real.sqrt (softLogScale σ N)) *
          D.ops.Pkernel N 0 (u / softLogScale σ N) w y ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 0))
    (hG_ut : ∀ u ∈ Icc (0 : ℝ) M, ∀ t ∈ Icc (0 : ℝ) T,
      Tendsto (fun N : ℕ => ∫ x, ∫ y,
        (∫ w, D.ops.Pkernel N 0 (u / softLogScale σ N) x w *
          (D.ops.Pkernel N 0 t w y / Real.sqrt (softLogScale σ N)) ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 0))
    (hG_uu : ∀ u ∈ Icc (0 : ℝ) M, ∀ u' ∈ Icc (0 : ℝ) M,
      Tendsto (fun N : ℕ => ∫ x, ∫ y,
        (∫ w, D.ops.Pkernel N 0 (u / softLogScale σ N) x w *
          D.ops.Pkernel N 0 (u' / softLogScale σ N) w y ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 0))
    (hmass_a : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) T,
      |exactCoulombLeadingMass D N t - softLogScale σ N * softBeta f t| ≤
        ε * Real.sqrt (softLogScale σ N))
    (hmass_b : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ u ∈ Icc (0 : ℝ) M,
      |exactCoulombLeadingMass D N (u / softLogScale σ N) - softKappa f * u| ≤ ε)
    {d k : ℕ} (g : Fin d → softTimeInterval T) (g' : Fin k → softTimeInterval M)
    (O : ∀ N : ℕ, Config N → (Fin d → ℝ) × (Fin k → ℝ))
    (hmeas : ∀ N : ℕ, AEMeasurable (O N) (productLaw f 0 N))
    (hO : ∀ᶠ N : ℕ in atTop, ∀ Z : Config N,
      O N Z = ((fun i => exactCoulombLeadingScaledAt D N (g i).1 Z),
        (fun j => exactCoulombLeadingInitialLayerAt D N (g' j).1 Z))) :
    letI : MeasurableSpace L.Ω := L.mΩ
    haveI : IsProbabilityMeasure L.μ := L.prob
    letI : ∀ N : ℕ, IsProbabilityMeasure (productLaw f 0 N) := fun N => by
      haveI := e4_prob0 D
      show IsProbabilityMeasure (Measure.pi fun _ : Fin N => vlasovMeasure f 0)
      infer_instance
    TendstoInDistribution O atTop
      (fun ω => ((fun i => L.pathFirst ω (g i)), (fun j => L.pathSecond ω (g' j))))
      (fun N => productLaw f 0 N) L.μ := by
  letI : MeasurableSpace L.Ω := L.mΩ
  haveI : IsProbabilityMeasure L.μ := L.prob
  haveI := e4_prob0 D
  haveI : ∀ N : ℕ, IsProbabilityMeasure (productLaw f 0 N) := fun N => by
    show IsProbabilityMeasure (Measure.pi fun _ : Fin N => vlasovMeasure f 0)
    infer_instance
  have hσ : 0 < σ := D.base.hσ0
  have hσ2 : σ < 1 / 2 := by linarith [D.base.hσ]
  have hT0' : 0 < T0 := D.base.hT0
  have h0mem : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0'.le⟩
  have htg : ∀ i : Fin d, (g i).1 ∈ softTimeInterval T0 :=
    fun i => ⟨(g i).2.1, (g i).2.2.trans hTT0⟩
  obtain ⟨C, hC0, hCb⟩ := D.ops.Pkernel_bounded
  obtain ⟨Cr, hCr0, hrow⟩ := gau_pkernel_row_sq_le D hσ hT0' le_rfl
  have hβ_mono := gau_softBeta_monotoneOn D.base.limiting hT0'
  have hβ0 : ∀ t ∈ Set.Icc (0:ℝ) T, 0 ≤ softBeta f t := by
    intro t ht
    have h0 : softBeta f 0 = 0 := by simp [softBeta]
    rw [← h0]
    exact hβ_mono h0mem ⟨ht.1, ht.2.trans hTT0⟩ ht.1
  have hβm : MonotoneOn (softBeta f) (Set.Icc 0 T) := fun a ha b hb hab =>
    hβ_mono ⟨ha.1, ha.2.trans hTT0⟩ ⟨hb.1, hb.2.trans hTT0⟩ hab
  have hκ : 0 ≤ softKappa f := by
    unfold softKappa
    have := landauCoefficient_pos D.base.limiting h0mem
    positivity
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      1 ≤ N ∧ 1 ≤ softLogScale σ N ∧ M ≤ T0 * softLogScale σ N := by
    have hev : ∀ᶠ N : ℕ in atTop, max 1 (M / T0) ≤ softLogScale σ N :=
      (gau_tendsto_softLogScale hσ).eventually_ge_atTop _
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hev
    refine ⟨max N₁ 1, fun N hN => ?_⟩
    have h := hN₁ N (le_trans (le_max_left _ _) hN)
    refine ⟨le_trans (le_max_right _ _) hN, le_trans (le_max_left _ _) h, ?_⟩
    have := (div_le_iff₀ hT0').1 (le_trans (le_max_right _ _) h)
    rw [mul_comm]
    exact this
  have hℓpos : ∀ N, N₀ ≤ N → 0 < softLogScale σ N :=
    fun N hN => lt_of_lt_of_le one_pos (hN₀ N hN).2.1
  have hMin : ∀ j : Fin k, ∀ N, N₀ ≤ N → (g' j).1 / softLogScale σ N ∈ softTimeInterval T0 := by
    intro j N hN
    obtain ⟨-, hℓ, hM⟩ := hN₀ N hN
    have hu := (g' j).2
    exact ⟨div_nonneg hu.1 (le_trans zero_le_one hℓ),
      (div_le_iff₀ (lt_of_lt_of_le one_pos hℓ)).2 (le_trans hu.2 hM)⟩
  have hbF : ∀ N, N₀ ≤ N → ∀ s, s ∈ softTimeInterval T0 → ∀ x y : Phase,
      |D.ops.Pkernel N 0 s x y| ≤ C / softCutoffScale σ N :=
    fun N hN s hs x y => hCb N (hN₀ N hN).1 0 h0mem s hs x y
  have hbound : ∀ i N x y, |gauH D g g' N₀ N i x y| ≤ C / softCutoffScale σ N := by
    intro i N x y
    by_cases hN : N₀ ≤ N
    · obtain ⟨hN1, hℓ, -⟩ := hN₀ N hN
      cases i with
      | inl i =>
        simp only [gauH, if_pos hN]
        have hs1 : (1:ℝ) ≤ Real.sqrt (softLogScale σ N) := by
          simpa using Real.sqrt_le_sqrt hℓ
        rw [abs_div, abs_neg, abs_of_pos (by linarith : (0:ℝ) < Real.sqrt (softLogScale σ N))]
        exact (div_le_self (abs_nonneg _) hs1).trans (hbF N hN _ (htg i) x y)
      | inr j =>
        simp only [gauH, if_pos hN]
        rw [abs_neg]
        exact hbF N hN _ (hMin j N hN) x y
    · cases i <;> simp only [gauH, if_neg hN, abs_zero] <;>
        exact div_nonneg hC0 (gau_softCutoff_nonneg σ N)
  have hmeasH : ∀ i N, Measurable (Function.uncurry (gauH D g g' N₀ N i)) := by
    intro i N
    by_cases hN : N₀ ≤ N
    · cases i with
      | inl i =>
        simp only [gauH, if_pos hN]
        exact ((gau_pkernel_meas D N (htg i)).neg).div_const _
      | inr j =>
        simp only [gauH, if_pos hN]
        exact (gau_pkernel_meas D N (hMin j N hN)).neg
    · cases i <;> simp only [gauH, if_neg hN, Function.uncurry_def] <;> exact measurable_const
  have hsymm : ∀ i N x y, gauH D g g' N₀ N i x y = gauH D g g' N₀ N i y x := by
    intro i N x y
    by_cases hN : N₀ ≤ N
    · cases i with
      | inl i =>
        simp only [gauH, if_pos hN, D.ops.Pkernel_symmetric N 0 h0mem _ (htg i) x y]
      | inr j =>
        simp only [gauH, if_pos hN, D.ops.Pkernel_symmetric N 0 h0mem _ (hMin j N hN) x y]
    · cases i <;> simp only [gauH, if_neg hN]
  have hcent : ∀ i N, IsSeparatelyCentredKernel (vlasovMeasure f 0) (gauH D g g' N₀ N i) := by
    intro i N
    by_cases hN : N₀ ≤ N
    · cases i with
      | inl i =>
        simp only [gauH, if_pos hN]
        exact gau_centred_neg_div _ (D.ops.Pkernel_centred N 0 h0mem _ (htg i))
      | inr j =>
        simp only [gauH, if_pos hN]
        exact gau_centred_neg (D.ops.Pkernel_centred N 0 h0mem _ (hMin j N hN))
    · cases i <;> simp only [gauH, if_neg hN] <;> exact gau_centred_zero
  have hrowH : ∀ i, ∀ᶠ N : ℕ in atTop, ∀ x : Phase,
      ∫ y, gauH D g g' N₀ N i x y ^ 2 ∂(vlasovMeasure f 0) ≤ 2 * Cr ^ 2 * (T0 + M) := by
    intro i
    filter_upwards [hrow, eventually_ge_atTop N₀] with N hrN hN
    intro x
    obtain ⟨hN1, hℓ, -⟩ := hN₀ N hN
    have hℓ0 : 0 < softLogScale σ N := by linarith
    cases i with
    | inl i =>
      simp only [gauH, if_pos hN, div_pow, neg_sq, Real.sq_sqrt hℓ0.le]
      rw [integral_div]
      have hA := gau_div_ell_le hℓ (by linarith [(g i).2.1] : (0:ℝ) ≤ (g i).1)
        (hrN (g i).1 (htg i) x) (sq_nonneg Cr)
      have h2 : 2 * Cr ^ 2 * (g i).1 ≤ 2 * Cr ^ 2 * (T0 + M) :=
        mul_le_mul_of_nonneg_left (by linarith [(g i).2.2, hTT0, hM.le]) (by positivity)
      exact hA.trans h2
    | inr j =>
      simp only [gauH, if_pos hN, neg_sq]
      have hu0 : (0:ℝ) ≤ (g' j).1 := (g' j).2.1
      have hA := gau_inr_le hℓ hu0 (hrN _ (hMin j N hN) x) (sq_nonneg Cr)
      have h2 : 2 * Cr ^ 2 * (g' j).1 ≤ 2 * Cr ^ 2 * (T0 + M) :=
        mul_le_mul_of_nonneg_left (by linarith [(g' j).2.2]) (by positivity)
      exact hA.trans h2
  have hL : Tendsto (fun N : ℕ => (C / softCutoffScale σ N) ^ 2 / N) atTop (𝓝 0) :=
    gau_L_tendsto hσ hσ2
  have hcov : ∀ i j, Tendsto (fun N : ℕ => ∫ x, ∫ y,
      gauH D g g' N₀ N i x y * gauH D g g' N₀ N j x y ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0))
      atTop (𝓝 (gauC (softBeta f) (softKappa f) g g' i j)) := by
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · refine (hcov_a (g i).1 (g i).2 (g j).1 (g j).2).congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      obtain ⟨hN1, hℓ, -⟩ := hN₀ N hN
      have hℓ0 : 0 < softLogScale σ N := by linarith
      have hsq := Real.mul_self_sqrt hℓ0.le
      simp only [gauH, if_pos hN, gau_neg_div_neg_div hsq, integral_div]
      congr 1
      exact (gau_iter_mul (F := fun x y => D.ops.Pkernel N 0 (g i).1 x y)
        (G := fun x y => D.ops.Pkernel N 0 (g j).1 x y) (c := C / softCutoffScale σ N)
        (gau_pkernel_meas D N (htg i)) (gau_pkernel_meas D N (htg j))
        (hbF N hN _ (htg i)) (hbF N hN _ (htg j)) (div_nonneg hC0 (gau_softCutoff_nonneg σ N))).symm
    · refine (hcov_c (g i).1 (g i).2 (g' j).1 (g' j).2).congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      obtain ⟨hN1, hℓ, -⟩ := hN₀ N hN
      simp only [gauH, if_pos hN, gau_mixed_alg, integral_div]
      congr 1
      exact (gau_iter_mul (F := fun x y => D.ops.Pkernel N 0 (g i).1 x y)
        (G := fun x y => D.ops.Pkernel N 0 ((g' j).1 / softLogScale σ N) x y)
        (c := C / softCutoffScale σ N)
        (gau_pkernel_meas D N (htg i)) (gau_pkernel_meas D N (hMin j N hN))
        (hbF N hN _ (htg i)) (hbF N hN _ (hMin j N hN))
        (div_nonneg hC0 (gau_softCutoff_nonneg σ N))).symm
    · refine (hcov_c (g j).1 (g j).2 (g' i).1 (g' i).2).congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      obtain ⟨hN1, hℓ, -⟩ := hN₀ N hN
      simp only [gauH, if_pos hN, gau_mixed_alg', integral_div]
      congr 1
      exact (gau_iter_mul (F := fun x y => D.ops.Pkernel N 0 (g j).1 x y)
        (G := fun x y => D.ops.Pkernel N 0 ((g' i).1 / softLogScale σ N) x y)
        (c := C / softCutoffScale σ N)
        (gau_pkernel_meas D N (htg j)) (gau_pkernel_meas D N (hMin i N hN))
        (hbF N hN _ (htg j)) (hbF N hN _ (hMin i N hN))
        (div_nonneg hC0 (gau_softCutoff_nonneg σ N))).symm
    · refine (hcov_b (g' i).1 (g' i).2 (g' j).1 (g' j).2).congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      simp only [gauH, if_pos hN, neg_mul_neg]
      exact (gau_iter_mul (F := fun x y => D.ops.Pkernel N 0 ((g' i).1 / softLogScale σ N) x y)
        (G := fun x y => D.ops.Pkernel N 0 ((g' j).1 / softLogScale σ N) x y)
        (c := C / softCutoffScale σ N)
        (gau_pkernel_meas D N (hMin i N hN)) (gau_pkernel_meas D N (hMin j N hN))
        (hbF N hN _ (hMin i N hN)) (hbF N hN _ (hMin j N hN))
        (div_nonneg hC0 (gau_softCutoff_nonneg σ N))).symm
  have hG : ∀ i j, Tendsto (fun N : ℕ => ∫ x, ∫ y,
      (∫ w, gauH D g g' N₀ N i x w * gauH D g g' N₀ N j w y ∂(vlasovMeasure f 0)) ^ 2
        ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 0) := by
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · refine (hG_tt (g i).1 (g i).2 (g j).1 (g j).2).congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      simp only [gauH, if_pos hN, neg_div, neg_mul_neg]
    · refine (hG_tu (g i).1 (g i).2 (g' j).1 (g' j).2).congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      simp only [gauH, if_pos hN, neg_div, neg_mul_neg]
    · refine (hG_ut (g' i).1 (g' i).2 (g j).1 (g j).2).congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      simp only [gauH, if_pos hN, neg_div, neg_mul_neg]
    · refine (hG_uu (g' i).1 (g' i).2 (g' j).1 (g' j).2).congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      simp only [gauH, if_pos hN, neg_mul_neg]
  have hX := pth_family_clt (fun i N => gauH D g g' N₀ N i) (fun N => C / softCutoffScale σ N)
    (gauC (softBeta f) (softKappa f) g g') (2 * Cr ^ 2 * (T0 + M)) hmeasH hsymm hcent hbound
    hrowH hcov hG hL (fun ω => gauY L g g' ω) (gauY_aemeasurable L g g')
    (fun ξ => gau_charFun L hβ0 hβm hκ g g' ξ)
  have hS : Tendsto (fun N : ℕ => (Sum.elim
      (fun i => (exactCoulombLeadingMass D N (g i).1 - softLogScale σ N * softBeta f (g i).1) /
        Real.sqrt (softLogScale σ N))
      (fun j => exactCoulombLeadingMass D N ((g' j).1 / softLogScale σ N)) :
        Fin d ⊕ Fin k → ℝ)) atTop
      (𝓝 (Sum.elim (fun _ => (0:ℝ)) (fun j => softKappa f * (g' j).1))) := by
    refine tendsto_pi_nhds.2 fun s => ?_
    rcases s with i | j
    · refine gau_tendsto_of_abs _ _ fun ε hε => ?_
      filter_upwards [hmass_a ε hε, eventually_ge_atTop N₀] with N hN hNN
      have hsp : 0 < Real.sqrt (softLogScale σ N) := Real.sqrt_pos.2 (hℓpos N hNN)
      simp only [Sum.elim_inl, sub_zero]
      rw [abs_div, abs_of_pos hsp, div_le_iff₀ hsp]
      exact hN (g i).1 (g i).2
    · refine gau_tendsto_of_abs _ _ fun ε hε => ?_
      filter_upwards [hmass_b ε hε] with N hN
      simp only [Sum.elim_inr]
      exact hN _ (g' j).2
  have hXl := gau_slutsky_det hX _ _ hS
  have hφc : Continuous (fun v : Fin d ⊕ Fin k → ℝ =>
      ((fun i => v (Sum.inl i)), (fun j => v (Sum.inr j)))) := by
    fun_prop
  have hY2 := hXl.continuous_comp hφc
  have hlimω : ∀ ω, (fun v : Fin d ⊕ Fin k → ℝ =>
      ((fun i => v (Sum.inl i)), (fun j => v (Sum.inr j))))
      (gauY L g g' ω + Sum.elim (fun _ => (0:ℝ)) (fun j => softKappa f * (g' j).1)) =
      ((fun i => L.pathFirst ω (g i)), (fun j => L.pathSecond ω (g' j))) := by
    intro ω
    simp [gauY]
  have hA := gau_tid_congr_dep ?_ hmeas hY2
  · exact TendstoInDistribution.congr (fun _ => Filter.EventuallyEq.refl _ _)
      (ae_of_all _ fun ω => hlimω ω) hA
  · filter_upwards [eventually_ge_atTop N₀, hO] with N hN hON
    refine ae_of_all _ fun Z => ?_
    rw [hON Z]
    simp only [Function.comp_apply, Function.comp_def, gauH, if_pos hN, Pi.add_apply,
      Sum.elim_inl, Sum.elim_inr, gau_scaled_eq, gau_initial_eq]
