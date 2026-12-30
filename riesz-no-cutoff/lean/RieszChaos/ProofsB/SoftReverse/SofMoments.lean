module

public import RieszChaos.ProofsB.SoftReverse.SofCov
public import RieszChaos.ProofsB.SoftReverse.SofAnalysis

/-!
# Quartic and mean limits for `sof_process_limit`

The squared-contraction terms `∫∫ (∫ A A)²` of the Gaussian limit, scaled by
`1/√ℓ` on each side as in the finite-dimensional limit, tend to `0`; the
means `a_t - ℓ β(t)` and `a_{u/ℓ} - κ u` converge uniformly.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace RieszChaos.ProofsB

/-- Squeeze to zero. -/
lemma sof_squeeze {F G : ℕ → ℝ} (h0 : ∀ᶠ N : ℕ in atTop, 0 ≤ F N)
    (h1 : ∀ᶠ N : ℕ in atTop, F N ≤ G N) (hG : Tendsto G atTop (𝓝 0)) :
    Tendsto F atTop (𝓝 0) :=
  squeeze_zero' h0 h1 hG

/-- Scaling identity, both factors scaled by `1/√ℓ`. -/
lemma sof_quart_both {μ : Measure Phase} {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : Phase → Phase → ℝ) :
    ∫ x, ∫ y, (∫ w, (a x w / Real.sqrt ℓ) * (b w y / Real.sqrt ℓ) ∂μ) ^ 2 ∂μ ∂μ
      = (∫ x, ∫ y, (∫ w, a x w * b w y ∂μ) ^ 2 ∂μ ∂μ) / ℓ ^ 2 := by
  have h1 : ∀ x y, ∫ w, (a x w / Real.sqrt ℓ) * (b w y / Real.sqrt ℓ) ∂μ
      = (∫ w, a x w * b w y ∂μ) / ℓ := by
    intro x y
    rw [← integral_div]
    congr 1
    ext w
    rw [div_mul_div_comm, Real.mul_self_sqrt hℓ.le]
  simp only [h1, div_pow, integral_div]

/-- Scaling identity, left factor scaled by `1/√ℓ`. -/
lemma sof_quart_left {μ : Measure Phase} {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : Phase → Phase → ℝ) :
    ∫ x, ∫ y, (∫ w, (a x w / Real.sqrt ℓ) * b w y ∂μ) ^ 2 ∂μ ∂μ
      = (∫ x, ∫ y, (∫ w, a x w * b w y ∂μ) ^ 2 ∂μ ∂μ) / ℓ := by
  have h1 : ∀ x y, ∫ w, (a x w / Real.sqrt ℓ) * b w y ∂μ
      = (∫ w, a x w * b w y ∂μ) / Real.sqrt ℓ := by
    intro x y
    rw [← integral_div]
    congr 1
    ext w
    rw [div_mul_eq_mul_div]
  simp only [h1, div_pow, integral_div, Real.sq_sqrt hℓ.le]

/-- Scaling identity, right factor scaled by `1/√ℓ`. -/
lemma sof_quart_right {μ : Measure Phase} {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : Phase → Phase → ℝ) :
    ∫ x, ∫ y, (∫ w, a x w * (b w y / Real.sqrt ℓ) ∂μ) ^ 2 ∂μ ∂μ
      = (∫ x, ∫ y, (∫ w, a x w * b w y ∂μ) ^ 2 ∂μ ∂μ) / ℓ := by
  have h1 : ∀ x y, ∫ w, a x w * (b w y / Real.sqrt ℓ) ∂μ
      = (∫ w, a x w * b w y ∂μ) / Real.sqrt ℓ := by
    intro x y
    rw [← integral_div]
    congr 1
    ext w
    rw [mul_div_assoc']
  simp only [h1, div_pow, integral_div, Real.sq_sqrt hℓ.le]

/-- Both factors scaled: `∫∫ (∫ (A_t/√ℓ)(A_{t'}/√ℓ))² → 0`. -/
theorem sof_hG_tt {σ T : ℝ} {f : ℝ → Phase → ℝ} {N₀ : ℕ} {C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C)
    {A : ℕ → ℝ → Phase → Phase → ℝ}
    (hquart : ∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ u ∈ Icc (0:ℝ) T,
      ∫ z, ∫ w, (∫ y, A N t z y * A N u y w ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
        ≤ C * (min t u) ^ 2 * (max t u * softLogScale σ N))
    {t t' : ℝ} (ht : t ∈ Icc (0:ℝ) T) (ht' : t' ∈ Icc (0:ℝ) T) :
    Tendsto (fun N : ℕ => ∫ x, ∫ y, (∫ w, (A N t x w / Real.sqrt (softLogScale σ N))
        * (A N t' w y / Real.sqrt (softLogScale σ N)) ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 0) := by
  have hℓ := tendsto_softLogScale_atTop hσ
  have hG : Tendsto (fun N : ℕ => C * (min t t') ^ 2 * (max t t') / softLogScale σ N)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hℓ
  refine sof_squeeze (Eventually.of_forall fun N => ?_) ?_ hG
  · exact integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
  · filter_upwards [eventually_ge_atTop N₀, hℓ.eventually_gt_atTop 0] with N hN hpos
    rw [sof_quart_both hpos (A N t) (A N t')]
    have hq := hquart N hN t ht t' ht'
    have e : C * min t t' ^ 2 * (max t t' * softLogScale σ N) / softLogScale σ N ^ 2
        = C * min t t' ^ 2 * max t t' / softLogScale σ N := by
      field_simp
    calc _ ≤ (C * min t t' ^ 2 * (max t t' * softLogScale σ N)) / softLogScale σ N ^ 2 :=
          div_le_div_of_nonneg_right hq (sq_nonneg _)
      _ = _ := e

/-- Left factor scaled, the other kernel at the layer time `u/ℓ`: `→ 0`. -/
theorem sof_hG_tu {σ T M : ℝ} {f : ℝ → Phase → ℝ} {N₀ : ℕ} {C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C)
    (hTM : ∀ᶠ N : ℕ in atTop, M / softLogScale σ N ≤ T) {A : ℕ → ℝ → Phase → Phase → ℝ}
    (hquart : ∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ u ∈ Icc (0:ℝ) T,
      ∫ z, ∫ w, (∫ y, A N t z y * A N u y w ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
        ≤ C * (min t u) ^ 2 * (max t u * softLogScale σ N))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) {u : ℝ} (hu : u ∈ Icc (0:ℝ) M) :
    Tendsto (fun N : ℕ => ∫ x, ∫ y, (∫ w, (A N t x w / Real.sqrt (softLogScale σ N))
        * A N (u / softLogScale σ N) w y ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 0) := by
  have hℓ := tendsto_softLogScale_atTop hσ
  have hs : Tendsto (fun N : ℕ => u / softLogScale σ N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hℓ
  have hG : Tendsto (fun N : ℕ => C * (u / softLogScale σ N) ^ 2 * T) atTop (𝓝 0) := by
    have := ((hs.pow 2).const_mul C).mul_const T
    simpa using this
  refine sof_squeeze (Eventually.of_forall fun N => ?_) ?_ hG
  · exact integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
  · filter_upwards [eventually_ge_atTop N₀, hℓ.eventually_ge_atTop 1,
      hℓ.eventually_gt_atTop 0, hTM] with N hN hge1 hpos hMTN
    rw [sof_quart_left hpos (A N t) (A N (u / softLogScale σ N))]
    have hs0 : 0 ≤ u / softLogScale σ N := div_nonneg hu.1 hpos.le
    have hsle : u / softLogScale σ N ≤ T :=
      (div_le_div_of_nonneg_right hu.2 hpos.le).trans hMTN
    have hsT : u / softLogScale σ N ∈ Icc (0:ℝ) T := ⟨hs0, hsle⟩
    have hq := hquart N hN t ht _ hsT
    have hm0 : 0 ≤ min t (u / softLogScale σ N) := le_min ht.1 hs0
    have hmax0 : 0 ≤ max t (u / softLogScale σ N) := le_max_of_le_left ht.1
    have hmin2 : min t (u / softLogScale σ N) ^ 2 ≤ (u / softLogScale σ N) ^ 2 :=
      pow_le_pow_left₀ hm0 (min_le_right _ _) 2
    have hmaxT : max t (u / softLogScale σ N) ≤ T := max_le ht.2 hsle
    have hbnd : C * min t (u / softLogScale σ N) ^ 2 * max t (u / softLogScale σ N)
        ≤ C * (u / softLogScale σ N) ^ 2 * T := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin2 hC) hmax0
      have h2 := mul_le_mul_of_nonneg_left hmaxT (by positivity :
        (0:ℝ) ≤ C * (u / softLogScale σ N) ^ 2)
      linarith
    have e : C * min t (u / softLogScale σ N) ^ 2 * (max t (u / softLogScale σ N)
        * softLogScale σ N) / softLogScale σ N
        = C * min t (u / softLogScale σ N) ^ 2 * max t (u / softLogScale σ N) := by
      field_simp
    calc _ ≤ (C * min t (u / softLogScale σ N) ^ 2 * (max t (u / softLogScale σ N)
          * softLogScale σ N)) / softLogScale σ N :=
          div_le_div_of_nonneg_right hq hpos.le
      _ = _ := e
      _ ≤ _ := hbnd

/-- Right factor scaled, the other kernel at the layer time `u/ℓ`: `→ 0`. -/
theorem sof_hG_ut {σ T M : ℝ} {f : ℝ → Phase → ℝ} {N₀ : ℕ} {C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C)
    (hTM : ∀ᶠ N : ℕ in atTop, M / softLogScale σ N ≤ T) {A : ℕ → ℝ → Phase → Phase → ℝ}
    (hquart : ∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ u ∈ Icc (0:ℝ) T,
      ∫ z, ∫ w, (∫ y, A N t z y * A N u y w ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
        ≤ C * (min t u) ^ 2 * (max t u * softLogScale σ N))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) {u : ℝ} (hu : u ∈ Icc (0:ℝ) M) :
    Tendsto (fun N : ℕ => ∫ x, ∫ y, (∫ w, A N (u / softLogScale σ N) x w
        * (A N t w y / Real.sqrt (softLogScale σ N)) ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 0) := by
  have hℓ := tendsto_softLogScale_atTop hσ
  have hs : Tendsto (fun N : ℕ => u / softLogScale σ N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hℓ
  have hG : Tendsto (fun N : ℕ => C * (u / softLogScale σ N) ^ 2 * T) atTop (𝓝 0) := by
    have := ((hs.pow 2).const_mul C).mul_const T
    simpa using this
  refine sof_squeeze (Eventually.of_forall fun N => ?_) ?_ hG
  · exact integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
  · filter_upwards [eventually_ge_atTop N₀, hℓ.eventually_ge_atTop 1,
      hℓ.eventually_gt_atTop 0, hTM] with N hN hge1 hpos hMTN
    rw [sof_quart_right hpos (A N (u / softLogScale σ N)) (A N t)]
    have hs0 : 0 ≤ u / softLogScale σ N := div_nonneg hu.1 hpos.le
    have hsle : u / softLogScale σ N ≤ T :=
      (div_le_div_of_nonneg_right hu.2 hpos.le).trans hMTN
    have hsT : u / softLogScale σ N ∈ Icc (0:ℝ) T := ⟨hs0, hsle⟩
    have hq := hquart N hN _ hsT t ht
    have hm0 : 0 ≤ min (u / softLogScale σ N) t := le_min hs0 ht.1
    have hmax0 : 0 ≤ max (u / softLogScale σ N) t := le_max_of_le_left hs0
    have hmin2 : min (u / softLogScale σ N) t ^ 2 ≤ (u / softLogScale σ N) ^ 2 :=
      pow_le_pow_left₀ hm0 (min_le_left _ _) 2
    have hmaxT : max (u / softLogScale σ N) t ≤ T := max_le hsle ht.2
    have hbnd : C * min (u / softLogScale σ N) t ^ 2 * max (u / softLogScale σ N) t
        ≤ C * (u / softLogScale σ N) ^ 2 * T := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin2 hC) hmax0
      have h2 := mul_le_mul_of_nonneg_left hmaxT (by positivity :
        (0:ℝ) ≤ C * (u / softLogScale σ N) ^ 2)
      linarith
    have e : C * min (u / softLogScale σ N) t ^ 2 * (max (u / softLogScale σ N) t
        * softLogScale σ N) / softLogScale σ N
        = C * min (u / softLogScale σ N) t ^ 2 * max (u / softLogScale σ N) t := by
      field_simp
    calc _ ≤ (C * min (u / softLogScale σ N) t ^ 2 * (max (u / softLogScale σ N) t
          * softLogScale σ N)) / softLogScale σ N :=
          div_le_div_of_nonneg_right hq hpos.le
      _ = _ := e
      _ ≤ _ := hbnd

/-- Both kernels at layer times: `∫∫ (∫ A_{u/ℓ} A_{u'/ℓ})² → 0`. -/
theorem sof_hG_uu {σ T M : ℝ} {f : ℝ → Phase → ℝ} {N₀ : ℕ} {C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C)
    (hTM : ∀ᶠ N : ℕ in atTop, M / softLogScale σ N ≤ T) {A : ℕ → ℝ → Phase → Phase → ℝ}
    (hquart : ∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ u ∈ Icc (0:ℝ) T,
      ∫ z, ∫ w, (∫ y, A N t z y * A N u y w ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
        ≤ C * (min t u) ^ 2 * (max t u * softLogScale σ N))
    {u u' : ℝ} (hu : u ∈ Icc (0:ℝ) M) (hu' : u' ∈ Icc (0:ℝ) M) :
    Tendsto (fun N : ℕ => ∫ x, ∫ y, (∫ w, A N (u / softLogScale σ N) x w
        * A N (u' / softLogScale σ N) w y ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 0) := by
  have hℓ := tendsto_softLogScale_atTop hσ
  have hG : Tendsto (fun N : ℕ => C * M ^ 3 / softLogScale σ N ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hℓ)
  refine sof_squeeze (Eventually.of_forall fun N => ?_) ?_ hG
  · exact integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
  · filter_upwards [eventually_ge_atTop N₀, hℓ.eventually_ge_atTop 1,
      hℓ.eventually_gt_atTop 0, hTM] with N hN hge1 hpos hMTN
    have hs0 : 0 ≤ u / softLogScale σ N := div_nonneg hu.1 hpos.le
    have hs0' : 0 ≤ u' / softLogScale σ N := div_nonneg hu'.1 hpos.le
    have hsM : u / softLogScale σ N ≤ M / softLogScale σ N :=
      div_le_div_of_nonneg_right hu.2 hpos.le
    have hsM' : u' / softLogScale σ N ≤ M / softLogScale σ N :=
      div_le_div_of_nonneg_right hu'.2 hpos.le
    have hsT : u / softLogScale σ N ∈ Icc (0:ℝ) T := ⟨hs0, hsM.trans hMTN⟩
    have hsT' : u' / softLogScale σ N ∈ Icc (0:ℝ) T := ⟨hs0', hsM'.trans hMTN⟩
    have hq := hquart N hN _ hsT _ hsT'
    have hm0 : 0 ≤ min (u / softLogScale σ N) (u' / softLogScale σ N) := le_min hs0 hs0'
    have hmax0 : 0 ≤ max (u / softLogScale σ N) (u' / softLogScale σ N) := le_max_of_le_left hs0
    have hmin2 : min (u / softLogScale σ N) (u' / softLogScale σ N) ^ 2
        ≤ (M / softLogScale σ N) ^ 2 :=
      pow_le_pow_left₀ hm0 ((min_le_left _ _).trans hsM) 2
    have hmax : max (u / softLogScale σ N) (u' / softLogScale σ N) ≤ M / softLogScale σ N :=
      max_le hsM hsM'
    have hbnd : C * min (u / softLogScale σ N) (u' / softLogScale σ N) ^ 2
        * max (u / softLogScale σ N) (u' / softLogScale σ N)
        ≤ C * (M / softLogScale σ N) ^ 3 := by
      have h1 : C * min (u / softLogScale σ N) (u' / softLogScale σ N) ^ 2
          ≤ C * (M / softLogScale σ N) ^ 2 := mul_le_mul_of_nonneg_left hmin2 hC
      have h2 := mul_le_mul_of_nonneg_right h1 hmax0
      have h3 := mul_le_mul_of_nonneg_left hmax (by positivity :
        (0:ℝ) ≤ C * (M / softLogScale σ N) ^ 2)
      have h4 : C * (M / softLogScale σ N) ^ 2 * (M / softLogScale σ N)
          = C * (M / softLogScale σ N) ^ 3 := by ring
      linarith
    have e : C * (M / softLogScale σ N) ^ 3 * softLogScale σ N = C * M ^ 3 / softLogScale σ N ^ 2 := by
      field_simp
    refine le_trans hq ?_
    calc C * min (u / softLogScale σ N) (u' / softLogScale σ N) ^ 2
          * (max (u / softLogScale σ N) (u' / softLogScale σ N) * softLogScale σ N)
        = (C * min (u / softLogScale σ N) (u' / softLogScale σ N) ^ 2
          * max (u / softLogScale σ N) (u' / softLogScale σ N)) * softLogScale σ N := by ring
      _ ≤ (C * (M / softLogScale σ N) ^ 3) * softLogScale σ N :=
          mul_le_mul_of_nonneg_right hbnd hpos.le
      _ = C * M ^ 3 / softLogScale σ N ^ 2 := e

/-- Uniform scaled mean: `|a_t - ℓ β(t)| ≤ ε √ℓ` on `[0,T]` eventually. -/
theorem sof_mass_scaled {σ T : ℝ} {f : ℝ → Phase → ℝ} {N₀ : ℕ} {C : ℝ} {a : ℕ → ℝ → ℝ}
    (hσ : 0 < σ) (hC : 0 ≤ C)
    (hmean : ∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T,
      |a N t - softLogScale σ N * softBeta f t| ≤ C * t * (1 + |Real.log t|)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T,
      |a N t - softLogScale σ N * softBeta f t| ≤ ε * Real.sqrt (softLogScale σ N) := by
  intro ε hε
  have hℓ := tendsto_softLogScale_atTop hσ
  have hsq : Tendsto (fun N : ℕ => Real.sqrt (softLogScale σ N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hℓ
  filter_upwards [hsq.eventually_ge_atTop (C * (2 + T + T ^ 2) / ε), eventually_ge_atTop N₀]
    with N hsqN hN t ht
  have hb := hmean N hN t ht
  have hbd : C * t * (1 + |Real.log t|) ≤ C * (2 + T + T ^ 2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (sof_tlog_bound ht.1 ht.2) hC
  have h2 := (div_le_iff₀ hε).1 hsqN
  calc |a N t - softLogScale σ N * softBeta f t|
      ≤ C * (2 + T + T ^ 2) := hb.trans hbd
    _ ≤ Real.sqrt (softLogScale σ N) * ε := h2
    _ = ε * Real.sqrt (softLogScale σ N) := mul_comm _ _

/-- Uniform layer mean: `|a_{u/ℓ} - κ u| ≤ ε` on `[0,M]` eventually. -/
theorem sof_mass_layer {σ T0 M T : ℝ} {f : ℝ → Phase → ℝ} {N₀ : ℕ} {C : ℝ} {a : ℕ → ℝ → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) (hσ : 0 < σ) (hM : 0 < M)
    (hTM : ∀ᶠ N : ℕ in atTop, M / softLogScale σ N ≤ T)
    (hC : 0 ≤ C)
    (hmean : ∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T,
      |a N t - softLogScale σ N * softBeta f t| ≤ C * t * (1 + |Real.log t|)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ u ∈ Icc (0:ℝ) M,
      |a N (u / softLogScale σ N) - softKappa f * u| ≤ ε := by
  intro ε hε
  have hlay := sof_layer_beta_unif hf hT0 hσ hM (ε := ε / 2) (by positivity)
  obtain ⟨δ, hδ, hg⟩ := sof_tlog_small (η := ε / (2 * (C + 1))) (by positivity)
  have hℓ := tendsto_softLogScale_atTop hσ
  filter_upwards [hlay, hℓ.eventually_ge_atTop (M / δ + 1), eventually_ge_atTop N₀,
    hℓ.eventually_ge_atTop 1, hTM] with N hlN hNℓ hN hge1 hMTN u hu
  have hpos : 0 < softLogScale σ N := by linarith
  have hMδ : M / δ < softLogScale σ N := by linarith
  have hMlt : M < softLogScale σ N * δ := (div_lt_iff₀ hδ).1 hMδ
  have hs0 : 0 ≤ u / softLogScale σ N := div_nonneg hu.1 hpos.le
  have hs : u / softLogScale σ N < δ := by
    rw [div_lt_iff₀ hpos]
    linarith [hu.2]
  have hsM : u / softLogScale σ N ≤ T :=
    (div_le_div_of_nonneg_right hu.2 hpos.le).trans hMTN
  have hb := hmean N hN (u / softLogScale σ N) ⟨hs0, hsM⟩
  have hgs := hg (u / softLogScale σ N) hs0 hs
  have hCg : C * (u / softLogScale σ N) * (1 + |Real.log (u / softLogScale σ N)|) ≤ ε / 2 := by
    rw [mul_assoc C]
    calc C * ((u / softLogScale σ N) * (1 + |Real.log (u / softLogScale σ N)|))
        ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hgs.le hC
      _ ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have hlinu := hlN u hu
  have e : a N (u / softLogScale σ N) - softKappa f * u
      = (a N (u / softLogScale σ N) - softLogScale σ N * softBeta f (u / softLogScale σ N))
        + (softLogScale σ N * softBeta f (u / softLogScale σ N) - softKappa f * u) := by ring
  rw [e]
  calc _ ≤ |a N (u / softLogScale σ N) - softLogScale σ N * softBeta f (u / softLogScale σ N)|
        + |softLogScale σ N * softBeta f (u / softLogScale σ N) - softKappa f * u| :=
        abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hb.trans hCg) hlinu
    _ ≤ ε := by linarith

end RieszChaos.ProofsB
