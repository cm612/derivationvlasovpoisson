module

public import RieszChaos.Proofs.TbEncFlow

/-!
# Core encounter estimate and final theorems (brief File 2, `tb_encounter`, `tb_encounter_stable`)

The constants are chosen in the order `θ, c₀, c₁` (from `tb_model`), the continuity radius `ε`,
then `δ`, `t₁`, and the smaller `c₁`; see `tb_core`. The final theorems are read off from `tb_core`.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos

/-- Core encounter estimate for the fixed initial data `x₀, v, v', e`. The constants are
chosen in the order: model constants `θ, c₀, c₁`, continuity radius `ε`, then `δ`, `t₁`,
and finally the smaller `c₁`. -/
lemma tb_core {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame 2 T f Φ) (h : PathLossProfile T f) (x₀ v v' e : Pos) (κ : ℝ)
    (hκ : 0 < κ) (he : ‖e‖ = 1) (hor : ⟪e, v - v'⟫_ℝ = 0) (hW : 1 ≤ ‖v - v'‖)
    (hκe : κ ≤ ⟪velocityScore f 0 (x₀, v) - velocityScore f 0 (x₀, v'), e⟫_ℝ) :
    ∃ δ t₁ c₀ c₁ : ℝ, 0 < δ ∧ δ ≤ 1 / 100 ∧ 0 < t₁ ∧ t₁ ≤ T ∧ t₁ ≤ 1 ∧ 0 < c₀ ∧ 0 < c₁ ∧
      c₁ ≤ 1 ∧ ∀ t ∈ Ioc 0 t₁, ∀ σ ∈ Icc (t / 4) (3 * t / 4), ∀ r ∈ Ioc 0 (c₁ * t),
        ∀ z z' : Phase, (Φ σ 0 z, Φ σ 0 z') ∈ tbStates x₀ v v' e δ r →
          c₀ / r ≤ ∫ s in (0:ℝ)..t, bKernel (pulledBackKernel 2 f Φ) s z z' ∧
          (∀ s ∈ Icc 0 t, (r + |s - σ|) / 4 ≤ ‖(Φ s 0 z).1 - (Φ s 0 z').1‖) ∧
          ‖(Φ σ 0 z).1 - (Φ σ 0 z').1‖ ≤ 2 * r := by
  obtain ⟨Cψ, hCψ0, hCψ⟩ := tb_score_bound h
  obtain ⟨CE, hCE0, hCE⟩ := tb_field_bound h
  have hT0 : 0 < T := h.hT
  have hS0 : (0:ℝ) ∈ profileTimeInterval T := tb_zero_mem hT0
  -- model constants
  obtain ⟨θ, cm₀, cm₁, hθ0, hθ1, hcm₀, hcm₁0, hcm₁1, hmodel⟩ :=
    tb_model κ (2 * Cψ) ‖v - v'‖ hκ (by linarith) hW
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = κ / (2 * (1 + ‖v - v'‖) ^ 3) := ⟨_, rfl⟩
  have hc₀pos : 0 < c₀ := by
    rw [hc₀]
    apply div_pos hκ
    apply mul_pos two_pos
    apply pow_pos
    linarith [norm_nonneg (v - v')]
  -- continuity radius of the score at the two starting points
  have hcont := tb_score_continuousOn h
  obtain ⟨ε1, hε1, hε1'⟩ := Metric.continuousWithinAt_iff.mp
    (hcont.continuousWithinAt (x := (0, (x₀, v))) ⟨hS0, mem_univ _⟩) (θ / 2) (by linarith)
  obtain ⟨ε2, hε2, hε2'⟩ := Metric.continuousWithinAt_iff.mp
    (hcont.continuousWithinAt (x := (0, (x₀, v'))) ⟨hS0, mem_univ _⟩) (θ / 2) (by linarith)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min ε1 ε2 := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; exact lt_min hε1 hε2
  have hε1le : ε ≤ ε1 := by rw [hε]; exact min_le_left _ _
  have hε2le : ε ≤ ε2 := by rw [hε]; exact min_le_right _ _
  have hnearA : ∀ s : ℝ, ∀ q : Phase, s ∈ profileTimeInterval T → |s| < ε → ‖q - (x₀, v)‖ < ε →
      ‖velocityScore f s q - velocityScore f 0 (x₀, v)‖ < θ / 2 := by
    intro s q hs hs' hq
    have hd : dist ((s, q) : ℝ × Phase) (0, (x₀, v)) < ε1 := by
      rw [Prod.dist_eq]
      apply max_lt
      · rw [Real.dist_eq, sub_zero]; linarith
      · rw [dist_eq_norm]; linarith
    have := hε1' (show (s, q) ∈ profileTimeInterval T ×ˢ (univ : Set Phase) from ⟨hs, mem_univ _⟩) hd
    rw [dist_eq_norm] at this
    exact this
  have hnearB : ∀ s : ℝ, ∀ q : Phase, s ∈ profileTimeInterval T → |s| < ε → ‖q - (x₀, v')‖ < ε →
      ‖velocityScore f s q - velocityScore f 0 (x₀, v')‖ < θ / 2 := by
    intro s q hs hs' hq
    have hd : dist ((s, q) : ℝ × Phase) (0, (x₀, v')) < ε2 := by
      rw [Prod.dist_eq]
      apply max_lt
      · rw [Real.dist_eq, sub_zero]; linarith
      · rw [dist_eq_norm]; linarith
    have := hε2' (show (s, q) ∈ profileTimeInterval T ×ˢ (univ : Set Phase) from ⟨hs, mem_univ _⟩) hd
    rw [dist_eq_norm] at this
    exact this
  -- size constants
  obtain ⟨Rv, hRv⟩ : ∃ R : ℝ, R = ‖v‖ + ‖v'‖ + 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Rv + CE := ⟨_, rfl⟩
  have hRv0 : 0 ≤ Rv := by rw [hRv]; linarith [norm_nonneg v, norm_nonneg v']
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  -- the radius δ and the time t₁
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (θ / 4) (ε / 8) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; exact lt_min (by linarith) (by linarith)
  have hδθ : δ ≤ θ / 4 := by rw [hδ]; exact min_le_left _ _
  have hδε : δ ≤ ε / 8 := by rw [hδ]; exact min_le_right _ _
  have hδ1 : δ ≤ 1 / 100 := by linarith
  have hK2 : 0 < 4 * (K + 2) := by linarith
  have hCE1 : 0 < 4 * (CE + 1) := by linarith
  obtain ⟨t₁, ht₁⟩ : ∃ t : ℝ, t = min (min T 1)
      (min (ε / (4 * (K + 2))) (θ / (4 * (CE + 1)))) := ⟨_, rfl⟩
  have ht₁pos : 0 < t₁ := by
    rw [ht₁]
    exact lt_min (lt_min hT0 one_pos) (lt_min (div_pos hεpos hK2) (div_pos hθ0 hCE1))
  have ht₁T : t₁ ≤ T := by
    rw [ht₁]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have ht₁1 : t₁ ≤ 1 := by
    rw [ht₁]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have ht₁K : (K + 2) * t₁ ≤ ε / 4 := by
    have h' : t₁ ≤ ε / (4 * (K + 2)) := by
      rw [ht₁]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    rw [le_div_iff₀ hK2] at h'
    nlinarith
  have ht₁θ : 4 * (CE + 1) * t₁ ≤ θ := by
    have h' : t₁ ≤ θ / (4 * (CE + 1)) := by
      rw [ht₁]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    rw [le_div_iff₀ hCE1] at h'
    nlinarith
  -- the constant c₁
  have hpCE : 0 < 2 * Cψ * CE + 1 := by
    have := mul_nonneg (mul_nonneg two_pos.le hCψ0) hCE0
    linarith
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = min (cm₁ / 4) (c₀ / (2 * Cψ * CE + 1)) := ⟨_, rfl⟩
  have hc₁pos : 0 < c₁ := by
    rw [hc₁]; exact lt_min (by linarith) (div_pos hc₀pos hpCE)
  have hc₁le : c₁ ≤ cm₁ / 4 := by rw [hc₁]; exact min_le_left _ _
  have hc₁le' : c₁ * (2 * Cψ * CE + 1) ≤ c₀ := by
    have h' : c₁ ≤ c₀ / (2 * Cψ * CE + 1) := by rw [hc₁]; exact min_le_right _ _
    rwa [le_div_iff₀ hpCE] at h'
  have hc₁1 : c₁ ≤ 1 := by linarith
  refine ⟨δ, t₁, c₀, c₁, hδpos, hδ1, ht₁pos, ht₁T, ht₁1, hc₀pos, hc₁pos, hc₁1, ?_⟩
  intro t ht σ hσ r hr z z' hst
  obtain ⟨ht0, htt₁⟩ := ht
  obtain ⟨hσ1, hσ2⟩ := hσ
  obtain ⟨hr0, hr1⟩ := hr
  have htT : t ≤ T := le_trans htt₁ ht₁T
  have ht1 : t ≤ 1 := le_trans htt₁ ht₁1
  have hsubI : Icc 0 t ⊆ profileTimeInterval T := Icc_subset_Icc_right (by linarith)
  have hσI : σ ∈ Icc 0 t := ⟨by linarith, by linarith⟩
  have hrt : r ≤ t := by
    have : c₁ * t ≤ 1 * t := mul_le_mul_of_nonneg_right hc₁1 ht0.le
    linarith
  have htK : K * t + 2 * t ≤ ε / 4 := by
    have e3 : K * t + 2 * t = (K + 2) * t := by ring
    rw [e3]
    exact le_trans (mul_le_mul_of_nonneg_left htt₁ (by linarith)) ht₁K
  have htθ : 4 * (CE + 1) * t ≤ θ :=
    le_trans (mul_le_mul_of_nonneg_left htt₁ (by linarith)) ht₁θ
  have htε : t < ε := by
    have : 0 ≤ K * t := mul_nonneg hK0 ht0.le
    linarith
  -- states at σ
  have hst1 : ‖Φ σ 0 z - (x₀, v)‖ ≤ δ := hst.1
  have hst2 : ‖(Φ σ 0 z').2 - v'‖ ≤ δ := hst.2.1
  obtain ⟨hs1, hs2, hsY, hs4⟩ := tb_states_bounds he hr0.le (by linarith) hst
  have hR1 : ‖(Φ σ 0 z).2‖ ≤ Rv := by
    have h' := norm_add_le ((Φ σ 0 z).2 - v) v
    have h'' : ‖(Φ σ 0 z).2‖ ≤ ‖(Φ σ 0 z).2 - v‖ + ‖v‖ := by simpa using h'
    rw [hRv]; linarith [norm_nonneg v', norm_nonneg v]
  have hR2 : ‖(Φ σ 0 z').2‖ ≤ Rv := by
    have h' := norm_add_le ((Φ σ 0 z').2 - v') v'
    have h'' : ‖(Φ σ 0 z').2‖ ≤ ‖(Φ σ 0 z').2 - v'‖ + ‖v'‖ := by simpa using h'
    rw [hRv]; linarith [norm_nonneg v', norm_nonneg v]
  -- positions stay near the starting points on [0,t]
  have hflowZ : ∀ s ∈ Icc 0 t, ‖Φ s 0 z - (x₀, v)‖ < ε := by
    intro s hs
    have h1 : ‖Φ s 0 z - Φ σ 0 z‖ ≤ K * t := by
      rw [hK]; exact tb_traj_dist hΦ h htT ht1 hCE0 hCE z hRv0 hR1 hs hσI
    have e : Φ s 0 z - (x₀, v) = (Φ s 0 z - Φ σ 0 z) + (Φ σ 0 z - (x₀, v)) := by abel
    rw [e]
    have := norm_add_le (Φ s 0 z - Φ σ 0 z) (Φ σ 0 z - (x₀, v))
    linarith
  have hflowZ' : ∀ s ∈ Icc 0 t, ‖Φ s 0 z' - (x₀, v')‖ < ε := by
    intro s hs
    have h1 : ‖Φ s 0 z' - Φ σ 0 z'‖ ≤ K * t := by
      rw [hK]; exact tb_traj_dist hΦ h htT ht1 hCE0 hCE z' hRv0 hR2 hs hσI
    have e : Φ s 0 z' - (x₀, v') = (Φ s 0 z' - Φ σ 0 z') + (Φ σ 0 z' - (x₀, v')) := by abel
    rw [e]
    have := norm_add_le (Φ s 0 z' - Φ σ 0 z') (Φ σ 0 z' - (x₀, v'))
    have hs4' : ‖Φ σ 0 z' - (x₀, v')‖ ≤ δ + 2 * r := hs4
    have hr2 : 2 * r ≤ 2 * t := by linarith
    linarith
  -- score closeness along the pair
  have hAclose : ∀ s ∈ Icc 0 t,
      ‖(velocityScore f s (Φ s 0 z) - velocityScore f s (Φ s 0 z')) -
        (velocityScore f 0 (x₀, v) - velocityScore f 0 (x₀, v'))‖ ≤ θ := by
    intro s hs
    have hsI : s ∈ profileTimeInterval T := hsubI hs
    have hsε : |s| < ε := by
      rw [abs_of_nonneg hs.1]; linarith [hs.2]
    have e1 := hnearA s (Φ s 0 z) hsI hsε (hflowZ s hs)
    have e2 := hnearB s (Φ s 0 z') hsI hsε (hflowZ' s hs)
    have e : (velocityScore f s (Φ s 0 z) - velocityScore f s (Φ s 0 z')) -
        (velocityScore f 0 (x₀, v) - velocityScore f 0 (x₀, v')) =
        (velocityScore f s (Φ s 0 z) - velocityScore f 0 (x₀, v)) -
          (velocityScore f s (Φ s 0 z') - velocityScore f 0 (x₀, v')) := by abel
    rw [e]
    have := norm_sub_le (velocityScore f s (Φ s 0 z) - velocityScore f 0 (x₀, v))
      (velocityScore f s (Φ s 0 z') - velocityScore f 0 (x₀, v'))
    linarith
  -- the model separation, applied at τ = s - σ
  obtain ⟨Ath, hAth⟩ : ∃ g : ℝ → Pos, ∀ s,
      g s = velocityScore f s (Φ s 0 z) - velocityScore f s (Φ s 0 z') := ⟨_, fun s => rfl⟩
  obtain ⟨Yth, hYth⟩ : ∃ g : ℝ → Pos, ∀ s, g s = (Φ s 0 z).1 - (Φ s 0 z').1 :=
    ⟨_, fun s => rfl⟩
  have hAthc : ContinuousOn Ath (Icc 0 t) := by
    have e : Ath = fun s => velocityScore f s (Φ s 0 z) - velocityScore f s (Φ s 0 z') :=
      funext hAth
    rw [e]
    exact (tb_score_path_continuousOn hΦ h htT z).sub
      (tb_score_path_continuousOn hΦ h htT z')
  have hYthc : ContinuousOn Yth (Icc 0 t) := by
    have e : Yth = fun s => (Φ s 0 z).1 - (Φ s 0 z').1 := funext hYth
    rw [e]
    exact (continuous_fst.comp_continuousOn (tb_flow_continuousOn hΦ h htT z)).sub
      (continuous_fst.comp_continuousOn (tb_flow_continuousOn hΦ h htT z'))
  have hA0 : ‖velocityScore f 0 (x₀, v) - velocityScore f 0 (x₀, v')‖ ≤ 2 * Cψ := by
    have h0 := norm_sub_le (velocityScore f 0 (x₀, v)) (velocityScore f 0 (x₀, v'))
    have h1 := hCψ 0 hS0 (x₀, v)
    have h2 := hCψ 0 hS0 (x₀, v')
    linarith
  have hAclose' : ∀ s ∈ Icc 0 t,
      ‖Ath s - (velocityScore f 0 (x₀, v) - velocityScore f 0 (x₀, v'))‖ ≤ θ := by
    intro s hs
    rw [hAth]
    exact hAclose s hs
  have hYclose : ∀ s ∈ Icc 0 t,
      ‖Yth s - (r • e + (s - σ) • (v - v'))‖ ≤ θ * (r + |s - σ|) := by
    intro s hs
    have h1 := tb_Y_bound hΦ h htT hCE0 hCE z z' v v' e hs1 hs2 hsY hs hσI
    rw [hYth, ← Real.norm_eq_abs]
    have hc1 : 2 * δ + 2 * CE * t ≤ θ := by linarith
    have h2 : δ * r ≤ θ * r := mul_le_mul_of_nonneg_right (by linarith) hr0.le
    have h3 : (2 * δ + 2 * CE * t) * ‖s - σ‖ ≤ θ * ‖s - σ‖ :=
      mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
    have h4 : θ * (r + ‖s - σ‖) = θ * r + θ * ‖s - σ‖ := by ring
    linarith
  have hℓ : 0 < t / 4 := by linarith
  have hrℓ : r ≤ cm₁ * (t / 4) := by
    have h' : c₁ * t ≤ cm₁ / 4 * t := mul_le_mul_of_nonneg_right hc₁le ht0.le
    linarith
  have hℓb : t / 4 ≤ t - σ := by linarith
  have hAc : ContinuousOn (fun τ => Ath (τ + σ)) (Icc (-σ) (t - σ)) :=
    hAthc.comp (by fun_prop : Continuous (fun τ : ℝ => τ + σ)).continuousOn
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hYc : ContinuousOn (fun τ => Yth (τ + σ)) (Icc (-σ) (t - σ)) :=
    hYthc.comp (by fun_prop : Continuous (fun τ : ℝ => τ + σ)).continuousOn
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hAcl : ∀ τ ∈ Icc (-σ) (t - σ),
      ‖(fun τ => Ath (τ + σ)) τ - (velocityScore f 0 (x₀, v) - velocityScore f 0 (x₀, v'))‖ ≤ θ :=
    fun τ hτ => hAclose' (τ + σ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hYcl : ∀ τ ∈ Icc (-σ) (t - σ),
      ‖(fun τ => Yth (τ + σ)) τ - (r • e + τ • (v - v'))‖ ≤ θ * (r + |τ|) := by
    intro τ hτ
    have h' := hYclose (τ + σ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [add_sub_cancel_right] at h'
    exact h'
  obtain ⟨hint, hlow, hY0⟩ := hmodel (velocityScore f 0 (x₀, v) - velocityScore f 0 (x₀, v'))
    e (v - v') r σ (t - σ) (t / 4) (fun τ => Ath (τ + σ)) (fun τ => Yth (τ + σ))
    he hor rfl hκe hA0 hr0 hℓ hrℓ hσ1 hℓb hAc hYc hAcl hYcl
  beta_reduce at hint hlow hY0
  rw [← hc₀] at hint
  have hsh : ∫ τ in (-σ)..(t - σ), ⟪Ath (τ + σ), rieszKernel 2 (Yth (τ + σ))⟫_ℝ =
      ∫ s in (0:ℝ)..t, ⟪Ath s, rieszKernel 2 (Yth s)⟫_ℝ := by
    have h' := intervalIntegral.integral_comp_add_right
      (fun s => ⟪Ath s, rieszKernel 2 (Yth s)⟫_ℝ) σ (a := -σ) (b := t - σ)
    simp only [neg_add_cancel, sub_add_cancel] at h'
    exact h'
  rw [hsh] at hint
  have hlowS : ∀ s ∈ Icc 0 t, (r + |s - σ|) / 4 ≤ ‖Yth s‖ := by
    intro s hs
    have h1 := hlow (s - σ) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [sub_add_cancel] at h1
    exact h1
  have hKc : ContinuousOn (fun s => rieszKernel 2 (Yth s)) (Icc 0 t) := by
    intro s hs
    have hne : Yth s ≠ 0 := by
      intro h0
      have h1 := hlowS s hs
      rw [h0, norm_zero] at h1
      have h2 : 0 < (r + |s - σ|) / 4 := by positivity
      linarith
    exact ContinuousAt.comp_continuousWithinAt (tb_K_continuousAt hne) (hYthc s hs)
  have hMc : ContinuousOn (fun s => ⟪Ath s, rieszKernel 2 (Yth s)⟫_ℝ) (Icc 0 t) :=
    hAthc.inner hKc
  have hMi : IntervalIntegrable (fun s => ⟪Ath s, rieszKernel 2 (Yth s)⟫_ℝ) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht0.le]
    exact hMc
  have hE1i := tb_E_integrable hΦ h htT ht0.le hCψ hCE z
  have hE2i := tb_E_integrable hΦ h htT ht0.le hCψ hCE z'
  have hsplit : ∫ s in (0:ℝ)..t, bKernel (pulledBackKernel 2 f Φ) s z z' =
      (∫ s in (0:ℝ)..t, ⟪Ath s, rieszKernel 2 (Yth s)⟫_ℝ)
        - (∫ s in (0:ℝ)..t, ⟪velocityScore f s (Φ s 0 z), rieszField 2 f s ((Φ s 0 z).1)⟫_ℝ)
        - ∫ s in (0:ℝ)..t, ⟪velocityScore f s (Φ s 0 z'), rieszField 2 f s ((Φ s 0 z').1)⟫_ℝ := by
    have hcongr : EqOn (fun s => bKernel (pulledBackKernel 2 f Φ) s z z')
        (fun s => (⟪Ath s, rieszKernel 2 (Yth s)⟫_ℝ
          - ⟪velocityScore f s (Φ s 0 z), rieszField 2 f s ((Φ s 0 z).1)⟫_ℝ)
          - ⟪velocityScore f s (Φ s 0 z'), rieszField 2 f s ((Φ s 0 z').1)⟫_ℝ)
        (uIcc 0 t) := by
      intro s _
      dsimp only
      rw [tb_bKernel_eq, hAth, hYth]
    rw [intervalIntegral.integral_congr hcongr]
    rw [intervalIntegral.integral_sub (hMi.sub hE1i) hE2i,
      intervalIntegral.integral_sub hMi hE1i]
  -- bounds on the field terms
  have hI1 : ‖∫ s in (0:ℝ)..t,
      ⟪velocityScore f s (Φ s 0 z), rieszField 2 f s ((Φ s 0 z).1)⟫_ℝ‖ ≤ Cψ * CE * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs =>
      tb_field_term_bound hCψ hCE (hsubI (Ioc_subset_Icc_self (by rwa [uIoc_of_le ht0.le] at hs)))
        (Φ s 0 z))
  have hI2 : ‖∫ s in (0:ℝ)..t,
      ⟪velocityScore f s (Φ s 0 z'), rieszField 2 f s ((Φ s 0 z').1)⟫_ℝ‖ ≤ Cψ * CE * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs =>
      tb_field_term_bound hCψ hCE (hsubI (Ioc_subset_Icc_self (by rwa [uIoc_of_le ht0.le] at hs)))
        (Φ s 0 z'))
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos ht0] at hI1 hI2
  have hI1' := abs_le.mp hI1
  have hI2' := abs_le.mp hI2
  -- the coupling constant: 2 Cψ CE t ≤ c₀ / r
  have hcorr : 2 * Cψ * CE * t ≤ c₀ / r := by
    rw [le_div_iff₀ hr0]
    have hC2 : 0 ≤ 2 * Cψ * CE := by
      have := mul_nonneg two_pos.le hCψ0
      exact mul_nonneg this hCE0
    have k1 : 2 * Cψ * CE * t * r ≤ 2 * Cψ * CE * t * (c₁ * t) :=
      mul_le_mul_of_nonneg_left hr1 (mul_nonneg hC2 ht0.le)
    have k2 : t * t ≤ 1 := by
      have := mul_le_mul ht1 ht1 ht0.le zero_le_one
      linarith
    have k3 : 2 * Cψ * CE * t * (c₁ * t) ≤ 2 * Cψ * CE * c₁ := by
      have e6 : 2 * Cψ * CE * t * (c₁ * t) = (2 * Cψ * CE * c₁) * (t * t) := by ring
      rw [e6]
      exact mul_le_of_le_one_right (mul_nonneg hC2 hc₁pos.le) k2
    have k4 : 2 * Cψ * CE * c₁ ≤ c₁ * (2 * Cψ * CE + 1) := by linarith [hc₁pos]
    linarith
  have hM2 : 2 * (c₀ / r) ≤ ∫ s in (0:ℝ)..t, ⟪Ath s, rieszKernel 2 (Yth s)⟫_ℝ := by
    have e5 : 2 * c₀ / r = 2 * (c₀ / r) := by ring
    rw [← e5]
    exact hint
  refine ⟨?_, ?_, ?_⟩
  · rw [hsplit]
    linarith [hI1'.1, hI1'.2, hI2'.1, hI2'.2, hcorr, hM2]
  · intro s hs
    have h1 := hlowS s hs
    rw [hYth] at h1
    exact h1
  · have h1 := hY0
    rw [zero_add, hYth] at h1
    exact h1

/-- Encounter estimate along the Vlasov flow (brief File 2, `tb_encounter`). -/
theorem tb_encounter {T : ℝ} {f : ℝ → Phase → ℝ} (D : LinearisedPropagatorData 2 T f)
    (h : PathLossProfile T f) :
    ∃ x₀ v v' e : Pos, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 100 ∧
      ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ T ∧ t₁ ≤ 1 ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧
      ‖e‖ = 1 ∧ ⟪e, v - v'⟫_ℝ = 0 ∧ 1 ≤ ‖v - v'‖ ∧
      ∀ t ∈ Ioc 0 t₁, ∀ σ ∈ Icc (t / 4) (3 * t / 4), ∀ r ∈ Ioc 0 (c₁ * t),
        ∀ z z' : Phase, (D.Φ σ 0 z, D.Φ σ 0 z') ∈ tbStates x₀ v v' e δ r →
          c₀ / r ≤ ∫ s in (0:ℝ)..t, bKernel (pulledBackKernel 2 f D.Φ) s z z' ∧
          (∀ s ∈ Icc 0 t, (r + |s - σ|) / 4 ≤ ‖(D.Φ s 0 z).1 - (D.Φ s 0 z').1‖) ∧
          ‖(D.Φ σ 0 z).1 - (D.Φ σ 0 z').1‖ ≤ 2 * r := by
  obtain ⟨x₀, v, v', e, κ, hκ, he, hor, hM, hκe⟩ := tb_velocities h 1
  obtain ⟨δ, t₁, c₀, c₁, hδ, hδ1, ht₁, ht₁T, ht₁1, hc₀, hc₁, -, hcore⟩ :=
    tb_core D.frame h x₀ v v' e κ hκ he hor hM hκe
  exact ⟨x₀, v, v', e, δ, hδ, hδ1, t₁, ht₁, ht₁T, ht₁1, c₀, hc₀, c₁, hc₁, he, hor, hM, hcore⟩

/-- Stability of the encounter estimate under perturbations of the starting points
(brief File 2, `tb_encounter_stable`): if the states of `(z, z')` at `σ` lie in the
`(δ/2) r`-ball and `‖ζ - z‖, ‖ζ' - z'‖ ≤ c₂ r`, then the states of `(ζ, ζ')` lie in
the `δ r`-ball, and the conclusion of `tb_encounter` holds for `(ζ, ζ')`. -/
theorem tb_encounter_stable {T : ℝ} {f : ℝ → Phase → ℝ} (D : LinearisedPropagatorData 2 T f)
    (h : PathLossProfile T f) :
    ∃ x₀ v v' e : Pos, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 100 ∧
      ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ T ∧ t₁ ≤ 1 ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧
      ∃ c₂ : ℝ, 0 < c₂ ∧
      ‖e‖ = 1 ∧ ⟪e, v - v'⟫_ℝ = 0 ∧ 1 ≤ ‖v - v'‖ ∧
      ∀ t ∈ Ioc 0 t₁, ∀ σ ∈ Icc (t / 4) (3 * t / 4), ∀ r ∈ Ioc 0 (c₁ * t),
        ∀ z z' ζ ζ' : Phase, (D.Φ σ 0 z, D.Φ σ 0 z') ∈ tbStates x₀ v v' e (δ / 2) r →
          ‖ζ - z‖ ≤ c₂ * r → ‖ζ' - z'‖ ≤ c₂ * r →
          (D.Φ σ 0 ζ, D.Φ σ 0 ζ') ∈ tbStates x₀ v v' e δ r ∧
          c₀ / r ≤ ∫ s in (0:ℝ)..t, bKernel (pulledBackKernel 2 f D.Φ) s ζ ζ' ∧
          (∀ s ∈ Icc 0 t, (r + |s - σ|) / 4 ≤ ‖(D.Φ s 0 ζ).1 - (D.Φ s 0 ζ').1‖) ∧
          ‖(D.Φ σ 0 ζ).1 - (D.Φ σ 0 ζ').1‖ ≤ 2 * r := by
  obtain ⟨x₀, v, v', e, κ, hκ, he, hor, hM1, hκe⟩ := tb_velocities h 1
  obtain ⟨δ, t₁, c₀, c₁, hδ, hδ1, ht₁, ht₁T, ht₁1, hc₀, hc₁, hc₁1, hcore⟩ :=
    tb_core D.frame h x₀ v v' e κ hκ he hor hM1 hκe
  obtain ⟨M, hM0, hMl⟩ := tb_flow_lip h D.frame
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℝ, c = δ / (4 * (M + 1)) := ⟨_, rfl⟩
  have hc₂pos : 0 < c₂ := by rw [hc₂]; exact div_pos hδ (by linarith)
  have hMc : M * c₂ ≤ δ / 4 := by
    rw [hc₂, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  refine ⟨x₀, v, v', e, δ, hδ, hδ1, t₁, ht₁, ht₁T, ht₁1, c₀, hc₀, c₁, hc₁, c₂, hc₂pos,
    he, hor, hM1, ?_⟩
  intro t ht σ hσ r hr z z' ζ ζ' hst hζ hζ'
  have htT : t ≤ T := le_trans ht.2 ht₁T
  have ht1 : t ≤ 1 := le_trans ht.2 ht₁1
  have hσI : σ ∈ profileTimeInterval T :=
    ⟨by linarith [hσ.1, ht.1], by linarith [hσ.2, ht.1]⟩
  have hr1 : r ≤ 1 := by
    have : c₁ * t ≤ 1 * t := mul_le_mul_of_nonneg_right hc₁1 ht.1.le
    linarith [hr.2]
  have hδr : δ * r ≤ δ := mul_le_of_le_one_right hδ.le hr1
  have hr0 : 0 ≤ r := hr.1.le
  have hflow : ∀ a b : Phase, ‖D.Φ σ 0 a - D.Φ σ 0 b‖ ≤ M * ‖a - b‖ := by
    intro a b
    have := hMl σ hσI a b
    rwa [dist_eq_norm, dist_eq_norm] at this
  -- the perturbed flow stays within δ r / 4 of the unperturbed one
  have hd1 : ‖D.Φ σ 0 ζ - D.Φ σ 0 z‖ ≤ δ / 4 * r := by
    have h1 := hflow ζ z
    have h2 : M * ‖ζ - z‖ ≤ M * (c₂ * r) := mul_le_mul_of_nonneg_left hζ hM0
    have h3 : M * (c₂ * r) = (M * c₂) * r := by ring
    have h4 : (M * c₂) * r ≤ δ / 4 * r := mul_le_mul_of_nonneg_right hMc hr0
    linarith
  have hd2 : ‖D.Φ σ 0 ζ' - D.Φ σ 0 z'‖ ≤ δ / 4 * r := by
    have h1 := hflow ζ' z'
    have h2 : M * ‖ζ' - z'‖ ≤ M * (c₂ * r) := mul_le_mul_of_nonneg_left hζ' hM0
    have h3 : M * (c₂ * r) = (M * c₂) * r := by ring
    have h4 : (M * c₂) * r ≤ δ / 4 * r := mul_le_mul_of_nonneg_right hMc hr0
    linarith
  have hst1 : ‖D.Φ σ 0 z - (x₀, v)‖ ≤ δ / 2 := hst.1
  have hst2 : ‖(D.Φ σ 0 z').2 - v'‖ ≤ δ / 2 := hst.2.1
  have hst3 : ‖(D.Φ σ 0 z).1 - (D.Φ σ 0 z').1 - r • e‖ ≤ δ / 2 * r := hst.2.2
  have hmem : (D.Φ σ 0 ζ, D.Φ σ 0 ζ') ∈ tbStates x₀ v v' e δ r := by
    refine ⟨?_, ?_, ?_⟩
    · show ‖D.Φ σ 0 ζ - (x₀, v)‖ ≤ δ
      have e1 : D.Φ σ 0 ζ - (x₀, v) = (D.Φ σ 0 ζ - D.Φ σ 0 z) + (D.Φ σ 0 z - (x₀, v)) := by
        abel
      have := norm_add_le (D.Φ σ 0 ζ - D.Φ σ 0 z) (D.Φ σ 0 z - (x₀, v))
      rw [e1]
      linarith
    · have e2 : (D.Φ σ 0 ζ').2 - v' = (D.Φ σ 0 ζ' - D.Φ σ 0 z').2 + ((D.Φ σ 0 z').2 - v') := by
        simp only [Prod.snd_sub]
        abel
      have n1 := norm_add_le (D.Φ σ 0 ζ' - D.Φ σ 0 z').2 ((D.Φ σ 0 z').2 - v')
      have n2 : ‖(D.Φ σ 0 ζ' - D.Φ σ 0 z').2‖ ≤ ‖D.Φ σ 0 ζ' - D.Φ σ 0 z'‖ := norm_snd_le _
      show ‖(D.Φ σ 0 ζ').2 - v'‖ ≤ δ
      rw [e2]
      linarith
    · have e3 : (D.Φ σ 0 ζ).1 - (D.Φ σ 0 ζ').1 - r • e =
          ((D.Φ σ 0 z).1 - (D.Φ σ 0 z').1 - r • e) +
            ((D.Φ σ 0 ζ - D.Φ σ 0 z).1 - (D.Φ σ 0 ζ' - D.Φ σ 0 z').1) := by
        simp only [Prod.fst_sub]
        abel
      have n1 := norm_add_le ((D.Φ σ 0 z).1 - (D.Φ σ 0 z').1 - r • e)
        ((D.Φ σ 0 ζ - D.Φ σ 0 z).1 - (D.Φ σ 0 ζ' - D.Φ σ 0 z').1)
      have n2 := norm_sub_le (D.Φ σ 0 ζ - D.Φ σ 0 z).1 (D.Φ σ 0 ζ' - D.Φ σ 0 z').1
      have n3 : ‖(D.Φ σ 0 ζ - D.Φ σ 0 z).1‖ ≤ ‖D.Φ σ 0 ζ - D.Φ σ 0 z‖ := norm_fst_le _
      have n4 : ‖(D.Φ σ 0 ζ' - D.Φ σ 0 z').1‖ ≤ ‖D.Φ σ 0 ζ' - D.Φ σ 0 z'‖ := norm_fst_le _
      show ‖(D.Φ σ 0 ζ).1 - (D.Φ σ 0 ζ').1 - r • e‖ ≤ δ * r
      rw [e3]
      nlinarith
  exact ⟨hmem, hcore t ht σ hσ r hr ζ ζ' hmem⟩
