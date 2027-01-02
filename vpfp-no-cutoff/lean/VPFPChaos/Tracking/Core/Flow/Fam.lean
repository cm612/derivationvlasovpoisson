module

public import VPFPChaos.Tracking.Core.Flow.Deriv

/-!
# Families of fields with bounded derivatives

A family `F : ι → ℝ → V → V` is admissible of order `k` when each field is smooth, continuous in
the time for each point, and the derivatives of orders `1, …, k` are bounded uniformly in the index,
the time and the point. This file collects the uniform consequences used by the induction:
Lipschitz bounds, joint continuity, and continuity in time of directional derivatives.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core.Flow

open Set Filter Topology

set_option linter.unusedSectionVars false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A family of fields of order `k`. -/
structure trkCF_Fam (k : ℕ) {ι : Type*} (F : ι → ℝ → V → V) : Prop where
  cont : ∀ i y, Continuous fun r => F i r y
  smooth : ∀ i r, ContDiff ℝ (⊤ : ℕ∞) (F i r)
  bd : ∀ j, 1 ≤ j → j ≤ k → ∃ M : ℝ, ∀ i r y, ‖iteratedFDeriv ℝ j (F i r) y‖ ≤ M

/-- Lipschitz bound from a bound on the derivative. -/
theorem trkCF_lip_of_fderiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : V → W} {M : ℝ} (hg : Differentiable ℝ g) (hM : ∀ y, ‖fderiv ℝ g y‖ ≤ M) :
    ∀ y y', ‖g y - g y'‖ ≤ M * ‖y - y'‖ := by
  intro y y'
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := g) (s := univ) (C := M)
    (fun x _ => hg x) (fun x _ => hM x) convex_univ (mem_univ y') (mem_univ y)
  simpa [norm_sub_rev] using this

/-- Joint continuity from continuity in time and a uniform Lipschitz bound in the point. -/
theorem trkCF_joint_of_lip {f : ℝ → V → V} {L : ℝ}
    (hc : ∀ y, Continuous fun r => f r y) (hL : ∀ r y y', ‖f r y - f r y'‖ ≤ L * ‖y - y'‖) :
    Continuous fun p : ℝ × V => f p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p0 => ?_
  refine Metric.continuousAt_iff.2 fun ε hε => ?_
  have hL' : 0 ≤ |L| + 1 := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuous_iff.1 (hc p0.2) p0.1 (ε / 2) (by linarith)
  refine ⟨min δ₁ (ε / (2 * (|L| + 1))), lt_min hδ₁ (by positivity), fun p hp => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hp
  obtain ⟨hp1, hp2⟩ := hp
  have hA : dist (f p.1 p.2) (f p.1 p0.2) < ε / 2 := by
    rw [dist_eq_norm]
    have h2 : dist p.2 p0.2 < ε / (2 * (|L| + 1)) := lt_of_lt_of_le hp2 (min_le_right _ _)
    have h3 := hL p.1 p.2 p0.2
    have h4 : |L| * dist p.2 p0.2 ≤ |L| * (ε / (2 * (|L| + 1))) :=
      mul_le_mul_of_nonneg_left h2.le (abs_nonneg L)
    have h5 : |L| * (ε / (2 * (|L| + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg L]
    rw [dist_eq_norm] at h4
    have h6 : L * ‖p.2 - p0.2‖ ≤ |L| * ‖p.2 - p0.2‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)
    linarith
  have hB : dist (f p.1 p0.2) (f p0.1 p0.2) < ε / 2 := by
    have := h₁ p.1 (lt_of_lt_of_le hp1 (min_le_left _ _))
    simpa using this
  calc dist (f p.1 p.2) (f p0.1 p0.2)
      ≤ dist (f p.1 p.2) (f p.1 p0.2) + dist (f p.1 p0.2) (f p0.1 p0.2) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hA hB
    _ = ε := by ring

/-- Lipschitz bound in the point for a family of order at least one. -/
theorem trkCF_fam_lip {k : ℕ} {ι : Type*} {F : ι → ℝ → V → V} (hF : trkCF_Fam k F)
    (hk : 1 ≤ k) : ∃ L : ℝ, ∀ i r y y', ‖F i r y - F i r y'‖ ≤ L * ‖y - y'‖ := by
  obtain ⟨M, hM⟩ := hF.bd 1 le_rfl hk
  refine ⟨M, fun i r y y' => ?_⟩
  exact trkCF_lip_of_fderiv ((hF.smooth i r).differentiable (by simp)) (fun y => by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]; exact hM i r y) y y'

/-- The derivative of a smooth map with bounded second derivative is Lipschitz. -/
theorem trkCF_fderiv_lip {g : V → V} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {M : ℝ}
    (hM : ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ M) :
    ∀ y y', ‖fderiv ℝ g y - fderiv ℝ g y'‖ ≤ M * ‖y - y'‖ := by
  have hd : Differentiable ℝ (fderiv ℝ g) :=
    ((hg.fderiv_right (m := 1) (by simp)).differentiable (by simp))
  refine trkCF_lip_of_fderiv hd (fun y => ?_)
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
  exact hM y

/-- Continuity in time of the directional derivatives of a family of order at least two:
difference quotients converge uniformly in the time, by the second order Taylor bound. -/
theorem trkCF_deriv_cont {k : ℕ} {ι : Type*} {F : ι → ℝ → V → V} (hF : trkCF_Fam k F)
    (hk : 2 ≤ k) (i : ι) (y v : V) :
    Continuous fun r => fderiv ℝ (F i r) y v := by
  obtain ⟨M, hM⟩ := hF.bd 2 (by norm_num) hk
  set K : ℝ := max M 0 with hKdef
  have hK0 : 0 ≤ K := le_max_right _ _
  have hDl : ∀ r y' y'', ‖fderiv ℝ (F i r) y' - fderiv ℝ (F i r) y''‖ ≤ K * ‖y' - y''‖ := by
    intro r y' y''
    exact trkCF_fderiv_lip (M := K) (hF.smooth i r) (fun z => (hM i r z).trans (le_max_left M 0)) y' y''
  let q : ℕ → ℝ → V := fun n r =>
    ((n : ℝ) + 1) • (F i r (y + (1 / ((n : ℝ) + 1)) • v) - F i r y)
  have hq : ∀ n, Continuous (q n) := by
    intro n
    exact (continuous_const.smul ((hF.cont i (y + (1 / ((n : ℝ) + 1)) • v)).sub (hF.cont i y)))
  have hunif : TendstoUniformly q (fun r => fderiv ℝ (F i r) y v) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * (K * ‖v‖ ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 := h0.mul_const (K * ‖v‖ ^ 2)
      rwa [zero_mul] at h1
    filter_upwards [(tendsto_order.1 hlim).2 ε hε] with n hn r
    set τ : ℝ := 1 / ((n : ℝ) + 1) with hτ
    have hτpos : 0 < τ := by positivity
    have hcτ : ((n : ℝ) + 1) * τ = 1 := by rw [hτ]; field_simp
    have hT := trkCF_taylor (G := F i r) (Dg := fun z => fderiv ℝ (F i r) z)
      (fun z => ((hF.smooth i r).differentiable (by simp) z).hasFDerivAt) (hDl r) hK0
      y (y + τ • v)
    have hsub : y + τ • v - y = τ • v := by abel
    simp only [hsub, map_smul, norm_smul, Real.norm_of_nonneg hτpos.le, mul_pow] at hT
    rw [dist_eq_norm, norm_sub_rev]
    have hA : q n r - fderiv ℝ (F i r) y v
        = ((n : ℝ) + 1) • (F i r (y + τ • v) - F i r y - τ • fderiv ℝ (F i r) y v) := by
      show ((n : ℝ) + 1) • (F i r (y + τ • v) - F i r y) - fderiv ℝ (F i r) y v = _
      simp only [smul_sub, smul_smul, hcτ, one_smul]
    rw [hA, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    have h3 := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    have h4 : ((n : ℝ) + 1) * (K * (τ ^ 2 * ‖v‖ ^ 2)) = τ * (K * ‖v‖ ^ 2) := by
      linear_combination (τ * (K * ‖v‖ ^ 2)) * hcτ
    calc ((n : ℝ) + 1) * ‖F i r (y + τ • v) - F i r y - τ • fderiv ℝ (F i r) y v‖
        ≤ ((n : ℝ) + 1) * (K * (τ ^ 2 * ‖v‖ ^ 2)) := h3
      _ = τ * (K * ‖v‖ ^ 2) := h4
      _ < ε := hn
  exact hunif.continuous (Eventually.frequently (Eventually.of_forall fun n => hq n))

/-- Elementary smallness: `c * x < ε / 3` when `x < ε / (3 (c + 1))`, `c, x ≥ 0`. -/
theorem trkCF_small_mul {c x ε : ℝ} (hc : 0 ≤ c) (hx0 : 0 ≤ x) (hε : 0 < ε)
    (hx : x < ε / (3 * (c + 1))) : c * x < ε / 3 := by
  have h3 : 0 < 3 * (c + 1) := by positivity
  have hx' : x * (3 * (c + 1)) < ε := (lt_div_iff₀ h3).1 hx
  nlinarith

/-- Joint continuity of an applied derivative `(r, y, v) ↦ D r y v`, from continuity in the time
and Lipschitz bounds in the point and in the direction. -/
theorem trkCF_joint_applied {D : ℝ → V → V → V} {K : ℝ}
    (hc : ∀ y v, Continuous fun r => D r y v)
    (hy : ∀ r y y' v, ‖D r y v - D r y' v‖ ≤ K * ‖y - y'‖ * ‖v‖)
    (hv : ∀ r y v v', ‖D r y v - D r y v'‖ ≤ K * ‖v - v'‖) :
    Continuous fun q : ℝ × V × V => D q.1 q.2.1 q.2.2 := by
  rw [Metric.continuous_iff]
  rintro ⟨r0, y0, v0⟩ ε hε
  set L : ℝ := |K| with hL
  have hL0 : 0 ≤ L := abs_nonneg K
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuous_iff.1 (hc y0 v0) r0 (ε / 3) (by linarith)
  have hδ₂ : 0 < ε / (3 * (L * ‖v0‖ + 1)) := by positivity
  have hδ₃ : 0 < ε / (3 * (L + 1)) := by positivity
  refine ⟨min δ₁ (min (ε / (3 * (L * ‖v0‖ + 1))) (ε / (3 * (L + 1)))), lt_min hδ₁
    (lt_min hδ₂ hδ₃), fun q hq => ?_⟩
  obtain ⟨r, y, v⟩ := q
  simp only [Prod.dist_eq, max_lt_iff] at hq
  obtain ⟨hr, hy', hv'⟩ := hq
  have hr' : dist r r0 < δ₁ := lt_of_lt_of_le hr (min_le_left _ _)
  have hy'' : dist y y0 < ε / (3 * (L * ‖v0‖ + 1)) :=
    lt_of_lt_of_le hy' ((min_le_right _ _).trans (min_le_left _ _))
  have hv'' : dist v v0 < ε / (3 * (L + 1)) :=
    lt_of_lt_of_le hv' ((min_le_right _ _).trans (min_le_right _ _))
  have hA : ‖D r y v - D r y v0‖ < ε / 3 := by
    refine lt_of_le_of_lt (hv r y v v0) ?_
    have h1 := trkCF_small_mul (c := L) (x := ‖v - v0‖) (ε := ε) hL0 (norm_nonneg _) hε
      (by rw [← dist_eq_norm]; exact hv'')
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg (v - v0))
    linarith
  have hB : ‖D r y v0 - D r y0 v0‖ < ε / 3 := by
    refine lt_of_le_of_lt (hy r y y0 v0) ?_
    have h2 := trkCF_small_mul (c := L * ‖v0‖) (x := ‖y - y0‖) (ε := ε)
      (by positivity) (norm_nonneg _) hε (by rw [← dist_eq_norm]; exact hy'')
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self K)
      (mul_nonneg (norm_nonneg (y - y0)) (norm_nonneg v0))
    nlinarith [h2, h3]
  have hC : ‖D r y0 v0 - D r0 y0 v0‖ < ε / 3 := by
    rw [← dist_eq_norm]
    exact h₁ r hr'
  have htri : ‖D r y v - D r0 y0 v0‖ ≤ ‖D r y v - D r y v0‖ + ‖D r y v0 - D r y0 v0‖ +
      ‖D r y0 v0 - D r0 y0 v0‖ := by
    have e1 : D r y v - D r0 y0 v0 = (D r y v - D r y v0) + (D r y v0 - D r y0 v0)
        + (D r y0 v0 - D r0 y0 v0) := by abel
    rw [e1]
    exact norm_add₃_le
  rw [dist_eq_norm]
  linarith

end VPFPChaos.Tracking.Core.Flow
