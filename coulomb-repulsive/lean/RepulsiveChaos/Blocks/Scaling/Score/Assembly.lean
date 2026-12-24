module
public import RepulsiveChaos.Blocks.Scaling.Score.Transport

@[expose] public section
namespace RepulsiveChaos.ScoreSplit
open MeasureTheory Set

/-- (SC16) The five `StressScore` bounds for `g₀`, for `u ∈ [0,p.T]` with `τ u ∈ [t₀, t₀+t] ⊂ [0,T] ⊂` window. -/
theorem g0_stress_bounds {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {c W t₀ t pT : ℝ} (hc : 0 < c) (hW : 0 < W) (hW1 : W ≤ 1) (hcW : c / W ≤ 1) (ht1 : t ≤ 1) (ht0 : 0 ≤ t)
    (hpT : pT = t * W / c) (ht₀ : t₀ ∈ Icc 0 T) (ht₀t : t₀ + t ≤ T) {u : ℝ} (hu : u ∈ Icc 0 pT) (z : Phase) :
    ‖velHess (g0 c W t₀ f) u z‖ +
      ‖fderiv ℝ (fun v => velHess (g0 c W t₀ f) u (z.1, v)) z.2‖ +
      (1 + pT) * (‖fderiv ℝ (fun x => velGrad (g0 c W t₀ f) u (x, z.2)) z.1‖ +
        ‖fderiv ℝ (fun y : ℝ × Phase => velHess (g0 c W t₀ f) y.1 y.2) (u, z) (1, (z.2, 0))‖) ≤
      8 * C + 2 * C * C := by
  have hC : 0 ≤ C := hf.C_pos.le
  have hcW0 : 0 ≤ c / W := div_nonneg hc.le hW.le
  have hpT0 : 0 ≤ pT := by
    rw [hpT]; exact div_nonneg (mul_nonneg ht0 hW.le) hc.le
  have hut : c * u / W ≤ t := by
    rw [div_le_iff₀ hW]
    calc c * u ≤ c * pT := mul_le_mul_of_nonneg_left hu.2 hc.le
      _ = t * W := by rw [hpT]; field_simp
  have hu0 : 0 ≤ c * u / W := div_nonneg (mul_nonneg hc.le hu.1) hW.le
  have hmem : tau c W t₀ u ∈ paddedWindow T pad := by
    have h1 : t₀ ≤ tau c W t₀ u := by unfold tau; linarith
    have h2 : tau c W t₀ u ≤ T := by unfold tau; linarith [ht₀t]
    exact ⟨by linarith [ht₀.1, hf.pad_pos], by linarith [hf.pad_pos]⟩
  obtain ⟨_, hH, hS, hW'⟩ := score_derivative_bounds hf hmem (physPt c W z)
  have hMat := score_hessian_material_bound hf hmem (physPt c W z)
  have hA : ‖velHess (g0 c W t₀ f) u z‖ ≤ C := by
    rw [velHess_g0_eq hf hW hmem z]; exact hH
  have hB : ‖fderiv ℝ (fun v => velHess (g0 c W t₀ f) u (z.1, v)) z.2‖ ≤ C := by
    rw [velHess_g0_dv hf hW hmem z]
    refine (le_of_eq (norm_smul_of_nonneg (E := Pos →L[ℝ] Pos →L[ℝ] Pos) hW.le _)).trans ?_
    calc W * ‖fderiv ℝ (fun w : Pos => scoreHess f (tau c W t₀ u, ((physPt c W z).1, w))) (physPt c W z).2‖
        ≤ 1 * C := mul_le_mul hW1 hW' (by positivity) zero_le_one
      _ = C := one_mul C
  have hXa : ‖fderiv ℝ (fun x => velGrad (g0 c W t₀ f) u (x, z.2)) z.1‖ ≤ c / W * C := by
    rw [velGrad_g0_dx hf hW hmem z]
    refine (le_of_eq (norm_smul_of_nonneg (E := Pos →L[ℝ] Pos) hcW0 _)).trans ?_
    exact mul_le_mul_of_nonneg_left hS hcW0
  have hXb : ‖fderiv ℝ (fun y : ℝ × Phase => velHess (g0 c W t₀ f) y.1 y.2) (u, z) (1, (z.2, 0))‖
      ≤ c / W * (C * C + 2 * C) := by
    rw [velHess_g0_dt hf hc hW hmem z]
    refine (le_of_eq (norm_smul_of_nonneg (E := Pos →L[ℝ] Pos) hcW0 _)).trans ?_
    exact mul_le_mul_of_nonneg_left hMat hcW0
  have hk : (1 + pT) * (c / W) ≤ 2 := by
    have e : (1 + pT) * (c / W) = c / W + t := by
      rw [hpT]; field_simp
    linarith
  have hK0 : 0 ≤ C + (C * C + 2 * C) := by nlinarith
  have h1pT : 0 ≤ 1 + pT := by linarith
  have hsum : ‖fderiv ℝ (fun x => velGrad (g0 c W t₀ f) u (x, z.2)) z.1‖ +
      ‖fderiv ℝ (fun y : ℝ × Phase => velHess (g0 c W t₀ f) y.1 y.2) (u, z) (1, (z.2, 0))‖
      ≤ c / W * (C + (C * C + 2 * C)) := by
    rw [mul_add]; exact add_le_add hXa hXb
  have hprod : (1 + pT) * (‖fderiv ℝ (fun x => velGrad (g0 c W t₀ f) u (x, z.2)) z.1‖ +
        ‖fderiv ℝ (fun y : ℝ × Phase => velHess (g0 c W t₀ f) y.1 y.2) (u, z) (1, (z.2, 0))‖)
      ≤ 2 * (C + (C * C + 2 * C)) := by
    calc (1 + pT) * (‖fderiv ℝ (fun x => velGrad (g0 c W t₀ f) u (x, z.2)) z.1‖ +
          ‖fderiv ℝ (fun y : ℝ × Phase => velHess (g0 c W t₀ f) y.1 y.2) (u, z) (1, (z.2, 0))‖)
        ≤ (1 + pT) * (c / W * (C + (C * C + 2 * C))) := mul_le_mul_of_nonneg_left hsum h1pT
      _ = (1 + pT) * (c / W) * (C + (C * C + 2 * C)) := by ring
      _ ≤ 2 * (C + (C * C + 2 * C)) := mul_le_mul_of_nonneg_right hk hK0
  linarith

/-- (RS9) PARENT: the rescaled score exists with a constant depending only on `Cdata`. -/
theorem rescaled_score_exists (δ σ T pad Cdata cdata : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ Cscore : ℝ, 0 < Cscore ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (f : ℝ → Phase → ℝ), RepulsiveData T pad Cdata cdata f → ∀ (t₀ t : ℝ),
      t₀ ∈ Icc 0 T → t₀+t ≤ T → 0 ≤ t → t ≤ blockH N → ∀ p : StressParams, p.N = N → p.T = t*bumpW δ N/coreRadius δ N →
      ∃ g : ℝ × Phase → ℝ, StressScore p Cscore g ∧ ∀ u ∈ Icc 0 p.T, ∀ z : Phase,
        g (u,z) = -((bumpW δ N)^2)⁻¹*Real.log (f (t₀+coreRadius δ N*u/bumpW δ N) (coreRadius δ N • z.1,bumpW δ N • z.2)) := by
  refine ⟨8 * |Cdata| + 2 * Cdata * Cdata + 1, by nlinarith [abs_nonneg Cdata, mul_self_nonneg Cdata], 1, ?_⟩
  intro N hN f hf t₀ t ht₀ ht₀t ht0 htN p hpN hpT
  obtain ⟨hc, hW, hW1, hcW, hbH⟩ := scales_le_one δ hδ.le hδ' N hN
  have hpad : 0 < pad := hf.pad_pos
  have ht1 : t ≤ 1 := htN.trans hbH
  have hε : 0 < pad / 2 * bumpW δ N / coreRadius δ N := div_pos (mul_pos (by linarith) hW) hc
  set c := coreRadius δ N with hc_def
  set W := bumpW δ N with hW_def
  set ε := pad / 2 * W / c with hε_def
  have hc0 : c ≠ 0 := hc.ne'
  have hW0 : W ≠ 0 := hW.ne'
  have hpT0 : 0 ≤ p.T := by rw [hpT]; exact div_nonneg (mul_nonneg ht0 hW.le) hc.le
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := timeCutoff_exists 0 p.T ε hε hpT0
  have hcε : c * ε / W = pad / 2 := by rw [hε_def]; field_simp
  have hcT : c * p.T / W = t := by rw [hpT]; field_simp
  have hwin : ∀ u ∈ Icc (0 - ε) (p.T + ε), tau c W t₀ u ∈ paddedWindow T pad := by
    intro u hu
    have h1 : c * (0 - ε) / W ≤ c * u / W :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.1 hc.le) hW.le
    have h2 : c * u / W ≤ c * (p.T + ε) / W :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 hc.le) hW.le
    have h3 : c * (p.T + ε) / W = t + pad / 2 := by
      rw [mul_add, add_div, hcT, hcε]
    have h4 : c * (0 - ε) / W = -(pad / 2) := by
      rw [zero_sub, mul_neg, neg_div, hcε]
    unfold paddedWindow tau
    exact ⟨by linarith [ht₀.1], by linarith [ht₀t]⟩
  have hg4 : ContDiff ℝ 4 (gcut c W t₀ f χ) := gcut_contDiff hf c W t₀ (0 - ε) (p.T + ε) hχ hχ0 hwin
  refine ⟨gcut c W t₀ f χ, ?_, ?_⟩
  · unfold StressScore
    have hg3 : ContDiff ℝ 3 (gcut c W t₀ f χ) := hg4.of_le (by norm_num)
    obtain ⟨hv1, hv2⟩ := velDerivs_contDiff hg3
    refine ⟨hg4.of_le (by norm_num), hv1, hv2, ?_⟩
    intro u hu z
    have hslab : u ∈ Ioo (0 - ε / 2) (p.T + ε / 2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hχ1' : ∀ v ∈ Ioo (0 - ε / 2) (p.T + ε / 2), χ v = 1 := fun v hv => hχ1 v ⟨hv.1.le, hv.2.le⟩
    obtain ⟨_, e2, e3, e4, e5⟩ := gcut_eq_g0_on_slab c W t₀ f hχ1' u hslab z
    rw [e2, e3, e4, e5]
    have hb := g0_stress_bounds hf (c := c) (W := W) (t₀ := t₀) (t := t) (pT := p.T) hc hW hW1 hcW
      ht1 ht0 hpT ht₀ ht₀t hu z
    have hC8 : 8 * Cdata + 2 * Cdata * Cdata ≤ 8 * |Cdata| + 2 * Cdata * Cdata + 1 := by
      have := le_abs_self Cdata
      linarith
    linarith
  · intro u hu z
    have hχu : χ u = 1 := hχ1 u ⟨by linarith [hu.1, hε], by linarith [hu.2, hε]⟩
    simp only [gcut, g0, tau, physPt, hχu, one_mul]

end RepulsiveChaos.ScoreSplit
