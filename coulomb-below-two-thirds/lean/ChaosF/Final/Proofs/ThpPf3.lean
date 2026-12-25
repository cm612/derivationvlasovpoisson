module

public import ChaosF.Final.Proofs.ThpPf2
public import CoulombCutoff.Infra.VP.Apriori.Energy
public import CoulombCutoff.Infra.Potential.SupBound
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Filter Topology Metric
/-- Time integral along nearly straight relative motion (M): if `y' = u` with
`|u - u₀| ≤ |u₀|/3` on `[a, b]`, then `∫ₐᵇ 1_{|y| ≥ δ} |y|^{-2} ≤ 6 / (|u₀| δ)`. Hint:
`h(s) = ⟨y(s), u₀/|u₀|⟩` has `h' ≥ (2/3)|u₀|`; `1_{|y| ≥ δ}|y|^{-2} ≤ max(δ, |h|)^{-2}
≤ (3/(2|u₀|)) h' max(δ,|h|)^{-2}`; substitute (`intervalIntegral.integral_comp_mul_deriv`) and
`∫_ℝ max(δ, |τ|)^{-2} dτ = 4/δ`. -/
theorem intervalIntegral_inv_sq_le {y u : ℝ → Pos} {a b δ : ℝ} {u₀ : Pos} (hab : a ≤ b)
    (hδ : 0 < δ) (hu₀ : u₀ ≠ 0) (hy : ∀ s ∈ Icc a b, HasDerivAt y (u s) s)
    (hu : ContinuousOn u (Icc a b)) (hu₀' : ∀ s ∈ Icc a b, ‖u s - u₀‖ ≤ ‖u₀‖ / 3) :
    ∫ s in a..b, (if δ ≤ ‖y s‖ then ‖y s‖ ^ (-(2 : ℝ)) else 0) ≤ 6 / (‖u₀‖ * δ) := by
  have hn : 0 < ‖u₀‖ := norm_pos_iff.2 hu₀
  set e : Pos := ‖u₀‖⁻¹ • u₀ with he
  have hne : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hue : inner ℝ u₀ e = ‖u₀‖ := by
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  set k : ℝ → ℝ := fun τ => (max δ |τ|) ^ (-2 : ℤ) with hk
  have hpos : ∀ τ : ℝ, 0 < max δ |τ| := fun τ => lt_max_of_lt_left hδ
  have hkc : Continuous k :=
    (continuous_const.max continuous_abs).zpow₀ _ (fun τ => Or.inl (hpos τ).ne')
  have hk0 : ∀ τ, 0 ≤ k τ := fun τ => zpow_nonneg (hpos τ).le _
  set h : ℝ → ℝ := fun s => inner ℝ (y s) e with hh
  set h' : ℝ → ℝ := fun s => inner ℝ (u s) e with hh'
  have hhd : ∀ s ∈ uIcc a b, HasDerivAt h (h' s) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have := (hy s hs).inner ℝ (hasDerivAt_const s e)
    simpa [hh, hh'] using this
  have hh'c : ContinuousOn h' (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hu.inner continuousOn_const
  have hlow : ∀ s ∈ Icc a b, 2 * ‖u₀‖ / 3 ≤ h' s := by
    intro s hs
    have h1 : inner ℝ (u s - u₀) e ≥ -‖u s - u₀‖ := by
      have := abs_real_inner_le_norm (u s - u₀) e
      rw [hne, mul_one] at this
      linarith [neg_abs_le (inner ℝ (u s - u₀) e)]
    have h2 : h' s = ‖u₀‖ + inner ℝ (u s - u₀) e := by
      simp only [hh']
      rw [← hue, ← inner_add_left]; congr 1; abel
    have := hu₀' s hs
    rw [h2]; linarith
  have hm : 0 < 2 * ‖u₀‖ / 3 := by positivity
  have hpt : ∀ s ∈ Icc a b, (if δ ≤ ‖y s‖ then ‖y s‖ ^ (-(2 : ℝ)) else 0) ≤
      (3 / (2 * ‖u₀‖)) * ((k ∘ h) s * h' s) := by
    intro s hs
    have hkm : k (h s) ≤ k (h s) * h' s / (2 * ‖u₀‖ / 3) := by
      rw [le_div_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (hlow s hs) (hk0 _)
    have e1 : (3 / (2 * ‖u₀‖)) * ((k ∘ h) s * h' s) = k (h s) * h' s / (2 * ‖u₀‖ / 3) := by
      simp only [Function.comp]; field_simp
    rw [e1]
    split_ifs with hd
    · refine le_trans ?_ hkm
      have hyh : |h s| ≤ ‖y s‖ := by
        have := abs_real_inner_le_norm (y s) e
        rwa [hne, mul_one] at this
      have hmax : max δ |h s| ≤ ‖y s‖ := max_le hd hyh
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]
      simp only [hk]
      rw [zpow_neg]
      exact inv_anti₀ (pow_pos (hpos _) 2) (pow_le_pow_left₀ (hpos _).le hmax 2)
    · exact (div_nonneg (mul_nonneg (hk0 _) (hlow s hs |> fun h => by linarith)) hm.le)
  have hRHS : ∫ s in a..b, (3 / (2 * ‖u₀‖)) * ((k ∘ h) s * h' s) ≤ 6 / (‖u₀‖ * δ) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_deriv hhd hh'c hkc]
    have hbound : ∫ τ in (h a)..(h b), k τ ≤ 4 / δ := by
      rcases le_total (h a) (h b) with hle | hle
      · exact integral_max_inv_sq_le hδ hle
      · rw [intervalIntegral.integral_symm]
        have : 0 ≤ ∫ τ in (h b)..(h a), k τ := intervalIntegral.integral_nonneg hle (fun τ _ => hk0 τ)
        have : 0 ≤ 4 / δ := by positivity
        linarith
    calc 3 / (2 * ‖u₀‖) * ∫ τ in (h a)..(h b), k τ ≤ 3 / (2 * ‖u₀‖) * (4 / δ) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = 6 / (‖u₀‖ * δ) := by field_simp; ring
  by_cases hint : IntervalIntegrable (fun s => if δ ≤ ‖y s‖ then ‖y s‖ ^ (-(2 : ℝ)) else 0) volume a b
  · refine le_trans (intervalIntegral.integral_mono_on hab hint ?_ hpt) hRHS
    have hc : ContinuousOn (fun s => (3 / (2 * ‖u₀‖)) * ((k ∘ h) s * h' s)) (uIcc a b) := by
      refine continuousOn_const.mul (ContinuousOn.mul ?_ hh'c)
      refine (hkc.comp_continuousOn ?_)
      exact fun s hs => (hhd s hs).continuousAt.continuousWithinAt
    exact hc.intervalIntegrable
  · rw [intervalIntegral.integral_undef hint]
    positivity


/-- Time integral along a pair of characteristics (H): for characteristics `(X, V)` and `(Y, W)`
with accelerations bounded by `Eb` on `[a, b]` and `(b - a) Eb ≤ p/8`, the `lintegral` of
`1_{good}(s) |Y - X|^{-2}` over `(a, b]` is at most `12 |W(b)|² / r`, where `good` is the
Pfaffelmoser condition `|W|, |W - V| ≥ p`, `|Y - X| > r / (|W|² |W - V|)`. Route: velocity
variation `≤ p/8`; `|W - V - u₀| ≤ p/4 ≤ |u₀|/3` for `u₀ = (W - V)(b)`;
`|Y - X| ≥ δ` on the good set; `intervalIntegral_inv_sq_le`. -/
theorem lintegral_good_time_le {a b Eb p r : ℝ} (hab : a ≤ b) (hp : 0 < p) (hr : 0 < r)
    (hΔE : (b - a) * Eb ≤ p / 8) {X V Y W aV bW : ℝ → Pos}
    (hX : ∀ s ∈ Icc a b, HasDerivAt X (V s) s) (hY : ∀ s ∈ Icc a b, HasDerivAt Y (W s) s)
    (hV : ∀ s ∈ Icc a b, HasDerivAt V (aV s) s) (hW : ∀ s ∈ Icc a b, HasDerivAt W (bW s) s)
    (haV : ∀ s ∈ Icc a b, ‖aV s‖ ≤ Eb) (hbW : ∀ s ∈ Icc a b, ‖bW s‖ ≤ Eb) :
    ∫⁻ s in Ioc a b, ENNReal.ofReal (if p ≤ ‖W s‖ ∧ p ≤ ‖W s - V s‖ ∧
        r / (‖W s‖ ^ 2 * ‖W s - V s‖) < ‖Y s - X s‖ then ‖Y s - X s‖ ^ (-(2 : ℝ)) else 0) ≤
      ENNReal.ofReal (12 * ‖W b‖ ^ 2 / r) := by
  set cond : ℝ → Prop := fun s => p ≤ ‖W s‖ ∧ p ≤ ‖W s - V s‖ ∧
    r / (‖W s‖ ^ 2 * ‖W s - V s‖) < ‖Y s - X s‖ with hcond
  classical
  set h : ℝ → ℝ := fun s => if cond s then ‖Y s - X s‖ ^ (-(2 : ℝ)) else 0 with hh
  have hEb : 0 ≤ Eb := (norm_nonneg _).trans (haV a ⟨le_rfl, hab⟩)
  by_cases hex : ∃ s ∈ Icc a b, cond s
  swap
  · push Not at hex
    have : ∀ s ∈ Ioc a b, ENNReal.ofReal (h s) = 0 := by
      intro s hs
      simp [hh, hex s ⟨hs.1.le, hs.2⟩]
    rw [setLIntegral_congr_fun measurableSet_Ioc this]
    simp
  obtain ⟨s₀, hs₀, hc₀⟩ := hex
  -- velocity variation
  have hWvar : ∀ s ∈ Icc a b, ‖W b - W s‖ ≤ p / 8 := by
    intro s hs
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := W) (f' := bW) (C := Eb)
      (a := s) (b := b) (fun x hx => (hW x ⟨hs.1.trans hx.1, hx.2⟩).hasDerivWithinAt)
      (fun x hx => hbW x ⟨hs.1.trans hx.1, hx.2.le⟩) b ⟨hs.2, le_rfl⟩
    refine this.trans ?_
    calc Eb * (b - s) ≤ Eb * (b - a) := by gcongr; exact hs.1
      _ ≤ p / 8 := by linarith
  have hVvar : ∀ s ∈ Icc a b, ‖V b - V s‖ ≤ p / 8 := by
    intro s hs
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := V) (f' := aV) (C := Eb)
      (a := s) (b := b) (fun x hx => (hV x ⟨hs.1.trans hx.1, hx.2⟩).hasDerivWithinAt)
      (fun x hx => haV x ⟨hs.1.trans hx.1, hx.2.le⟩) b ⟨hs.2, le_rfl⟩
    refine this.trans ?_
    calc Eb * (b - s) ≤ Eb * (b - a) := by gcongr; exact hs.1
      _ ≤ p / 8 := by linarith
  set w : Pos := W b with hw
  set u₀ : Pos := W b - V b with hu₀
  have hwlow : 7 * p / 8 ≤ ‖w‖ := by
    have h1 := hc₀.1
    have h2 := hWvar s₀ hs₀
    have := norm_sub_norm_le (W s₀) (W b)
    rw [norm_sub_rev] at h2
    have h3 : ‖W s₀‖ - ‖W b‖ ≤ ‖W s₀ - W b‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev] at h3
    linarith
  have hdu : ∀ s ∈ Icc a b, ‖(W s - V s) - u₀‖ ≤ p / 4 := by
    intro s hs
    have e : (W s - V s) - u₀ = -(W b - W s) + (V b - V s) := by simp only [hu₀]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    linarith [hWvar s hs, hVvar s hs]
  have hu₀low : 3 * p / 4 ≤ ‖u₀‖ := by
    have h1 := hc₀.2.1
    have h2 := hdu s₀ hs₀
    have h3 : ‖W s₀ - V s₀‖ - ‖u₀‖ ≤ ‖(W s₀ - V s₀) - u₀‖ := norm_sub_norm_le _ _
    linarith
  have hu₀ne : u₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu₀low; linarith
  have hw0 : 0 < ‖w‖ := by linarith
  have hu₀0 : 0 < ‖u₀‖ := by linarith
  set δ : ℝ := r / (‖w‖ ^ 2 * ‖u₀‖ * (256 / 147)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hDd : ∀ s ∈ Icc a b, HasDerivAt (fun s => Y s - X s) (W s - V s) s :=
    fun s hs => (hY s hs).sub (hX s hs)
  have hWc : ContinuousOn W (Icc a b) := fun s hs => (hW s hs).continuousAt.continuousWithinAt
  have hVc : ContinuousOn V (Icc a b) := fun s hs => (hV s hs).continuousAt.continuousWithinAt
  have hDc : ContinuousOn (fun s => Y s - X s) (Icc a b) :=
    fun s hs => (hDd s hs).continuousAt.continuousWithinAt
  have hbound := intervalIntegral_inv_sq_le (y := fun s => Y s - X s) (u := fun s => W s - V s)
    (a := a) (b := b) (δ := δ) (u₀ := u₀) hab hδ0 hu₀ne hDd (hWc.sub hVc)
    (fun s hs => by have := hdu s hs; linarith)
  set ht : ℝ → ℝ := fun s => if δ ≤ ‖Y s - X s‖ then ‖Y s - X s‖ ^ (-(2 : ℝ)) else 0 with hht
  have hpt : ∀ s ∈ Icc a b, h s ≤ ht s := by
    intro s hs
    by_cases hcs : cond s
    · have hWs : ‖W s‖ ≤ 8 / 7 * ‖w‖ := by
        have : ‖W s‖ ≤ ‖w‖ + ‖W b - W s‖ := by
          have := norm_add_le (W b) (W s - W b)
          have e : W b + (W s - W b) = W s := by abel
          rw [e] at this
          rw [norm_sub_rev] at this
          simpa [hw, add_comm] using this
        linarith [hWvar s hs]
      have hus : ‖W s - V s‖ ≤ 4 / 3 * ‖u₀‖ := by
        have := norm_sub_norm_le (W s - V s) u₀
        have := hdu s hs
        have h3 : ‖W s - V s‖ - ‖u₀‖ ≤ ‖(W s - V s) - u₀‖ := norm_sub_norm_le _ _
        linarith
      have hWpos : 0 < ‖W s‖ := hp.trans_le hcs.1
      have hupos : 0 < ‖W s - V s‖ := hp.trans_le hcs.2.1
      have hQ : ‖W s‖ ^ 2 * ‖W s - V s‖ ≤ ‖w‖ ^ 2 * ‖u₀‖ * (256 / 147) := by
        have h1 : ‖W s‖ ^ 2 ≤ (8 / 7 * ‖w‖) ^ 2 := pow_le_pow_left₀ hWpos.le hWs 2
        calc ‖W s‖ ^ 2 * ‖W s - V s‖ ≤ (8 / 7 * ‖w‖) ^ 2 * (4 / 3 * ‖u₀‖) :=
              mul_le_mul h1 hus hupos.le (by positivity)
          _ = _ := by ring
      have hδle : δ ≤ r / (‖W s‖ ^ 2 * ‖W s - V s‖) := by
        rw [hδ]
        exact div_le_div_of_nonneg_left hr.le (by positivity) hQ
      have hdl : δ ≤ ‖Y s - X s‖ := hδle.trans hcs.2.2.le
      simp only [hh, hht, hcs, hdl, ite_true]
      exact le_rfl
    · simp only [hh, hcs, ite_false]
      simp only [hht]
      split_ifs
      · exact Real.rpow_nonneg (norm_nonneg _) _
      · exact le_rfl
  have hlin1 : ∫⁻ s in Ioc a b, ENNReal.ofReal (h s) ≤ ∫⁻ s in Ioc a b, ENNReal.ofReal (ht s) :=
    setLIntegral_mono' measurableSet_Ioc
      (fun s hs => ENNReal.ofReal_le_ofReal (hpt s ⟨hs.1.le, hs.2⟩))
  refine hlin1.trans ?_
  -- integrability of `ht` on `(a, b]`
  set g : ℝ → ℝ := fun t => if δ ≤ t then t ^ (-(2 : ℝ)) else 0 with hg
  have hgm : Measurable g := by
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    exact measurable_id.pow_const _
  have hnorm : AEMeasurable (fun s => ‖Y s - X s‖) (volume.restrict (Ioc a b)) :=
    (hDc.mono Ioc_subset_Icc_self).norm.aemeasurable measurableSet_Ioc
  have hhtm : AEStronglyMeasurable ht (volume.restrict (Ioc a b)) :=
    (hgm.comp_aemeasurable hnorm).aestronglyMeasurable
  have hht0 : ∀ s, 0 ≤ ht s := fun s => by
    simp only [hht]; split_ifs
    · exact Real.rpow_nonneg (norm_nonneg _) _
    · exact le_rfl
  have hhtb : ∀ s, ht s ≤ δ ^ (-(2 : ℝ)) := fun s => by
    simp only [hht]; split_ifs with hs
    · exact Real.rpow_le_rpow_of_nonpos hδ0 hs (by norm_num)
    · exact (Real.rpow_nonneg hδ0.le _)
  have hint : IntegrableOn ht (Ioc a b) := by
    refine Integrable.mono' (g := fun _ => δ ^ (-(2 : ℝ))) (integrable_const _) hhtm ?_
    refine Filter.Eventually.of_forall fun s => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hht0 s)]
    exact hhtb s
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hht0),
    ← intervalIntegral.integral_of_le hab]
  refine ENNReal.ofReal_le_ofReal (hbound.trans ?_)
  have e : 6 / (‖u₀‖ * δ) = 6 * (256 / 147) * ‖w‖ ^ 2 / r := by
    rw [hδ]; field_simp
  rw [e]
  have : 0 ≤ ‖w‖ ^ 2 / r := by positivity
  rw [mul_div_assoc, mul_div_assoc]
  nlinarith


/-- `ofReal` of a set integral of a nonnegative function is at most the set `lintegral` (equality
when integrable, and the Bochner integral is `0` otherwise). -/
theorem ofReal_setIntegral_le_lintegral {S : Set Phase} {F : Phase → ℝ} (hF : ∀ ζ, 0 ≤ F ζ) :
    ENNReal.ofReal (∫ ζ in S, F ζ) ≤ ∫⁻ ζ in S, ENNReal.ofReal (F ζ) := by
  by_cases hi : IntegrableOn F S
  · exact (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hF)).le
  · rw [integral_undef hi]; simp

section Pfaffelmoser

variable {ω T₀ c M B : ℝ} {f : ℝ → Phase → ℝ} {fin : Phase → ℝ} {G : ℝ → Pos → Pos}
  {φ : ℝ → ℝ → Phase → Phase}

end Pfaffelmoser

end CoulombCutoff.Thp
