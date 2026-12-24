module

public import ChaosF.Section9.Proofs.OmiProjection
public import ChaosF.Section9.LongDefs

/-! # Part F, Section 9. Projection for a fast crossing in a long block, adapted from RegSeparationInt -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

private lemma lngB_soft {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ‖coreForce ζ ε x‖ ≤ 8 / (ε ^ 2 + ‖x‖ ^ 2) := by
  have h := (le_div_iff₀ (by positivity : 0 < ε ^ 2)).mp (omi_core_bound hζ hε x)
  have hx : ‖coreForce ζ ε x‖ * ‖x‖ ^ 2 ≤ 1 := by
    by_cases hz : x = 0
    · simp [hz]
    have hpos := norm_pos_iff.mpr hz
    exact (le_div_iff₀ (by positivity)).mp (by rw [one_div]; exact xt_coreForce_norm hζ hε x)
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_add]
  linarith

lemma lngB_eps_pos (β : ℝ) (hN : 1 ≤ N) : 0 < coreRadius β N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  unfold coreRadius
  exact Real.rpow_pos_of_pos hN0 _

/-- The fundamental theorem for `arctan(s/ε)/ε`: the integral of `s'/(ε²+s²)` over `[a,b]`. -/
lemma lngB_arctan_FTC {ε : ℝ} (hε : 0 < ε) (s s' : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt s (s' x) (Icc a b) x) (hc : ContinuousOn s' (Icc a b)) :
    ∫ x in a..b, s' x / (ε ^ 2 + (s x) ^ 2) = (Real.arctan (s b / ε) - Real.arctan (s a / ε)) / ε := by
  have hsc : ContinuousOn s (Icc a b) := fun x hx => (hd x hx).continuousWithinAt
  have hden : ContinuousOn (fun x => ε ^ 2 + (s x) ^ 2) (Icc a b) :=
    continuousOn_const.add (hsc.pow 2)
  have hcd : ContinuousOn (fun x => s' x / (ε ^ 2 + (s x) ^ 2)) (Icc a b) :=
    hc.div hden (fun x _ => by positivity)
  have hint : IntervalIntegrable (fun x => s' x / (ε ^ 2 + (s x) ^ 2)) MeasureTheory.volume a b :=
    hcd.intervalIntegrable_of_Icc hab
  have hcont : ContinuousOn (fun y => Real.arctan (s y / ε) / ε) (Icc a b) := by
    intro x hx
    exact ((Real.continuous_arctan.continuousAt.comp_continuousWithinAt
      ((hsc x hx).div_const ε))).div_const ε
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt (fun y => Real.arctan (s y / ε) / ε)
      (s' x / (ε ^ 2 + (s x) ^ 2)) x := by
    intro x hx
    have hdA : HasDerivAt s (s' x) x :=
      (hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have h1 : HasDerivAt (fun y => s y / ε) (s' x / ε) x := hdA.div_const ε
    have hA := HasDerivAt.comp x (Real.hasDerivAt_arctan (s x / ε)) h1
    refine (hA.div_const ε).congr_deriv ?_
    have hε0 : ε ≠ 0 := hε.ne'
    have hx0 : ε ^ 2 + (s x) ^ 2 ≠ 0 := by positivity
    field_simp
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint
  rw [this]
  ring

/-- **One-dimensional integral bound** (FILE 3 (c)): if the relative velocity stays within `u₀/2` of its initial value
`W₀`, with `‖W₀‖ = u₀`, then `∫ F_ij ≤ 16 π (charge N / ε) / u₀`. -/
lemma lngB_integral_F (hN : 1 ≤ N) (D : Block N) (hD : S9.Physical D T pad f) (i j : Fin N)
    {t₁ t₂ u₀ : ℝ} (hu₀ : 0 < u₀) (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ D.tf)
    (hW0 : ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ = u₀)
    (hW : ∀ u ∈ Icc t₁ t₂, ‖((D.γ u i).2 - (D.γ u j).2) - ((D.γ 0 i).2 - (D.γ 0 j).2)‖ ≤ u₀ / 2) :
    ∫ u in t₁..t₂, D.F u i j ≤ 16 * Real.pi * (charge N / D.ε) / u₀ := by
  have hε : 0 < D.ε := lngB_eps_pos D.β hN
  have hcharge : 0 ≤ charge N := by unfold charge; positivity
  obtain ⟨e, he⟩ : ∃ e : Pos, e = u₀⁻¹ • ((D.γ 0 i).2 - (D.γ 0 j).2) := ⟨_, rfl⟩
  have he_norm : ‖e‖ = 1 := by
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu₀), hW0, inv_mul_cancel₀ hu₀.ne']
  have he_W0 : inner ℝ ((D.γ 0 i).2 - (D.γ 0 j).2) e = u₀ := by
    rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, hW0]
    field_simp
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ, s = fun u => inner ℝ ((D.γ u i).1 - (D.γ u j).1) e := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s' : ℝ → ℝ, s' = fun u => inner ℝ ((D.γ u i).2 - (D.γ u j).2) e := ⟨_, rfl⟩
  have hs_apply : ∀ u, s u = inner ℝ ((D.γ u i).1 - (D.γ u j).1) e := fun u => by rw [hs]
  have hs'_apply : ∀ u, s' u = inner ℝ ((D.γ u i).2 - (D.γ u j).2) e := fun u => by rw [hs']
  have hIcc : ∀ x ∈ Icc t₁ t₂, x ∈ Icc 0 D.tf := fun x hx => ⟨h1.trans hx.1, hx.2.trans h2⟩
  have hsub : Icc t₁ t₂ ⊆ Icc 0 D.tf := fun x hx => hIcc x hx
  -- derivative of the projection of the relative position
  have hd : ∀ x ∈ Icc t₁ t₂, HasDerivWithinAt s (s' x) (Icc t₁ t₂) x := by
    intro x hx
    have hxT := hIcc x hx
    have hpi := hD.system.position i (Finset.mem_univ i) x hxT
    have hpj := hD.system.position j (Finset.mem_univ j) x hxT
    have hz := (hpi.sub hpj).mono hsub
    have hin := hz.inner ℝ (hasDerivWithinAt_const x (Icc t₁ t₂) e)
    rw [hs, hs']
    refine HasDerivWithinAt.congr_deriv hin ?_
    simp
  have hWon : ContinuousOn (fun u => (D.γ u i).2 - (D.γ u j).2) (Icc t₁ t₂) := by
    intro x hx
    have hxT := hIcc x hx
    exact ((hD.system.velocity i (Finset.mem_univ i) x hxT).continuousWithinAt.sub
      (hD.system.velocity j (Finset.mem_univ j) x hxT).continuousWithinAt).mono hsub
  have hc : ContinuousOn s' (Icc t₁ t₂) := by
    rw [hs']
    exact ContinuousOn.inner hWon continuousOn_const
  have hsc : ContinuousOn s (Icc t₁ t₂) := fun x hx => (hd x hx).continuousWithinAt
  have hden : ContinuousOn (fun x => D.ε ^ 2 + (s x) ^ 2) (Icc t₁ t₂) :=
    continuousOn_const.add (hsc.pow 2)
  have hcd : ContinuousOn (fun x => s' x / (D.ε ^ 2 + (s x) ^ 2)) (Icc t₁ t₂) :=
    hc.div hden (fun x _ => by positivity)
  -- the projected velocity is at least `u₀/2`
  have hproj : ∀ u ∈ Icc t₁ t₂, u₀ / 2 ≤ s' u := by
    intro u hu
    have hv := hW u hu
    have hcs := abs_real_inner_le_norm ((D.γ u i).2 - (D.γ u j).2 - ((D.γ 0 i).2 - (D.γ 0 j).2)) e
    rw [he_norm, mul_one] at hcs
    have hb := (abs_le.1 (hcs.trans hv)).1
    have hsplit : (D.γ u i).2 - (D.γ u j).2 = ((D.γ 0 i).2 - (D.γ 0 j).2)
        + (((D.γ u i).2 - (D.γ u j).2) - ((D.γ 0 i).2 - (D.γ 0 j).2)) := by abel
    rw [hs'_apply, hsplit, inner_add_left, he_W0]
    linarith
  -- pointwise bound of the force by the projected speed
  have hFbd : ∀ u ∈ Icc t₁ t₂, D.F u i j ≤ (16 * charge N / u₀) * (s' u / (D.ε ^ 2 + (s u) ^ 2)) := by
    intro u hu
    have hX : 0 < D.ε ^ 2 + (s u) ^ 2 := by positivity
    have hz := lngB_soft hD.cut hε ((D.γ u i).1 - (D.γ u j).1)
    have hsz1 := abs_real_inner_le_norm ((D.γ u i).1 - (D.γ u j).1) e
    rw [he_norm, mul_one, ← hs_apply] at hsz1
    have hsq := mul_le_mul hsz1 hsz1 (abs_nonneg _) (norm_nonneg _)
    have hsz : (s u) ^ 2 ≤ ‖(D.γ u i).1 - (D.γ u j).1‖ ^ 2 := by nlinarith [sq_abs (s u)]
    have hXle : D.ε ^ 2 + (s u) ^ 2 ≤ (D.ε ^ 2 + ‖(D.γ u i).1 - (D.γ u j).1‖ ^ 2) := by
      linarith
    have h8 : 8 / (D.ε ^ 2 + ‖(D.γ u i).1 - (D.γ u j).1‖ ^ 2) ≤ 8 / (D.ε ^ 2 + (s u) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) hX hXle
    have hk : 1 ≤ 2 / u₀ * s' u := by
      have := hproj u hu
      rw [div_mul_eq_mul_div, le_div_iff₀ hu₀]
      linarith
    have h9 : 8 / (D.ε ^ 2 + (s u) ^ 2) ≤ 8 * (2 / u₀ * s' u / (D.ε ^ 2 + (s u) ^ 2)) := by
      have h1' : 1 / (D.ε ^ 2 + (s u) ^ 2) ≤ 2 / u₀ * s' u / (D.ε ^ 2 + (s u) ^ 2) :=
        div_le_div_of_nonneg_right hk hX.le
      have e8 : 8 / (D.ε ^ 2 + (s u) ^ 2) = 8 * (1 / (D.ε ^ 2 + (s u) ^ 2)) := by ring
      rw [e8]
      linarith
    show charge N * ‖coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u j).1)‖ ≤ _
    calc charge N * ‖coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u j).1)‖
        ≤ charge N * (8 / (D.ε ^ 2 + ‖(D.γ u i).1 - (D.γ u j).1‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hz hcharge
      _ ≤ charge N * (8 * (2 / u₀ * s' u / (D.ε ^ 2 + (s u) ^ 2))) :=
          mul_le_mul_of_nonneg_left (h8.trans h9) hcharge
      _ = (16 * charge N / u₀) * (s' u / (D.ε ^ 2 + (s u) ^ 2)) := by ring
  -- the integral of the bound, by the fundamental theorem for `arctan`
  have hcoef : 0 ≤ 16 * charge N / u₀ := div_nonneg (mul_nonneg (by norm_num) hcharge) hu₀.le
  have hgint : IntervalIntegrable (fun u => (16 * charge N / u₀) * (s' u / (D.ε ^ 2 + (s u) ^ 2)))
      MeasureTheory.volume t₁ t₂ :=
    (continuousOn_const.mul hcd).intervalIntegrable_of_Icc h12
  have hG : ∫ u in t₁..t₂, (16 * charge N / u₀) * (s' u / (D.ε ^ 2 + (s u) ^ 2))
      = (16 * charge N / u₀) * ((Real.arctan (s t₂ / D.ε) - Real.arctan (s t₁ / D.ε)) / D.ε) := by
    rw [intervalIntegral.integral_const_mul, lngB_arctan_FTC hε s s' h12 hd hc]
  have hdiff : (Real.arctan (s t₂ / D.ε) - Real.arctan (s t₁ / D.ε)) / D.ε ≤ Real.pi / D.ε := by
    apply div_le_div_of_nonneg_right _ hε.le
    have := Real.arctan_lt_pi_div_two (s t₂ / D.ε)
    have := Real.neg_pi_div_two_lt_arctan (s t₁ / D.ε)
    linarith [Real.pi_pos]
  by_cases hF : IntervalIntegrable (fun u => D.F u i j) MeasureTheory.volume t₁ t₂
  · calc ∫ u in t₁..t₂, D.F u i j
        ≤ ∫ u in t₁..t₂, (16 * charge N / u₀) * (s' u / (D.ε ^ 2 + (s u) ^ 2)) :=
          intervalIntegral.integral_mono_on h12 hF hgint (fun u hu => hFbd u hu)
      _ = (16 * charge N / u₀) * ((Real.arctan (s t₂ / D.ε) - Real.arctan (s t₁ / D.ε)) / D.ε) := hG
      _ ≤ (16 * charge N / u₀) * (Real.pi / D.ε) := mul_le_mul_of_nonneg_left hdiff hcoef
      _ = 16 * Real.pi * (charge N / D.ε) / u₀ := by ring
  · rw [intervalIntegral.integral_undef hF]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (div_nonneg hcharge hε.le))
      hu₀.le

end ChaosF.Proofs
