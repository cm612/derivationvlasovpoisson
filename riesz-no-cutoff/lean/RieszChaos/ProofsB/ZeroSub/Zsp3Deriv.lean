module

public import RieszChaos.ProofsB.ZeroSub.Zsp3Abs

/-! # zsp_3, derivative and trace continuity for the abstract propagator

* `zsp3_G0_J`: continuity of `t ↦ J(G_{0,t})`;
* `zsp3_deriv`: the derivative of `s ↦ m(-P_{s,t})` (copy of `bt_deriv`);
* `zsp3_inner_eq`: `⟪J G_{s,t}, J X_{s,t}⟫ = ⟪J(-P_{s,t}), J T_s⟫` (copy of `bt_inner_eq`);
* `zsp3_m_cont`: continuity of `t ↦ m(A^R_t)` on the profile interval (copy of the Klein
  sandwich argument with the HS continuity of `t ↦ P_{0,t}`). -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

variable {μ : Measure Phase}

section Deriv

variable {κ : Type*} {e : HilbertBasis κ ℝ (Lp ℝ 2 μ)} {T : ℝ} {K : ℝ → Phase → Phase → ℝ}
  {TR : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {U : ℝ → ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

/-- Continuity of `t ↦ J(G_{0,t})` (second variable). -/
theorem zsp3_G0_J (H : Zsp3Hyp e T K TR U) :
    ContinuousOn (fun t => hlJ e (zsp3_G U 0 t)) (profileTimeInterval T) := by
  intro t0 ht0
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, ht0.1.trans ht0.2⟩
  have hAJ : ContinuousWithinAt (fun t => hlJ e (-P_R U 0 t)) (profileTimeInterval T) t0 :=
    (H.jP0 t0 ht0).neg.congr (fun t ht => hl_neg (H.hsP 0 h0 t ht) e)
      (hl_neg (H.hsP 0 h0 t0 ht0) e)
  have hAHS : ∀ t ∈ profileTimeInterval T, IsHilbertSchmidt (-P_R U 0 t) := fun t ht =>
    hl_isHilbertSchmidt_neg (H.hsP 0 h0 t ht)
  have hMc : ContinuousWithinAt (fun t => Ring.inverse (1 - P_R U 0 t))
      (profileTimeInterval T) t0 :=
    (zsp3_inv_contOn (fun t => 1 - P_R U 0 t)
      (continuousOn_const.sub (zsp3_P0_opcont H.prop H.cont)) (fun t ht =>
        zsp3_isUnit H.prop h0 ht)) t0 ht0
  have hY := hp_cont_right (e := e) (S := profileTimeInterval T) (s₀ := t0)
    (C := fun t => Ring.inverse (1 - P_R U 0 t)) (X := fun t => -P_R U 0 t)
    hAHS hMc hAJ ht0
  refine (hY.const_smul (1 / 2 : ℝ)).congr (fun t ht => ?_) ?_
  · unfold zsp3_G
    exact hl_smul (hl_isHilbertSchmidt_comp_right (hAHS t ht) _) _ e
  · unfold zsp3_G
    exact hl_smul (hl_isHilbertSchmidt_comp_right (hAHS t0 ht0) _) _ e

/-- Taylor estimate on `[0,t]` for `s ↦ hlJ(-P_{s,t})`. -/
theorem zsp3_path_taylor (H : Zsp3Hyp e T K TR U) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∀ s ∈ Icc 0 t, ∀ ε > 0, ∃ δ > 0, ∀ s' ∈ Icc 0 t, |s' - s| < δ →
      ‖hlJ e (-P_R U s' t) - hlJ e (-P_R U s t) - (s' - s) • hlJ e (zsp3_X TR U s t)‖
        ≤ ε * |s' - s| := by
  have hsub : Icc 0 t ⊆ profileTimeInterval T := fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
  exact hp_taylor (e := e) (L := 0) (U := t) (A := fun r => -P_R U r t)
    (X := fun r => zsp3_X TR U r t)
    (fun r hr => (zsp3_A_deriv H.prop H.cont (hsub hr) ht).mono hsub)
    ((zsp3_X_opcont H ht).mono hsub)
    (fun r hr => hl_isHilbertSchmidt_neg (H.hsP r (hsub hr) t ht))
    (fun r hr => zsp3_X_hs H (hsub hr) t)
    ((zsp3_X_J H ht).mono hsub)

/-- **Derivative of the trace-log functional along the backward path** (copy of `bt_deriv`).
For `t` in the profile interval and `s ∈ [0,t]`, `s ↦ m(-P_{s,t})` has derivative
`⟪J G_{s,t}, J X_{s,t}⟫` within `[0,t]`. -/
theorem zsp3_deriv (H : Zsp3Hyp e T K TR U) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {s : ℝ} (hs : s ∈ Icc 0 t) :
    HasDerivWithinAt (fun r => RieszChaos.m (-P_R U r t))
      ⟪hlJ e (zsp3_G U s t), hlJ e (zsp3_X TR U s t)⟫_ℝ (Icc 0 t) s := by
  have hsP : ∀ r ∈ Icc 0 t, r ∈ profileTimeInterval T := fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
  have hsP' : s ∈ profileTimeInterval T := hsP s hs
  have hres : ∀ r ∈ Icc 0 t, Nonempty (HasSpectralResolution (-P_R U r t)) := fun r hr =>
    bt_spectral H.prop (hsP r hr) ht (hl_isHilbertSchmidt_neg (H.hsP r (hsP r hr) t ht))
  -- the Klein sandwich for `m` at `s` and any `r ∈ [0,t]`
  have hsand : ∀ r ∈ Icc 0 t,
      ⟪hlJ e (zsp3_G U s t), hlJ e (-P_R U r t - -P_R U s t)⟫_ℝ ≤
          RieszChaos.m (-P_R U r t) - RieszChaos.m (-P_R U s t) ∧
        RieszChaos.m (-P_R U r t) - RieszChaos.m (-P_R U s t) ≤
          ⟪hlJ e (zsp3_G U r t), hlJ e (-P_R U r t - -P_R U s t)⟫_ℝ := by
    intro r hr
    have hBA := hl_isHilbertSchmidt_sub
      (hl_isHilbertSchmidt_neg (H.hsP r (hsP r hr) t ht))
      (hl_isHilbertSchmidt_neg (H.hsP s hsP' t ht))
    exact bt_sandwich (-P_R U s t) (-P_R U r t) (zsp3_G U s t) (zsp3_G U r t)
      (hres s hs).some (hres r hr).some e (zsp3_G_hs (H.hsP s hsP' t ht))
      (zsp3_G_hs (H.hsP r (hsP r hr) t ht)) hBA
      (zsp3_G_eigen H.prop hsP' ht (hres s hs).some)
      (zsp3_G_eigen H.prop (hsP r hr) ht (hres r hr).some)
  -- Taylor and continuity data at `s`
  have htay := zsp3_path_taylor H ht s hs
  have hGc : ContinuousWithinAt (fun r => hlJ e (zsp3_G U r t)) (Icc 0 t) s :=
    ((zsp3_G_J H ht) s hsP').mono (fun r hr => hsP r hr)
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  obtain ⟨ε, hεpos, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ε ≤ c / (2 * (‖hlJ e (zsp3_G U s t)‖ + 1)) :=
    ⟨min (c / (2 * (‖hlJ e (zsp3_G U s t)‖ + 1))) 1, lt_min (by positivity) one_pos,
      min_le_right _ _, min_le_left _ _⟩
  obtain ⟨δ₁, hδ₁, hT⟩ := htay ε hεpos
  have hη : 0 < c / (2 * (‖hlJ e (zsp3_X TR U s t)‖ + 1)) := by positivity
  obtain ⟨δ₂, hδ₂, hG⟩ := Metric.continuousWithinAt_iff.1 hGc _ hη
  refine hp_eventually_nhdsWithin ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r' hr' hrδ => ?_⟩
  have hPr : IsHilbertSchmidt (-P_R U r' t) :=
    hl_isHilbertSchmidt_neg (H.hsP r' (hsP r' hr') t ht)
  have hPs : IsHilbertSchmidt (-P_R U s t) := hl_isHilbertSchmidt_neg (H.hsP s hsP' t ht)
  obtain ⟨hL, hU⟩ := hsand r' hr'
  have hD : hlJ e (-P_R U r' t - -P_R U s t) =
      hlJ e (-P_R U r' t) - hlJ e (-P_R U s t) := hl_sub hPr hPs e
  rw [hD] at hL hU
  have hTr := hT r' hr' (lt_of_lt_of_le hrδ (min_le_left _ _))
  have hGr' : dist (hlJ e (zsp3_G U r' t)) (hlJ e (zsp3_G U s t)) <
      c / (2 * (‖hlJ e (zsp3_X TR U s t)‖ + 1)) :=
    hG hr' (by rw [Real.dist_eq]; exact lt_of_lt_of_le hrδ (min_le_right _ _))
  rw [dist_eq_norm] at hGr'
  show ‖RieszChaos.m (-P_R U r' t) - RieszChaos.m (-P_R U s t) -
      (r' - s) * ⟪hlJ e (zsp3_G U s t), hlJ e (zsp3_X TR U s t)⟫_ℝ‖ ≤ c * ‖r' - s‖
  set g := hlJ e (zsp3_G U s t) with hg
  set g' := hlJ e (zsp3_G U r' t) with hg'
  set X := hlJ e (zsp3_X TR U s t) with hXd
  set Dd := hlJ e (-P_R U r' t) - hlJ e (-P_R U s t) with hDd
  set φr := RieszChaos.m (-P_R U r' t) with hφr
  set φs := RieszChaos.m (-P_R U s t) with hφs
  have hIR : ⟪g, Dd⟫_ℝ - (r' - s) * ⟪g, X⟫_ℝ = ⟪g, Dd - (r' - s) • X⟫_ℝ := by
    simp only [inner_sub_right, real_inner_smul_right]
  have hR1 := abs_le.1 (abs_real_inner_le_norm g (Dd - (r' - s) • X))
  have hG1 : ⟪g', Dd⟫_ℝ - ⟪g, Dd⟫_ℝ = ⟪g' - g, Dd⟫_ℝ := (inner_sub_left _ _ _).symm
  have hG2 := abs_le.1 (abs_real_inner_le_norm (g' - g) Dd)
  have hDdb : ‖Dd‖ ≤ (‖X‖ + 1) * |r' - s| := by
    have h1 : Dd = (r' - s) • X + (Dd - (r' - s) • X) := by abel
    calc ‖Dd‖ = ‖(r' - s) • X + (Dd - (r' - s) • X)‖ := by rw [← h1]
      _ ≤ ‖(r' - s) • X‖ + ‖Dd - (r' - s) • X‖ := norm_add_le _ _
      _ ≤ |r' - s| * ‖X‖ + ε * |r' - s| := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add (le_of_eq (by ring)) hTr
      _ ≤ (‖X‖ + 1) * |r' - s| := by
          nlinarith [abs_nonneg (r' - s), norm_nonneg X]
  have hkey1 : ‖g' - g‖ * ‖Dd‖ ≤ c / 2 * |r' - s| := by
    have hq : ‖g' - g‖ * (‖X‖ + 1) ≤ c / 2 := by
      have hpos : (0 : ℝ) < 2 * (‖X‖ + 1) := by positivity
      rw [lt_div_iff₀ hpos] at hGr'
      nlinarith
    calc ‖g' - g‖ * ‖Dd‖ ≤ ‖g' - g‖ * ((‖X‖ + 1) * |r' - s|) :=
          mul_le_mul_of_nonneg_left hDdb (norm_nonneg _)
      _ = (‖g' - g‖ * (‖X‖ + 1)) * |r' - s| := by ring
      _ ≤ c / 2 * |r' - s| := mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  have hkey2 : ‖g‖ * ‖Dd - (r' - s) • X‖ ≤ c / 2 * |r' - s| := by
    have hpos : (0 : ℝ) < 2 * (‖g‖ + 1) := by positivity
    have hq : ε * (‖g‖ + 1) ≤ c / 2 := by
      rw [le_div_iff₀ hpos] at hε2
      nlinarith
    calc ‖g‖ * ‖Dd - (r' - s) • X‖ ≤ ‖g‖ * (ε * |r' - s|) :=
          mul_le_mul_of_nonneg_left hTr (norm_nonneg _)
      _ = (ε * ‖g‖) * |r' - s| := by ring
      _ ≤ c / 2 * |r' - s| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          nlinarith [norm_nonneg g]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [abs_nonneg (r' - s)]

/-- **Trace-pairing identity** (copy of `bt_inner_eq`): `⟪J G_s, J X_s⟫ = ⟪J A_s, J T_s⟫`. -/
theorem zsp3_inner_eq (H : Zsp3Hyp e T K TR U) {s t : ℝ} (hs : s ∈ profileTimeInterval T)
    (ht : t ∈ profileTimeInterval T) :
    ⟪hlJ e (zsp3_G U s t), hlJ e (zsp3_X TR U s t)⟫_ℝ =
      ⟪hlJ e (-P_R U s t), hlJ e (TR s)⟫_ℝ := by
  have hu := zsp3_isUnit H.prop hs ht
  have hMN : (1 - P_R U s t) * Ring.inverse (1 - P_R U s t) = 1 :=
    Ring.mul_inverse_cancel _ hu
  have hNM : Ring.inverse (1 - P_R U s t) * (1 - P_R U s t) = 1 :=
    Ring.inverse_mul_cancel _ hu
  have hPa : (P_R U s t)† = P_R U s t := by
    unfold P_R
    rw [map_sub, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have hMa : (1 - P_R U s t)† = 1 - P_R U s t := by
    rw [map_sub, ContinuousLinearMap.adjoint_one, hPa]
  have hAa : (-P_R U s t)† = -P_R U s t := by
    rw [map_neg, hPa]
  have hMA : (1 - P_R U s t) * (-P_R U s t) = (-P_R U s t) * (1 - P_R U s t) := by
    noncomm_ring
  have hA := hl_isHilbertSchmidt_neg (H.hsP s hs t ht)
  have hT := H.hsTR s hs
  exact bt_inner_alg (-P_R U s t) (1 - P_R U s t) (Ring.inverse (1 - P_R U s t))
    (TR s) e hA hT hMN hNM hMa hAa hMA

/-- **Continuity of the trace-log functional in the terminal time** (clause 1 of `ZspTrace`):
`t ↦ m(A^R_t) = m(-P_{0,t})` is continuous on the profile interval. The Klein sandwich
`bt_sandwich` bounds `|m(-P_t) - m(-P_{t₀})|` by `C ‖J(-P_t) - J(-P_{t₀})‖`, with `C` bounded
near `t₀` by the continuity of `t ↦ J(G_{0,t})`. -/
theorem zsp3_m_cont (H : Zsp3Hyp e T K TR U) :
    ContinuousOn (fun t => RieszChaos.m (A_t_R U t)) (profileTimeInterval T) := by
  intro t0 ht0
  show ContinuousWithinAt (fun t => RieszChaos.m (-P_R U 0 t)) (profileTimeInterval T) t0
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, ht0.1.trans ht0.2⟩
  have hsP0 : ∀ t ∈ profileTimeInterval T, IsHilbertSchmidt (-P_R U 0 t) := fun t ht =>
    hl_isHilbertSchmidt_neg (H.hsP 0 h0 t ht)
  obtain ⟨resA⟩ := bt_spectral H.prop h0 ht0 (hsP0 t0 ht0)
  -- the Klein sandwich between `t₀` and `t`
  have hsand : ∀ t ∈ profileTimeInterval T,
      ⟪hlJ e (zsp3_G U 0 t0), hlJ e (-P_R U 0 t - -P_R U 0 t0)⟫_ℝ ≤
          RieszChaos.m (-P_R U 0 t) - RieszChaos.m (-P_R U 0 t0) ∧
        RieszChaos.m (-P_R U 0 t) - RieszChaos.m (-P_R U 0 t0) ≤
          ⟪hlJ e (zsp3_G U 0 t), hlJ e (-P_R U 0 t - -P_R U 0 t0)⟫_ℝ := by
    intro t ht
    obtain ⟨resB⟩ := bt_spectral H.prop h0 ht (hsP0 t ht)
    have hBA := hl_isHilbertSchmidt_sub (hsP0 t ht) (hsP0 t0 ht0)
    exact bt_sandwich (-P_R U 0 t0) (-P_R U 0 t) (zsp3_G U 0 t0) (zsp3_G U 0 t) resA resB e
      (zsp3_G_hs (H.hsP 0 h0 t0 ht0)) (zsp3_G_hs (H.hsP 0 h0 t ht)) hBA
      (zsp3_G_eigen H.prop h0 ht0 resA) (zsp3_G_eigen H.prop h0 ht resB)
  -- continuity of `t ↦ J(-P_{0,t})` at `t₀`
  have hJneg : ContinuousWithinAt (fun t => hlJ e (-P_R U 0 t)) (profileTimeInterval T) t0 :=
    (H.jP0 t0 ht0).neg.congr (fun t ht => hl_neg (H.hsP 0 h0 t ht) e)
      (hl_neg (H.hsP 0 h0 t0 ht0) e)
  have hDt : Tendsto (fun t => ‖hlJ e (-P_R U 0 t) - hlJ e (-P_R U 0 t0)‖)
      (𝓝[profileTimeInterval T] t0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hJneg
  -- the factor `‖J G_{0,t}‖` stays bounded near `t₀`
  have hGT : Tendsto (fun t => ‖hlJ e (zsp3_G U 0 t)‖) (𝓝[profileTimeInterval T] t0)
      (𝓝 ‖hlJ e (zsp3_G U 0 t0)‖) :=
    ((zsp3_G0_J H) t0 ht0).norm
  have hGb : ∀ᶠ t in 𝓝[profileTimeInterval T] t0,
      ‖hlJ e (zsp3_G U 0 t)‖ < ‖hlJ e (zsp3_G U 0 t0)‖ + 1 :=
    hGT.eventually (gt_mem_nhds (lt_add_one _))
  have hbound : ∀ᶠ t in 𝓝[profileTimeInterval T] t0,
      |RieszChaos.m (-P_R U 0 t) - RieszChaos.m (-P_R U 0 t0)| ≤
        (2 * (‖hlJ e (zsp3_G U 0 t0)‖ + 1)) * ‖hlJ e (-P_R U 0 t) - hlJ e (-P_R U 0 t0)‖ := by
    filter_upwards [hGb, self_mem_nhdsWithin] with t hGt htS
    obtain ⟨h1, h2⟩ := hsand t htS
    have hD : hlJ e (-P_R U 0 t - -P_R U 0 t0) =
        hlJ e (-P_R U 0 t) - hlJ e (-P_R U 0 t0) := hl_sub (hsP0 t htS) (hsP0 t0 ht0) e
    rw [hD] at h1 h2
    have hx := abs_le.1 (abs_real_inner_le_norm (hlJ e (zsp3_G U 0 t0))
      (hlJ e (-P_R U 0 t) - hlJ e (-P_R U 0 t0)))
    have hy := abs_le.1 (abs_real_inner_le_norm (hlJ e (zsp3_G U 0 t))
      (hlJ e (-P_R U 0 t) - hlJ e (-P_R U 0 t0)))
    have hnz : 0 ≤ ‖hlJ e (-P_R U 0 t) - hlJ e (-P_R U 0 t0)‖ := norm_nonneg _
    have hxz : ‖hlJ e (zsp3_G U 0 t0)‖ * ‖hlJ e (-P_R U 0 t) - hlJ e (-P_R U 0 t0)‖ ≤
        (‖hlJ e (zsp3_G U 0 t0)‖ + 1) * ‖hlJ e (-P_R U 0 t) - hlJ e (-P_R U 0 t0)‖ :=
      mul_le_mul_of_nonneg_right (by linarith) hnz
    have hyz : ‖hlJ e (zsp3_G U 0 t)‖ * ‖hlJ e (-P_R U 0 t) - hlJ e (-P_R U 0 t0)‖ ≤
        (‖hlJ e (zsp3_G U 0 t0)‖ + 1) * ‖hlJ e (-P_R U 0 t) - hlJ e (-P_R U 0 t0)‖ :=
      mul_le_mul_of_nonneg_right hGt.le hnz
    have hpos : 0 ≤ (‖hlJ e (zsp3_G U 0 t0)‖ + 1) *
        ‖hlJ e (-P_R U 0 t) - hlJ e (-P_R U 0 t0)‖ := mul_nonneg (by positivity) hnz
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hlim : Tendsto (fun t => (2 * (‖hlJ e (zsp3_G U 0 t0)‖ + 1)) *
      ‖hlJ e (-P_R U 0 t) - hlJ e (-P_R U 0 t0)‖) (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
    simpa using hDt.const_mul (2 * (‖hlJ e (zsp3_G U 0 t0)‖ + 1))
  have hfin : Tendsto (fun t => ‖RieszChaos.m (-P_R U 0 t) - RieszChaos.m (-P_R U 0 t0)‖)
      (𝓝[profileTimeInterval T] t0) (𝓝 0) :=
    squeeze_zero' (eventually_nhdsWithin_of_forall fun t _ => norm_nonneg _)
      (hbound.mono fun t ht => by rw [Real.norm_eq_abs]; exact ht) hlim
  exact tendsto_iff_norm_sub_tendsto_zero.2 hfin

end Deriv

end RieszChaos.ProofsB
