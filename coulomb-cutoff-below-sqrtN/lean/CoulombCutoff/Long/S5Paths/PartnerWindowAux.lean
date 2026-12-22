module

public import CoulombCutoff.Long.S5Paths.PartnerFlowAux

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Total absolute impulse of the near force over a sustained approach window, with any
additional restriction imposed on the time integrand. -/
theorem partnerNearForce_total_projection {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {ω ε C₀ b w t₀ t₁ : ℝ} {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε)
    (hω : |ω| ≤ 1) (hε : 0 < ε) (hb : 0 < b) (hw : 0 < w)
    {N : ℕ} (hN : 0 < N) {R R' : ℝ → Pos} {e : Pos} (he : ‖e‖ = 1) (ht : t₀ ≤ t₁)
    (hR : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt R (R' s) s)
    (hsp : ∀ s ∈ Set.Icc t₀ t₁, w / 2 ≤ inner ℝ (R' s) e) (P : Set ℝ) :
    (∫ s in t₀..t₁, P.indicator (fun t =>
      (N : ℝ)⁻¹ * ‖Kε (R t) - farKernelLong χ Kε b (R t)‖) s) ≤
      16 * max 1 |C₀| / ((N : ℝ) * ε * w) := by
  let C := max (1 : ℝ) |C₀|
  have hC : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : ∀ s ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun t => inner ℝ (R t) e) (inner ℝ (R' s) e) s :=
    fun s hs => proj_hasDerivAt (hR s hs)
  have hi := integral_le_of_le_proj (K := 4 * C / N) (δ := ε)
    (F := P.indicator (fun t => (N : ℝ)⁻¹ * ‖Kε (R t) - farKernelLong χ Kε b (R t)‖))
    (by positivity) hε hw ht hd hsp (fun s hs => ?_)
  · exact hi.trans_eq (by field_simp <;> ring)
  · by_cases hsP : s ∈ P
    · rw [Set.indicator_of_mem hsP]
      have hR0 : 0 < ε + ‖R s‖ := add_pos_of_pos_of_nonneg hε (norm_nonneg _)
      calc _ ≤ (N : ℝ)⁻¹ * ‖Kε (R s)‖ :=
            mul_le_mul_of_nonneg_left (partnerNearForce_bounds hχ hb (R s)).1 (by positivity)
           _ ≤ (N : ℝ)⁻¹ * (4 * C * (ε + ‖R s‖) ^ (-(2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (cutoffKernel_norm_le_s3 hK hω hε (R s)) (by positivity)
           _ = (4 * C / N) * ((ε + ‖R s‖) ^ 2)⁻¹ := by
             rw [Real.rpow_neg hR0.le, Real.rpow_two, div_eq_mul_inv]
             ring
           _ ≤ _ := by
             apply mul_le_mul_of_nonneg_left _ (by positivity)
             apply inv_anti₀ (by positivity)
             gcongr
             exact abs_inner_unit_le he
    · rw [Set.indicator_of_notMem hsP]
      positivity

/-- One high-speed contact on a short time window supplies a projection for that entire window.
The small-time and stopped-error margins are uniform in the window. -/
theorem partnerProjection_short_window {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hsol : IsClassicalVPSolution ω f)
    (hω : ω = 1 ∨ ω = -1) (hφ : IsVlasovCharacteristic ω f pd.φ)
    {Λ Lip B Cs ts t₀ t₁ s₀ b w : ℝ} (hΛ : 0 ≤ Λ) (hL : 0 ≤ Lip) (hCs : 0 ≤ Cs)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (pd.T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (pd.T + 1),
      ∀ z z' : Phase, ‖pd.φ s t z - pd.φ s t z'‖ ≤ Lip * ‖z - z'‖)
    (hfield : ∀ s ∈ Set.Icc (0 : ℝ) pd.T, ∀ x y : Pos,
      ‖selfField ω f s x - selfField ω f s y‖ ≤ Λ * ‖x - y‖)
    (hstop : pd.BeforeStop B Cs ts Z₀) (hwin : Set.Icc t₀ t₁ ⊆ Set.Icc (0 : ℝ) ts)
    (hts : ts ≤ pd.T) (hs₀ : s₀ ∈ Set.Icc t₀ t₁) (hw : 0 < w)
    (htlen : t₁ - t₀ ≤ 1 / (16 * (Λ * Lip + 1)))
    (hwLarge : 16 * (Cs + 1) * etaScale pd.β N ≤ w) (hbη : b ≤ etaScale pd.β N)
    (j k : Fin N)
    (hb : ‖(pd.Φ s₀ Z₀ j).1 - (pd.Φ s₀ Z₀ k).1‖ ≤ b)
    (hwEq : ‖(pd.Φ s₀ Z₀ j).2 - (pd.Φ s₀ Z₀ k).2‖ = w) :
    ∃ e : Pos, ‖e‖ = 1 ∧ ∀ s ∈ Set.Icc t₀ t₁,
      w / 2 ≤ inner ℝ ((pd.Φ s Z₀ j).2 - (pd.Φ s Z₀ k).2) e := by
  let η := etaScale pd.β N
  let L := Λ * Lip
  have hL0 : 0 ≤ L := mul_nonneg hΛ hL
  have hη : 0 ≤ η := by unfold η etaScale cutoffScale; positivity
  have hE : 0 ≤ Cs * η := mul_nonneg hCs hη
  have hsmall : 4 * (Cs * η) ≤ w / 4 := by
    change 16 * (Cs + 1) * η ≤ w at hwLarge
    linarith
  have hlength : 0 ≤ t₁ - t₀ := sub_nonneg.mpr (hs₀.1.trans hs₀.2)
  have hsum : 2 * (Cs * η) + b + w ≤ 2 * w := by linarith
  have hpair : L * (t₁ - t₀) ≤ 1 / 16 := by
    have hden : 0 < 16 * (L + 1) := by positivity
    have h := (le_div_iff₀ hden).1 htlen
    nlinarith
  refine partnerProjection_on_flow_window pd Z₀ hsol hω hφ hΛ hL hLip hfield
    hstop hwin hts hs₀ hw j k hb hwEq ?_
  change 4 * (Cs * η) + (Λ * (2 * Lip * (2 * (Cs * η) + b + w))) * (t₁ - t₀) ≤ w / 2
  have hh : (Λ * (2 * Lip * (2 * (Cs * η) + b + w))) * (t₁ - t₀) ≤ w / 4 := by
    calc _ = (2 * (2 * (Cs * η) + b + w)) * (L * (t₁ - t₀)) := by dsimp [L]; ring
         _ ≤ (4 * w) * (1 / 16) := by
           exact mul_le_mul (by linarith) hpair (by positivity) (by positivity)
         _ = w / 4 := by ring
  linarith

end CoulombCutoff
