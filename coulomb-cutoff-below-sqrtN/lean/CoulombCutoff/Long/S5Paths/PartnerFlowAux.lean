module

public import CoulombCutoff.Long.S5Paths.MultiplicityAux
public import CoulombCutoff.Long.S5Paths.FarField
public import CoulombCutoff.Long.S5Paths.PartnerImpulseAux

@[expose] public section

namespace CoulombCutoff

/-- The subtracted force is supported on `‖x‖ < b` and is no larger in norm than the
regularized force. The profile used here vanishes at argument two, not at argument one. -/
theorem partnerNearForce_bounds {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {Kε : Pos → Pos}
    {b : ℝ} (hb : 0 < b) (x : Pos) :
    ‖Kε x - farKernelLong χ Kε b x‖ ≤ ‖Kε x‖ ∧
      (b ≤ ‖x‖ → Kε x - farKernelLong χ Kε b x = 0) := by
  have he : Kε x - farKernelLong χ Kε b x = χ (2 * ‖x‖ / b) • Kε x := by
    unfold farKernelLong
    abel
  rw [he]
  refine ⟨?_, fun hx => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (profile_nonneg hχ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (profile_le_one hχ _)
  · rw [hχ.eq_zero _ ((le_div_iff₀ hb).2 (by linarith)), zero_smul]

/-- A close contact with sufficiently large speed fixes a common projection on a short
window. The constants record the error from the stopped particle trajectories. -/
theorem partnerProjection_on_flow_window {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hsol : IsClassicalVPSolution ω f)
    (hω : ω = 1 ∨ ω = -1) (hφ : IsVlasovCharacteristic ω f pd.φ)
    {Λ Lip B Cs ts t₀ t₁ s₀ b w : ℝ} (hΛ : 0 ≤ Λ) (hL : 0 ≤ Lip)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (pd.T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (pd.T + 1),
      ∀ z z' : Phase, ‖pd.φ s t z - pd.φ s t z'‖ ≤ Lip * ‖z - z'‖)
    (hfield : ∀ s ∈ Set.Icc (0 : ℝ) pd.T, ∀ x y : Pos,
      ‖selfField ω f s x - selfField ω f s y‖ ≤ Λ * ‖x - y‖)
    (hstop : pd.BeforeStop B Cs ts Z₀) (hwin : Set.Icc t₀ t₁ ⊆ Set.Icc (0 : ℝ) ts)
    (hts : ts ≤ pd.T) (hs₀ : s₀ ∈ Set.Icc t₀ t₁) (hw : 0 < w)
    (j k : Fin N)
    (hb : ‖(pd.Φ s₀ Z₀ j).1 - (pd.Φ s₀ Z₀ k).1‖ ≤ b)
    (hwEq : ‖(pd.Φ s₀ Z₀ j).2 - (pd.Φ s₀ Z₀ k).2‖ = w)
    (hbudget : 4 * (Cs * etaScale pd.β N) +
      (Λ * (2 * Lip * (2 * (Cs * etaScale pd.β N) + b + w))) * (t₁ - t₀) ≤ w / 2) :
    ∃ e : Pos, ‖e‖ = 1 ∧ ∀ s ∈ Set.Icc t₀ t₁,
      w / 2 ≤ inner ℝ ((pd.Φ s Z₀ j).2 - (pd.Φ s Z₀ k).2) e := by
  let Z (s : ℝ) (i : Fin N) := pd.φ s 0 (Z₀ i)
  let V (s : ℝ) := (pd.Φ s Z₀ j).2 - (pd.Φ s Z₀ k).2
  let Vr (s : ℝ) := (Z s j).2 - (Z s k).2
  let F (s : ℝ) := selfField ω f s (Z s j).1 - selfField ω f s (Z s k).1
  let E := Cs * etaScale pd.β N
  have ht (s : ℝ) (hs : s ∈ Set.Icc t₀ t₁) : s ∈ Set.Icc (0 : ℝ) pd.T :=
    ⟨(hwin hs).1, (hwin hs).2.trans hts⟩
  have hd0 : phaseDist (Z s₀ j) (Z s₀ k) ≤ 2 * E + b + w := by
    have hj := (hstop s₀ (hwin hs₀)).2 j
    have hk := (hstop s₀ (hwin hs₀)).2 k
    have h₁ := multAux_dist_triangle (Z s₀ j) (pd.Φ s₀ Z₀ j) (Z s₀ k)
    have h₂ := multAux_dist_triangle (pd.Φ s₀ Z₀ j) (pd.Φ s₀ Z₀ k) (Z s₀ k)
    rw [multAux_dist_comm (Z s₀ j) (pd.Φ s₀ Z₀ j)] at h₁
    have h₃ : phaseDist (pd.Φ s₀ Z₀ j) (pd.Φ s₀ Z₀ k) ≤ b + w := by
      unfold phaseDist
      rw [hwEq]
      exact add_le_add_left hb _
    change phaseDist (pd.Φ s₀ Z₀ j) (Z s₀ j) ≤ E at hj
    change phaseDist (pd.Φ s₀ Z₀ k) (Z s₀ k) ≤ E at hk
    linarith
  have hclose (s : ℝ) (hs : s ∈ Set.Icc t₀ t₁) : ‖V s - Vr s‖ ≤ 2 * E := by
    have hv (i : Fin N) : ‖(pd.Φ s Z₀ i).2 - (Z s i).2‖ ≤ E :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans ((hstop s (hwin hs)).2 i)
    calc
      _ = ‖((pd.Φ s Z₀ j).2 - (Z s j).2) - ((pd.Φ s Z₀ k).2 - (Z s k).2)‖ := by
        dsimp [V, Vr]; congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith [hv j, hv k])
  have hder (s : ℝ) (_hs : s ∈ Set.Icc t₀ t₁) : HasDerivAt Vr (F s) s := by
    have hh (i : Fin N) : HasDerivAt (fun t => (Z t i).2) (selfField ω f s (Z s i).1) s :=
      by simpa [Z, Function.comp_def] using
        (hasFDerivAt_snd (𝕜 := ℝ) (p := pd.φ s 0 (Z₀ i))).comp_hasDerivAt s (hφ.deriv 0 (Z₀ i) s)
    exact (hh j).sub (hh k)
  have hF (s : ℝ) (hs : s ∈ Set.Icc t₀ t₁) :
      ‖F s‖ ≤ Λ * (2 * Lip * (2 * E + b + w)) := by
    have hab := multAux_flow_dist hLip hL (ht s hs) (ht s₀ hs₀) (Z s₀ j) (Z s₀ k)
    have hh (i : Fin N) : pd.φ s s₀ (Z s₀ i) = Z s i := IsVlasovCharacteristic.comp hω hsol hφ _ _ _ _
    rw [hh j, hh k] at hab
    refine (hfield s (ht s hs) _ _).trans (mul_le_mul_of_nonneg_left ?_ hΛ)
    refine (le_add_of_nonneg_right (norm_nonneg _)).trans (hab.trans ?_)
    exact mul_le_mul_of_nonneg_left hd0 (by positivity)
  have hpos : 0 ≤ Λ * (2 * Lip * (2 * E + b + w)) :=
    (norm_nonneg _).trans (hF s₀ hs₀)
  exact partnerProjection_of_reference hs₀ hw (le_of_eq hwEq.symm) hpos hclose hder hF
    (by change 2 * (2 * E) + _ ≤ _; convert hbudget using 1 <;> dsimp [E] <;> ring)

open MeasureTheory in
/-- The absolute near-force impulse in a grid shell on a sustained approach window.
The indicator may also restrict to a speed bin or to a stopped interval. -/
theorem partnerNearForce_shell_projection {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {ω ε C₀ b w l t₀ t₁ : ℝ} {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε)
    (hω : |ω| ≤ 1) (hε : 0 < ε) (hb : 0 < b) (hw : 0 < w) (hl : 0 < l)
    {N : ℕ} (hN : 0 < N) {R R' : ℝ → Pos} {e : Pos} (he : ‖e‖ = 1) (ht : t₀ ≤ t₁)
    (hR : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt R (R' s) s)
    (hsp : ∀ s ∈ Set.Icc t₀ t₁, w / 2 ≤ inner ℝ (R' s) e)
    (P : Set ℝ)
    (hP : ∀ s ∈ P, ‖R s‖ ≤ l ∧ l ≤ 2 * (ε + ‖R s‖)) :
    (∫ s in t₀..t₁, P.indicator (fun t =>
      (N : ℝ)⁻¹ * ‖Kε (R t) - farKernelLong χ Kε b (R t)‖) s) ≤
      256 * max 1 |C₀| / ((N : ℝ) * l * w) := by
  let C := max (1 : ℝ) |C₀|
  have hC : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hi := partnerImpulse_shell_le (K := 16 * C / N) (div_nonneg (by positivity) hNr.le)
    hl hw he ht hR hsp (F := P.indicator (fun t =>
      (N : ℝ)⁻¹ * ‖Kε (R t) - farKernelLong χ Kε b (R t)‖)) (fun s hs => ?_)
  · exact hi.trans_eq (by field_simp <;> ring)
  · by_cases hsP : s ∈ P
    · rw [Set.indicator_of_mem hsP, if_pos (hP s hsP).1]
      have hR0 : 0 < ε + ‖R s‖ := add_pos_of_pos_of_nonneg hε (norm_nonneg _)
      have hinv : (ε + ‖R s‖) ^ (-(2 : ℝ)) ≤ 4 / l ^ 2 := by
        rw [Real.rpow_neg hR0.le, Real.rpow_two, inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hh : l ^ 2 ≤ (2 * (ε + ‖R s‖)) ^ 2 := by gcongr; exact (hP s hsP).2
        nlinarith only [hh]
      calc _ ≤ (N : ℝ)⁻¹ * ‖Kε (R s)‖ :=
            mul_le_mul_of_nonneg_left (partnerNearForce_bounds hχ hb (R s)).1 (by positivity)
           _ ≤ (N : ℝ)⁻¹ * (4 * C * (ε + ‖R s‖) ^ (-(2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (cutoffKernel_norm_le_s3 hK hω hε (R s)) (by positivity)
           _ ≤ (N : ℝ)⁻¹ * (4 * C * (4 / l ^ 2)) := by gcongr
           _ = _ := by ring
    · rw [Set.indicator_of_notMem hsP]
      split_ifs <;> positivity

end CoulombCutoff
