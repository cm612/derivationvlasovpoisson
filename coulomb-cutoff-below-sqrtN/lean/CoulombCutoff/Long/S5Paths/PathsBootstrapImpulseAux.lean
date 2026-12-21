module

public import CoulombCutoff.Long.S5Paths.PartnerPairAux

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- A projection estimate needing the tracking error only on the current time window. -/
theorem pathsBootstrap_projection_local {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hsol : IsClassicalVPSolution ω f)
    (hω : ω = 1 ∨ ω = -1) (hφ : IsVlasovCharacteristic ω f pd.φ)
    {Λ Lip E t₀ t₁ s₀ b w : ℝ} (hΛ : 0 ≤ Λ) (hL : 0 ≤ Lip)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (pd.T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (pd.T + 1),
      ∀ z z' : Phase, ‖pd.φ s t z - pd.φ s t z'‖ ≤ Lip * ‖z - z'‖)
    (hfield : ∀ s ∈ Set.Icc (0 : ℝ) pd.T, ∀ x y : Pos,
      ‖selfField ω f s x - selfField ω f s y‖ ≤ Λ * ‖x - y‖)
    (hstop : ∀ s ∈ Set.Icc t₀ t₁, ∀ j,
      phaseDist (pd.Φ s Z₀ j) (pd.φ s 0 (Z₀ j)) ≤ E)
    (hwin : Set.Icc t₀ t₁ ⊆ Set.Icc (0 : ℝ) pd.T) (hs₀ : s₀ ∈ Set.Icc t₀ t₁) (hw : 0 < w)
    (j k : Fin N)
    (hb : ‖(pd.Φ s₀ Z₀ j).1 - (pd.Φ s₀ Z₀ k).1‖ ≤ b)
    (hwEq : ‖(pd.Φ s₀ Z₀ j).2 - (pd.Φ s₀ Z₀ k).2‖ = w)
    (hbudget : 4 * E +
      (Λ * (2 * Lip * (2 * E + b + w))) * (t₁ - t₀) ≤ w / 2) :
    ∃ e : Pos, ‖e‖ = 1 ∧ ∀ s ∈ Set.Icc t₀ t₁,
      w / 2 ≤ inner ℝ ((pd.Φ s Z₀ j).2 - (pd.Φ s Z₀ k).2) e := by
  let Z (s : ℝ) (i : Fin N) := pd.φ s 0 (Z₀ i)
  let V (s : ℝ) := (pd.Φ s Z₀ j).2 - (pd.Φ s Z₀ k).2
  let Vr (s : ℝ) := (Z s j).2 - (Z s k).2
  let F (s : ℝ) := selfField ω f s (Z s j).1 - selfField ω f s (Z s k).1
  have hd0 : phaseDist (Z s₀ j) (Z s₀ k) ≤ 2 * E + b + w := by
    have hj := hstop s₀ hs₀ j
    have hk := hstop s₀ hs₀ k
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
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hstop s hs i)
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
    have hab := multAux_flow_dist hLip hL (hwin hs) (hwin hs₀) (Z s₀ j) (Z s₀ k)
    have hh (i : Fin N) : pd.φ s s₀ (Z s₀ i) = Z s i := IsVlasovCharacteristic.comp hω hsol hφ _ _ _ _
    rw [hh j, hh k] at hab
    refine (hfield s (hwin hs) _ _).trans (mul_le_mul_of_nonneg_left ?_ hΛ)
    refine (le_add_of_nonneg_right (norm_nonneg _)).trans (hab.trans ?_)
    exact mul_le_mul_of_nonneg_left hd0 (by positivity)
  have hpos : 0 ≤ Λ * (2 * Lip * (2 * E + b + w)) :=
    (norm_nonneg _).trans (hF s₀ hs₀)
  exact partnerProjection_of_reference hs₀ hw (le_of_eq hwEq.symm) hpos hclose hder hF
    (by change 2 * (2 * E) + _ ≤ _; convert hbudget using 1 <;> ring)

/-- Short-window criterion for the local tracking error used in the bootstrap. -/
theorem pathsBootstrap_projection_short {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hsol : IsClassicalVPSolution ω f)
    (hω : ω = 1 ∨ ω = -1) (hφ : IsVlasovCharacteristic ω f pd.φ)
    {Λ Lip E t₀ t₁ s₀ b w : ℝ} (hΛ : 0 ≤ Λ) (hL : 0 ≤ Lip) (hE : 0 ≤ E)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (pd.T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (pd.T + 1),
      ∀ z z' : Phase, ‖pd.φ s t z - pd.φ s t z'‖ ≤ Lip * ‖z - z'‖)
    (hfield : ∀ s ∈ Set.Icc (0 : ℝ) pd.T, ∀ x y : Pos,
      ‖selfField ω f s x - selfField ω f s y‖ ≤ Λ * ‖x - y‖)
    (hstop : ∀ s ∈ Set.Icc t₀ t₁, ∀ j,
      phaseDist (pd.Φ s Z₀ j) (pd.φ s 0 (Z₀ j)) ≤ E)
    (hwin : Set.Icc t₀ t₁ ⊆ Set.Icc (0 : ℝ) pd.T) (hs₀ : s₀ ∈ Set.Icc t₀ t₁) (hw : 0 < w)
    (htlen : t₁ - t₀ ≤ 1 / (16 * (Λ * Lip + 1)))
    (hwLarge : 16 * (E + etaScale pd.β N) ≤ w) (hbη : b ≤ etaScale pd.β N)
    (j k : Fin N)
    (hb : ‖(pd.Φ s₀ Z₀ j).1 - (pd.Φ s₀ Z₀ k).1‖ ≤ b)
    (hwEq : ‖(pd.Φ s₀ Z₀ j).2 - (pd.Φ s₀ Z₀ k).2‖ = w) :
    ∃ e : Pos, ‖e‖ = 1 ∧ ∀ s ∈ Set.Icc t₀ t₁,
      w / 2 ≤ inner ℝ ((pd.Φ s Z₀ j).2 - (pd.Φ s Z₀ k).2) e := by
  let η := etaScale pd.β N
  let L := Λ * Lip
  have hL0 : 0 ≤ L := mul_nonneg hΛ hL
  have hη : 0 ≤ η := by unfold η etaScale cutoffScale; positivity
  have hsmall : 4 * E ≤ w / 4 := by
    change 16 * (E + η) ≤ w at hwLarge
    linarith
  have hlength : 0 ≤ t₁ - t₀ := sub_nonneg.mpr (hs₀.1.trans hs₀.2)
  have hsum : 2 * E + b + w ≤ 2 * w := by linarith
  have hpair : L * (t₁ - t₀) ≤ 1 / 16 := by
    have hden : 0 < 16 * (L + 1) := by positivity
    have h := (le_div_iff₀ hden).1 htlen
    nlinarith
  refine pathsBootstrap_projection_local pd Z₀ hsol hω hφ hΛ hL hLip hfield
    hstop hwin hs₀ hw j k hb hwEq ?_
  change 4 * E + (Λ * (2 * Lip * (2 * E + b + w))) * (t₁ - t₀) ≤ w / 2
  have hh : (Λ * (2 * Lip * (2 * E + b + w))) * (t₁ - t₀) ≤ w / 4 := by
    calc _ = (2 * (2 * E + b + w)) * (L * (t₁ - t₀)) := by dsimp [L]; ring
         _ ≤ (4 * w) * (1 / 16) := by
           exact mul_le_mul (by linarith) hpair (by positivity) (by positivity)
         _ = w / 4 := by ring
  linarith

/-- Absolute pair impulse from a local tracking bound, independent of global stops. -/
theorem pathsBootstrap_local_pair_impulse {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hsol : IsClassicalVPSolution ω f)
    (hω : ω = 1 ∨ ω = -1) (hφ : IsVlasovCharacteristic ω f pd.φ)
    (hΦ : IsParticleFlow pd.Kε pd.Φ) (hχ : IsCutoffProfile pd.χ)
    {Λ Lip E a t b W ε C₀ : ℝ} (hΛ : 0 ≤ Λ) (hL : 0 ≤ Lip) (hE : 0 ≤ E)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (pd.T + 1), ∀ u ∈ Set.Icc (-1 : ℝ) (pd.T + 1),
      ∀ z z' : Phase, ‖pd.φ s u z - pd.φ s u z'‖ ≤ Lip * ‖z - z'‖)
    (hfield : ∀ s ∈ Set.Icc (0 : ℝ) pd.T, ∀ x y : Pos,
      ‖selfField ω f s x - selfField ω f s y‖ ≤ Λ * ‖x - y‖)
    (hstop : ∀ s ∈ Set.Icc a t, ∀ j,
      phaseDist (pd.Φ s Z₀ j) (pd.φ s 0 (Z₀ j)) ≤ E)
    (hwin : Set.Icc a t ⊆ Set.Icc (0 : ℝ) pd.T) (hat : a ≤ t) (hK : IsCutoffKernel ω ε C₀ pd.Kε)
    (hε : 0 < ε) (hb : 0 < b) (hW : 0 < W) (hN : 0 < N)
    (hWLarge : 16 * (E + etaScale pd.β N) ≤ W) (hbη : b ≤ etaScale pd.β N)
    (j k : Fin N) (P : Set ℝ)
    (hP : ∀ s ∈ Set.Icc a t, s ∈ P →
      ‖(pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1‖ ≤ b ∧
      W ≤ ‖(pd.Φ s Z₀ j).2 - (pd.Φ s Z₀ k).2‖)
    (hInt : IntervalIntegrable (P.indicator (fun s =>
      (N : ℝ)⁻¹ * ‖pd.Kε ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1) -
        farKernelLong pd.χ pd.Kε b ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1)‖)) volume a t) :
    (∫ s in a..t, P.indicator (fun s =>
      (N : ℝ)⁻¹ * ‖pd.Kε ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1) -
        farKernelLong pd.χ pd.Kε b ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1)‖) s) ≤
      (⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) *
        (16 * max 1 |C₀| / ((N : ℝ) * ε * W)) := by
  let R (s : ℝ) := (pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1
  let V (s : ℝ) := (pd.Φ s Z₀ j).2 - (pd.Φ s Z₀ k).2
  let F (s : ℝ) := (N : ℝ)⁻¹ * ‖pd.Kε (R s) - farKernelLong pd.χ pd.Kε b (R s)‖
  let δ := partnerWindowLength Λ Lip
  let C := 16 * max (1 : ℝ) |C₀|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hδ : 0 < δ := by unfold δ partnerWindowLength; positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hω' : |ω| ≤ (1 : ℝ) := by rcases hω with rfl | rfl <;> norm_num
  have hR (s : ℝ) : HasDerivAt R (V s) s := by
    have hh (i : Fin N) : HasDerivAt (fun r => (pd.Φ r Z₀ i).1) ((pd.Φ s Z₀ i).2) s :=
      by simpa [Function.comp_def, particleField] using
        (hasFDerivAt_fst (𝕜 := ℝ) (p := pd.Φ s Z₀ i)).comp_hasDerivAt s
          (hasDerivAt_pi.mp (hΦ.deriv Z₀ s) i)
    exact (hh j).sub (hh k)
  change (∫ s in a..t, P.indicator F s) ≤ (⌈pd.T / δ⌉₊ : ℝ) * (C / ((N : ℝ) * ε * W))
  refine (partnerImpulse_partition_le (F := P.indicator F)
    (C := C / ((N : ℝ) * ε * W)) hat hδ hInt ?_).trans ?_
  · intro u hu v hv huv hlen
    have hsub : Set.Icc u v ⊆ Set.Icc a t := Set.Icc_subset_Icc hu.1 hv.2
    by_cases hhit : ∃ s ∈ Set.Icc u v, s ∈ P
    · obtain ⟨s₀, hs₀, hs₀P⟩ := hhit
      let w := ‖V s₀‖
      have hw : W ≤ w := (hP s₀ (hsub hs₀) hs₀P).2
      have hw0 : 0 < w := hW.trans_le hw
      obtain ⟨e, he, hsp⟩ := pathsBootstrap_projection_short pd Z₀ hsol hω hφ hΛ hL hE
        hLip hfield (fun s hs j => hstop s (hsub hs) j) (hsub.trans hwin) hs₀ hw0 hlen (hWLarge.trans hw) hbη j k
        (hP s₀ (hsub hs₀) hs₀P).1 rfl
      have hi := partnerNearForce_total_projection hχ hK hω' hε hb hw0 hN he huv
        (fun s _ => hR s) hsp (P ∩ Set.Icc u v)
      calc (∫ s in u..v, P.indicator F s) =
          ∫ s in u..v, (P ∩ Set.Icc u v).indicator F s := by
            refine intervalIntegral.integral_congr ?_
            rw [Set.uIcc_of_le huv]
            intro s hs
            by_cases hmem : s ∈ P
            · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show s ∈ P ∩ Set.Icc u v from ⟨hmem, hs⟩)]
            · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (fun hz : s ∈ P ∩ Set.Icc u v => hmem hz.1)]
        _ ≤ C / ((N : ℝ) * ε * w) := hi
        _ ≤ _ := div_le_div_of_nonneg_left hC (by positivity)
          (mul_le_mul_of_nonneg_left hw (by positivity))
    · have hzero : (∫ s in u..v, P.indicator F s) = 0 := by
        calc
          _ = ∫ _s in u..v, (0 : ℝ) := by
            refine intervalIntegral.integral_congr ?_
            rw [Set.uIcc_of_le huv]
            intro s hs
            exact Set.indicator_of_notMem (fun hp => hhit ⟨s, hs, hp⟩) F
          _ = 0 := by simp
      simp only [hzero]
      positivity
  · have ha : 0 ≤ a := (hwin ⟨le_rfl, hat⟩).1
    have ht : t ≤ pd.T := (hwin ⟨hat, le_rfl⟩).2
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hδ.le))

end CoulombCutoff
