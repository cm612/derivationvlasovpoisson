module

public import CoulombCutoff.Long.S5Paths.PartnerWindowAux

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The factor for the number of short windows is independent of the particle and of the bin. -/
noncomputable def partnerWindowLength (Λ Lip : ℝ) : ℝ := 1 / (16 * (Λ * Lip + 1))

/-- Impulse of one counted particle in a fixed radius/speed test. A nonempty window supplies
one contact that sets the projection for all the contributions in that window. -/
theorem partnerPair_shell_le {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hsol : IsClassicalVPSolution ω f)
    (hω : ω = 1 ∨ ω = -1) (hφ : IsVlasovCharacteristic ω f pd.φ)
    (hΦ : IsParticleFlow pd.Kε pd.Φ) (hχ : IsCutoffProfile pd.χ)
    {Λ Lip B Cs ts a t b l W ε C₀ : ℝ} (hΛ : 0 ≤ Λ) (hL : 0 ≤ Lip) (hCs : 0 ≤ Cs)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (pd.T + 1), ∀ u ∈ Set.Icc (-1 : ℝ) (pd.T + 1),
      ∀ z z' : Phase, ‖pd.φ s u z - pd.φ s u z'‖ ≤ Lip * ‖z - z'‖)
    (hfield : ∀ s ∈ Set.Icc (0 : ℝ) pd.T, ∀ x y : Pos,
      ‖selfField ω f s x - selfField ω f s y‖ ≤ Λ * ‖x - y‖)
    (hstop : pd.BeforeStop B Cs ts Z₀) (hwin : Set.Icc a t ⊆ Set.Icc (0 : ℝ) ts)
    (hts : ts ≤ pd.T) (hat : a ≤ t) (hK : IsCutoffKernel ω ε C₀ pd.Kε)
    (hε : 0 < ε) (hb : 0 < b) (hW : 0 < W) (hl : 0 < l) (hlb : l ≤ b) (hN : 0 < N)
    (hWLarge : 16 * (Cs + 1) * etaScale pd.β N ≤ W) (hbη : b ≤ etaScale pd.β N)
    (j k : Fin N) (P : Set ℝ)
    (hP : ∀ s ∈ Set.Icc a t, s ∈ P →
      ‖(pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1‖ ≤ l ∧
      l ≤ 2 * (ε + ‖(pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1‖) ∧
      W ≤ ‖(pd.Φ s Z₀ j).2 - (pd.Φ s Z₀ k).2‖)
    (hInt : IntervalIntegrable (P.indicator (fun s =>
      (N : ℝ)⁻¹ * ‖pd.Kε ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1) -
        farKernelLong pd.χ pd.Kε b ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1)‖)) volume a t) :
    (∫ s in a..t, P.indicator (fun s =>
      (N : ℝ)⁻¹ * ‖pd.Kε ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1) -
        farKernelLong pd.χ pd.Kε b ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1)‖) s) ≤
      (⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) *
        (256 * max 1 |C₀| / ((N : ℝ) * l * W)) := by
  let R (s : ℝ) := (pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1
  let V (s : ℝ) := (pd.Φ s Z₀ j).2 - (pd.Φ s Z₀ k).2
  let F (s : ℝ) := (N : ℝ)⁻¹ * ‖pd.Kε (R s) - farKernelLong pd.χ pd.Kε b (R s)‖
  let δ := partnerWindowLength Λ Lip
  let C := 256 * max (1 : ℝ) |C₀|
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
  change (∫ s in a..t, P.indicator F s) ≤ (⌈pd.T / δ⌉₊ : ℝ) * (C / ((N : ℝ) * l * W))
  refine (partnerImpulse_partition_le (F := P.indicator F)
    (C := C / ((N : ℝ) * l * W)) hat hδ hInt ?_).trans ?_
  · intro u hu v hv huv hlen
    have hsub : Set.Icc u v ⊆ Set.Icc a t := Set.Icc_subset_Icc hu.1 hv.2
    by_cases hhit : ∃ s ∈ Set.Icc u v, s ∈ P
    · obtain ⟨s₀, hs₀, hs₀P⟩ := hhit
      let w := ‖V s₀‖
      have hw : W ≤ w := (hP s₀ (hsub hs₀) hs₀P).2.2
      have hw0 : 0 < w := hW.trans_le hw
      obtain ⟨e, he, hsp⟩ := partnerProjection_short_window pd Z₀ hsol hω hφ hΛ hL hCs
        hLip hfield hstop (hsub.trans hwin) hts hs₀ hw0 hlen (hWLarge.trans hw) hbη j k
        ((hP s₀ (hsub hs₀) hs₀P).1.trans hlb) rfl
      have hmask : ∀ s ∈ P ∩ Set.Icc u v, ‖R s‖ ≤ l ∧ l ≤ 2 * (ε + ‖R s‖) := by
        intro s hs
        exact ⟨(hP s (hsub hs.2) hs.1).1, (hP s (hsub hs.2) hs.1).2.1⟩
      have hi := partnerNearForce_shell_projection hχ hK hω' hε hb hw0 hl hN he huv
        (fun s _ => hR s) hsp (P ∩ Set.Icc u v) hmask
      calc (∫ s in u..v, P.indicator F s) =
          ∫ s in u..v, (P ∩ Set.Icc u v).indicator F s := by
            refine intervalIntegral.integral_congr ?_
            rw [Set.uIcc_of_le huv]
            intro s hs
            by_cases hmem : s ∈ P
            · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show s ∈ P ∩ Set.Icc u v from ⟨hmem, hs⟩)]
            · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (fun hz : s ∈ P ∩ Set.Icc u v => hmem hz.1)]
        _ ≤ C / ((N : ℝ) * l * w) := hi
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
    have ht : t ≤ ts := (hwin ⟨hat, le_rfl⟩).2
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hδ.le))

/-- The total impulse on a selected pair, used for the fast and omitted partners. -/
theorem partnerPair_total_le {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hsol : IsClassicalVPSolution ω f)
    (hω : ω = 1 ∨ ω = -1) (hφ : IsVlasovCharacteristic ω f pd.φ)
    (hΦ : IsParticleFlow pd.Kε pd.Φ) (hχ : IsCutoffProfile pd.χ)
    {Λ Lip B Cs ts a t b W ε C₀ : ℝ} (hΛ : 0 ≤ Λ) (hL : 0 ≤ Lip) (hCs : 0 ≤ Cs)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (pd.T + 1), ∀ u ∈ Set.Icc (-1 : ℝ) (pd.T + 1),
      ∀ z z' : Phase, ‖pd.φ s u z - pd.φ s u z'‖ ≤ Lip * ‖z - z'‖)
    (hfield : ∀ s ∈ Set.Icc (0 : ℝ) pd.T, ∀ x y : Pos,
      ‖selfField ω f s x - selfField ω f s y‖ ≤ Λ * ‖x - y‖)
    (hstop : pd.BeforeStop B Cs ts Z₀) (hwin : Set.Icc a t ⊆ Set.Icc (0 : ℝ) ts)
    (hts : ts ≤ pd.T) (hat : a ≤ t) (hK : IsCutoffKernel ω ε C₀ pd.Kε)
    (hε : 0 < ε) (hb : 0 < b) (hW : 0 < W) (hN : 0 < N)
    (hWLarge : 16 * (Cs + 1) * etaScale pd.β N ≤ W) (hbη : b ≤ etaScale pd.β N)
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
      obtain ⟨e, he, hsp⟩ := partnerProjection_short_window pd Z₀ hsol hω hφ hΛ hL hCs
        hLip hfield hstop (hsub.trans hwin) hts hs₀ hw0 hlen (hWLarge.trans hw) hbη j k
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
    have ht : t ≤ ts := (hwin ⟨hat, le_rfl⟩).2
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hδ.le))

/-- Multiply an encounter count by the per-encounter impulse: the factor `N*l*W` cancels. -/
theorem partner_count_times_impulse {ι : Type*} (P : Finset ι) {D C ξ : ℝ}
    (hD : 0 < D) (hC : 0 ≤ C) {gain : ℝ}
    (hcard : (P.card : ℝ) ≤ gain * D * ξ) (J : ι → ℝ)
    (hJ : ∀ i ∈ P, J i ≤ C / D) :
    (∑ i ∈ P, J i) ≤ C * gain * ξ := by
  calc
    _ ≤ ∑ _i ∈ P, C / D := Finset.sum_le_sum hJ
    _ = (P.card : ℝ) * (C / D) := by simp [nsmul_eq_mul]
    _ ≤ (gain * D * ξ) * (C / D) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp <;> ring

end CoulombCutoff
