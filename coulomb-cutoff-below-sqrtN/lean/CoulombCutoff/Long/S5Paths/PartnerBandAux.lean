module

public import CoulombCutoff.Long.S5Paths.PartnerCountedAux

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open Classical

/-- Counted intermediate-speed contribution to the partner impulse. This is the complete sum
over the speed and radius bins, with the original distinct-particle counts. -/
theorem partner_counted_band_le {N : ℕ} (hN : 2 ≤ N) (pd : PathData N) (Z₀ : Config N)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hsol : IsClassicalVPSolution ω f)
    (hω : ω = 1 ∨ ω = -1) (hφ : IsVlasovCharacteristic ω f pd.φ)
    (hΦ : IsParticleFlow pd.Kε pd.Φ) (hχ : IsCutoffProfile pd.χ)
    {Λ Lip B Cs ts a s hi U H C₀ ξ gain : ℝ}
    (hΛ : 0 ≤ Λ) (hL : 0 ≤ Lip) (hCs : 0 ≤ Cs)
    (hLip : ∀ r ∈ Set.Icc (-1 : ℝ) (pd.T + 1), ∀ u ∈ Set.Icc (-1 : ℝ) (pd.T + 1),
      ∀ z z' : Phase, ‖pd.φ r u z - pd.φ r u z'‖ ≤ Lip * ‖z - z'‖)
    (hfield : ∀ r ∈ Set.Icc (0 : ℝ) pd.T, ∀ x y : Pos,
      ‖selfField ω f r x - selfField ω f r y‖ ≤ Λ * ‖x - y‖)
    (hstop : pd.BeforeStop B Cs ts Z₀) (hwin : Set.Icc a (a + s) ⊆ Set.Icc (0 : ℝ) ts)
    (hts : ts ≤ pd.T) (hs : 0 ≤ s) (hshi : s ≤ hi)
    (hK : IsCutoffKernel ω (cutoffScale pd.β N) C₀ pd.Kε)
    (hV : (N : ℝ)⁻¹ ≤ (rangeOf pd.β).Vcut N H U)
    (hεN : (N : ℝ)⁻¹ ≤ cutoffScale pd.β N)
    (hεb : cutoffScale pd.β N ≤ (rangeOf pd.β).bsc N)
    (hb : (rangeOf pd.β).bsc N ≤ 1) (hbη : (rangeOf pd.β).bsc N ≤ etaScale pd.β N)
    (hVLarge : 16 * (Cs + 1) * etaScale pd.β N ≤ (rangeOf pd.β).Vcut N H U)
    (j : Fin N) (KK : Finset (Fin N)) (hind : pd.BeforeIndivStop Z₀ a ξ j s)
    (hcard : ∀ m p : ℕ, m ≤ partnerGrid N → p ≤ partnerGrid N →
      (indivEncounterCount pd Z₀ a ξ j KK hi (lGrid pd.β N p)
        (lScale N ^ (-wGrid pd.β N H U m)) : ℝ) ≤
      gain * ((N : ℝ) * lGrid pd.β N p * lScale N ^ (-wGrid pd.β N H U m)) * ξ) :
    (∑ k ∈ KK.erase j, ∫ r in a..(a + s),
      ({t | ‖(pd.Φ t Z₀ j).2 - (pd.Φ t Z₀ k).2‖ ∈
          Set.Icc ((rangeOf pd.β).Vcut N H U) ((N : ℝ) ^ 2)} : Set ℝ).indicator
        (fun t => (N : ℝ)⁻¹ * ‖pd.Kε ((pd.Φ t Z₀ j).1 - (pd.Φ t Z₀ k).1) -
          farKernelLong pd.χ pd.Kε ((rangeOf pd.β).bsc N) ((pd.Φ t Z₀ j).1 - (pd.Φ t Z₀ k).1)‖) r) ≤
      (partnerGrid N + 1 : ℝ) ^ 2 *
        (((⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (256 * max 1 |C₀|)) * gain * ξ) := by
  let V := (rangeOf pd.β).Vcut N H U
  let ε := cutoffScale pd.β N
  let b := (rangeOf pd.β).bsc N
  let X (k : Fin N) (r : ℝ) := (pd.Φ r Z₀ j).1 - (pd.Φ r Z₀ k).1
  let W (k : Fin N) (r : ℝ) := ‖(pd.Φ r Z₀ j).2 - (pd.Φ r Z₀ k).2‖
  let F₀ (k : Fin N) (r : ℝ) := (N : ℝ)⁻¹ * ‖pd.Kε (X k r) - farKernelLong pd.χ pd.Kε b (X k r)‖
  let Band (k : Fin N) : Set ℝ := {r | W k r ∈ Set.Icc V ((N : ℝ) ^ 2)}
  let F (k : Fin N) := (Band k).indicator (F₀ k)
  let C := (⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (256 * max (1 : ℝ) |C₀|) * gain * ξ
  have hn : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hn
  have hε : 0 < ε := (inv_pos.mpr hNr).trans_le hεN
  have hb0 : 0 < b := hε.trans_le hεb
  have hV0 : 0 < V := (inv_pos.mpr hNr).trans_le hV
  have hcΦ (k : Fin N) : Continuous (fun r => pd.Φ r Z₀ k) :=
    continuous_iff_continuousAt.2 (fun r => (hasDerivAt_pi.mp (hΦ.deriv Z₀ r) k).continuousAt)
  have hcX (k : Fin N) : Continuous (X k) :=
    (continuous_fst.comp (hcΦ j)).sub (continuous_fst.comp (hcΦ k))
  have hcW (k : Fin N) : Continuous (W k) :=
    ((continuous_snd.comp (hcΦ j)).sub (continuous_snd.comp (hcΦ k))).norm
  have hcF (k : Fin N) : Continuous (F₀ k) := by
    have hcK := hK.continuous.comp (hcX k)
    have hcχ := hχ.contDiff.continuous.comp
      (((continuous_const.mul (hcX k).norm).div_const b) : Continuous (fun r => 2 * ‖X k r‖ / b))
    unfold F₀ farKernelLong
    exact continuous_const.mul (hcK.sub (hcK.sub (hcχ.smul hcK))).norm
  have hmBand (k : Fin N) : MeasurableSet (Band k) :=
    (hcW k).measurable measurableSet_Icc
  have hmTest (k : Fin N) (mp : ℕ × ℕ) : MeasurableSet (partnerGridTest pd Z₀ j k U H mp) := by
    exact (measurableSet_le (hcX k).norm.measurable measurable_const).inter
      ((measurableSet_le measurable_const
        (measurable_const.mul (measurable_const.add (hcX k).norm.measurable))).inter
        ((hcW k).measurable measurableSet_Icc))
  have hmask (k : Fin N) (mp : ℕ × ℕ) :
      (partnerGridTest pd Z₀ j k U H mp).indicator (F k) =
        (partnerGridTest pd Z₀ j k U H mp ∩ Band k).indicator (F₀ k) := by
    funext r
    by_cases h₁ : r ∈ partnerGridTest pd Z₀ j k U H mp <;> by_cases h₂ : r ∈ Band k <;>
      simp [F, Set.indicator, h₁, h₂]
  change (∑ k ∈ KK.erase j, ∫ r in a..(a + s), F k r) ≤ (partnerGrid N + 1 : ℝ) ^ 2 * C
  refine partner_counted_grid_le hN pd Z₀ j KK hs hshi hind hV hεN hεb hb F
    (fun k _ r _ => Set.indicator_nonneg (fun _ _ => by dsimp [F₀]; positivity) _) ?_
    (fun k _ => partner_intervalIntegrable_indicator (hcF k) (hmBand k) _ _) ?_ ?_
  · intro k _ r _ h
    have hB : r ∈ Band k := by
      by_contra hnB
      exact (lt_irrefl (0 : ℝ)) (by simpa [F, Set.indicator_of_notMem hnB] using h)
    have hx : ‖X k r‖ ≤ b := by
      by_contra hxb
      have hzero := (partnerNearForce_bounds hχ (Kε := pd.Kε) hb0 (X k r)).2 (le_of_lt (lt_of_not_ge hxb))
      exact (lt_irrefl (0 : ℝ)) (by simpa [F, F₀, Set.indicator_of_mem hB, hzero] using h)
    exact ⟨hx, hB.1, hB.2⟩
  · intro k _ mp
    rw [hmask k mp]
    exact partner_intervalIntegrable_indicator (hcF k) ((hmTest k mp).inter (hmBand k)) _ _
  · intro m p hm hp
    let l := lGrid pd.β N p
    let w := lScale N ^ (-wGrid pd.β N H U m)
    have hL₀ := one_lt_lScale hN
    have hwg : w = V * 2 ^ m := by
      unfold w wGrid
      rw [neg_neg, Real.rpow_logb (by linarith) hL₀.ne' (by positivity)]
    have hwV : V ≤ w := by
      rw [hwg]
      exact le_mul_of_one_le_right hV0.le (one_le_pow₀ (by norm_num))
    have hl : 0 < l := lt_min (by positivity) hb0
    have hlb : l ≤ b := min_le_right _ _
    simp_rw [hmask]
    refine partner_counted_bin_le pd Z₀ hsol hω hφ hΦ hχ hΛ hL hCs hLip hfield
      hstop hwin hts hs hshi hK hε hb0 (hV0.trans_le hwV) hl hlb hn (hVLarge.trans hwV) hbη
      j KK hind (hcard m p hm hp) (fun k => partnerGridTest pd Z₀ j k U H (m, p) ∩ Band k)
      (fun k r hr => hr.1) ?_
    intro k _
    exact partner_intervalIntegrable_indicator (hcF k) ((hmTest k (m,p)).inter (hmBand k)) _ _

end CoulombCutoff
