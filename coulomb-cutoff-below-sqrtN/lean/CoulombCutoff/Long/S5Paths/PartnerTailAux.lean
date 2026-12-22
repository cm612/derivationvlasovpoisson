module

public import CoulombCutoff.Long.S5Paths.PartnerPairAux
public import CoulombCutoff.Long.S5Paths.PartnerMaskAux

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Natural normalization of the impulse per pair. -/
theorem partner_eta_sq {β : ℝ} {N : ℕ} (hN : 0 < N) :
    etaScale β N ^ 2 = ((N : ℝ) * cutoffScale β N)⁻¹ := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have he : 0 ≤ (N : ℝ) * cutoffScale β N := by
    exact mul_nonneg hn.le (Real.rpow_nonneg hn.le _)
  unfold etaScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul he, ← Real.rpow_neg_one]
  norm_num

/-- Any measurable selection of contact times that has a common lower speed admits
a summed impulse bound proportional to the number of selected labels. -/
theorem partner_tail_sum_le {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hsol : IsClassicalVPSolution ω f)
    (hω : ω = 1 ∨ ω = -1) (hφ : IsVlasovCharacteristic ω f pd.φ)
    (hΦ : IsParticleFlow pd.Kε pd.Φ) (hχ : IsCutoffProfile pd.χ)
    {Λ Lip B Cs ts a t b W C₀ D : ℝ} (hΛ : 0 ≤ Λ) (hL : 0 ≤ Lip) (hCs : 0 ≤ Cs)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (pd.T + 1), ∀ u ∈ Set.Icc (-1 : ℝ) (pd.T + 1),
      ∀ z z' : Phase, ‖pd.φ s u z - pd.φ s u z'‖ ≤ Lip * ‖z - z'‖)
    (hfield : ∀ s ∈ Set.Icc (0 : ℝ) pd.T, ∀ x y : Pos,
      ‖selfField ω f s x - selfField ω f s y‖ ≤ Λ * ‖x - y‖)
    (hstop : pd.BeforeStop B Cs ts Z₀) (hwin : Set.Icc a t ⊆ Set.Icc (0 : ℝ) ts)
    (hts : ts ≤ pd.T) (hat : a ≤ t) (hK : IsCutoffKernel ω (cutoffScale pd.β N) C₀ pd.Kε)
    (hb : 0 < b) (hW : 0 < W) (hN : 0 < N)
    (hWLarge : 16 * (Cs + 1) * etaScale pd.β N ≤ W) (hbη : b ≤ etaScale pd.β N)
    (j : Fin N) (P : Finset (Fin N)) (Q : Fin N → Set ℝ)
    (hD : (P.card : ℝ) ≤ D) (hm : ∀ k ∈ P, MeasurableSet (Q k))
    (hQ : ∀ k ∈ P, ∀ s ∈ Set.Icc a t, s ∈ Q k →
      ‖(pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1‖ ≤ b →
      W ≤ ‖(pd.Φ s Z₀ j).2 - (pd.Φ s Z₀ k).2‖) :
    (∑ k ∈ P, ∫ s in a..t, (Q k).indicator (fun r =>
      (N : ℝ)⁻¹ * ‖pd.Kε ((pd.Φ r Z₀ j).1 - (pd.Φ r Z₀ k).1) -
        farKernelLong pd.χ pd.Kε b ((pd.Φ r Z₀ j).1 - (pd.Φ r Z₀ k).1)‖) s) ≤
      ((⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (16 * max 1 |C₀|)) *
        (D * etaScale pd.β N ^ 2 / W) := by
  let X (k : Fin N) (s : ℝ) := (pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1
  let F (k : Fin N) (s : ℝ) := (N : ℝ)⁻¹ * ‖pd.Kε (X k s) -
    farKernelLong pd.χ pd.Kε b (X k s)‖
  let C := (⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (16 * max 1 |C₀|)
  let ε := cutoffScale pd.β N
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have he : 0 < ε := Real.rpow_pos_of_pos hn _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpair (k : Fin N) (hk : k ∈ P) :
      (∫ s in a..t, (Q k).indicator (F k) s) ≤ C * (etaScale pd.β N ^ 2 / W) := by
    let Pk := Q k ∩ {s | ‖X k s‖ ≤ b}
    have hc (i : Fin N) : Continuous (fun r => pd.Φ r Z₀ i) :=
      continuous_iff_continuousAt.2 (fun r => (hasDerivAt_pi.mp (hΦ.deriv Z₀ r) i).continuousAt)
    have hx : Continuous (X k) := (continuous_fst.comp (hc j)).sub (continuous_fst.comp (hc k))
    have hf : Continuous (F k) := by
      have hcK := hK.continuous.comp hx
      have hcχ := hχ.contDiff.continuous.comp
        (((continuous_const.mul hx.norm).div_const b) : Continuous (fun r => 2 * ‖X k r‖ / b))
      unfold F farKernelLong
      exact continuous_const.mul (hcK.sub (hcK.sub (hcχ.smul hcK))).norm
    have hmp : MeasurableSet Pk :=
      (hm k hk).inter (measurableSet_le hx.norm.measurable measurable_const)
    have hin (r : ℝ) (_hr : r ∈ Set.Icc a t) (hp : r ∈ Pk) :
        ‖X k r‖ ≤ b ∧ W ≤ ‖(pd.Φ r Z₀ j).2 - (pd.Φ r Z₀ k).2‖ :=
      ⟨hp.2, hQ k hk r _hr hp.1 hp.2⟩
    have hi := partnerPair_total_le pd Z₀ hsol hω hφ hΦ hχ hΛ hL hCs hLip hfield
      hstop hwin hts hat hK he hb hW hN hWLarge hbη j k Pk hin
      (partner_intervalIntegrable_indicator hf hmp a t)
    calc
      _ = ∫ s in a..t, Pk.indicator (F k) s := by
        apply intervalIntegral.integral_congr
        intro r _
        by_cases hr : r ∈ Q k
        · by_cases hb' : ‖X k r‖ ≤ b
          · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (show r ∈ Pk from ⟨hr, hb'⟩)]
          · rw [Set.indicator_of_mem hr, Set.indicator_of_notMem (show r ∉ Pk from fun hp => hb' hp.2)]
            have hz := (partnerNearForce_bounds hχ (Kε := pd.Kε) hb (X k r)).2 (le_of_lt (lt_of_not_ge hb'))
            simp [F, hz]
        · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem (show r ∉ Pk from fun hp => hr hp.1)]
      _ ≤ _ := hi
      _ = C * (etaScale pd.β N ^ 2 / W) := by
        rw [partner_eta_sq hN]
        change (⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (16 * max 1 |C₀| / ((N : ℝ) * ε * W)) = C * (((N : ℝ) * ε)⁻¹ / W)
        dsimp [C]
        field_simp [hn.ne', he.ne', hW.ne']
  change (∑ k ∈ P, ∫ s in a..t, (Q k).indicator (F k) s) ≤ C * (D * etaScale pd.β N ^ 2 / W)
  calc
    _ ≤ ∑ _k ∈ P, C * (etaScale pd.β N ^ 2 / W) := Finset.sum_le_sum hpair
    _ = (P.card : ℝ) * (C * (etaScale pd.β N ^ 2 / W)) := by simp
    _ ≤ D * (C * (etaScale pd.β N ^ 2 / W)) :=
      mul_le_mul_of_nonneg_right hD (by positivity)
    _ = _ := by ring

end CoulombCutoff
