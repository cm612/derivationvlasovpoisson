module

public import CoulombCutoff.Long.S5Paths.PartnerMaskAux

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- A closed window mask in the global time integral restricts it exactly to that window. -/
theorem farImpulse_integral_window {a t ts : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ ts)
    (F : ℝ → ℝ) :
    (∫ r in (0 : ℝ)..ts, (Set.Icc a t).indicator F r) = ∫ r in a..t, F r := by
  rw [intervalIntegral.integral_of_le (ha.trans (hat.trans ht)), intervalIntegral.integral_of_le hat,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc ha ht)]

/-- Pathcount on one time window and one radius/speed test, multiplied by the per-label
shell impulse, cancels the scale factors N*l*W. -/
theorem farImpulse_counted_window_shell {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hsol : IsClassicalVPSolution ω f)
    (hω : ω = 1 ∨ ω = -1) (hφ : IsVlasovCharacteristic ω f pd.φ)
    (hΦ : IsParticleFlow pd.Kε pd.Φ) (hχ : IsCutoffProfile pd.χ)
    {Λ Lip B Cs ts a t b l W ε C₀ gain : ℝ} (hΛ : 0 ≤ Λ) (hL : 0 ≤ Lip) (hCs : 0 ≤ Cs)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (pd.T + 1), ∀ u ∈ Set.Icc (-1 : ℝ) (pd.T + 1),
      ∀ z z' : Phase, ‖pd.φ s u z - pd.φ s u z'‖ ≤ Lip * ‖z - z'‖)
    (hfield : ∀ s ∈ Set.Icc (0 : ℝ) pd.T, ∀ x y : Pos,
      ‖selfField ω f s x - selfField ω f s y‖ ≤ Λ * ‖x - y‖)
    (hstop : pd.BeforeStop B Cs ts Z₀) (hwin : Set.Icc a t ⊆ Set.Icc (0 : ℝ) ts)
    (hts : ts ≤ pd.T) (hat : a ≤ t) (hK : IsCutoffKernel ω ε C₀ pd.Kε)
    (hε : 0 < ε) (hb : 0 < b) (hW : 0 < W) (hl : 0 < l) (hlb : l ≤ b) (hN : 0 < N)
    (hWLarge : 16 * (Cs + 1) * etaScale pd.β N ≤ W) (hbη : b ≤ etaScale pd.β N)
    (i : Fin N) (hcard : (encounterCountLong pd.Φ Z₀ i a t l W : ℝ) ≤ gain * ((N : ℝ) * l * W)) :
    let X (k : Fin N) (r : ℝ) := (pd.Φ r Z₀ i).1 - (pd.Φ r Z₀ k).1
    let V (k : Fin N) (r : ℝ) := ‖(pd.Φ r Z₀ i).2 - (pd.Φ r Z₀ k).2‖
    let P (k : Fin N) : Set ℝ :=
      {r | ‖X k r‖ ≤ l ∧ l ≤ 2 * (ε + ‖X k r‖) ∧ V k r ∈ Set.Icc W (2 * W)}
    let F (k : Fin N) (r : ℝ) := (N : ℝ)⁻¹ *
      ‖pd.Kε (X k r) - farKernelLong pd.χ pd.Kε b (X k r)‖
    (∑ k ∈ Finset.univ.erase i, ∫ r in a..t, (P k).indicator (F k) r) ≤
      ((⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (256 * max 1 |C₀|)) * gain := by
  classical
  dsimp only
  let X (k : Fin N) (r : ℝ) := (pd.Φ r Z₀ i).1 - (pd.Φ r Z₀ k).1
  let V (k : Fin N) (r : ℝ) := ‖(pd.Φ r Z₀ i).2 - (pd.Φ r Z₀ k).2‖
  let P (k : Fin N) : Set ℝ :=
    {r | ‖X k r‖ ≤ l ∧ l ≤ 2 * (ε + ‖X k r‖) ∧ V k r ∈ Set.Icc W (2 * W)}
  let F (k : Fin N) (r : ℝ) := (N : ℝ)⁻¹ * ‖pd.Kε (X k r) - farKernelLong pd.χ pd.Kε b (X k r)‖
  let J (k : Fin N) := ∫ r in a..t, (P k).indicator (F k) r
  let A := (Finset.univ.erase i).filter (fun k => ∃ r ∈ Set.Icc a t,
    ‖X k r‖ ≤ l ∧ V k r ∈ Set.Icc W (2 * W))
  let C := (⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (256 * max 1 |C₀|)
  let D := (N : ℝ) * l * W
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsum : (∑ k ∈ A, J k) = ∑ k ∈ Finset.univ.erase i, J k := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro k hk hkn
    have hz (r : ℝ) (hr : r ∈ Set.Icc a t) : r ∉ P k := fun hp =>
      hkn (Finset.mem_filter.mpr ⟨hk, r, hr, hp.1, hp.2.2⟩)
    calc
      _ = ∫ r in a..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hat]
        intro r hr
        exact Set.indicator_of_notMem (hz r hr) _
      _ = _ := by simp
  change (∑ k ∈ Finset.univ.erase i, J k) ≤ C * gain
  rw [← hsum]
  have hk (k : Fin N) (_hk : k ∈ A) : J k ≤ C / D := by
    have hc (j : Fin N) : Continuous (fun r => pd.Φ r Z₀ j) :=
      continuous_iff_continuousAt.2 (fun r => (hasDerivAt_pi.mp (hΦ.deriv Z₀ r) j).continuousAt)
    have hx : Continuous (X k) := (continuous_fst.comp (hc i)).sub (continuous_fst.comp (hc k))
    have hv : Continuous (V k) :=
      ((continuous_snd.comp (hc i)).sub (continuous_snd.comp (hc k))).norm
    have hf : Continuous (F k) := by
      have hcK := hK.continuous.comp hx
      have hcχ := hχ.contDiff.continuous.comp
        (((continuous_const.mul hx.norm).div_const b) : Continuous (fun r => 2 * ‖X k r‖ / b))
      unfold F farKernelLong
      exact continuous_const.mul (hcK.sub (hcK.sub (hcχ.smul hcK))).norm
    have hm : MeasurableSet (P k) := by
      exact (measurableSet_le hx.norm.measurable measurable_const).inter
        ((measurableSet_le measurable_const
          (measurable_const.mul (measurable_const.add hx.norm.measurable))).inter
          (hv.measurable measurableSet_Icc))
    have h := partnerPair_shell_le pd Z₀ hsol hω hφ hΦ hχ hΛ hL hCs hLip hfield
      hstop hwin hts hat hK hε hb hW hl hlb hN hWLarge hbη i k (P k)
      (fun r _ hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩) (partner_intervalIntegrable_indicator hf hm a t)
    exact h.trans_eq (by dsimp [C, D]; ring)
  have hA : encounterCountLong pd.Φ Z₀ i a t l W = A.card := by
    unfold encounterCountLong A
    congr 1
  have hc : (A.card : ℝ) ≤ gain * D * 1 := by simpa only [mul_one, hA, D] using hcard
  simpa only [mul_one] using partner_count_times_impulse A hD hC hc J hk

/-- The window-grid, mid-speed, and fast impulse costs leave the required power margin. -/
theorem farImpulse_budget_eventually (Cgrid Cmid Clog Cfast : ℝ)
    (hClog : 0 ≤ Clog) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      Cgrid * (partnerGrid N + 1 : ℝ)^2 * lScale N ^ (-deltaPath) +
        Cmid * lScale N ^ (-(0.015 : ℝ)) +
        Clog * lScale N ^ (-deltaPath) * Real.log N +
        Cfast * lScale N ^ (-(1 : ℝ)) ≤ lScale N ^ (-(deltaPath / 8)) := by
  let r := deltaPath / 8
  let q := (deltaPath - r) / 42
  obtain ⟨N₁, h₁⟩ := partnerGrid_eventually_le (e := q) (by norm_num [q, r, deltaPath]) (3 * (Cgrid + Clog))
  obtain ⟨N₂, h₂⟩ := lScale_rpow_eventually (e := (0.015 : ℝ) - r)
    (by norm_num [r, deltaPath]) (3 * Cmid)
  obtain ⟨N₃, h₃⟩ := lScale_rpow_eventually (e := 1 - r)
    (by norm_num [r, deltaPath]) (3 * Cfast)
  refine ⟨max 2 (max N₁ (max N₂ N₃)), fun N hN => ?_⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < lScale N := by linarith [one_lt_lScale (show 2 ≤ N by omega)]
  let G := (partnerGrid N + 1 : ℝ)
  have hG : 1 ≤ G := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hlog : Real.log N ≤ G^2 := by
    have hh := Nat.le_ceil (Real.logb 2 N)
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hh
    have hlog₂ : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hce := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) ⌈Real.logb 2 N⌉₊) hlog₂
    have hle : (⌈Real.logb 2 N⌉₊ : ℝ) ≤ G := by
      dsimp [G, partnerGrid]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) ⌈Real.logb 2 N⌉₊]
    exact (hh.trans (hce.trans hle)).trans (by simpa [pow_two] using le_mul_of_one_le_right (by linarith : 0 ≤ G) hG)
  have hNq : (N : ℝ)^q = lScale N ^ (deltaPath - r) := by
    unfold q lScale
    rw [← Real.rpow_mul hn.le]
    congr 1 <;> ring
  have hg : 3 * ((Cgrid + Clog) * G^2) ≤ lScale N ^ (deltaPath - r) := by
    rw [← hNq, ← mul_assoc]
    exact h₁ N (by omega)
  have hab (C j : ℝ) (hc : 3 * C ≤ lScale N ^ (j - r)) :
      C * lScale N ^ (-j) ≤ lScale N ^ (-r) / 3 := by
    calc
      _ ≤ (lScale N ^ (j - r) / 3) * lScale N ^ (-j) :=
        mul_le_mul_of_nonneg_right (by linarith only [hc]) (Real.rpow_nonneg hl.le _)
      _ = (lScale N ^ (j - r) * lScale N ^ (-j)) / 3 := by ring
      _ = _ := by rw [← Real.rpow_add hl, show j - r + -j = -r by ring]
  have hlog' := mul_le_mul_of_nonneg_left hlog
    (mul_nonneg hClog (Real.rpow_nonneg hl.le (-deltaPath)))
  have hcombine : Cgrid * G^2 * lScale N ^ (-deltaPath) +
      Clog * lScale N ^ (-deltaPath) * Real.log N ≤ (Cgrid + Clog) * G^2 * lScale N ^ (-deltaPath) := by
    linarith only [hlog']
  change Cgrid * G^2 * lScale N ^ (-deltaPath) + Cmid * lScale N ^ (-(0.015 : ℝ)) +
    Clog * lScale N ^ (-deltaPath) * Real.log N + Cfast * lScale N ^ (-(1 : ℝ)) ≤ lScale N ^ (-r)
  linarith only [hcombine, hab ((Cgrid + Clog) * G^2) deltaPath hg,
    hab Cmid 0.015 (h₂ N (by omega)), hab Cfast 1 (h₃ N (by omega))]

end CoulombCutoff
