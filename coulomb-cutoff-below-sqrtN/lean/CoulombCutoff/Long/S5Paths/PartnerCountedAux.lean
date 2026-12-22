module

public import CoulombCutoff.Long.S5Paths.ThirdParticle
public import CoulombCutoff.Long.S5Paths.PartnerSpeedAux
public import CoulombCutoff.Long.S5Paths.SecondTransferAux
public import CoulombCutoff.Long.S5Paths.PartnerPairAux
public import CoulombCutoff.Long.S5Paths.PartnerMaskAux

@[expose] public section

namespace CoulombCutoff

open Classical

/-- Each counted contact before the end of a stopped prefix belongs to a dyadic test
and to that test's counted set. The shell's upper radius also bounds its regularized
inverse-square force up to a constant. -/
theorem partnerGrid_active_cover {N : ℕ} (hN : 2 ≤ N) (pd : PathData N) (Z₀ : Config N)
    (j k : Fin N) (KK : Finset (Fin N)) (hk : k ∈ KK.erase j)
    {a U H ξ hi s r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) s) (hshi : s ≤ hi)
    (hstop : pd.BeforeIndivStop Z₀ a ξ j s)
    (hV : (N : ℝ)⁻¹ ≤ (rangeOf pd.β).Vcut N H U)
    (hεN : (N : ℝ)⁻¹ ≤ cutoffScale pd.β N) (hεb : cutoffScale pd.β N ≤ (rangeOf pd.β).bsc N)
    (hb : (rangeOf pd.β).bsc N ≤ 1)
    (hx : ‖(pd.Φ (a + r) Z₀ j).1 - (pd.Φ (a + r) Z₀ k).1‖ ≤ (rangeOf pd.β).bsc N)
    (hv : (rangeOf pd.β).Vcut N H U ≤ ‖(pd.Φ (a + r) Z₀ j).2 - (pd.Φ (a + r) Z₀ k).2‖)
    (hv' : ‖(pd.Φ (a + r) Z₀ j).2 - (pd.Φ (a + r) Z₀ k).2‖ ≤ (N : ℝ) ^ 2) :
    ∃ m p : ℕ, m ≤ partnerGrid N ∧ p ≤ partnerGrid N ∧
      k ∈ (KK.erase j).filter (fun k' => pd.MeetsBeforeStop Z₀ a ξ j k' 0 hi
        (lGrid pd.β N p) (lScale N ^ (-wGrid pd.β N H U m))) ∧
      ‖(pd.Φ (a + r) Z₀ j).1 - (pd.Φ (a + r) Z₀ k).1‖ ≤ lGrid pd.β N p ∧
      lGrid pd.β N p ≤
        2 * (cutoffScale pd.β N + ‖(pd.Φ (a + r) Z₀ j).1 - (pd.Φ (a + r) Z₀ k).1‖) ∧
      ‖(pd.Φ (a + r) Z₀ j).2 - (pd.Φ (a + r) Z₀ k).2‖ ∈
        Set.Icc (lScale N ^ (-wGrid pd.β N H U m)) (2 * lScale N ^ (-wGrid pd.β N H U m)) := by
  let V := (rangeOf pd.β).Vcut N H U
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hV0 : 0 < V := (inv_pos.mpr hN0).trans_le hV
  let x := ‖(pd.Φ (a + r) Z₀ j).1 - (pd.Φ (a + r) Z₀ k).1‖
  let w := ‖(pd.Φ (a + r) Z₀ j).2 - (pd.Φ (a + r) Z₀ k).2‖
  obtain ⟨m, hm, hmL, hmU⟩ := partnerGrid_speed hN hV hv hv'
  obtain ⟨p, hp, hpL, hp0, hpInv⟩ :=
    partnerGrid_shell hN hεN hεb (show 0 ≤ x from norm_nonneg _) hx hb
  have hε : 0 < cutoffScale pd.β N := (inv_pos.mpr hN0).trans_le hεN
  have hpU : lGrid pd.β N p ≤ 2 * (cutoffScale pd.β N + x) := by
    have hxε : 0 < cutoffScale pd.β N + x := add_pos_of_pos_of_nonneg hε (norm_nonneg _)
    change (cutoffScale pd.β N + x) ^ (-(2 : ℝ)) ≤ 4 / (lGrid pd.β N p) ^ 2 at hpInv
    have hpPos : 0 < lGrid pd.β N p := hp0
    rw [Real.rpow_neg hxε.le, Real.rpow_two, inv_eq_one_div, div_le_div_iff₀ (by positivity)
      (by positivity)] at hpInv
    nlinarith [sq_nonneg (lGrid pd.β N p - 2 * (cutoffScale pd.β N + x))]
  have hL := one_lt_lScale hN
  have hWg : lScale N ^ (-wGrid pd.β N H U m) = V * 2 ^ m := by
    unfold wGrid
    rw [neg_neg, Real.rpow_logb (by linarith) hL.ne' (by positivity)]
  have hwg : w ∈ Set.Icc (lScale N ^ (-wGrid pd.β N H U m))
      (2 * lScale N ^ (-wGrid pd.β N H U m)) := by
    rw [hWg]
    exact ⟨hmL, hmU⟩
  have hstop' : pd.BeforeIndivStop Z₀ a ξ j r := by
    intro q hq
    exact hstop q ⟨hq.1, hq.2.trans_le hr.2⟩
  refine ⟨m, p, hm, hp, Finset.mem_filter.mpr ⟨hk, ?_⟩, hpL, hpU, hwg⟩
  exact ⟨r, ⟨hr.1, hr.2.trans hshi⟩, hstop', hpL, hwg⟩

open MeasureTheory in
/-- Counted third-particle impulse in one actual test. The potential shell and the speed
bin are imposed by the same predicate that witnesses membership in the counted set. -/
theorem partner_counted_bin_le {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hsol : IsClassicalVPSolution ω f)
    (hω : ω = 1 ∨ ω = -1) (hφ : IsVlasovCharacteristic ω f pd.φ)
    (hΦ : IsParticleFlow pd.Kε pd.Φ) (hχ : IsCutoffProfile pd.χ)
    {Λ Lip B Cs ts a s hi b l W ε C₀ ξ gain : ℝ}
    (hΛ : 0 ≤ Λ) (hL : 0 ≤ Lip) (hCs : 0 ≤ Cs)
    (hLip : ∀ r ∈ Set.Icc (-1 : ℝ) (pd.T + 1), ∀ u ∈ Set.Icc (-1 : ℝ) (pd.T + 1),
      ∀ z z' : Phase, ‖pd.φ r u z - pd.φ r u z'‖ ≤ Lip * ‖z - z'‖)
    (hfield : ∀ r ∈ Set.Icc (0 : ℝ) pd.T, ∀ x y : Pos,
      ‖selfField ω f r x - selfField ω f r y‖ ≤ Λ * ‖x - y‖)
    (hstop : pd.BeforeStop B Cs ts Z₀) (hwin : Set.Icc a (a + s) ⊆ Set.Icc (0 : ℝ) ts)
    (hts : ts ≤ pd.T) (hs : 0 ≤ s) (hshi : s ≤ hi) (hK : IsCutoffKernel ω ε C₀ pd.Kε)
    (hε : 0 < ε) (hb : 0 < b) (hW : 0 < W) (hl : 0 < l) (hlb : l ≤ b) (hN : 0 < N)
    (hWLarge : 16 * (Cs + 1) * etaScale pd.β N ≤ W) (hbη : b ≤ etaScale pd.β N)
    (j : Fin N) (KK : Finset (Fin N)) (hind : pd.BeforeIndivStop Z₀ a ξ j s)
    (hcard : (indivEncounterCount pd Z₀ a ξ j KK hi l W : ℝ) ≤
      gain * ((N : ℝ) * l * W) * ξ)
    (P : Fin N → Set ℝ)
    (hP : ∀ k r, r ∈ P k →
      ‖(pd.Φ r Z₀ j).1 - (pd.Φ r Z₀ k).1‖ ≤ l ∧
      l ≤ 2 * (ε + ‖(pd.Φ r Z₀ j).1 - (pd.Φ r Z₀ k).1‖) ∧
      ‖(pd.Φ r Z₀ j).2 - (pd.Φ r Z₀ k).2‖ ∈ Set.Icc W (2 * W))
    (hInt : ∀ k ∈ KK.erase j, IntervalIntegrable ((P k).indicator (fun r =>
      (N : ℝ)⁻¹ * ‖pd.Kε ((pd.Φ r Z₀ j).1 - (pd.Φ r Z₀ k).1) -
        farKernelLong pd.χ pd.Kε b ((pd.Φ r Z₀ j).1 - (pd.Φ r Z₀ k).1)‖))
        volume a (a + s)) :
    (∑ k ∈ KK.erase j, ∫ r in a..(a + s), (P k).indicator (fun r =>
      (N : ℝ)⁻¹ * ‖pd.Kε ((pd.Φ r Z₀ j).1 - (pd.Φ r Z₀ k).1) -
        farKernelLong pd.χ pd.Kε b ((pd.Φ r Z₀ j).1 - (pd.Φ r Z₀ k).1)‖) r) ≤
    ((⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (256 * max 1 |C₀|)) * gain * ξ := by
  let S := (KK.erase j).filter (fun k => pd.MeetsBeforeStop Z₀ a ξ j k 0 hi l W)
  let F (k : Fin N) (r : ℝ) :=
    (N : ℝ)⁻¹ * ‖pd.Kε ((pd.Φ r Z₀ j).1 - (pd.Φ r Z₀ k).1) -
      farKernelLong pd.χ pd.Kε b ((pd.Φ r Z₀ j).1 - (pd.Φ r Z₀ k).1)‖
  let J (k : Fin N) := ∫ r in a..(a + s), (P k).indicator (F k) r
  let C := (⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (256 * max 1 |C₀|)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ha : a ≤ a + s := by linarith
  have hsubset : S ⊆ KK.erase j := Finset.filter_subset _ _
  have hmem (k : Fin N) (hk : k ∈ KK.erase j) (r : ℝ) (hr : r ∈ Set.Icc a (a + s))
      (hrP : r ∈ P k) : k ∈ S := by
    have hr' : r - a ∈ Set.Icc (0 : ℝ) s := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hpre : pd.BeforeIndivStop Z₀ a ξ j (r - a) := by
      intro q hq
      exact hind q ⟨hq.1, hq.2.trans_le hr'.2⟩
    refine Finset.mem_filter.mpr ⟨hk, ⟨r - a, ⟨hr'.1, hr'.2.trans hshi⟩, hpre, ?_, ?_⟩⟩
    · simpa only [add_sub_cancel] using (hP k r hrP).1
    · simpa only [add_sub_cancel] using (hP k r hrP).2.2
  have hzero (k : Fin N) (hk : k ∈ KK.erase j) (hks : k ∉ S) : J k = 0 := by
    calc
      _ = ∫ _r in a..(a + s), (0 : ℝ) := by
        refine intervalIntegral.integral_congr ?_
        rw [Set.uIcc_of_le ha]
        intro r hr
        exact Set.indicator_of_notMem (fun hrP => hks (hmem k hk r hr hrP)) _
      _ = 0 := by simp
  have hden : 0 < (N : ℝ) * l * W :=
    mul_pos (mul_pos (by exact_mod_cast hN) hl) hW
  have hJ (k : Fin N) (hk : k ∈ S) : J k ≤ C / ((N : ℝ) * l * W) := by
    have hbnd := partnerPair_shell_le pd Z₀ hsol hω hφ hΦ hχ hΛ hL hCs hLip hfield
      hstop hwin hts ha hK hε hb hW hl hlb hN hWLarge hbη j k (P k)
      (fun r hr hrP => ⟨(hP k r hrP).1, (hP k r hrP).2.1, (hP k r hrP).2.2.1⟩)
      (hInt k (hsubset hk))
    simpa only [C, mul_div_assoc] using hbnd
  change (∑ k ∈ KK.erase j, J k) ≤ C * gain * ξ
  rw [← Finset.sum_subset hsubset hzero]
  exact partner_count_times_impulse S hden hC hcard J hJ

/-- The mask for a radius and speed bin of the counted contribution. -/
noncomputable def partnerGridTest {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    (j k : Fin N) (U H : ℝ) (mp : ℕ × ℕ) : Set ℝ :=
  {t |
    ‖(pd.Φ t Z₀ j).1 - (pd.Φ t Z₀ k).1‖ ≤ lGrid pd.β N mp.2 ∧
    lGrid pd.β N mp.2 ≤ 2 * (cutoffScale pd.β N + ‖(pd.Φ t Z₀ j).1 - (pd.Φ t Z₀ k).1‖) ∧
    ‖(pd.Φ t Z₀ j).2 - (pd.Φ t Z₀ k).2‖ ∈
      Set.Icc (lScale N ^ (-wGrid pd.β N H U mp.1)) (2 * lScale N ^ (-wGrid pd.β N H U mp.1))}

open MeasureTheory in
/-- The grid covers the whole intermediate-speed impulse of the counted labels. The
contributions may overlap, so the estimate is by an upper bound on the number of bins. -/
theorem partner_counted_grid_le {N : ℕ} (hN : 2 ≤ N) (pd : PathData N) (Z₀ : Config N)
    (j : Fin N) (KK : Finset (Fin N)) {a U H ξ hi s C : ℝ}
    (hs : 0 ≤ s) (hshi : s ≤ hi) (hstop : pd.BeforeIndivStop Z₀ a ξ j s)
    (hV : (N : ℝ)⁻¹ ≤ (rangeOf pd.β).Vcut N H U)
    (hεN : (N : ℝ)⁻¹ ≤ cutoffScale pd.β N)
    (hεb : cutoffScale pd.β N ≤ (rangeOf pd.β).bsc N) (hb : (rangeOf pd.β).bsc N ≤ 1)
    (F : Fin N → ℝ → ℝ)
    (hnonneg : ∀ k ∈ KK.erase j, ∀ t ∈ Set.Icc a (a + s), 0 ≤ F k t)
    (hpos : ∀ k ∈ KK.erase j, ∀ t ∈ Set.Icc a (a + s), 0 < F k t →
      ‖(pd.Φ t Z₀ j).1 - (pd.Φ t Z₀ k).1‖ ≤ (rangeOf pd.β).bsc N ∧
      (rangeOf pd.β).Vcut N H U ≤ ‖(pd.Φ t Z₀ j).2 - (pd.Φ t Z₀ k).2‖ ∧
      ‖(pd.Φ t Z₀ j).2 - (pd.Φ t Z₀ k).2‖ ≤ (N : ℝ) ^ 2)
    (hInt : ∀ k ∈ KK.erase j, IntervalIntegrable (F k) volume a (a + s))
    (hMask : ∀ k ∈ KK.erase j, ∀ mp : ℕ × ℕ,
      IntervalIntegrable ((partnerGridTest pd Z₀ j k U H mp).indicator (F k)) volume a (a + s))
    (hbin : ∀ m p : ℕ, m ≤ partnerGrid N → p ≤ partnerGrid N →
      (∑ k ∈ KK.erase j, ∫ t in a..(a + s),
        (partnerGridTest pd Z₀ j k U H (m, p)).indicator (F k) t) ≤ C) :
    (∑ k ∈ KK.erase j, ∫ t in a..(a + s), F k t) ≤ (partnerGrid N + 1 : ℝ) ^ 2 * C := by
  let G := (Finset.range (partnerGrid N + 1)).product (Finset.range (partnerGrid N + 1))
  have hcov (k : Fin N) (hk : k ∈ KK.erase j) (t : ℝ) (ht : t ∈ Set.Icc a (a + s))
      (hFk : 0 < F k t) : ∃ mp ∈ G, t ∈ partnerGridTest pd Z₀ j k U H mp := by
    obtain ⟨hx, hv, hv'⟩ := hpos k hk t ht hFk
    let r := t - a
    have hr : r ∈ Set.Icc (0 : ℝ) s := ⟨by dsimp [r]; linarith [ht.1], by dsimp [r]; linarith [ht.2]⟩
    have ht' : a + r = t := by dsimp [r]; ring
    obtain ⟨m, p, hm, hp, _, hxl, hxl', hw⟩ :=
      partnerGrid_active_cover hN pd Z₀ j k KK hk hr hshi hstop hV hεN hεb hb
        (by rwa [ht']) (by rwa [ht']) (by rwa [ht'])
    refine ⟨(m, p), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, ?_⟩
    rw [ht'] at hxl hxl' hw
    exact ⟨hxl, hxl', hw⟩
  have hb' (mp : ℕ × ℕ) (hmp : mp ∈ G) :
      (∑ k ∈ KK.erase j, ∫ t in a..(a + s),
        (partnerGridTest pd Z₀ j k U H mp).indicator (F k) t) ≤ C := by
    obtain ⟨hm, hp⟩ := Finset.mem_product.mp hmp
    exact hbin mp.1 mp.2 (by have := Finset.mem_range.mp hm; omega)
      (by have := Finset.mem_range.mp hp; omega)
  simpa [G, pow_two] using
    partner_mask_cover_sum (KK.erase j) G (le_add_of_nonneg_right hs) F
      (fun mp k => partnerGridTest pd Z₀ j k U H mp) hnonneg hcov hInt
      (fun k hk mp _ => hMask k hk mp) hb'

end CoulombCutoff
