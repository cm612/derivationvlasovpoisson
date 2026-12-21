module

public import CoulombCutoff.Long.S5Paths.PartnerTailAux
public import CoulombCutoff.Long.S5Paths.FarImpulseDyadicAux
public import CoulombCutoff.Long.S5Paths.FarImpulseGeomAux

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- A nonnegative sum is at most the sum over an overlapping cover of its positive labels. -/
theorem farImpulse_label_cover {ι α : Type*} (A : Finset ι) (G : Finset α)
    (I : α → Finset ι) (J : ι → ℝ)
    (hsub : ∀ q ∈ G, I q ⊆ A) (hn : ∀ k ∈ A, 0 ≤ J k)
    (hc : ∀ k ∈ A, 0 < J k → ∃ q ∈ G, k ∈ I q) :
    (∑ k ∈ A, J k) ≤ ∑ q ∈ G, ∑ k ∈ I q, J k := by
  classical
  let F (q : α) (k : ι) := if k ∈ I q then J k else 0
  have hpt (k : ι) (hk : k ∈ A) : J k ≤ ∑ q ∈ G, F q k := by
    have hF (q : α) (_ : q ∈ G) : 0 ≤ F q k := by
      by_cases h : k ∈ I q <;> simp [F, h, hn k hk]
    by_cases h : 0 < J k
    · obtain ⟨q, hq, hkq⟩ := hc k hk h
      simpa only [F, ite_eq_left hkq] using Finset.single_le_sum hF hq
    · exact (le_of_not_gt h).trans (Finset.sum_nonneg hF)
  calc
    _ ≤ ∑ k ∈ A, ∑ q ∈ G, F q k := Finset.sum_le_sum hpt
    _ = ∑ q ∈ G, ∑ k ∈ A, F q k := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hq
      have hsum : (∑ k ∈ I q, F q k) = ∑ k ∈ A, F q k :=
        Finset.sum_subset (hsub q hq) (fun k _ hk => by simp [F, hk])
      rw [← hsum]
      exact Finset.sum_congr rfl fun k hk => by simp [F, hk]

/-- The whole sub-regular-speed impulse, using the initial distance bins rather than
assuming a lower speed cutoff in the actual force integral. -/
theorem farImpulse_mid_actual {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hsol : IsClassicalVPSolution ω f)
    (hω : ω = 1 ∨ ω = -1) (hφ : IsVlasovCharacteristic ω f pd.φ)
    (hΦ : IsParticleFlow pd.Kε pd.Φ) (hχ : IsCutoffProfile pd.χ)
    {Λ Lip B Cs ts C₀ Cm CD : ℝ} (hΛ : 0 ≤ Λ) (hL : 1 ≤ Lip) (hCs : 0 ≤ Cs)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (pd.T + 1), ∀ u ∈ Set.Icc (-1 : ℝ) (pd.T + 1),
      ∀ z z' : Phase, ‖pd.φ s u z - pd.φ s u z'‖ ≤ Lip * ‖z - z'‖)
    (hfield : ∀ s ∈ Set.Icc (0 : ℝ) pd.T, ∀ x y : Pos,
      ‖selfField ω f s x - selfField ω f s y‖ ≤ Λ * ‖x - y‖)
    (hstop : pd.BeforeStop B Cs ts Z₀) (hts : ts ∈ Set.Icc (0 : ℝ) pd.T)
    (hK : IsCutoffKernel ω (cutoffScale pd.β N) C₀ pd.Kε)
    (hβ : pd.β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hN2 : 2 ≤ N)
    (hb : 0 < (rangeOf pd.β).bsc N) (hbη : (rangeOf pd.β).bsc N ≤ etaScale pd.β N)
    (hCm : 4 * Lip ≤ Cm) (hCm' : 1 + 2 * Cs ≤ Cm)
    (hlarge : 64 * Lip * (Cs + 1) ≤ lScale N ^ deltaPath)
    (hmin : lScale N ^ deltaPath * etaScale pd.β N ≤ Cm * lScale N ^ (-(rangeOf pd.β).eSlow))
    (i : Fin N) (S : Finset (Fin N))
    (hS : ∀ k ∈ S, k ≠ i ∧
      4 * Lip * (2 * (Cs * etaScale pd.β N) + (rangeOf pd.β).bsc N) ≤ phaseDist (Z₀ i) (Z₀ k) ∧
      lScale N ^ deltaPath * etaScale pd.β N ≤ phaseDist (Z₀ i) (Z₀ k))
    (hmid : ∀ m : ℕ, let w := lScale N ^ deltaPath * etaScale pd.β N * 2 ^ m
      w ≤ Cm * lScale N ^ (-(rangeOf pd.β).eSlow) →
      (Set.ncard {k : Fin N | k ≠ i ∧ phaseDist (Z₀ i) (Z₀ k) ∈ Set.Icc w (2*w) ∧
          ∃ s ∈ Set.Icc (0 : ℝ) pd.T,
            ‖refPos pd.φ 0 s (Z₀ i) - refPos pd.φ 0 s (Z₀ k)‖ ≤ Cm * etaScale pd.β N} : ℝ) ≤
        CD * ((N : ℝ) * etaScale pd.β N ^ 2 * w ^ 4 + Real.log N)) :
    let b := (rangeOf pd.β).bsc N
    let V := lScale N ^ (-(rangeOf pd.β).eSlow)
    let X (k : Fin N) (r : ℝ) := (pd.Φ r Z₀ i).1 - (pd.Φ r Z₀ k).1
    let v (k : Fin N) (r : ℝ) := ‖(pd.Φ r Z₀ i).2 - (pd.Φ r Z₀ k).2‖
    let C := (⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (16 * max 1 |C₀|) * (4 * Lip) * max CD 0
    (∑ k ∈ S, ∫ r in (0 : ℝ)..ts, ({r | v k r < V} : Set ℝ).indicator
      (fun r => (N : ℝ)⁻¹ * ‖pd.Kε (X k r) - farKernelLong pd.χ pd.Kε b (X k r)‖) r) ≤
      C * (2 * etaScale pd.β N * (Cm^3 * lScale N ^ (-(0.015 : ℝ)) +
        lScale N ^ (-deltaPath) * Real.log N)) := by
  classical
  dsimp only
  let b := (rangeOf pd.β).bsc N
  let V := lScale N ^ (-(rangeOf pd.β).eSlow)
  let η := etaScale pd.β N
  let a := lScale N ^ deltaPath * η
  let d (k : Fin N) := phaseDist (Z₀ i) (Z₀ k)
  let X (k : Fin N) (r : ℝ) := (pd.Φ r Z₀ i).1 - (pd.Φ r Z₀ k).1
  let v (k : Fin N) (r : ℝ) := ‖(pd.Φ r Z₀ i).2 - (pd.Φ r Z₀ k).2‖
  let F (k : Fin N) (r : ℝ) := (N : ℝ)⁻¹ * ‖pd.Kε (X k r) - farKernelLong pd.χ pd.Kε b (X k r)‖
  let Q (k : Fin N) : Set ℝ := {r | v k r < V}
  let J (k : Fin N) := ∫ r in (0 : ℝ)..ts, (Q k).indicator (F k) r
  let K := (⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (16 * max 1 |C₀|)
  let C := K * (4 * Lip) * max CD 0
  have hLip0 : 0 < Lip := by linarith
  have hC : 0 ≤ C := by dsimp [C, K]; positivity
  have hn : 0 < N := by omega
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hη : 0 < η := by dsimp [η, etaScale, cutoffScale]; positivity
  have ha : 0 < a := mul_pos (Real.rpow_pos_of_pos (by linarith [one_lt_lScale hN2]) _) hη
  obtain ⟨n, htop, hwtop, hgrid⟩ := farImpulse_mid_grid ha hmin
  let w (m : ℕ) := a * (2 : ℝ)^m
  have hw (m : ℕ) : 0 < w m := by dsimp [w]; positivity
  let I (m : ℕ) := S.filter fun k =>
    d k ∈ Set.Icc (w m) (2 * w m) ∧ ∃ r ∈ Set.Icc (0 : ℝ) ts, r ∈ Q k ∧ ‖X k r‖ ≤ b
  have hcomp : ∀ s t r z, pd.φ s t (pd.φ t r z) = pd.φ s r z :=
    IsVlasovCharacteristic.comp hω hsol hφ
  have hgeom (k : Fin N) (hk : k ∈ S) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) ts)
      (hx : ‖X k r‖ ≤ b) :
      d k / (4 * Lip) ≤ v k r ∧ v k r ≤ (1 + 2 * Lip) * d k ∧
        ‖(pd.φ r 0 (Z₀ i)).1 - (pd.φ r 0 (Z₀ k)).1‖ ≤ b + 2 * (Cs * η) :=
    farImpulse_contact_from_marks hL hLip hcomp hφ.self ⟨le_rfl, hts.1.trans hts.2⟩
      ⟨hr.1, hr.2.trans hts.2⟩ (mul_nonneg hCs hη.le) hb.le
      ((hstop r hr).2 i) ((hstop r hr).2 k) hx (hS k hk).2.1
  have hnear : b + 2 * (Cs * η) ≤ Cm * η := by
    have hh := mul_le_mul_of_nonneg_right hCm' hη.le
    linarith only [hh, hbη]
  have hcard (m : ℕ) (hm : m < n) :
      ((I m).card : ℝ) ≤ max CD 0 * ((N : ℝ) * η^2 * (w m)^4 + Real.log N) := by
    let A : Set (Fin N) := {k | k ≠ i ∧ d k ∈ Set.Icc (w m) (2 * w m) ∧
      ∃ s ∈ Set.Icc (0 : ℝ) pd.T, ‖refPos pd.φ 0 s (Z₀ i) - refPos pd.φ 0 s (Z₀ k)‖ ≤ Cm * η}
    have hsub : (↑(I m) : Set (Fin N)) ⊆ A := by
      intro k hk
      obtain ⟨hk, hdk, r, hr, _, hxr⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hk)
      refine ⟨(hS k hk).1, hdk, r, ⟨hr.1, hr.2.trans hts.2⟩, ?_⟩
      simpa only [refPos, zero_add] using (hgeom k hk r hr hxr).2.2.trans hnear
    have hh := Set.ncard_le_ncard hsub (Set.toFinite A)
    rw [Set.ncard_coe_finset] at hh
    calc
      _ ≤ (A.ncard : ℝ) := by exact_mod_cast hh
      _ ≤ _ := hmid m (hwtop m hm)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hc (j : Fin N) : Continuous (fun r => pd.Φ r Z₀ j) :=
    continuous_iff_continuousAt.2 (fun r => (hasDerivAt_pi.mp (hΦ.deriv Z₀ r) j).continuousAt)
  have hv (k : Fin N) : Continuous (v k) :=
    ((continuous_snd.comp (hc i)).sub (continuous_snd.comp (hc k))).norm
  have hQ (k : Fin N) : MeasurableSet (Q k) := measurableSet_lt (hv k).measurable measurable_const
  have hcover (k : Fin N) (hk : k ∈ S) (hp : 0 < J k) : ∃ m ∈ Finset.range n, k ∈ I m := by
    have he : ∃ r ∈ Set.Icc (0 : ℝ) ts, r ∈ Q k ∧ ‖X k r‖ ≤ b := by
      by_contra hn
      have hz : J k = 0 := by
        calc
          _ = ∫ r in (0 : ℝ)..ts, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            rw [Set.uIcc_of_le hts.1]
            intro r hr
            by_cases hq : r ∈ Q k
            · have hnot : ¬ ‖X k r‖ ≤ b := fun h => hn ⟨r, hr, hq, h⟩
              have hh := (partnerNearForce_bounds hχ (Kε := pd.Kε) hb (X k r)).2
                (le_of_lt (lt_of_not_ge hnot))
              change pd.Kε (X k r) - farKernelLong pd.χ pd.Kε b (X k r) = 0 at hh
              simp [F, Set.indicator_of_mem hq, hh]
            · exact Set.indicator_of_notMem hq _
          _ = _ := by simp
      linarith
    obtain ⟨r, hr, hqr, hxr⟩ := he
    have hv' : v k r < V := hqr
    have hle : d k ≤ Cm * V := by
      have hh := (div_le_iff₀ (by positivity : 0 < 4 * Lip)).1 (hgeom k hk r hr hxr).1
      have hv0 : 0 ≤ v k r := norm_nonneg _
      calc
        _ ≤ v k r * (4 * Lip) := hh
        _ ≤ v k r * Cm := mul_le_mul_of_nonneg_left hCm hv0
        _ ≤ _ := by rw [mul_comm (v k r)]; exact mul_le_mul_of_nonneg_left hv'.le (by linarith)
    obtain ⟨m, hm, hd⟩ := hgrid (d k) ⟨(hS k hk).2.2, hle⟩
    exact ⟨m, Finset.mem_range.mpr hm, Finset.mem_filter.mpr ⟨hk, hd, r, hr, hqr, hxr⟩⟩
  have hpart (m : ℕ) (hm : m ∈ Finset.range n) :
      (∑ k ∈ I m, J k) ≤ C * (η^2 / w m * ((N : ℝ) * η^2 * (w m)^4 + Real.log N)) := by
    let U := w m / (4 * Lip)
    have hU : 0 < U := div_pos (hw m) (by positivity)
    have hUlarge : 16 * (Cs + 1) * η ≤ U := by
      apply (le_div_iff₀ (by positivity : 0 < 4 * Lip)).2
      have hh := mul_le_mul_of_nonneg_right hlarge hη.le
      calc
        _ = (64 * Lip * (Cs + 1)) * η := by ring
        _ ≤ a := hh
        _ ≤ w m := le_mul_of_one_le_right ha.le (one_le_pow₀ (by norm_num))
    have hh := partner_tail_sum_le pd Z₀ hsol hω hφ hΦ hχ (W := U) (b := b) (a := 0) (t := ts)
      hΛ hLip0.le hCs hLip hfield hstop (Set.Subset.rfl) hts.2 hts.1 hK hb hU hn hUlarge hbη
      i (I m) Q (hcard m (Finset.mem_range.mp hm)) (fun k _ => hQ k) (fun k hk r hr _ hxr => by
        obtain ⟨hk, hdk, _⟩ := Finset.mem_filter.mp hk
        exact (div_le_div_of_nonneg_right hdk.1 (by positivity : 0 ≤ 4 * Lip)).trans (hgeom k hk r hr hxr).1)
    exact hh.trans_eq (by dsimp only [U, K, C]; field_simp [hLip0.ne', (hw m).ne'] <;> ring)
  change (∑ k ∈ S, J k) ≤ C * _
  refine (farImpulse_label_cover S (Finset.range n) I J (fun _ _ => Finset.filter_subset _ _)
    (fun k _ => intervalIntegral.integral_nonneg hts.1 (fun _ _ => Set.indicator_nonneg
      (fun _ _ => by dsimp [F]; positivity) _)) hcover).trans ?_
  refine (Finset.sum_le_sum hpart).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (farImpulse_mid_bound_scaled hβ (by linarith) hN2 n htop) hC

end CoulombCutoff
