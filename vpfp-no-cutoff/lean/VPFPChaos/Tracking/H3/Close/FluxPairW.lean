module

public import VPFPChaos.Tracking.H3.Close.FluxW

/-!
# H3 exterior exchangeability: per-label identities

The `k`-th weighted marginal is invariant under permutations of the tail
labels `j ≥ k`.  Hence every tail label has the same `A`-flux integral as the
first tail label `k`, and each scalar tail pairing is integrable.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X3
open VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.Support
open VPFPChaos.Tracking.F3

/-- Almost-everywhere measurability of the `ofReal` H3 weight. -/
lemma trkH3W_weight_ofReal_aemeasurable
    {T C0 m κ ν L0 C₀' t s : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {b M0 : ℝ}
    {E : ℝ → Pos → Pos} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hN : 2 ≤ N) (hL0 : 0 < L0)
    (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {k : ℕ} (hk : k ≤ n) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    (hB : trkH3_Backward ν t E u Gfun)
    (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) t) :
    AEMeasurable (fun ω => ENNReal.ofReal
      (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω))
      (sampleLaw n fIn W) :=
  ENNReal.measurable_ofReal.comp_aemeasurable
    (trkH3_weight_aemeasurable (φ := φ) hφ hT hm hκ hN hL0 hIn hnlow hD hZ hk hB ht hs)

/-- A scalar tail-label `A`-pairing is bounded and measurable under the weighted
marginal, hence integrable. -/
lemma trkH3W_tail_integrable
    {T C0 m κ ν L0 C₀' t s : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {b M0 : ℝ}
    {E : ℝ → Pos → Pos} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hN : 2 ≤ N) (hL0 : 0 < L0)
    (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {k : ℕ} (hk : k ≤ n) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    (hB : trkH3_Backward ν t E u Gfun)
    (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) t)
    (i : Fin k) (j : Fin n)
    {Y : (Fin k → Phase) → Pos} (hYm : Measurable Y)
    (hYb : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖Y z‖ ≤ C) :
    Integrable (fun ω : Config n × Noise n =>
      inner ℝ (trkH3_A φ (trkH3_a N)
        ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1))
        (Y (trkH3_m6_proj n k hk Z s ω)))
      (trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) := by
  classical
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  let μk : Measure (Config n × Noise n) :=
    trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
  obtain ⟨CY, hCY0, hCY⟩ := hYb
  have hχ_ae : ∀ᵐ ω ∂μk, trkH3_chi φ m N b M0 T E (Z ω) s = 1 :=
    trkH3_m6_muW_chi_ae (φ := φ) (m := m) (N := N) (b := b) (M0 := M0)
      (T := T) (E := E) (n := n) (k := k) hk (α := α) (u := u) (Gfun := Gfun)
      (mfun := mfun) (fIn := fIn) (W := W) (Z := Z) (t := t) (s := s)
      (trkH3W_weight_ofReal_aemeasurable (φ := φ) hφ hT hm hκ hN hL0 hIn hnlow hD hZ
        hk hB ht hs)
  have hZs_aem : AEMeasurable (fun ω : Config n × Noise n => Z ω s) P := by
    have hZf : ∀ᵐ ω ∂P, trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) := by
      filter_upwards [hZ] with ω hω
      exact ⟨hω.continuousOn, hω.noCollision, hω.position, hω.velocity⟩
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    exact trkF3_Z_slice_aemeasurable_ref (T := T) (C0 := C0) (m := m) (κ := κ)
      (ν := ν) (L0 := L0) (C₀' := C₀') (N := N) (n := n)
      hT hN hL0 hIn hnlow hD hZf hsT
  have hμk_ac : μk ≪ P := withDensity_absolutelyContinuous P _
  have hZs_aem_k : AEMeasurable (fun ω : Config n × Noise n => Z ω s) μk :=
    hZs_aem.mono_ac hμk_ac
  have hproj_aem : AEMeasurable (trkH3_m6_proj n k hk Z s) μk := by
    refine aemeasurable_pi_iff.mpr fun i' => ?_
    exact (measurable_pi_apply (Fin.castLE hk i')).comp_aemeasurable hZs_aem_k
  have hA_meas : Measurable (fun x : Pos => trkH3_A φ (trkH3_a N) x) :=
    trkH3Close_A_measurable hφ (trkH3_a_pos hN)
  have hterm_meas : AEMeasurable (fun ω : Config n × Noise n =>
      inner ℝ (trkH3_A φ (trkH3_a N)
        ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1))
        (Y (trkH3_m6_proj n k hk Z s ω))) μk := by
    have hzi0 : Measurable (fun z : Config n => (z (Fin.castLE hk i)).1) :=
      (continuous_fst : Continuous fun p : Phase => p.1).measurable.comp (measurable_pi_apply (Fin.castLE hk i))
    have hzj0 : Measurable (fun z : Config n => (z j).1) :=
      (continuous_fst : Continuous fun p : Phase => p.1).measurable.comp (measurable_pi_apply j)
    have hzi : AEMeasurable (fun ω : Config n × Noise n => (Z ω s (Fin.castLE hk i)).1) μk :=
      hzi0.comp_aemeasurable hZs_aem_k
    have hzj : AEMeasurable (fun ω : Config n × Noise n => (Z ω s j).1) μk :=
      hzj0.comp_aemeasurable hZs_aem_k
    have hsub : AEMeasurable (fun ω : Config n × Noise n =>
        (Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) μk := hzi.sub hzj
    have hA : AEMeasurable (fun ω : Config n × Noise n =>
        trkH3_A φ (trkH3_a N)
          ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1)) μk :=
      hA_meas.comp_aemeasurable hsub
    have hY : AEMeasurable (fun ω : Config n × Noise n =>
        Y (trkH3_m6_proj n k hk Z s ω)) μk := hYm.comp_aemeasurable hproj_aem
    exact continuous_inner.measurable.comp_aemeasurable (hA.prodMk hY)
  have hbound : ∀ᵐ ω ∂μk, ‖inner ℝ (trkH3_A φ (trkH3_a N)
        ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1))
        (Y (trkH3_m6_proj n k hk Z s ω))‖ ≤ CY * (N : ℝ) ^ 8 := by
    filter_upwards [hχ_ae] with ω hχ
    have hχT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    have hnb := trkH3Close_not_bad_of_chi (φ := φ) (m := m) (N := N) (b := b)
      (M0 := M0) (T := T) (E := E) (Z := Z ω) hχT hχ
    have hsep : ∀ a b : Fin n, a ≠ b →
        (N : ℝ) ^ (-4 : ℝ) < ‖(Z ω s a).1 - (Z ω s b).1‖ := by
      intro a b hab
      exact lt_of_not_ge (fun hle =>
        hnb (Or.inr (Or.inr (Or.inr ⟨a, b, hab, hle⟩))))
    have hA_bound : ‖trkH3_A φ (trkH3_a N)
        ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1)‖ ≤ (N : ℝ) ^ 8 := by
      by_cases hij : Fin.castLE hk i = j
      · have hzero : (Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1 = 0 := by
          rw [hij, sub_self]
        simpa [hzero] using trkH3W_A_norm_le_all hφ hN (Or.inl hzero)
      · have hgt := hsep j (Fin.castLE hk i) (fun h => hij h.symm)
        rw [norm_sub_rev] at hgt
        exact trkH3W_A_norm_le_all hφ hN (Or.inr hgt.le)
    have hinner : ‖inner ℝ (trkH3_A φ (trkH3_a N)
        ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1))
        (Y (trkH3_m6_proj n k hk Z s ω))‖ ≤
        ‖trkH3_A φ (trkH3_a N) ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1)‖ *
          ‖Y (trkH3_m6_proj n k hk Z s ω)‖ :=
      abs_real_inner_le_norm _ _
    exact (hinner.trans (mul_le_mul hA_bound (hCY _) (norm_nonneg _)
      (pow_nonneg (Nat.cast_nonneg N) 8))).trans_eq (by ring)
  haveI : IsFiniteMeasure μk := by
    have hne := trkH3_m6_μw_univ_ne_top (T := T) (C0 := C0) (m := m) (κ := κ)
      (ν := ν) (L0 := L0) (C₀' := C₀') (N := N) (n := n)
      (φ := φ) (b := b) (M0 := M0) (E := E) (fIn := fIn) (W := W) (γ := γ)
      hT hN hL0 hIn hnlow hD (Z := Z) hk (α := α) (u := u) (Gfun := Gfun)
      (mfun := mfun) (t := t) (s := s) hB ht hs
    exact ⟨lt_top_iff_ne_top.mpr hne⟩
  have hmeas_es : AEStronglyMeasurable (fun ω : Config n × Noise n =>
      inner ℝ (trkH3_A φ (trkH3_a N)
        ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1))
        (Y (trkH3_m6_proj n k hk Z s ω))) μk :=
    hterm_meas.aestronglyMeasurable
  exact Integrable.mono' (integrable_const (CY * (N : ℝ) ^ 8)) hmeas_es
    (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hbound)

/-- Exchangeability of a scalar tail-label `A`-pairing. -/
lemma trkH3W_tail_integral_swap
    {T C0 m κ ν L0 C₀' t s : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} {b M0 : ℝ}
    {E : ℝ → Pos → Pos} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {k : ℕ} (hk : k ≤ n) (hk1 : k + 1 ≤ n) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) t)
    (i : Fin k) (j : Fin n) (hj : k ≤ (j : ℕ))
    (Y : (Fin k → Phase) → Pos) :
    (∫ ω, inner ℝ (trkH3_A φ (trkH3_a N)
        ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1))
        (Y (trkH3_m6_proj n k hk Z s ω))
        ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s)) =
      (∫ ω, inner ℝ (trkH3_A φ (trkH3_a N)
        ((Z ω s (Fin.castLE hk i)).1 - (Z ω s (trkH3W_kIdx hk1)).1))
        (Y (trkH3_m6_proj n k hk Z s ω))
        ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s)) := by
  classical
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  let μk : Measure (Config n × Noise n) :=
    trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
  let kIdx : Fin n := trkH3W_kIdx hk1
  let σ : Equiv.Perm (Fin n) := Equiv.swap kIdx j
  have hfix : ∀ l : Fin n, (l : ℕ) < k → σ l = l := by
    intro l hl
    have hl1 : l ≠ kIdx := by
      intro h
      have hv : (l : ℕ) = k := by simpa [kIdx] using congrArg Fin.val h
      omega
    have hl2 : l ≠ j := by
      intro h
      have hv : (l : ℕ) = (j : ℕ) := congrArg Fin.val h
      omega
    exact Equiv.swap_apply_of_ne_of_ne hl1 hl2
  have hσk : σ kIdx = j := by
    simp [σ]
  let Eperm := trkX3_permSampleEquiv (N := n) σ
  have hmap : Measure.map Eperm μk = μk :=
    trkH3_m6_μw_map_perm (T := T) (C0 := C0) (m := m) (κ := κ) (ν := ν)
      (L0 := L0) (C₀' := C₀') (N := N) (n := n) (φ := φ) (b := b)
      (M0 := M0) (E := E) (fIn := fIn) (W := W) (γ := γ)
      hT hN hL0 hIn hnlow hD hZ hk (α := α) (u := u) (Gfun := Gfun)
      (mfun := mfun) (t := t) (s := s) ht hs σ hfix
  have hpathP := trkH3_path_perm_ae (T := T) (C0 := C0) (m := m) (κ := κ)
    (ν := ν) (L0 := L0) (C₀' := C₀') (N := N) (n := n)
    hT hN hL0 hIn hnlow hD hZ (σ := σ)
  have hpathμ : ∀ᵐ ω ∂μk, ∀ r (hr : r ∈ Icc (0 : ℝ) T),
      Z (trkX3_permSample σ ω) r = trkX3_permConfig σ (Z ω r) := by
    have hμk_ac : μk ≪ P := withDensity_absolutelyContinuous P _
    exact hμk_ac.ae_le hpathP
  let F : Fin n → (Config n × Noise n) → ℝ := fun l ω =>
    inner ℝ (trkH3_A φ (trkH3_a N)
      ((Z ω s (Fin.castLE hk i)).1 - (Z ω s l).1))
      (Y (trkH3_m6_proj n k hk Z s ω))
  have hpt : ∀ᵐ ω ∂μk, F j ω = F kIdx (Eperm ω) := by
    filter_upwards [hpathμ] with ω hω
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    have hZs : Z (Eperm ω) s = trkX3_permConfig σ (Z ω s) := by
      have hp : Eperm ω = trkX3_permSample σ ω := trkX3_permSampleEquiv_apply σ ω
      rw [hp]
      exact hω s hsT
    have hZi : Z (Eperm ω) s (Fin.castLE hk i) = Z ω s (Fin.castLE hk i) := by
      rw [hZs]
      simp only [trkX3_permConfig_apply]
      rw [hfix _ (by simpa using i.isLt)]
    have hZk : Z (Eperm ω) s kIdx = Z ω s j := by
      rw [hZs]
      simp only [trkX3_permConfig_apply, hσk]
    have hproj : trkH3_m6_proj n k hk Z s (Eperm ω) =
        trkH3_m6_proj n k hk Z s ω := by
      funext i'
      simp only [trkH3_m6_proj]
      rw [hZs]
      simp only [trkX3_permConfig_apply]
      rw [hfix _ (by simpa using i'.isLt)]
    simp only [F, hZi, hZk, hproj]
  calc (∫ ω, F j ω ∂μk)
      = ∫ ω, F kIdx (Eperm ω) ∂μk := integral_congr_ae hpt
    _ = ∫ ω, F kIdx ω ∂μk := by
        have hmapint : (∫ y, F kIdx y ∂Measure.map Eperm μk) =
            ∫ x, F kIdx (Eperm x) ∂μk := integral_map_equiv Eperm (F kIdx)
        rw [hmap] at hmapint
        exact hmapint.symm

end VPFPChaos.Tracking.H3Close
