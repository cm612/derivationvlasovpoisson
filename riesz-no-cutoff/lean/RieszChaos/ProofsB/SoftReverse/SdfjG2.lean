module

public import RieszChaos.ProofsB.SoftReverse.SdfjG3
public import RieszChaos.ProofsB.SoftReverse.SdfScale
public import RieszChaos.ProofsB.SoftShellBound

/-! # GOAL 2: `sdfj_J`, the `J`-bound for the regularised two-time integrals (prefix `sdfj_`)

From GOAL 1 (`sdfj_diff`) with the clamped kernel `W0c = sdyW χ d_N f Φ0` (jointly measurable by
continuity on `[0,T]`), and `sdf_J` for the limiting kernel, using `√d (1 + log(1/d)) ≤ 3`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

/-- Restriction of a kernel to `[0,T]` in the time argument: the clamped kernel agrees on `[0,t]`. -/
lemma sdfj_F_clamp (W : ℝ → Phase → Phase → ℝ) {T t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (p : Phase × Phase) :
    sdfj_F (fun s z z' => W (max 0 (min T s)) z z') t p = sdfj_F W t p := by
  unfold sdfj_F
  refine intervalIntegral.integral_congr (fun r hr => ?_)
  rw [Set.uIcc_of_le ht] at hr
  simp only [min_eq_right (hr.2.trans htT), max_eq_right hr.1]

theorem sdfj_J {σ T0 : ℝ} {χ : ℝ → ℝ} {B : RieszChaos.SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd)
    {Φ0 : ℝ → ℝ → Phase → Phase} (hΦ0 : IsSoftVlasovFrameOn T0 f Φ0)
    (Φ : ℕ → ℝ → ℝ → Phase → Phase) (T : ℝ) (hT : T ≤ RieszChaos.LimJ.limT T0 B) (hT1 : T ≤ 1)
    (C C₁ : ℝ) (N₀ : ℕ)
    (hD : ∀ N : ℕ, N₀ ≤ N → SdyData C (softCutoffScale σ N) T χ (fd N) (Φ N))
    (hR : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      |sdyW χ (softCutoffScale σ N) (fd N) (Φ N) s z z' - sdyW χ (softCutoffScale σ N) f Φ0 s z z'|
        ≤ C₁ * (softCutoffScale σ N * sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z z')
          + Real.sqrt (softCutoffScale σ N) * sdyE 2 (softCutoffScale σ N) (sdyX (Φ N) s z z')
          + Real.sqrt (softCutoffScale σ N))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N₁ : ℕ, N₀ ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → ∀ t u : ℝ, 0 < t → t ≤ u → u ≤ T →
      |(∫ p, sdfj_F (sdyW χ (softCutoffScale σ N) (fd N) (Φ N)) t p
            * sdfj_F (sdyW χ (softCutoffScale σ N) (fd N) (Φ N)) u p
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
          - 4 * softLogScale σ N * softBeta f t|
        ≤ K * t * (1 + |Real.log t|) := by
  obtain ⟨C₃, hC₃, hdiff⟩ := sdfj_diff C C₁
  obtain ⟨K, hK, hJ⟩ := sdf_J h hΦ0
  refine ⟨4 * C₃ + K, by linarith, max N₀ 2, le_max_left _ _, ?_⟩
  intro N hN t u ht htu huT
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hDN := hD N hN0
  have hdpos := hDN.d_pos
  have hd1 := hDN.d_le
  have hTpos : 0 < T := hDN.T_pos
  have hTT0 : T ≤ T0 := hT.trans (RieszChaos.LimJ.limT_le_T0 T0 B)
  have hb : SoftProfileCoulomb T0 f := h.limiting.toSoftProfileCoulomb
  have hΦ : SoftVlasovFrameFields T0 f Φ0 := softVlasovFrameFields_of_isSoftVlasovFrameOn hΦ0
  obtain ⟨W0c, hW0c_def⟩ : ∃ W0c : ℝ → Phase → Phase → ℝ,
      W0c = fun s z z' => sdyW χ (softCutoffScale σ N) f Φ0 (max 0 (min T s)) z z' := ⟨_, rfl⟩
  have hcont : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
      sdyW χ (softCutoffScale σ N) f Φ0 P.1 P.2.1 P.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    (regPulled_continuousOn_joint hb hΦ h.hT0 h.cutoff hdpos).mono
      (Set.prod_mono (Icc_subset_Icc le_rfl hTT0) subset_rfl)
  have hmeas : Measurable (fun q : ℝ × (Phase × Phase) => W0c q.1 q.2.1 q.2.2) := by
    rw [hW0c_def]
    exact (sdfj_clamp_cont_W _ hcont hTpos.le le_rfl).measurable
  have hRc : ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      |sdyW χ (softCutoffScale σ N) (fd N) (Φ N) s z z' - W0c s z z'|
        ≤ C₁ * (softCutoffScale σ N * sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z z')
          + Real.sqrt (softCutoffScale σ N) * sdyE 2 (softCutoffScale σ N) (sdyX (Φ N) s z z')
          + Real.sqrt (softCutoffScale σ N)) := by
    intro s hs z z'
    have hs' : s ∈ Icc (0:ℝ) T := hs
    have e : max 0 (min T s) = s := by rw [min_eq_right hs'.2, max_eq_right hs'.1]
    rw [hW0c_def]
    simp only [e]
    exact hR N hN0 s hs z z'
  have hdN := hdiff (softCutoffScale σ N) T χ (fd N) (Φ N) hDN W0c hmeas hRc t u ht.le htu huT
  have hμN : vlasovMeasure (fd N) 0 = vlasovMeasure f 0 := by
    unfold vlasovMeasure
    rw [h.same_initial N]
  rw [hμN] at hdN
  have e1 : ∀ p : Phase × Phase, sdfj_F W0c t p = sdfj_F (sdyW χ (softCutoffScale σ N) f Φ0) t p := by
    intro p
    rw [hW0c_def]
    exact sdfj_F_clamp _ ht.le (htu.trans huT) p
  have e2 : ∀ p : Phase × Phase, sdfj_F W0c u p = sdfj_F (sdyW χ (softCutoffScale σ N) f Φ0) u p := by
    intro p
    rw [hW0c_def]
    exact sdfj_F_clamp _ (ht.le.trans htu) huT p
  simp only [e1, e2] at hdN
  have hJN : |(∫ p, sdfj_F (sdyW χ (softCutoffScale σ N) f Φ0) t p
        * sdfj_F (sdyW χ (softCutoffScale σ N) f Φ0) u p
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
      - 4 * softLogScale σ N * softBeta f t| ≤ K * t * (1 + |Real.log t|) :=
    hJ N hN2 t u ht htu (huT.trans hT)
  have hsl : softLogScale σ N = Real.log (1 / softCutoffScale σ N) := rfl
  have hsq3 : Real.sqrt (softCutoffScale σ N) * (1 + Real.log (1 / softCutoffScale σ N)) ≤ 3 :=
    sdfj_sqlog hdpos hd1
  have hlog : t ≤ t * (1 + |Real.log t|) :=
    le_mul_of_one_le_right ht.le (by linarith [abs_nonneg (Real.log t)])
  have hX : C₃ * t * (1 + Real.sqrt (softCutoffScale σ N) * (1 + Real.log (1 / softCutoffScale σ N)))
      ≤ C₃ * t * 4 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hY : C₃ * t * 4 ≤ 4 * C₃ * (t * (1 + |Real.log t|)) := by
    have := mul_le_mul_of_nonneg_left hlog (by linarith : (0:ℝ) ≤ 4 * C₃)
    nlinarith [this]
  have hfin : (4 * C₃ + K) * t * (1 + |Real.log t|)
      = 4 * C₃ * (t * (1 + |Real.log t|)) + K * t * (1 + |Real.log t|) := by ring
  rw [hsl]
  rw [hsl] at hJN
  refine (abs_sub_le _ (∫ p, sdfj_F (sdyW χ (softCutoffScale σ N) f Φ0) t p
        * sdfj_F (sdyW χ (softCutoffScale σ N) f Φ0) u p
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) _).trans ?_
  rw [hfin]
  linarith [add_le_add hdN hJN, hX, hY]

end RieszChaos.ProofsB
