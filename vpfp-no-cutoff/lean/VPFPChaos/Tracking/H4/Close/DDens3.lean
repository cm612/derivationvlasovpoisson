module

public import VPFPChaos.Tracking.H4.Close.DDens2
public import VPFPChaos.Tracking.H4.Close.DAlive
public import VPFPChaos.Tracking.H4.Close.DUnif
public import VPFPChaos.Tracking.H4.Close.DConv
public import VPFPChaos.Tracking.Kit.KitMisc

/-!
# The density data for a positive time

For `0 < t ≤ T` the density data of `trkH4c_WeakClaim` are produced from the family lemma: the
killed weight is the common reference, the source and the positive and negative parts of the
coordinates of the flux vector are the test families, and one constant `c` controls all of them.

Main declaration: `trkH4d_densities_pos`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface VPFPChaos.Tracking.H2.Close VPFPChaos.Tracking.H2
open VPFPChaos.Tracking.H1Time VPFPChaos.Tracking.H3Close

/-- The density data of `trkH4c_WeakClaim` for a positive time, without the weak inequality, with
the integrability of the flux integrand. -/
theorem trkH4d_densities_core {T C0 m κ : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {b M0 : ℝ} (hb : 0 < b) (hM0 : 0 < M0)
    {L0 : ℝ} (hL0 : 2 * b + 1 < L0) {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hrange : InRange L0 ν N)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase} {C₀' : ℝ}
    (hRef : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {n : ℕ} (hn1 : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ)) (hn2 : (n : ℝ) ≤ (N : ℝ))
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (mfun : ℝ → ℝ) (hB : trkH2_Backward ν t E u Gfun)
    {k : ℕ} (hk : k ≤ n) {α : ℝ}
    (hα : α = 0 ∨ α = (trkH2_a N) ^ 2 ∨ α = -((trkH2_a N) ^ 2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    (hGm : Measurable (fun p : ℝ × (Config n × Noise n) =>
      trkH4d_Wcl φ m N b M0 T E n hN0 hn ν hν k Gfun α t u mfun p))
    (hXm : Measurable (trkH4d_Xs hk N hN0 hn ν hν t))
    (hsrcm : Measurable (fun p : ℝ × (Config n × Noise n) =>
      trkH4d_srcCl φ N ν E k hk α Gfun t hN0 hn hν p))
    (hVm : ∀ i : Fin k, Measurable (fun p : ℝ × (Config n × Noise n) =>
      trkH4d_Vp φ N E hk i t hN0 hn ν hν p))
    (hpf : ∀ s ∈ Icc (0 : ℝ) t, trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
      = trkH4d_pf (sampleLaw n fIn W) (trkH4d_Xs hk N hN0 hn ν hν t)
          (fun p => trkH4d_Wcl φ m N b M0 T E n hN0 hn ν hν k Gfun α t u mfun p) s) :
    ∃ (g S : ℝ → (Fin k → Phase) → ℝ) (J : ℝ → Fin k → (Fin k → Phase) → Pos)
      (𝒦 : Set (Fin k → Phase)) (M : ℝ), IsCompact 𝒦 ∧
      Measurable (fun p : ℝ × (Fin k → Phase) => g p.1 p.2) ∧
      Measurable (fun p : ℝ × (Fin k → Phase) => S p.1 p.2) ∧
      (∀ i, Measurable fun p : ℝ × (Fin k → Phase) => J p.1 i p.2) ∧
      (∀ s z, 0 ≤ g s z ∧ g s z ≤ M ∧ 0 ≤ S s z ∧ S s z ≤ M ∧ ∀ i, ‖J s i z‖ ≤ M) ∧
      (∀ s z, (z ∉ 𝒦 ∨ ∃ i j, i ≠ j ∧ ‖(z i).1 - (z j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ)) →
        g s z = 0 ∧ S s z = 0 ∧ ∀ i, J s i z = 0) ∧
      (∀ s ∈ Icc (0 : ℝ) t, trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
        = volume.withDensity (fun z => ENNReal.ofReal (g s z))) ∧
      (∀ s ∈ Icc (0 : ℝ) t, ∀ ψ : (Fin k → Phase) → ℝ, Continuous ψ → HasCompactSupport ψ →
        (∀ z, 0 ≤ ψ z) → ∫ z, S s z * ψ z
          = trkH2_absSourcePair φ m N ν b M0 T E k hk α u Gfun mfun fIn W Z t s ψ) ∧
      (∀ s ∈ Icc (0 : ℝ) t, ∀ i, ∀ Ψ : (Fin k → Phase) → Pos, Continuous Ψ → HasCompactSupport Ψ →
        ∫ z, inner ℝ (J s i z) (Ψ z)
          = trkH4c_fluxVec φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s i Ψ) ∧
      (∀ s ∈ Icc (0 : ℝ) t, ∀ i, ∀ Ψ : (Fin k → Phase) → Pos, Continuous Ψ → HasCompactSupport Ψ →
        Integrable (fun ω => trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω *
          inner ℝ (trkH2_c φ (trkH2_a N) N E (Z ω) s (Fin.castLE hk i)
              + (N : ℝ)⁻¹ • ∑ j : Fin n, if k ≤ (j : ℕ) then
                  trkH2_A φ (trkH2_a N) ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0)
            (Ψ (fun l : Fin k => Z ω s (Fin.castLE hk l)))) (sampleLaw n fIn W)) := by
  -- basic facts
  haveI hIS : IsProbabilityMeasure (initialMeasure fIn) :=
    VPFPChaos.Tracking.F1.trkF1_initialMeasure_isProb hRef.mass
  have hW := hRef.wiener
  have hE := hRef.E_smooth
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : 1 ≤ N := by omega
  have hT0 : 0 ≤ T := hT.le
  have htI : t ∈ Icc (0 : ℝ) T := ⟨ht0, htT⟩
  haveI hSP : IsProbabilityMeasure (sampleLaw n fIn W) :=
    VPFPChaos.Tracking.trkKit_sampleLaw_isProbability hRef.measurable hRef.nonneg hRef.mass
      hW.isProbabilityMeasure
  have hae := (trkH2c_stopped_system (m := m) (b := b) (M0 := M0) hφ hN1 hE hN0 hn hν hT0 fIn W hW Z hZ).2
  have hG0 : ∀ p : ℝ × (Config n × Noise n),
      0 ≤ trkH4d_Wcl φ m N b M0 T E n hN0 hn ν hν k Gfun α t u mfun p := by
    intro p
    unfold trkH4d_Wcl trkH2a_wR
    split_ifs <;> positivity
  -- the uniform bound on the reference family
  obtain ⟨D, hD, hDb⟩ := trkH4d_uniform_D hT hm hκ (trkH4d_mollifier_toH3 hφ)
    (by linarith : (0 : ℝ) < L0) hN hrange hRef hn1
    (hZ.mono fun ω h => trkH4d_isSol_toH3 h) htI hB mfun hk hα
  -- constants
  obtain ⟨Mg, hMg⟩ := hB.grad_bounded
  set B : ℝ := trkH2_B b N with hBdef
  set Cs : ℝ := trkH4d_Cs α ν N n k B Mg with hCsdef
  set Cv : ℝ := trkH4d_Cv B N n with hCvdef
  set c : ℝ := |Cs| + |Cv| + 1 with hcdef
  have hc0 : 0 ≤ c := by
    have := abs_nonneg Cs
    have := abs_nonneg Cv
    rw [hcdef]; linarith
  have hc1 : 1 ≤ c := by
    have := abs_nonneg Cs
    have := abs_nonneg Cv
    rw [hcdef]; linarith
  have hCsc : Cs ≤ c := by
    have := le_abs_self Cs
    have := abs_nonneg Cv
    rw [hcdef]; linarith
  have hCvc : Cv ≤ c := by
    have := le_abs_self Cv
    have := abs_nonneg Cs
    rw [hcdef]; linarith
  -- the reference family
  set G : ℝ × (Config n × Noise n) → ℝ :=
    fun p => trkH4d_Wcl φ m N b M0 T E n hN0 hn ν hν k Gfun α t u mfun p with hGdef
  set X : ℝ × (Config n × Noise n) → (Fin k → Phase) := trkH4d_Xs hk N hN0 hn ν hν t with hXdef
  have hG0' : ∀ p, 0 ≤ G p := hG0
  have hGm' : Measurable G := hGm
  have hle : ∀ s ∈ Icc (0 : ℝ) t,
      ((sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal (G (s, ω)))).map
        (fun ω => X (s, ω)) ≤ D • volume := by
    intro s hs
    have e : trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
        = trkH4d_pf (sampleLaw n fIn W) X G s :=
      hpf s hs
    have h2 : trkH4d_pf (sampleLaw n fIn W) X G s = ((sampleLaw n fIn W).withDensity
        (fun ω => ENNReal.ofReal (G (s, ω)))).map (fun ω => X (s, ω)) := rfl
    rw [← h2, ← e]
    exact (hDb s hs).1
  have hK0 : ∀ s ∈ Icc (0 : ℝ) t,
      ((sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal (G (s, ω)))).map
        (fun ω => X (s, ω)) (trkH3Fin_support N m k)ᶜ = 0 := by
    intro s hs
    have e : trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
        = trkH4d_pf (sampleLaw n fIn W) X G s :=
      hpf s hs
    have h2 : trkH4d_pf (sampleLaw n fIn W) X G s = ((sampleLaw n fIn W).withDensity
        (fun ω => ENNReal.ofReal (G (s, ω)))).map (fun ω => X (s, ω)) := rfl
    rw [← h2, ← e]
    exact (hDb s hs).2
  have hK : MeasurableSet (trkH3Fin_support N m k) := trkH3Fin_support_measurable N m k
  have hKfin : volume (trkH3Fin_support N m k) ≠ ⊤ := trkH3Fin_support_volume_ne_top N m k
  -- a.e. bounds on the killed support
  have hSbd : ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ s ∈ Icc (0 : ℝ) t, G (s, ω) ≠ 0 →
      |trkH4d_srcCl φ N ν E k hk α Gfun t hN0 hn hν (s, ω)| ≤ c := by
    filter_upwards [hae] with ω hω s hs h0
    exact ((trkH4d_pt_bound hk hN hN0 hn hν hφ hMg htT Z ω hω hs h0).1).trans hCsc
  have hVbd : ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ s ∈ Icc (0 : ℝ) t, G (s, ω) ≠ 0 →
      ∀ (i : Fin k) (l : Fin 3),
        |inner ℝ (trkH4d_e l) (trkH4d_Vp φ N E hk i t hN0 hn ν hν (s, ω))| ≤ c := by
    filter_upwards [hae] with ω hω s hs h0 i l
    have hy : |inner ℝ (trkH4d_e l) (trkH4d_Vp φ N E hk i t hN0 hn ν hν (s, ω))|
        ≤ ‖trkH4d_Vp φ N E hk i t hN0 hn ν hν (s, ω)‖ := by
      have := abs_real_inner_le_norm (trkH4d_e l) (trkH4d_Vp φ N E hk i t hN0 hn ν hν (s, ω))
      rwa [trkH4d_e_norm, one_mul] at this
    exact hy.trans (((trkH4d_pt_bound hk hN hN0 hn hν hφ hMg htT Z ω hω hs h0).2 i).trans hCvc)
  -- the six test families and the source family
  have hSF : Measurable (fun p : ℝ × (Config n × Noise n) =>
      G p * |trkH4d_srcCl φ N ν E k hk α Gfun t hN0 hn hν p|) :=
    hGm'.mul (continuous_abs.measurable.comp hsrcm)
  have hPF : ∀ (ij : Fin k × Fin 3), Measurable (fun p : ℝ × (Config n × Noise n) =>
      G p * max (inner ℝ (trkH4d_e ij.2) (trkH4d_Vp φ N E hk ij.1 t hN0 hn ν hν p)) 0) := by
    intro ij
    exact hGm'.mul ((continuous_id.max continuous_const).measurable.comp
      (Continuous.measurable2 continuous_inner measurable_const (hVm ij.1)))
  have hMF : ∀ (ij : Fin k × Fin 3), Measurable (fun p : ℝ × (Config n × Noise n) =>
      G p * max (-inner ℝ (trkH4d_e ij.2) (trkH4d_Vp φ N E hk ij.1 t hN0 hn ν hν p)) 0) := by
    intro ij
    exact hGm'.mul ((continuous_id.neg.max continuous_const).measurable.comp
      (Continuous.measurable2 continuous_inner measurable_const (hVm ij.1)))
  have hFGS : ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ s ∈ Icc (0 : ℝ) t,
      G (s, ω) * |trkH4d_srcCl φ N ν E k hk α Gfun t hN0 hn hν (s, ω)| ≤ c * G (s, ω) := by
    filter_upwards [hSbd] with ω hω s hs
    by_cases h0 : G (s, ω) = 0
    · simp [h0]
    · calc G (s, ω) * |trkH4d_srcCl φ N ν E k hk α Gfun t hN0 hn hν (s, ω)|
          ≤ G (s, ω) * c := mul_le_mul_of_nonneg_left (hω s hs h0) (hG0' _)
        _ = c * G (s, ω) := mul_comm _ _
  have hFGP : ∀ ij : Fin k × Fin 3, ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ s ∈ Icc (0 : ℝ) t,
      G (s, ω) * max (inner ℝ (trkH4d_e ij.2) (trkH4d_Vp φ N E hk ij.1 t hN0 hn ν hν (s, ω))) 0
        ≤ c * G (s, ω) := by
    intro ij
    filter_upwards [hVbd] with ω hω s hs
    by_cases h0 : G (s, ω) = 0
    · simp [h0]
    · calc G (s, ω) * max (inner ℝ (trkH4d_e ij.2) (trkH4d_Vp φ N E hk ij.1 t hN0 hn ν hν (s, ω))) 0
          ≤ G (s, ω) * c := mul_le_mul_of_nonneg_left
            (max_le (le_trans (le_abs_self _) (hω s hs h0 ij.1 ij.2)) hc0) (hG0' _)
        _ = c * G (s, ω) := mul_comm _ _
  have hFGM : ∀ ij : Fin k × Fin 3, ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ s ∈ Icc (0 : ℝ) t,
      G (s, ω) * max (-inner ℝ (trkH4d_e ij.2) (trkH4d_Vp φ N E hk ij.1 t hN0 hn ν hν (s, ω))) 0
        ≤ c * G (s, ω) := by
    intro ij
    filter_upwards [hVbd] with ω hω s hs
    by_cases h0 : G (s, ω) = 0
    · simp [h0]
    · calc G (s, ω) * max (-inner ℝ (trkH4d_e ij.2) (trkH4d_Vp φ N E hk ij.1 t hN0 hn ν hν (s, ω))) 0
          ≤ G (s, ω) * c := mul_le_mul_of_nonneg_left
            (max_le (le_trans (neg_le_abs _) (hω s hs h0 ij.1 ij.2)) hc0) (hG0' _)
        _ = c * G (s, ω) := mul_comm _ _
  have hFGg : ∀ _ : Unit, ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ s ∈ Icc (0 : ℝ) t,
      G (s, ω) ≤ c * G (s, ω) :=
    fun _ => ae_of_all _ fun ω s _ => le_mul_of_one_le_left (hG0' _) hc1
  -- the families
  obtain ⟨gG, hgG⟩ := trkH4d_fam_all (ι := Unit) (sampleLaw n fIn W) t c ht0 hc0 X hXm
    G hGm' hG0' (fun _ => G) (fun _ => hGm') (fun _ p => hG0' p) hFGg
    (trkH3Fin_support N m k) hK hKfin D hD hle hK0
  obtain ⟨gS, hgS⟩ := trkH4d_fam_all (ι := Unit) (sampleLaw n fIn W) t c ht0 hc0 X hXm
    G hGm' hG0' (fun _ p => G p * |trkH4d_srcCl φ N ν E k hk α Gfun t hN0 hn hν p|)
    (fun _ => hSF) (fun _ p => mul_nonneg (hG0' p) (abs_nonneg _)) (fun _ => hFGS)
    (trkH3Fin_support N m k) hK hKfin D hD hle hK0
  obtain ⟨gP, hgP⟩ := trkH4d_fam_all (ι := Fin k × Fin 3) (sampleLaw n fIn W) t c ht0 hc0 X hXm
    G hGm' hG0' (fun ij p => G p * max (inner ℝ (trkH4d_e ij.2)
      (trkH4d_Vp φ N E hk ij.1 t hN0 hn ν hν p)) 0) hPF
    (fun ij p => mul_nonneg (hG0' p) (le_max_right _ _)) hFGP
    (trkH3Fin_support N m k) hK hKfin D hD hle hK0
  obtain ⟨gM, hgM⟩ := trkH4d_fam_all (ι := Fin k × Fin 3) (sampleLaw n fIn W) t c ht0 hc0 X hXm
    G hGm' hG0' (fun ij p => G p * max (-inner ℝ (trkH4d_e ij.2)
      (trkH4d_Vp φ N E hk ij.1 t hN0 hn ν hν p)) 0) hMF
    (fun ij p => mul_nonneg (hG0' p) (le_max_right _ _)) hFGM
    (trkH3Fin_support N m k) hK hKfin D hD hle hK0
  -- the flux pairing for one time and one label
  have hFlux : ∀ s ∈ Icc (0 : ℝ) t, ∀ (i : Fin k) (Ψ : (Fin k → Phase) → Pos),
      Continuous Ψ → HasCompactSupport Ψ →
      Integrable (fun ω => G (s, ω) * inner ℝ (trkH4d_Vp φ N E hk i t hN0 hn ν hν (s, ω))
          (Ψ (X (s, ω)))) (sampleLaw n fIn W) ∧
      ∫ z, inner ℝ (∑ l : Fin 3, (gP (i, l) s z - gM (i, l) s z) • trkH4d_e l) (Ψ z)
        = ∫ ω, G (s, ω) * inner ℝ (trkH4d_Vp φ N E hk i t hN0 hn ν hν (s, ω))
            (Ψ (X (s, ω))) ∂(sampleLaw n fIn W) := by
    intro s hs i Ψ hΨ hΨc
    exact trkH4d_flux_generic (sampleLaw n fIn W) (fun ω => X (s, ω)) (fun ω => G (s, ω))
      (fun ω => trkH4d_Vp φ N E hk i t hN0 hn ν hν (s, ω)) (fun l z => gP (i, l) s z)
      (fun l z => gM (i, l) s z) (fun l ψ hm hb => (hgP (i, l)).2.2.2.2 s hs ψ hm hb)
      (fun l ψ hm hb => (hgM (i, l)).2.2.2.2 s hs ψ hm hb) Ψ hΨ hΨc
  refine ⟨fun s z => gG () s z, fun s z => gS () s z,
    fun s i z => ∑ l : Fin 3, (gP (i, l) s z - gM (i, l) s z) • trkH4d_e l,
    Set.univ.pi (fun _ : Fin k => trkH3Fin_box N m), 3 * (ENNReal.ofReal c * D).toReal,
    isCompact_univ_pi (fun _ => trkH3Fin_box_isCompact N m), (hgG ()).1, (hgS ()).1, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · -- measurability of the flux density
    intro i
    exact Finset.measurable_sum _ fun l _ => ((hgP (i, l)).1.sub (hgM (i, l)).1).smul_const _
  · -- uniform bounds
    intro s z
    have hM0' : 0 ≤ (ENNReal.ofReal c * D).toReal := ENNReal.toReal_nonneg
    have hg := (hgG ()).2.1 s z
    have hs' := (hgS ()).2.1 s z
    have hJ : ∀ i, ‖∑ l : Fin 3, (gP (i, l) s z - gM (i, l) s z) • trkH4d_e l‖
        ≤ 3 * (ENNReal.ofReal c * D).toReal := by
      intro i
      calc ‖∑ l : Fin 3, (gP (i, l) s z - gM (i, l) s z) • trkH4d_e l‖
          ≤ ∑ l : Fin 3, ‖(gP (i, l) s z - gM (i, l) s z) • trkH4d_e l‖ := norm_sum_le _ _
        _ ≤ ∑ _l : Fin 3, (ENNReal.ofReal c * D).toReal := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [norm_smul, trkH4d_e_norm, mul_one, Real.norm_eq_abs]
            have h1 := (hgP (i, l)).2.1 s z
            have h2 := (hgM (i, l)).2.1 s z
            exact abs_sub_le_iff.2 ⟨by linarith [h1.1, h1.2, h2.1, h2.2],
              by linarith [h1.1, h1.2, h2.1, h2.2]⟩
        _ = 3 * (ENNReal.ofReal c * D).toReal := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
    exact ⟨hg.1, by linarith [hg.2], hs'.1, by linarith [hs'.2], fun i => hJ i⟩
  · -- the density vanishes off the support
    intro s z hz
    have hzK : z ∉ trkH3Fin_support N m k := by
      intro hK
      rcases hz with h | ⟨i, j, hij, hle'⟩
      · exact h (Set.mem_univ_pi.2 fun i => hK.1 i)
      · linarith [hK.2 i j hij]
    refine ⟨(hgG ()).2.2.1 s z hzK, (hgS ()).2.2.1 s z hzK, fun i => ?_⟩
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [(hgP (i, l)).2.2.1 s z hzK, (hgM (i, l)).2.2.1 s z hzK, sub_self, zero_smul]
  · -- the marginal is the density
    intro s hs
    have e : trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
        = trkH4d_pf (sampleLaw n fIn W) X G s :=
      hpf s hs
    rw [e]
    exact (hgG ()).2.2.2.1 s hs
  · -- the absolute source pairing
    intro s hs ψ hψc hψcc hψ0
    have hψb : ∃ C : ℝ, ∀ z, |ψ z| ≤ C := by
      obtain ⟨C, hC⟩ := hψc.bounded_above_of_compact_support hψcc
      exact ⟨C, fun z => by simpa [Real.norm_eq_abs] using hC z⟩
    have key := (hgS ()).2.2.2.2 s hs ψ hψc.measurable hψb
    have e1 : ∫ z, gS () s z * ψ z = ∫ z, ψ z * gS () s z := by
      simp_rw [mul_comm]
    show ∫ z, gS () s z * ψ z = _
    rw [e1, key.2.2]
    unfold trkH2_absSourcePair
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rw [trkH4d_pt_src hk hN0 hn hν htT Z ω hω ψ hs, abs_of_nonneg (hψ0 _)]
  · -- the flux pairing
    intro s hs i Ψ hΨ hΨc
    refine (hFlux s hs i Ψ hΨ hΨc).2.trans ?_
    unfold trkH4c_fluxVec
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    exact (trkH4d_pt_flux hk hN0 hn hν htT Z ω hω i Ψ hs).symm
  · -- integrability of the flux integrand
    intro s hs i Ψ hΨ hΨc
    refine (hFlux s hs i Ψ hΨ hΨc).1.congr ?_
    filter_upwards [hae] with ω hω
    exact (trkH4d_pt_flux hk hN0 hn hν htT Z ω hω i Ψ hs).symm

end VPFPChaos.Tracking.H4.Close
