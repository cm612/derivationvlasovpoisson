module

public import RieszChaos.ProofsB.SoftReverse.SdfcQuart
public import RieszChaos.ProofsB.SoftReverse.SdfcCovMain
public import RieszChaos.ProofsB.SoftReverse.SdfjG2
public import RieszChaos.ProofsB.SoftReverse.SdfamFam
public import RieszChaos.ProofsB.SoftReverse.SfcBeta
public import RieszChaos.ProofsB.SoftReverse.Sdk2Ker
public import RieszChaos.ProofsB.SoftReverse.SdtRowMain
public import RieszChaos.ProofsB.SoftReverse.SdkWk2
public import RieszChaos.ProofsB.SoftReverse.SdkBound

/-! # The SoftSetup family satisfies `SdfcHyp` (prefix `sdfcFam_`), and C1–C4 for it. -/

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- Transport of a `SdyOps` along an equality of measures. -/
def sdfcFam_transport {C d T : ℝ} {μ ν : Measure Phase} {W : ℝ → Phase → Phase → ℝ}
    (e : μ = ν) (ops : SdyOps C d T μ W) : SdyOps C d T ν W := by
  subst e; exact ops

/-- The frame gives continuity of `z ↦ Φ s 0 z` for `s ∈ [0,T]`. -/
lemma sdfcFam_frame_cont {K : Pos → Pos} {T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hfr : sun_KernelSoftVlasovFrameOn K T g Φ)
    {s : ℝ} (hs : s ∈ softTimeInterval T) : Continuous (fun z : Phase => Φ s 0 z) := by
  have hc : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
      (softTimeInterval T ×ˢ (Set.univ : Set Phase)) := hfr.contDiffOn.continuousOn
  have hsl : Continuous (fun z : Phase => ((s, z) : ℝ × Phase)) := by fun_prop
  exact hc.comp_continuous hsl (fun z => ⟨hs, Set.mem_univ _⟩)

/-- Joint measurability of `(z,z') ↦ X_s(z,z')` for fixed `s ∈ [0,T]`. -/
lemma sdfcFam_sdyX_meas {K : Pos → Pos} {T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hfr : sun_KernelSoftVlasovFrameOn K T g Φ)
    {s : ℝ} (hs : s ∈ softTimeInterval T) :
    Measurable (Function.uncurry fun z z' : Phase => sdyX Φ s z z') := by
  have hc := sdfcFam_frame_cont hfr hs
  have hp : Continuous (fun z : Phase => position (Φ s 0 z)) := continuous_fst.comp hc
  have hcont : Continuous (fun p : Phase × Phase => sdyX Φ s p.1 p.2) :=
    (hp.comp continuous_fst).sub (hp.comp continuous_snd)
  exact hcont.measurable

/-- Joint measurability of `(z,z') ↦ W_s(z,z')` for fixed `s ∈ [0,T]`. -/
lemma sdfcFam_sdyW_meas {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ)
    {s : ℝ} (hs : s ∈ softTimeInterval T) :
    Measurable (Function.uncurry fun z z' : Phase => sdyW χ d g Φ s z z') := by
  have hc2 : ContinuousOn (fun P : ℝ × (Phase × Phase) => sdyW χ d g Φ P.1 P.2.1 P.2.2)
      (softTimeInterval T ×ˢ (Set.univ : Set (Phase × Phase))) := sdk_W_jointCont hD
  have hsl : Continuous (fun p : Phase × Phase => ((s, p.1, p.2) : ℝ × (Phase × Phase))) :=
    continuous_const.prodMk (continuous_fst.prodMk continuous_snd)
  have hmaps : ∀ p : Phase × Phase, ((s, p.1, p.2) : ℝ × (Phase × Phase)) ∈
      softTimeInterval T ×ˢ (Set.univ : Set (Phase × Phase)) :=
    fun p => ⟨hs, Set.mem_univ _⟩
  have h3 := hc2.comp_continuous hsl hmaps
  dsimp only [Function.comp_def] at h3
  exact h3.measurable

/-- The linear bound `0 ≤ β_t ≤ C_β t` and continuity of `β` on `[0,T]`. -/
lemma sdfcFam_beta {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) {T : ℝ} (hTT0 : T ≤ T0) :
    ∃ Cβ : ℝ, 0 ≤ Cβ ∧ ContinuousOn (softBeta f) (softTimeInterval T) ∧
      ∀ t ∈ softTimeInterval T, 0 ≤ softBeta f t ∧ softBeta f t ≤ Cβ * t := by
  have hf := h.limitingLegacy
  have hL : ContinuousOn (landauCoefficient f) (softTimeInterval T0) :=
    sfc_landau_continuousOn hf h.hT0
  obtain ⟨ML, hML⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T0)).exists_bound_of_continuousOn hL
  refine ⟨Real.pi * |ML|, mul_nonneg Real.pi_pos.le (abs_nonneg _), ?_, ?_⟩
  · exact (continuousOn_softBeta h.limitingLegacy).mono
      (fun t ht => ⟨ht.1, ht.2.trans hTT0⟩)
  · intro t ht
    have ht0 : 0 ≤ t := ht.1
    have htT : t ≤ T0 := ht.2.trans hTT0
    refine ⟨h.softBeta_nonneg ht0 htT, ?_⟩
    unfold softBeta
    have hint : ∫ s in (0 : ℝ)..t, landauCoefficient f s ≤ ∫ s in (0 : ℝ)..t, |ML| := by
      apply intervalIntegral.integral_mono_on ht0
      · apply ContinuousOn.intervalIntegrable
        apply hL.mono
        rw [Set.uIcc_of_le ht0]
        exact fun x hx => ⟨hx.1, hx.2.trans htT⟩
      · exact intervalIntegrable_const
      · intro x hx
        have hxm : x ∈ softTimeInterval T0 := ⟨hx.1, hx.2.trans htT⟩
        have hx' := hML x hxm
        rw [Real.norm_eq_abs] at hx'
        exact (le_abs_self _).trans (hx'.trans (le_abs_self _))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
    have hpi := mul_le_mul_of_nonneg_left hint Real.pi_pos.le
    calc Real.pi * ∫ s in (0 : ℝ)..t, landauCoefficient f s
        ≤ Real.pi * (t * |ML|) := hpi
      _ = Real.pi * |ML| * t := by ring


/-- **The SoftSetup family satisfies `SdfcHyp`** (with threshold `N₁`, and `hR` the only analytic
input). -/
theorem sdfcFam_hyp {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd)
    {Φ0 : ℝ → ℝ → Phase → Phase} (hΦ0 : IsSoftVlasovFrameOn T0 f Φ0)
    (Φ : ℕ → ℝ → ℝ → Phase → Phase) {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hTT0 : T ≤ T0)
    (hTlim : T ≤ RieszChaos.LimJ.limT T0 B) (C C₁ : ℝ) (N₀ : ℕ)
    (hD : ∀ N : ℕ, N₀ ≤ N → SdyData C (softCutoffScale σ N) T χ (fd N) (Φ N))
    (hR : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      |sdyW χ (softCutoffScale σ N) (fd N) (Φ N) s z z' - sdyW χ (softCutoffScale σ N) f Φ0 s z z'|
        ≤ C₁ * (softCutoffScale σ N * sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z z')
          + Real.sqrt (softCutoffScale σ N) * sdyE 2 (softCutoffScale σ N) (sdyX (Φ N) s z z')
          + Real.sqrt (softCutoffScale σ N))) :
    ∃ (N₁ : ℕ) (C₁' C₂ K Cβ : ℝ) (O : ∀ N : ℕ, N₁ ≤ N →
        SdyOps C₁' (softCutoffScale σ N) T (vlasovMeasure f 0)
          (sdyW χ (softCutoffScale σ N) (fd N) (Φ N))),
      SdfcHyp C₁' T (vlasovMeasure f 0) N₁ (fun N => softCutoffScale σ N)
        (fun N => softLogScale σ N) (fun N => sdyW χ (softCutoffScale σ N) (fd N) (Φ N))
        (softBeta f) Cβ C₂ K O := by
  obtain ⟨K, hK0, N₁, hN₁, hJ⟩ :=
    sdfj_J h hΦ0 Φ T hTlim hT1 C C₁ N₀ hD hR
  obtain ⟨C₂, hC₂0, hJ2⟩ := sdfj_J2 C
  obtain ⟨Cβ, hCβ0, hβcont, hβb⟩ := sdfcFam_beta h hTT0
  obtain ⟨C₁', hops⟩ := sdk2_ops C
  have e : ∀ N : ℕ, vlasovMeasure (fd N) 0 = vlasovMeasure f 0 := fun N => by
    unfold vlasovMeasure; rw [h.same_initial N]
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hT.le⟩
  have hD1 : ∀ N : ℕ, N₁ ≤ N → SdyData C (softCutoffScale σ N) T χ (fd N) (Φ N) :=
    fun N hN => hD N (hN₁.trans hN)
  let O : ∀ N : ℕ, N₁ ≤ N → SdyOps C₁' (softCutoffScale σ N) T (vlasovMeasure f 0)
      (sdyW χ (softCutoffScale σ N) (fd N) (Φ N)) := fun N hN =>
    sdfcFam_transport (e N) (Classical.choice (hops _ _ _ _ _ (hD1 N hN)))
  -- row constants
  obtain ⟨c2a, hc2a0, hc2a⟩ := sdt_row 2 (by norm_num) (by norm_num) C
  obtain ⟨c2b, hc2b0, hc2b⟩ := sdt_row_left 2 (by norm_num) (by norm_num) C
  obtain ⟨c3a, hc3a0, hc3a⟩ := sdt_row3 C
  obtain ⟨c3b, hc3b0, hc3b⟩ := sdt_row3_left C
  obtain ⟨Cw, hCw0, hCw⟩ := sdk_W_bound C
  set C₃ : ℝ := c2a + c2b + c3a + c3b with hC₃
  have hc2a' : c2a ≤ C₃ := by rw [hC₃]; linarith
  have hc2b' : c2b ≤ C₃ := by rw [hC₃]; linarith
  have hc3a' : c3a ≤ C₃ := by rw [hC₃]; linarith
  have hc3b' : c3b ≤ C₃ := by rw [hC₃]; linarith
  have hlog : ∀ N : ℕ, N₁ ≤ N → 0 ≤ 1 + Real.log (1 / softCutoffScale σ N) := by
    intro N hN
    have hd := (hD1 N hN).d_pos
    have hd1 := (hD1 N hN).d_le
    have : 0 ≤ Real.log (1 / softCutoffScale σ N) :=
      Real.log_nonneg (one_le_one_div hd hd1)
    linarith
  -- the family hypotheses
  have hR' : ∀ N (hN : N₁ ≤ N), ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      |sdyW χ (softCutoffScale σ N) (fd N) (Φ N) s z z' - sdyW χ (softCutoffScale σ N) f Φ0 s z z'|
        ≤ C₁ * (softCutoffScale σ N * sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z z')
          + Real.sqrt (softCutoffScale σ N) * sdyE 2 (softCutoffScale σ N) (sdyX (Φ N) s z z')
          + Real.sqrt (softCutoffScale σ N)) :=
    fun N hN => hR N (hN₁.trans hN)
  have hXm : ∀ N (hN : N₁ ≤ N), ∀ s ∈ softTimeInterval T,
      Measurable (Function.uncurry fun z z' : Phase => sdyX (Φ N) s z z') :=
    fun N hN s hs => sdfcFam_sdyX_meas (hD1 N hN).frame hs
  have hWm : ∀ N (hN : N₁ ≤ N), ∀ s ∈ softTimeInterval T,
      Measurable (Function.uncurry fun z z' : Phase =>
        sdyW χ (softCutoffScale σ N) (fd N) (Φ N) s z z') :=
    fun N hN s hs => sdfcFam_sdyW_meas (hD1 N hN) hs
  have hrow2a : ∀ N (hN : N₁ ≤ N), ∀ s ∈ softTimeInterval T, ∀ w : Phase,
      ∫ z, sdyE 2 (softCutoffScale σ N) (sdyX (Φ N) s w z) ∂(vlasovMeasure f 0) ≤ C₃ := by
    intro N hN s hs w
    have := hc2a (softCutoffScale σ N) T χ (fd N) (Φ N) (hD1 N hN) s hs w
    rw [e N] at this
    exact this.trans hc2a'
  have hrow2b : ∀ N (hN : N₁ ≤ N), ∀ s ∈ softTimeInterval T, ∀ z : Phase,
      ∫ w, sdyE 2 (softCutoffScale σ N) (sdyX (Φ N) s w z) ∂(vlasovMeasure f 0) ≤ C₃ := by
    intro N hN s hs z
    have := hc2b (softCutoffScale σ N) T χ (fd N) (Φ N) (hD1 N hN) s hs z
    rw [e N] at this
    exact this.trans hc2b'
  have hrow3a : ∀ N (hN : N₁ ≤ N), ∀ s ∈ softTimeInterval T, ∀ w : Phase,
      ∫ z, sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s w z) ∂(vlasovMeasure f 0)
        ≤ C₃ * (1 + Real.log (1 / softCutoffScale σ N)) := by
    intro N hN s hs w
    have := hc3a (softCutoffScale σ N) T χ (fd N) (Φ N) (hD1 N hN) s hs w
    rw [e N] at this
    exact this.trans (mul_le_mul_of_nonneg_right hc3a' (hlog N hN))
  have hrow3b : ∀ N (hN : N₁ ≤ N), ∀ s ∈ softTimeInterval T, ∀ z : Phase,
      ∫ w, sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s w z) ∂(vlasovMeasure f 0)
        ≤ C₃ * (1 + Real.log (1 / softCutoffScale σ N)) := by
    intro N hN s hs z
    have := hc3b (softCutoffScale σ N) T χ (fd N) (Φ N) (hD1 N hN) s hs z
    rw [e N] at this
    exact this.trans (mul_le_mul_of_nonneg_right hc3b' (hlog N hN))
  obtain ⟨Mf, hMf1, C4, hC40, hfamF⟩ :=
    sdfam_family h hΦ0 hT (le_min hT1 hTT0) O hR' hXm hWm hrow2a hrow2b hrow3a hrow3b
  refine ⟨N₁, C₁', C₂, K, Cβ, O, ?_⟩
  exact
    { prob := by
        have := (hD1 N₁ le_rfl).prob 0 h0
        rw [e N₁] at this
        exact this
      T_pos := hT
      T_le := hT1
      d_pos := fun N hN => (hD1 N hN).d_pos
      d_le := fun N hN => (hD1 N hN).d_le
      ℓ_eq := fun N _ => rfl
      ℓ_top := tendsto_softLogScale_atTop h.hσ0
      W_cont := fun N hN => sdk_W_jointCont (hD1 N hN)
      W_bdd := fun N hN => ⟨Cw / (softCutoffScale σ N) ^ 2, fun s hs z z' =>
        (hCw (softCutoffScale σ N) T χ (fd N) (Φ N) (hD1 N hN) s hs z z').2⟩
      β_cont := hβcont
      β_nonneg := fun t ht => (hβb t ht).1
      β_le := fun t ht => (hβb t ht).2
      J_mass := fun N hN t u ht htu huT => hJ N hN t u ht htu huT
      J_sq := fun N hN t ht => by
        have := hJ2 (softCutoffScale σ N) T χ (fd N) (Φ N) (hD1 N hN) t ht.1 ht.2
        rw [e N] at this
        exact this
      fam := ⟨Mf, hMf1, C4, hC40, hfamF⟩ }


/-- **C1–C4 for the SoftSetup family.** The only analytic hypothesis is `hR`. -/
theorem sdfcFam_C1_C4 {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd)
    {Φ0 : ℝ → ℝ → Phase → Phase} (hΦ0 : IsSoftVlasovFrameOn T0 f Φ0)
    (Φ : ℕ → ℝ → ℝ → Phase → Phase) {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hTT0 : T ≤ T0)
    (hTlim : T ≤ RieszChaos.LimJ.limT T0 B) (C C₁ : ℝ) (N₀ : ℕ)
    (hD : ∀ N : ℕ, N₀ ≤ N → SdyData C (softCutoffScale σ N) T χ (fd N) (Φ N))
    (hR : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      |sdyW χ (softCutoffScale σ N) (fd N) (Φ N) s z z' - sdyW χ (softCutoffScale σ N) f Φ0 s z z'|
        ≤ C₁ * (softCutoffScale σ N * sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z z')
          + Real.sqrt (softCutoffScale σ N) * sdyE 2 (softCutoffScale σ N) (sdyX (Φ N) s z z')
          + Real.sqrt (softCutoffScale σ N))) :
    ∃ (N₁ : ℕ) (C₁' C₂ K Cβ : ℝ) (O : ∀ N : ℕ, N₁ ≤ N →
        SdyOps C₁' (softCutoffScale σ N) T (vlasovMeasure f 0)
          (sdyW χ (softCutoffScale σ N) (fd N) (Φ N))),
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ hN : N₁ ≤ N, ∀ t ∈ softTimeInterval T,
        |∫ p, (sdfcAk (O N hN) t p.1 p.2) ^ 2 ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
          - 4 * softLogScale σ N * softBeta f t| ≤ ε * (1 + t * softLogScale σ N)) ∧
      (∃ C₅ : ℝ, ∀ᶠ N in atTop, ∀ hN : N₁ ≤ N, ∀ t ∈ softTimeInterval T,
        ∫ p, (sdfcAk (O N hN) t p.1 p.2) ^ 2 ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
          ≤ C₅ * t * softLogScale σ N) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ hN : N₁ ≤ N, ∀ t ∈ softTimeInterval T,
        |RieszChaos.m (famA (fun s => (O N hN).U s 0) t) - softLogScale σ N * softBeta f t|
          ≤ ε * (1 + t * Real.sqrt (softLogScale σ N))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ hN : N₁ ≤ N, ∀ t ∈ softTimeInterval T,
        ∀ u ∈ softTimeInterval T,
        |∫ p, sdfcAk (O N hN) t p.1 p.2 * sdfcAk (O N hN) u p.1 p.2
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
          - 4 * softLogScale σ N * softBeta f (min t u)|
          ≤ ε * (1 + min t u * softLogScale σ N)) ∧
      (∃ C₇ : ℝ, ∀ᶠ N in atTop, ∀ hN : N₁ ≤ N, ∀ t ∈ softTimeInterval T, ∀ u ∈ softTimeInterval T,
        ∫ p, (∫ y, sdfcAk (O N hN) t p.1 y * sdfcAk (O N hN) u y p.2 ∂(vlasovMeasure f 0)) ^ 2
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
          ≤ C₇ * (min t u) ^ 2 * (max t u * softLogScale σ N)) := by
  obtain ⟨N₁, C₁', C₂, K, Cβ, O, hyp⟩ := sdfcFam_hyp h hΦ0 Φ hT hT1 hTT0 hTlim C C₁ N₀ hD hR
  exact ⟨N₁, C₁', C₂, K, Cβ, O, (sdfc_hs hyp).1, (sdfc_hs hyp).2, sdfc_mean hyp,
    sdfc_cov hyp, sdfc_quart hyp⟩

end RieszChaos.ProofsB
