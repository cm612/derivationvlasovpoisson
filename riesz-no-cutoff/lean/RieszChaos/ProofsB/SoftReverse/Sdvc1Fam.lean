module

public import RieszChaos.ProofsB.SoftReverse.SdfcFam

/-! # A1: the conclusions of `sdfcFam_C1_C4` for a GIVEN family of operators (prefix `sdvc_`) -/

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB.SoftUniform

lemma sdvc_transport_int {C d T t : ℝ} {μ ν : Measure Phase} {W : ℝ → Phase → Phase → ℝ}
    (e : μ = ν) (O : SdyOps C d T μ W) :
    ∫ p, (sdfcAk (sdfcFam_transport e O) t p.1 p.2) ^ 2 ∂(ν.prod ν)
      = ∫ p, (sdfcAk O t p.1 p.2) ^ 2 ∂(μ.prod μ) := by
  subst e; rfl

lemma sdvc_transport_m {C d T t : ℝ} {μ ν : Measure Phase} {W : ℝ → Phase → Phase → ℝ}
    (e : μ = ν) (O : SdyOps C d T μ W) :
    RieszChaos.m (famA (fun s => (sdfcFam_transport e O).U s 0) t)
      = RieszChaos.m (famA (fun s => O.U s 0) t) := by
  subst e; rfl

/-- **`SdfcHyp` for a given family of operators.** -/
theorem sdvc_family_hyp {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd)
    {Φ0 : ℝ → ℝ → Phase → Phase} (hΦ0 : IsSoftVlasovFrameOn T0 f Φ0)
    (Φ : ℕ → ℝ → ℝ → Phase → Phase) {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hTT0 : T ≤ T0)
    (hTlim : T ≤ RieszChaos.LimJ.limT T0 B) (C C₁ CO : ℝ) (N₀ : ℕ)
    (hD : ∀ N : ℕ, N₀ ≤ N → SdyData C (softCutoffScale σ N) T χ (fd N) (Φ N))
    (hR : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      |sdyW χ (softCutoffScale σ N) (fd N) (Φ N) s z z' - sdyW χ (softCutoffScale σ N) f Φ0 s z z'|
        ≤ C₁ * (softCutoffScale σ N * sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z z')
          + Real.sqrt (softCutoffScale σ N) * sdyE 2 (softCutoffScale σ N) (sdyX (Φ N) s z z')
          + Real.sqrt (softCutoffScale σ N)))
    (Og : ∀ N : ℕ, N₀ ≤ N → SdyOps CO (softCutoffScale σ N) T (vlasovMeasure (fd N) 0)
          (sdyW χ (softCutoffScale σ N) (fd N) (Φ N))) :
    ∃ (N₁ : ℕ) (h01 : N₀ ≤ N₁) (e : ∀ N : ℕ, vlasovMeasure (fd N) 0 = vlasovMeasure f 0)
      (C₂ K Cβ : ℝ),
      SdfcHyp CO T (vlasovMeasure f 0) N₁ (fun N => softCutoffScale σ N)
        (fun N => softLogScale σ N) (fun N => sdyW χ (softCutoffScale σ N) (fd N) (Φ N))
        (softBeta f) Cβ C₂ K
        (fun N hN => sdfcFam_transport (e N) (Og N (h01.trans hN))) := by
  obtain ⟨K, hK0, N₁, hN₁, hJ⟩ :=
    sdfj_J h hΦ0 Φ T hTlim hT1 C C₁ N₀ hD hR
  obtain ⟨C₂, hC₂0, hJ2⟩ := sdfj_J2 C
  obtain ⟨Cβ, hCβ0, hβcont, hβb⟩ := sdfcFam_beta h hTT0
  have e : ∀ N : ℕ, vlasovMeasure (fd N) 0 = vlasovMeasure f 0 := fun N => by
    unfold vlasovMeasure; rw [h.same_initial N]
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hT.le⟩
  have hD1 : ∀ N : ℕ, N₁ ≤ N → SdyData C (softCutoffScale σ N) T χ (fd N) (Φ N) :=
    fun N hN => hD N (hN₁.trans hN)
  let O : ∀ N : ℕ, N₁ ≤ N → SdyOps CO (softCutoffScale σ N) T (vlasovMeasure f 0)
      (sdyW χ (softCutoffScale σ N) (fd N) (Φ N)) := fun N hN =>
    sdfcFam_transport (e N) (Og N (hN₁.trans hN))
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
  refine ⟨N₁, hN₁, e, C₂, K, Cβ, ?_⟩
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

/-- **A1.** The conclusions of `sdfcFam_C1_C4` for a given family `O N`. -/
theorem sdvc_family {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd)
    {Φ0 : ℝ → ℝ → Phase → Phase} (hΦ0 : IsSoftVlasovFrameOn T0 f Φ0)
    (Φ : ℕ → ℝ → ℝ → Phase → Phase) {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hTT0 : T ≤ T0)
    (hTlim : T ≤ RieszChaos.LimJ.limT T0 B) (C C₁ CO : ℝ) (N₀ : ℕ)
    (hD : ∀ N : ℕ, N₀ ≤ N → SdyData C (softCutoffScale σ N) T χ (fd N) (Φ N))
    (hR : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      |sdyW χ (softCutoffScale σ N) (fd N) (Φ N) s z z' - sdyW χ (softCutoffScale σ N) f Φ0 s z z'|
        ≤ C₁ * (softCutoffScale σ N * sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z z')
          + Real.sqrt (softCutoffScale σ N) * sdyE 2 (softCutoffScale σ N) (sdyX (Φ N) s z z')
          + Real.sqrt (softCutoffScale σ N)))
    (Og : ∀ N : ℕ, N₀ ≤ N → SdyOps CO (softCutoffScale σ N) T (vlasovMeasure (fd N) 0)
          (sdyW χ (softCutoffScale σ N) (fd N) (Φ N))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ hN : N₀ ≤ N, ∀ t ∈ softTimeInterval T,
      |∫ p, (sdfcAk (Og N hN) t p.1 p.2) ^ 2
          ∂((vlasovMeasure (fd N) 0).prod (vlasovMeasure (fd N) 0))
        - 4 * softLogScale σ N * softBeta f t| ≤ ε * (1 + t * softLogScale σ N)) ∧
    (∃ C₅ : ℝ, ∀ᶠ N in atTop, ∀ hN : N₀ ≤ N, ∀ t ∈ softTimeInterval T,
      ∫ p, (sdfcAk (Og N hN) t p.1 p.2) ^ 2
          ∂((vlasovMeasure (fd N) 0).prod (vlasovMeasure (fd N) 0))
        ≤ C₅ * t * softLogScale σ N) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ hN : N₀ ≤ N, ∀ t ∈ softTimeInterval T,
      |RieszChaos.m (famA (fun s => (Og N hN).U s 0) t) - softLogScale σ N * softBeta f t|
        ≤ ε * (1 + t * Real.sqrt (softLogScale σ N))) := by
  obtain ⟨N₁, h01, e, C₂, K, Cβ, hyp⟩ :=
    sdvc_family_hyp h hΦ0 Φ hT hT1 hTT0 hTlim C C₁ CO N₀ hD hR Og
  have a1 := (sdfc_hs hyp).1
  obtain ⟨C₅, a2⟩ := (sdfc_hs hyp).2
  have a3 := sdfc_mean hyp
  refine ⟨fun ε hε => ?_, ⟨C₅, ?_⟩, fun ε hε => ?_⟩
  · filter_upwards [a1 ε hε, eventually_ge_atTop N₁] with N hN1 hge hN t ht
    have := hN1 hge t ht
    rwa [sdvc_transport_int] at this
  · filter_upwards [a2, eventually_ge_atTop N₁] with N hN1 hge hN t ht
    have := hN1 hge t ht
    rwa [sdvc_transport_int] at this
  · filter_upwards [a3 ε hε, eventually_ge_atTop N₁] with N hN1 hge hN t ht
    have := hN1 hge t ht
    rwa [sdvc_transport_m] at this

end RieszChaos.ProofsB
