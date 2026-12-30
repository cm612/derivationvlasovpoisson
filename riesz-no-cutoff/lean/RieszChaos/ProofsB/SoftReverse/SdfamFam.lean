module

public import RieszChaos.ProofsB.SoftReverse.SdfamAbs
public import RieszChaos.ProofsB.SoftReverse.SdfamLog
public import RieszChaos.ProofsB.SoftReverse.SdfamRep
public import RieszChaos.ProofsB.SoftReverse.SdfSplit
public import RieszChaos.ProofsB.SoftReverse.SdfPert
public import RieszChaos.ProofsB.SoftReverse.SdoDefs

/-! # Part (2): the uniform family of propagators (prefix `sdfam_`)

`sdfam_family`: for the regularised family `W N s = sdyW χ (d N) (fd N) (Φ N) s` with operators `O N`
(`SdyOps`), and the limit kernel `sdyW χ (d N) f Φ0 s`, the propagators `O N` form a `LeadFamily` with
`M` and `C₄` independent of `N, δ`, with split constant `K = K(δ)` and remainder `w ≤ C₄ δ^{1/4}`
for all large `N`.

Proof: `Tt s - R_s` represents the limit kernel, where `R_s` is the Schatten-4 operator of the
difference kernel (`sdf_R_S4`); `sdf_split'` splits `Tt s - R_s`, and `R_s` is added to the remainder.
Hypotheses added beyond the statement of part (2): the measurability of the kernel `W N s` and of the
position difference `sdyX (Φ N) s`, which `sdf_R_S4` needs and the library does not provide for an
arbitrary `SdyOps`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB

theorem sdfam_family {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd)
    {Φ0 : ℝ → ℝ → Phase → Phase} (hΦ0 : IsSoftVlasovFrameOn T0 f Φ0)
    {Φ : ℕ → ℝ → ℝ → Phase → Phase} {T : ℝ} (hT : 0 < T) (hTT0 : T ≤ min 1 T0)
    {C₁ C₂ C₃ : ℝ} {N₀ : ℕ}
    (O : ∀ N : ℕ, N₀ ≤ N → SdyOps C₁ (softCutoffScale σ N) T (vlasovMeasure f 0)
      (sdyW χ (softCutoffScale σ N) (fd N) (Φ N)))
    (hR : ∀ N (hN : N₀ ≤ N), ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      |sdyW χ (softCutoffScale σ N) (fd N) (Φ N) s z z' - sdyW χ (softCutoffScale σ N) f Φ0 s z z'|
        ≤ C₂ * (softCutoffScale σ N * sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z z')
          + Real.sqrt (softCutoffScale σ N) * sdyE 2 (softCutoffScale σ N) (sdyX (Φ N) s z z')
          + Real.sqrt (softCutoffScale σ N)))
    (hXm : ∀ N (hN : N₀ ≤ N), ∀ s ∈ softTimeInterval T,
      Measurable (Function.uncurry fun z z' : Phase => sdyX (Φ N) s z z'))
    (hWm : ∀ N (hN : N₀ ≤ N), ∀ s ∈ softTimeInterval T,
      Measurable (Function.uncurry fun z z' : Phase =>
        sdyW χ (softCutoffScale σ N) (fd N) (Φ N) s z z'))
    (hrow2a : ∀ N (hN : N₀ ≤ N), ∀ s ∈ softTimeInterval T, ∀ w : Phase,
      ∫ z, sdyE 2 (softCutoffScale σ N) (sdyX (Φ N) s w z) ∂(vlasovMeasure f 0) ≤ C₃)
    (hrow2b : ∀ N (hN : N₀ ≤ N), ∀ s ∈ softTimeInterval T, ∀ z : Phase,
      ∫ w, sdyE 2 (softCutoffScale σ N) (sdyX (Φ N) s w z) ∂(vlasovMeasure f 0) ≤ C₃)
    (hrow3a : ∀ N (hN : N₀ ≤ N), ∀ s ∈ softTimeInterval T, ∀ w : Phase,
      ∫ z, sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s w z) ∂(vlasovMeasure f 0)
        ≤ C₃ * (1 + Real.log (1 / softCutoffScale σ N)))
    (hrow3b : ∀ N (hN : N₀ ≤ N), ∀ s ∈ softTimeInterval T, ∀ z : Phase,
      ∫ w, sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s w z) ∂(vlasovMeasure f 0)
        ≤ C₃ * (1 + Real.log (1 / softCutoffScale σ N))) :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ K : ℝ, 0 ≤ K ∧ ∃ N₁ : ℕ, ∀ N : ℕ, ∀ hN : N₀ ≤ N, N₁ ≤ N →
        ∃ w : ℝ, 0 ≤ w ∧ w ≤ C₄ * δ ^ ((1 : ℝ) / 4) ∧
          LeadFamily (O N hN).Tt (fun s => (O N hN).U s 0) T M K w := by
  have hσ : 0 < σ := h.hσ0
  have hT0 : 0 < T0 := h.hT0
  have hf : SoftProfileCoulomb T0 f := h.limitingLegacy
  have hΦ' : SoftVlasovFrameFields T0 f Φ0 := softVlasovFrameFields_of_isSoftVlasovFrameOn hΦ0
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  have hT1 : T ≤ 1 := hTT0.trans (min_le_left _ _)
  have hTT0' : T ≤ T0 := hTT0.trans (min_le_right _ _)
  have h0T : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hT.le⟩
  have hTsub : ∀ s ∈ softTimeInterval T, s ∈ softTimeInterval T0 :=
    fun s hs => ⟨hs.1, hs.2.trans hTT0'⟩
  obtain ⟨CY, hCY0, hCY⟩ := M6.m4_Kx_bound hf hΦ' hT0 h.cutoff
  obtain ⟨CR, hCR0, hCR⟩ := sdf_R_S4 (abs_nonneg C₂) (abs_nonneg C₃)
  obtain ⟨Csp, hCsp0, hsp⟩ := sdf_split' hf hT0 h.cutoff hΦ0
  have hC₁0 : 0 ≤ C₁ := le_trans (norm_nonneg _) ((O N₀ le_rfl).U_norm 0 h0T 0 h0T)
  -- the split at any scale `δ`, with the remainder bound of the difference kernel
  have hkey : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, ∀ hN : N₀ ≤ N, 1 ≤ N →
      softCutoffScale σ N ≤ δ → ∀ s ∈ softTimeInterval T,
      ∃ P R : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0),
        (O N hN).Tt s = P + R ∧ (∃ h : IsHilbertSchmidt P, hsNorm P h ≤ K) ∧
        (∃ h : IsSchatten4 R, schatten4Norm R h ≤
          Csp * δ ^ ((1 : ℝ) / 4)
            + CR * softCutoffScale σ N ^ ((1 : ℝ) / 8) * (1 + Real.log (1 / softCutoffScale σ N))) := by
    intro δ hδ0 hδ1
    obtain ⟨K, hK0, hKb⟩ := hsp δ hδ0 hδ1
    refine ⟨K, hK0, ?_⟩
    intro N hN hN1 hdδ s hs
    obtain ⟨hd0, hd1⟩ := sdfam_cut_le_one hσ hN1
    have hsT0 := hTsub s hs
    have hℓ : 0 ≤ Real.log (1 / softCutoffScale σ N) :=
      Real.log_nonneg ((one_le_div hd0).mpr hd1)
    -- the kernels: `W` of the family, `Y` of the limit, `Δ = W - Y`
    set d := softCutoffScale σ N with hd_def
    let Y : Phase → Phase → ℝ := fun z z' => sdyW χ d f Φ0 s z z'
    let W : Phase → Phase → ℝ := fun z z' => sdyW χ d (fd N) (Φ N) s z z'
    let Δ : Phase → Phase → ℝ := fun z z' => W z z' - Y z z'
    have hYm : Measurable (Function.uncurry Y) :=
      ecm1_reg_pulled_measurable hf hΦ' hT0 h.cutoff hd0 hsT0
    have hΔm : Measurable (Function.uncurry Δ) := (hWm N hN s hs).sub hYm
    have hΔS : ∀ z z' : Phase, |Δ z z'| ≤ |C₂| * (d * sdyE 3 d (sdyX (Φ N) s z z')
        + Real.sqrt d * sdyE 2 d (sdyX (Φ N) s z z') + Real.sqrt d) := by
      intro z z'
      have hb := hR N hN s hs z z'
      have hE2 := sdfam_E_bounds hd0 (sdyX (Φ N) s z z')
      have hS0 : 0 ≤ d * sdyE 3 d (sdyX (Φ N) s z z') + Real.sqrt d * sdyE 2 d (sdyX (Φ N) s z z')
          + Real.sqrt d :=
        add_nonneg (add_nonneg (mul_nonneg hd0.le hE2.2.2.1) (mul_nonneg (Real.sqrt_nonneg _) hE2.1))
          (Real.sqrt_nonneg _)
      have hC : C₂ * (d * sdyE 3 d (sdyX (Φ N) s z z') + Real.sqrt d * sdyE 2 d (sdyX (Φ N) s z z')
          + Real.sqrt d) ≤ |C₂| * (d * sdyE 3 d (sdyX (Φ N) s z z') + Real.sqrt d * sdyE 2 d (sdyX (Φ N) s z z')
          + Real.sqrt d) := mul_le_mul_of_nonneg_right (le_abs_self _) hS0
      exact hb.trans hC
    have hΔb : ∀ z z' : Phase, |Δ z z'| ≤ |C₂| * (3 * (d ^ 3)⁻¹) := fun z z' =>
      (hΔS z z').trans (sdfam_R_envelope hd0 hd1 C₂ (sdyX (Φ N) s z z'))
    have hYb : ∀ z z' : Phase, |Y z z'| ≤ CY / d ^ 2 := fun z z' => hCY d hd0 hd1 s hsT0 z z'
    have hWb : ∀ z z' : Phase, |W z z'| ≤ CY / d ^ 2 + |C₂| * (3 * (d ^ 3)⁻¹) := by
      intro z z'
      have e : W z z' = Y z z' + Δ z z' := by simp only [Δ]; ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add (hYb z z') (hΔb z z'))
    have hℓ1 : 0 ≤ 1 + Real.log (1 / d) := by linarith
    have hrows2a : ∀ w : Phase, ∫ z, sdyE 2 d (sdyX (Φ N) s w z) ∂(vlasovMeasure f 0) ≤ |C₃| :=
      fun w => (hrow2a N hN s hs w).trans (le_abs_self _)
    have hrows2b : ∀ z : Phase, ∫ w, sdyE 2 d (sdyX (Φ N) s w z) ∂(vlasovMeasure f 0) ≤ |C₃| :=
      fun z => (hrow2b N hN s hs z).trans (le_abs_self _)
    have hrows3a : ∀ w : Phase, ∫ z, sdyE 3 d (sdyX (Φ N) s w z) ∂(vlasovMeasure f 0)
        ≤ |C₃| * (1 + Real.log (1 / d)) := fun w =>
      (hrow3a N hN s hs w).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hℓ1)
    have hrows3b : ∀ z : Phase, ∫ w, sdyE 3 d (sdyX (Φ N) s w z) ∂(vlasovMeasure f 0)
        ≤ |C₃| * (1 + Real.log (1 / d)) := fun z =>
      (hrow3b N hN s hs z).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hℓ1)
    obtain ⟨TΔ, hrepΔ, hTΔ⟩ := hCR (vlasovMeasure f 0) d (Real.log (1 / d))
      (fun z z' => sdyX (Φ N) s z z') Δ hd0 hd1 hℓ (hXm N hN s hs) hΔm hΔS hrows2a hrows2b
      hrows3a hrows3b
    -- the operator of `W` minus the operator of `Δ` represents `Y`
    have hrepW : RepresentsIntegralOperator (fun z z' => sdyW χ d (fd N) (Φ N) s z z')
        ((O N hN).Tt s) := (O N hN).T_rep s hs
    have hrepSub := sdfam_rep_sub (K1 := W) (K2 := Δ) (T1 := (O N hN).Tt s) (T2 := TΔ)
      (hWm N hN s hs) hΔm hWb hΔb hrepW hrepΔ
    have hYeq : (fun z z' => W z z' - Δ z z') = Y := by
      funext z z'
      simp only [Δ]
      ring
    rw [hYeq] at hrepSub
    obtain ⟨P, R0, hPR, hP, hR0⟩ := hKb d hd0 hdδ s hsT0 ((O N hN).Tt s - TΔ) hrepSub
    have hTeq : (O N hN).Tt s = P + (R0 + TΔ) := by
      rw [← sub_add_cancel ((O N hN).Tt s) TΔ, hPR]
      abel
    obtain ⟨hR0s, hR0b⟩ := hR0
    obtain ⟨hTs, hTb⟩ := hTΔ
    obtain ⟨hs4, hs4b⟩ := sdfam_s4_add hR0s hTs
    refine ⟨P, R0 + TΔ, hTeq, hP, ⟨hs4, ?_⟩⟩
    linarith
  -- uniform constants: `MT` bounds the Schatten-4 norm of every `Tt s` (split at scale `1`)
  obtain ⟨K1, hK10, hK1⟩ := hkey 1 one_pos le_rfl
  obtain ⟨MT, hMTdef⟩ : ∃ MT : ℝ, MT = K1 + Csp + 17 * CR := ⟨_, rfl⟩
  have hMT0 : 0 ≤ MT := by rw [hMTdef]; linarith
  have hMT_bound : ∀ N (hN : N₀ ≤ N), 1 ≤ N → ∀ s ∈ softTimeInterval T,
      ∃ h : IsSchatten4 ((O N hN).Tt s), schatten4Norm ((O N hN).Tt s) h ≤ MT := by
    intro N hN hN1 s hs
    obtain ⟨hd0, hd1⟩ := sdfam_cut_le_one hσ hN1
    obtain ⟨P, R, hTeq, ⟨hPh, hPb⟩, ⟨hRs, hRb⟩⟩ := hK1 N hN hN1 hd1 s hs
    obtain ⟨hP4, hP4b⟩ := sdfam_hs_schatten4 hPh
    obtain ⟨hS, hSb⟩ := sdfam_s4_add hP4 hRs
    simp only [Real.one_rpow, mul_one] at hRb
    have hlog := sdfam_log_bound hd0 hd1
    have hq : softCutoffScale σ N ^ ((1 : ℝ) / 16) ≤ 1 :=
      Real.rpow_le_one hd0.le hd1 (by norm_num)
    have h17 : CR * softCutoffScale σ N ^ ((1 : ℝ) / 8)
        * (1 + Real.log (1 / softCutoffScale σ N)) ≤ CR * 17 := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hlog hCR0).trans
        (mul_le_mul_of_nonneg_left (by linarith) hCR0)
    rw [hTeq]
    refine ⟨hS, ?_⟩
    rw [hMTdef]
    linarith
  have hT4 : ∀ N (hN : N₀ ≤ N), 1 ≤ N → ∀ s ∈ softTimeInterval T,
      ∃ h : IsSchatten4 ((O N hN).Tt s), schatten4Norm ((O N hN).Tt s) h ≤ MT := hMT_bound
  -- the constant `M`
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 1 + C₁ + MT + MT * C₁ := ⟨_, rfl⟩
  have hMC : 0 ≤ MT * C₁ := mul_nonneg hMT0 hC₁0
  have hM1 : 1 ≤ M := by rw [hMdef]; linarith
  have hCM : C₁ ≤ M := by rw [hMdef]; linarith
  have hMTM : MT ≤ M := by rw [hMdef]; linarith
  have hMCM : MT * C₁ ≤ M := by rw [hMdef]; linarith
  refine ⟨M, hM1, Csp + CR, add_nonneg hCsp0 hCR0, ?_⟩
  intro δ hδ0 hδ1
  obtain ⟨K, hK0, hKb⟩ := hkey δ hδ0 hδ1
  have hE1 : ∀ᶠ N : ℕ in atTop, softCutoffScale σ N < δ :=
    (tendsto_order.1 (sdfam_cut_tendsto hσ)).2 δ hδ0
  have hE2 : ∀ᶠ N : ℕ in atTop, softCutoffScale σ N ^ ((1 : ℝ) / 16) < δ ^ ((1 : ℝ) / 4) / 17 :=
    (tendsto_order.1 (sdfam_cut16_tendsto hσ)).2 _
      (div_pos (Real.rpow_pos_of_pos hδ0 _) (by norm_num))
  have hE3 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hE1.and (hE2.and hE3))
  refine ⟨K, hK0, N₁, ?_⟩
  intro N hN hNN₁
  obtain ⟨hdδ, hd16, hN1⟩ := hN₁ N hNN₁
  obtain ⟨hd0, hd1⟩ := sdfam_cut_le_one hσ hN1
  have hl := sdfam_log_bound hd0 hd1
  have hbound : CR * softCutoffScale σ N ^ ((1 : ℝ) / 8)
      * (1 + Real.log (1 / softCutoffScale σ N)) ≤ CR * δ ^ ((1 : ℝ) / 4) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hCR0
  refine ⟨(Csp + CR) * δ ^ ((1 : ℝ) / 4),
    mul_nonneg (add_nonneg hCsp0 hCR0) (Real.rpow_nonneg hδ0.le _), le_rfl, ?_⟩
  have hUc : ContinuousOn (fun s : ℝ => (O N hN).U s 0) (softTimeInterval T) :=
    (O N hN).U_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, h0T⟩)
  have hUcx : ∀ x : Lp ℝ 2 (vlasovMeasure f 0),
      ContinuousOn (fun s : ℝ => (O N hN).U s 0 x) (softTimeInterval T) :=
    fun x => hUc.clm_apply continuousOn_const
  have hVeq : ∀ s ∈ softTimeInterval T, ∀ x : Lp ℝ 2 (vlasovMeasure f 0),
      (O N hN).U s 0 x = x - ∫ r in (0 : ℝ)..s, (O N hN).Tt r ((O N hN).U r 0 x) :=
    fun s hs x => (O N hN).prop.integral_eq 0 h0T s hs x
  have hT4c : ∀ s (hs : s ∈ softTimeInterval T), IsSchatten4 ((O N hN).Tt s) :=
    fun s hs => (hT4 N hN hN1 s hs).choose
  have hT4cb : ∀ s (hs : s ∈ softTimeInterval T),
      schatten4Norm ((O N hN).Tt s) (hT4c s hs) ≤ MT :=
    fun s hs => (hT4 N hN hN1 s hs).choose_spec
  have hdu := sdfam_duhamel_S4 T MT C₁ (O N hN).Tt (fun s => (O N hN).U s 0) hT hMT0 hC₁0
    (O N hN).T_cont hUcx hVeq hT4c hT4cb (fun s hs => (O N hN).U_norm s hs 0 h0T)
  refine
    { tau_pos := hT
      tau_le := by linarith
      one_le := hM1
      K_nonneg := hK0
      w_nonneg := mul_nonneg (add_nonneg hCsp0 hCR0) (Real.rpow_nonneg hδ0.le _)
      T_cont := (O N hN).T_cont
      U_cont := hUcx
      U_eq := hVeq
      U_bd := fun s hs => ((O N hN).U_norm s hs 0 h0T).trans hCM
      U_lower := by
        intro s hs x
        have hc := (O N hN).prop.composition 0 h0T s hs 0 h0T
        have hid := (O N hN).prop.identity 0 h0T
        have hx : (O N hN).U 0 s ((O N hN).U s 0 x) = x := by
          have := congrArg (fun L : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) =>
            L x) (hc.trans hid)
          simpa using this
        calc ‖x‖ = ‖(O N hN).U 0 s ((O N hN).U s 0 x)‖ := by rw [hx]
          _ ≤ ‖(O N hN).U 0 s‖ * ‖(O N hN).U s 0 x‖ := ((O N hN).U 0 s).le_opNorm _
          _ ≤ C₁ * ‖(O N hN).U s 0 x‖ :=
              mul_le_mul_of_nonneg_right ((O N hN).U_norm 0 h0T s hs) (norm_nonneg _)
          _ ≤ M * ‖(O N hN).U s 0 x‖ := mul_le_mul_of_nonneg_right hCM (norm_nonneg _)
      T_four := fun s hs => by
        obtain ⟨h, hb⟩ := hT4 N hN hN1 s hs
        exact ⟨h, hb.trans hMTM⟩
      T_four_adj := fun s hs => by
        obtain ⟨h, hb⟩ := hT4 N hN hN1 s hs
        refine ⟨sd_isSchatten4_adjoint _ h, ?_⟩
        rw [sd_schatten4Norm_adjoint_eq _ h]
        exact hb.trans hMTM
      X_four := fun s hs => by
        obtain ⟨⟨h, hb⟩, _⟩ := hdu s hs
        exact ⟨h, hb.trans (mul_le_mul_of_nonneg_right hMCM hs.1)⟩
      X_four_adj := fun s hs => by
        obtain ⟨_, ⟨h, hb⟩⟩ := hdu s hs
        exact ⟨h, hb.trans (mul_le_mul_of_nonneg_right hMCM hs.1)⟩
      split := fun s hs => by
        obtain ⟨P, R, hT', hP, ⟨hR, hRb⟩⟩ := hKb N hN hN1 hdδ.le s hs
        have e : (Csp + CR) * δ ^ ((1 : ℝ) / 4) = Csp * δ ^ ((1 : ℝ) / 4) + CR * δ ^ ((1 : ℝ) / 4) := by
          ring
        exact ⟨P, R, hT', hP, ⟨hR, hRb.trans (by linarith [hbound, e])⟩⟩ }

end RieszChaos.ProofsB
