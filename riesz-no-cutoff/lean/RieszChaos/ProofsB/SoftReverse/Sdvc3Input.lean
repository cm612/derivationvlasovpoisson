module

public import RieszChaos.ProofsB.SoftReverse.Sdvc1Fam
public import RieszChaos.ProofsB.SoftReverse.Sdvc2Aux
public import RieszChaos.ProofsB.SoftReverse.Sdvd0Stmt
public import RieszChaos.ProofsB.SoftReverse.Sdvb1Dyn
public import RieszChaos.ProofsB.SoftReverse.Sdv4Rev
public import RieszChaos.ProofsB.SoftReverse.SdgRow
public import RieszChaos.ProofsB.SoftReverse.Sdk2Ker
public import RieszChaos.ProofsB.SoftReverse.SdySetup
public import RieszChaos.ProofsB.SoftReverse.SdyReverse
public import RieszChaos.ProofsB.SoftReverse.SdvaDensity
public import RieszChaos.ProofsB.SoftVlasovFrameCore

/-! # A2, A3: the total-variation input `sdvb_input` from `SdvRemStmt`, `SdvTailStmt` and the
profile comparison (prefix `sdvc_`) -/

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped InnerProduct RealInnerProductSpace
open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- The profile comparison (`hR`) for every setup, frames on `[0,T0]` and uniform data on `[0,T]`
(the form of `sdpr_hR`, without its `hflow` and `hscore` hypotheses). -/
def SdvProfileComparison : Prop :=
  ∀ (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds) (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
    (_h : SoftSetup σ T0 χ B f fd) (Φ0 : ℝ → ℝ → Phase → Phase), IsSoftVlasovFrameOn T0 f Φ0 →
    ∀ Φ : ℕ → ℝ → ℝ → Phase → Phase,
      (∀ N : ℕ, 1 ≤ N → sun_KernelSoftVlasovFrameOn
        (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) (Φ N)) →
    ∀ (T : ℝ), 0 < T → T ≤ T0 → ∀ C : ℝ,
      (∀ N : ℕ, 1 ≤ N → SdyData C (softCutoffScale σ N) T χ (fd N) (Φ N)) →
      ∃ (C₁ : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
        |sdyW χ (softCutoffScale σ N) (fd N) (Φ N) s z z'
            - sdyW χ (softCutoffScale σ N) f Φ0 s z z'|
          ≤ C₁ * (softCutoffScale σ N
              * sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z z')
            + Real.sqrt (softCutoffScale σ N)
              * sdyE 2 (softCutoffScale σ N) (sdyX (Φ N) s z z')
            + Real.sqrt (softCutoffScale σ N))

/-- The `L²` norm of the two-point kernel from the row bound of `sdg_row`. -/
lemma sdvc_Ak_sq_le {C' d T t M : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : ℝ → Phase → Phase → ℝ} (O : SdyOps C' d T μ W) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hrow : ∀ z : Phase, ∫ z', (O.P 0 t z z') ^ 2 ∂μ ≤ M) :
    ∫ p, (sdfcAk O t p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ M := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, ht0.trans htT⟩
  have ht : t ∈ softTimeInterval T := ⟨ht0, htT⟩
  have hm : Measurable (fun p : Phase × Phase => (sdfcAk O t p.1 p.2) ^ 2) :=
    ((O.P_C1 0 h0 t ht).continuous.neg.measurable).pow_const 2
  have hint : Integrable (fun p : Phase × Phase => (sdfcAk O t p.1 p.2) ^ 2) (μ.prod μ) := by
    refine Integrable.of_bound hm.aestronglyMeasurable ((C' / d) ^ 2)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    show |(-O.P 0 t p.1 p.2)| ≤ C' / d
    rw [abs_neg]
    exact O.P_sup 0 h0 t ht p.1 p.2
  rw [integral_prod _ hint]
  have hinner : ∀ z : Phase, ∫ z', (sdfcAk O t z z') ^ 2 ∂μ ≤ M := fun z => by
    simpa only [sdfcAk, neg_sq] using hrow z
  calc ∫ z, ∫ z', (sdfcAk O t z z') ^ 2 ∂μ ∂μ
      ≤ ∫ _z, M ∂μ :=
        integral_mono hint.integral_prod_left (integrable_const M) hinner
    _ = M := by simp

lemma sdvc_hsNorm_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A A' : H →L[ℝ] H} (e : A = A') (h : IsHilbertSchmidt A)
    (h' : IsHilbertSchmidt A') : hsNorm A h = hsNorm A' h' := by
  subst e; rfl

lemma sdvc_famA_eq {μ : Measure Phase} (U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) (t : ℝ) :
    famA (fun s => U s 0) t = A_t_R U t := by
  unfold famA A_t_R P_R
  rw [neg_sub]

/-- **A3.** `sdvb_input`: the total-variation input from the two probabilistic clauses
(`SdvRemStmt`, `SdvTailStmt`) and the profile comparison. -/
theorem sdvc_input (hRem : SdvRemStmt) (hTail : SdvTailStmt) (hR : SdvProfileComparison) :
    SdvInputStmt := by
  intro σ T0 χ B hσ0 hσ hT0 hχ
  -- the constants (A2)
  obtain ⟨C₀, hC₀1, hsetup⟩ := sdy_of_setup χ B hσ0 hσ hT0 hχ
  obtain ⟨C₁, hops⟩ := sdk2_ops C₀
  obtain ⟨CO, hCOdef⟩ : ∃ CO : ℝ, CO = max C₁ 1 := ⟨_, rfl⟩
  have hCO1 : 1 ≤ CO := hCOdef ▸ le_max_right _ _
  have hC₁CO : C₁ ≤ CO := hCOdef ▸ le_max_left _ _
  obtain ⟨Cr, hCrdef⟩ : ∃ Cr : ℝ, Cr = sdv4_Cr C₀ CO := ⟨_, rfl⟩
  have hCr0 : 0 ≤ Cr := hCrdef ▸ (sdg_row C₀ CO).choose_spec.1
  have hrowg := (sdg_row C₀ CO).choose_spec.2
  rw [show (sdg_row C₀ CO).choose = Cr from hCrdef.symm] at hrowg
  obtain ⟨C', hC'def⟩ : ∃ C' : ℝ, C' = sdv3_Cp CO Cr := ⟨_, rfl⟩
  have hC'1 : 1 ≤ C' := by
    rw [hC'def]; unfold sdv3_Cp
    linarith [abs_nonneg CO, abs_nonneg Cr]
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = C₀ + C' + 2 * Cr := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hCdef]; linarith
  have hC₀C : C₀ ≤ C := by rw [hCdef]; linarith
  have hC'C : C' ≤ C := by rw [hCdef]; linarith
  have hCrC : 2 * Cr ≤ C := by rw [hCdef]; linarith
  have hC1 : 1 ≤ C := hC₀1.trans hC₀C
  obtain ⟨TR, hTR, hRem'⟩ := hRem σ T0 χ B hσ0 hσ hT0 hχ
  obtain ⟨TT, hTT, hTail'⟩ := hTail σ T0 χ B hσ0 hσ hT0 hχ
  have hL : 0 < RieszChaos.LimJ.limT T0 B := RieszChaos.LimJ.limT_pos B hT0
  have hb1 : 0 < 1 / (9 * C) := by positivity
  have hb2 : 0 < 1 / (20000 * σ * C) := by positivity
  refine ⟨min (min 1 (RieszChaos.LimJ.limT T0 B))
      (min (min (1 / (9 * C)) (1 / (20000 * σ * C))) (min TR TT)),
    lt_min (lt_min one_pos hL) (lt_min (lt_min hb1 hb2) (lt_min hTR hTT)),
    fun T hT hTT₂ hTT0 f fd h S hS => ?_⟩
  have hT1 : T ≤ 1 := hTT₂.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hTlim : T ≤ RieszChaos.LimJ.limT T0 B :=
    hTT₂.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hT9 : T ≤ 1 / (9 * C) :=
    hTT₂.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hTσ : T ≤ 1 / (20000 * σ * C) :=
    hTT₂.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hTTR : T ≤ TR :=
    hTT₂.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hTTT : T ≤ TT :=
    hTT₂.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hCT9 : C * T ≤ 1 / 9 := by
    have := mul_le_mul_of_nonneg_left hT9 hC0.le
    have e : C * (1 / (9 * C)) = 1 / 9 := by field_simp
    linarith
  have hCTσ : C * T * σ ≤ 1 / 20000 := by
    have := mul_le_mul_of_nonneg_left hTσ (mul_nonneg hC0.le hσ0.le)
    have e : C * σ * (1 / (20000 * σ * C)) = 1 / 20000 := by field_simp
    have e2 : C * T * σ = C * σ * T := by ring
    linarith
  have h4C : 4 * C * T ≤ 1 := by nlinarith
  have h4C₀ : 4 * C₀ * T ≤ 1 := by nlinarith
  -- frames and data
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℝ → ℝ → Phase → Phase, ∀ N, sun_KernelSoftVlasovFrameOn
      (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) (Φ N) :=
    ⟨fun N => (sun_exists_regularisedFrame h N).choose,
      fun N => (sun_exists_regularisedFrame h N).choose_spec⟩
  have hD : ∀ N : ℕ, 1 ≤ N → SdyData C₀ (softCutoffScale σ N) T χ (fd N) (Φ N) :=
    fun N hN => hsetup T hT hTT0 h4C₀ f fd h N hN (Φ N) (hΦ N)
  have hFam : SdvdFam σ T0 χ B T C f fd S Φ :=
    ⟨hS, fun N hN => sdvc_data_mono (hD N hN) hC₀C h4C⟩
  -- forward operators
  have hOne : ∀ N : ℕ, 1 ≤ N → Nonempty (SdyOps CO (softCutoffScale σ N) T
      (vlasovMeasure (fd N) 0) (sdyW χ (softCutoffScale σ N) (fd N) (Φ N))) := by
    intro N hN
    obtain ⟨O⟩ := hops _ _ _ _ _ (hD N hN)
    exact ⟨sdvc_ops_mono O hC₁CO (hD N hN).d_pos.le⟩
  let O : ∀ N : ℕ, 1 ≤ N → SdyOps CO (softCutoffScale σ N) T
      (vlasovMeasure (fd N) 0) (sdyW χ (softCutoffScale σ N) (fd N) (Φ N)) :=
    fun N hN => Classical.choice (hOne N hN)
  -- reversed operators
  have hOtne : ∀ (N : ℕ) (t : ℝ), t ∈ Ioc 0 T → Nonempty (SdyOps CO (softCutoffScale σ N) t
      (vlasovMeasure (sdyRevG t (fd N)) 0)
      (sdyW χ (softCutoffScale σ N) (sdyRevG t (fd N)) (sdyRevΦ t (Φ N)))) := by
    intro N t ht
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · have hd0 : softCutoffScale σ N = 0 := by rw [h0]; exact softCutoffScale_zero hσ0
      rw [hd0]
      exact sdvc_dummy_ops CO t hCO1 _ _ (fun s z z' => sdvc_W_zero _ _ _ s z z')
    · have hr := sdy_reverse (hD N h0) ht.1 ht.2
      obtain ⟨Ot⟩ := hops _ _ _ _ _ hr
      exact ⟨sdvc_ops_mono Ot hC₁CO hr.d_pos.le⟩
  let Ot : ∀ (N : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 T), SdyOps CO (softCutoffScale σ N) t
      (vlasovMeasure (sdyRevG t (fd N)) 0)
      (sdyW χ (softCutoffScale σ N) (sdyRevG t (fd N)) (sdyRevΦ t (Φ N))) :=
    fun N t ht => Classical.choice (hOtne N t ht)
  -- profile comparison and thresholds
  obtain ⟨Φ0, hΦ0⟩ : ∃ Φ0, IsSoftVlasovFrameOn T0 f Φ0 := by
    obtain ⟨Φ0, h0⟩ := softVlasovFrame_fields h.limitingLegacy h.hT0
    exact ⟨Φ0,
      { identity := h0.identity
        composition := h0.composition
        contDiffOn := h0.contDiffOn
        contDiffOn_backward := h0.contDiffOn_backward
        deriv := h0.deriv
        pushes_measure := h0.pushes_measure
        pushes_measure_backward := h0.pushes_measure_backward }⟩
  obtain ⟨CR, NR, hRN⟩ := hR σ T0 χ B f fd h Φ0 hΦ0 Φ (fun N _ => hΦ N) T hT hTT0 C₀ hD
  obtain ⟨Nℓ, hNℓ⟩ := eventually_atTop.1
    ((tendsto_softLogScale_atTop hσ0).eventually_ge_atTop 1)
  obtain ⟨N₀, hN₀def⟩ : ∃ N₀ : ℕ, N₀ = max (max 2 NR) Nℓ := ⟨_, rfl⟩
  have hN₀2 : 2 ≤ N₀ := by rw [hN₀def]; exact (le_max_left 2 NR).trans (le_max_left _ _)
  have hN₀R : NR ≤ N₀ := by rw [hN₀def]; exact (le_max_right 2 NR).trans (le_max_left _ _)
  have hN₀ℓ : Nℓ ≤ N₀ := by rw [hN₀def]; exact le_max_right _ _
  have hN1 : ∀ N : ℕ, N₀ ≤ N → 1 ≤ N := fun N hN => by omega
  have hℓ1 : ∀ N : ℕ, N₀ ≤ N → 1 ≤ softLogScale σ N := fun N hN => hNℓ N (hN₀ℓ.trans hN)
  have hNσ : ∀ N : ℕ, N₀ ≤ N → 1 ≤ (N : ℝ) ^ σ := fun N hN =>
    Real.one_le_rpow (by exact_mod_cast hN1 N hN) hσ0.le
  have hsup : ∀ N : ℕ, C' / softCutoffScale σ N = C' * (N : ℝ) ^ σ := fun N => by
    unfold softCutoffScale
    rw [Real.rpow_neg (Nat.cast_nonneg N), div_inv_eq_mul]
  -- forward rows
  have hrowF : ∀ (N : ℕ) (hN : N₀ ≤ N) (t : ℝ), t ∈ softTimeInterval T →
      ∀ z : Phase, ∫ z', ((O N (hN1 N hN)).P 0 t z z') ^ 2 ∂(vlasovMeasure (fd N) 0)
        ≤ Cr * t * (1 + softLogScale σ N) := by
    intro N hN t ht z
    have h0T : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hT.le⟩
    have := (hrowg _ _ _ _ _ (hD N (hN1 N hN)) (O N (hN1 N hN)) 0 h0T t ht ht.1 z).1
    rw [sub_zero] at this
    exact this
  -- the setup of the reversed term
  let St : ∀ (N : ℕ) (_hN : N₀ ≤ N) (t : ℝ) (_ht : t ∈ Ioc 0 T),
      Sdv3Setup C₀ CO CO Cr (softCutoffScale σ N) T t χ (fd N) (Φ N) := fun N hN t ht =>
    { hD := hD N (hN1 N hN)
      h0 := ht.1
      ht := ht.2
      O := O N (hN1 N hN)
      Ot := Ot N t ht
      ℓ := softLogScale σ N
      hℓ := hℓ1 N hN
      hrow := fun s hs u hu hsu z =>
        (hrowg _ _ _ _ _ (sdy_reverse (hD N (hN1 N hN)) ht.1 ht.2) (Ot N t ht) s hs u hu hsu
          z).1 }
  -- the reversed kernel terms
  have hℓ0 : ∀ N : ℕ, N₀ ≤ N → 0 ≤ softLogScale σ N := fun N hN =>
    zero_le_one.trans (hℓ1 N hN)
  let hpos : ∀ (N : ℕ) (hN : N₀ ≤ N) (t : ℝ) (ht : t ∈ Ioc 0 T),
      RvsRevKernel (vlasovMeasure (fd N) t) (softLogScale σ N) (C * (N : ℝ) ^ σ) C (C * t) :=
    fun N hN t ht =>
      sdvc_weaken (sdv3_term (St N hN t ht))
        (by
          rw [← hC'def, hsup N]
          exact mul_le_mul_of_nonneg_right hC'C (zero_le_one.trans (hNσ N hN)))
        (by
          rw [← hC'def]
          exact mul_le_mul_of_nonneg_right hC'C (hℓ0 N hN))
        (by
          rw [← hC'def]
          exact mul_le_mul_of_nonneg_right hC'C ht.1.le)
  let hzero : ∀ (N : ℕ) (_hN : N₀ ≤ N) (t : ℝ) (_ht : 0 ≤ t),
      RvsRevKernel (vlasovMeasure (fd N) t) (softLogScale σ N) (C * (N : ℝ) ^ σ) C (C * t) :=
    fun N hN t ht =>
      sdvc_weaken (sdv3_zeroTerm (vlasovMeasure (fd N) t) (softLogScale σ N) C (C * t)
          (hℓ0 N hN) hC0.le (mul_nonneg hC0.le ht))
        (le_mul_of_one_le_right hC0.le (hNσ N hN)) le_rfl le_rfl
  let K : (N : ℕ) → (t : ℝ) → Option (RvsRevKernel (vlasovMeasure (fd N) t)
      (softLogScale σ N) (C * (N : ℝ) ^ σ) C (C * t)) := fun N t =>
    if hn : N₀ ≤ N ∧ t ∈ softTimeInterval T then
      if h0 : 0 < t then some (hpos N hn.1 t ⟨h0, hn.2.2⟩) else some (hzero N hn.1 t hn.2.1)
    else none
  have hKex : ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ softTimeInterval T, ∃ r, K N t = some r := by
    intro N hN t ht
    have hn : N₀ ≤ N ∧ t ∈ softTimeInterval T := ⟨hN, ht⟩
    by_cases h0 : 0 < t
    · exact ⟨hpos N hN t ⟨h0, ht.2⟩, by simp only [K, dite_eq_left hn, dite_eq_left h0]⟩
    · exact ⟨hzero N hN t ht.1, by simp only [K, dite_eq_left hn, dite_eq_right h0]⟩
  have hKcase : ∀ N t r, K N t = some r → N₀ ≤ N ∧ t ∈ softTimeInterval T ∧
      ((∃ (hN : N₀ ≤ N) (ht : t ∈ Ioc 0 T), r = hpos N hN t ht) ∨
        (t = 0 ∧ ∃ (hN : N₀ ≤ N) (ht : 0 ≤ t), r = hzero N hN t ht)) := by
    intro N t r hr
    by_cases hn : N₀ ≤ N ∧ t ∈ softTimeInterval T
    · refine ⟨hn.1, hn.2, ?_⟩
      by_cases h0 : 0 < t
      · simp only [K, dite_eq_left hn, dite_eq_left h0, Option.some.injEq] at hr
        exact Or.inl ⟨hn.1, ⟨h0, hn.2.2⟩, hr.symm⟩
      · simp only [K, dite_eq_left hn, dite_eq_right h0, Option.some.injEq] at hr
        exact Or.inr ⟨le_antisymm (not_lt.1 h0) hn.2.1, hn.1, hn.2.1, hr.symm⟩
    · simp only [K, dite_eq_right hn] at hr
      exact absurd hr (by simp)
  -- the reversed remainder and the link
  let Rt : (N : ℕ) → ℝ → Config N → ℝ := fun N t Z =>
    if ht : t ∈ Ioc 0 T then sdvdRem (S N) (Ot N t ht) Z else 0
  have hlink : SdvRtLink σ T C CO χ fd Φ S K Rt := by
    refine ⟨?_, ?_, ?_⟩
    · intro N t r hr Z
      obtain ⟨hN, -, hcase⟩ := hKcase N t r hr
      rcases hcase with ⟨hN', ht, rfl⟩ | ⟨ht0, hN', ht, rfl⟩
      · have hlog := sdv4_log (St N hN' t ht) (hS N) (hN₀2.trans hN') Z
        have hRt : Rt N t Z = sdv4_R (St N hN' t ht) (S N) Z := by
          simp only [Rt, dite_eq_left ht]
          rfl
        rw [hRt]
        exact hlog
      · subst ht0
        have hRt : Rt N 0 Z = 0 := by
          simp only [Rt]
          rw [dite_eq_right (fun h : (0 : ℝ) ∈ Ioc 0 T => lt_irrefl _ h.1)]
        have hm : RieszChaos.m (hzero N hN' 0 ht).𝒞 = 0 := m_zero
        have hp : pairKernelAverage (hzero N hN' 0 ht).H Z = 0 := by
          show pairKernelAverage (fun _ _ => (0 : ℝ)) Z = 0
          simp [pairKernelAverage]
        have hρ : Real.log (sdvaRho (S N) (fd N) 0 Z) = 0 := by
          unfold sdvaRho pathLogRatio
          rw [Real.log_exp]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [neg_zero, (hS N).zero, (hS N).zero, sub_self]
        rw [hρ, hm, hp, hRt]
        ring
    · intro N Z
      simp only [Rt]
      rw [dite_eq_right (fun h : (0 : ℝ) ∈ Ioc 0 T => lt_irrefl _ h.1)]
    · intro N t ht
      exact ⟨Ot N t ht, fun Z => by simp only [Rt, dite_eq_left ht]⟩
  -- probability of the one-particle law
  have hprob : ∀ N : ℕ, N₀ ≤ N → IsProbabilityMeasure (vlasovMeasure (fd N) 0) := fun N hN =>
    (hD N (hN1 N hN)).prob 0 ⟨le_rfl, hT.le⟩
  -- the Hilbert-Schmidt norm as a kernel integral
  have hHS : ∀ N t r, K N t = some r → ∀ hN : N₀ ≤ N,
      (hsNorm r.D r.hsD) ^ 2
        = ∫ p, (sdfcAk (O N (hN1 N hN)) t p.1 p.2) ^ 2
            ∂((vlasovMeasure (fd N) 0).prod (vlasovMeasure (fd N) 0)) := by
    intro N t r hr hN
    have := hprob N hN
    obtain ⟨-, htT, hcase⟩ := hKcase N t r hr
    obtain ⟨hA, hAeq⟩ := sdfc_hsA_sq (O N (hN1 N hN)) htT.1 htT.2
    rw [← hAeq]
    rcases hcase with ⟨hN', ht, rfl⟩ | ⟨ht0, hN', ht, rfl⟩
    · congr 1
      refine (sdv3_hs (St N hN' t ht)).trans ?_
      exact sdvc_hsNorm_congr (sdvc_famA_eq _ t).symm _ hA
    · subst ht0
      have h0T : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hT.le⟩
      have hz : hsNorm (famA (fun s => (O N (hN1 N hN)).U s 0) 0) hA ^ 2 = 0 := by
        rw [hAeq]
        simp [sdfcAk, (O N (hN1 N hN)).P_diag 0 h0T]
      rw [hz]
      have hD0 : (hzero N hN' 0 ht).D = 0 := rfl
      rw [sdvc_hsNorm_congr hD0 _ isHilbertSchmidt_zero]
      have : hsNorm (0 : Lp ℝ 2 (vlasovMeasure (fd N) 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure (fd N) 0))
          isHilbertSchmidt_zero = 0 := by
        have hres : HasSpectralResolution
            (0 : Lp ℝ 2 (vlasovMeasure (fd N) 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure (fd N) 0)) :=
          hasSpectralResolution_zero
        have h2 := hsNorm_sq_eq_tsum_basis hres.b
          (isHilbertSchmidt_zero : IsHilbertSchmidt
            (0 : Lp ℝ 2 (vlasovMeasure (fd N) 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure (fd N) 0)))
        simp [_root_.zero_apply] at h2
        exact h2
      rw [this]
      ring
  -- the family theorem for the chosen forward operators
  have hfam := sdvc_family h hΦ0 Φ hT hT1 hTT0 hTlim C₀ CR CO N₀
    (fun N hN => hD N (hN1 N hN))
    (fun N hN s hs z z' => hRN N (hN₀R.trans hN) s hs z z')
    (fun N hN => O N (hN1 N hN))
  refine ⟨C, hC0, hCT9, hCTσ, N₀, K, hKex, ?_, ?_, ?_⟩
  · intro N hN t ht r hr
    have := hprob N hN
    rw [hHS N t r hr hN]
    have h1 := sdvc_Ak_sq_le (O N (hN1 N hN)) ht.1 ht.2 (hrowF N hN t ht)
    refine h1.trans ?_
    have hℓ := hℓ1 N hN
    have h2 : Cr * t * (1 + softLogScale σ N) ≤ Cr * t * (2 * softLogScale σ N) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCr0 ht.1)
    have h3 : 2 * Cr * (t * softLogScale σ N) ≤ C * (t * softLogScale σ N) :=
      mul_le_mul_of_nonneg_right hCrC (mul_nonneg ht.1 (hℓ0 N hN))
    calc Cr * t * (1 + softLogScale σ N) ≤ Cr * t * (2 * softLogScale σ N) := h2
      _ = 2 * Cr * (t * softLogScale σ N) := by ring
      _ ≤ C * (t * softLogScale σ N) := h3
      _ = C * t * softLogScale σ N := by ring
  · intro ε hε
    filter_upwards [hfam.1 ε hε, eventually_ge_atTop N₀] with N h1 hN t ht r hr
    rw [hHS N t r hr hN]
    exact h1 hN t ht
  · refine ⟨fun N t => sdvaRho (S N) (fd N) t, ?_, ?_⟩
    · intro N hN t ht
      have := sdva_density (N := N) (hD N (hN1 N hN)) (hS N) ht
      rw [h.same_initial N] at this
      exact this
    · intro ε hε η hη
      have hr1 := hRem' T hT hTTR hTT0 f fd h S C Φ hFam CO K Rt hlink ε hε η hη
      have hr2 := hTail' T hT hTTT hTT0 f fd h S C Φ hFam η hη
      filter_upwards [hr1, hr2] with N h1 h2 t ht r hr
      refine ⟨?_, h2 t ht⟩
      have hNn : N₀ ≤ N := (hKcase N t r hr).1
      have := hprob N hNn
      have hfin : IsFiniteMeasure (particleLaw (S N) (f 0) t) := by
        have h0T : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hT.le⟩
        have hP : IsProbabilityMeasure (oneParticleMeasure (f 0)) := by
          have := (hD N (hN1 N hNn)).prob 0 h0T
          rw [← h.same_initial N]
          exact this
        have := isProbabilityMeasure_particleLaw
          (isProbabilityMeasure_initialProductLaw (N := N) hP) (S N) t
        infer_instance
      refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)) (h1 t ht r hr)
      intro Z hZ
      have e : Real.log (sdvaRho (S N) (fd N) t Z)
            - (-RieszChaos.m r.𝒞 - pairKernelAverage r.H Z)
          = Real.log (sdvaRho (S N) (fd N) t Z)
            + RieszChaos.m r.𝒞 + pairKernelAverage r.H Z := by ring
      show ε < |_|
      rw [← e]
      exact hZ.2

/-- The dynamics input of `theorem_soft` from the forward input, the two probabilistic clauses and
the profile comparison. -/
theorem sdvc_dynamics (hF : SdvFwdStmt) (hRem : SdvRemStmt) (hTail : SdvTailStmt)
    (hR : SdvProfileComparison) : SfcDynamics :=
  sdvb_dynamics hF (sdvc_input hRem hTail hR)

end RieszChaos.ProofsB
