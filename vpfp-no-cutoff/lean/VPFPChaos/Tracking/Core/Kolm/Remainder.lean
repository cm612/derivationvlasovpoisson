module

public import VPFPChaos.Tracking.S2.RefFlow
public import VPFPChaos.Tracking.Core.Kolm.TaylorGen

/-!
# Deterministic flow estimates for the one-step expansion

For a fixed noise path `w`, the fixed-noise flow over `[s, s+h]` from `z = (x, v)` satisfies the
integral equations of the reference flow.  Writing `n r = trkS2_noise ν w s r`, the flow map
`Φ = trkS2_flowMap … s (s+h) z` differs from the first-order approximation
`z + (0, n (s+h)) + h • (v, E s x)` by a remainder bounded by `K₁ (h² + ∫_s^{s+h} ‖n r‖ dr)`
(`trkCK_R_bound`).  The Lipschitz bound `trkCK_E_lip` for `E` comes from the derivative bound.

Main declarations: `trkCK_E_lip`, `trkCK_refField_apply`, `trkCK_flow_eqs`,
`trkCK_flowMap_formula`, `trkCK_R_bound`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.S2
open scoped NNReal

/-- Lipschitz bound for `E` in time and space from a uniform bound on its first derivative on
`[0,T] × Pos`. -/
lemma trkCK_E_lip {T : ℝ} {E : ℝ → Pos → Pos}
    (hS : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2)) {M : ℝ}
    (hM : ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ 1 (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M)
    {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) T) (x y : Pos) :
    ‖E r y - E s x‖ ≤ M * (|r - s| + ‖y - x‖) := by
  set f : ℝ × Pos → Pos := fun p => E p.1 p.2 with hf
  have hS1 : ContDiff ℝ 1 f := hS.of_le (by norm_num)
  have hd : Differentiable ℝ f := hS1.differentiable (by norm_num)
  have hconv : Convex ℝ (Icc (0 : ℝ) T ×ˢ (univ : Set Pos)) :=
    (convex_Icc 0 T).prod convex_univ
  have hbd : ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos), ‖fderiv ℝ f q‖ ≤ M := fun q hq => by
    rw [← norm_iteratedFDeriv_one]
    exact hM q hq
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (s, x) ⟨hs, mem_univ _⟩)
  have hxs : (s, x) ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos) := ⟨hs, mem_univ _⟩
  have hys : (r, y) ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos) := ⟨hr, mem_univ _⟩
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le (fun q _ => hd q) hbd hconv
    hxs hys
  have hn : ‖(r, y) - (s, x)‖ ≤ |r - s| + ‖y - x‖ := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  calc ‖E r y - E s x‖ = ‖f (r, y) - f (s, x)‖ := rfl
    _ ≤ M * ‖(r, y) - (s, x)‖ := key
    _ ≤ M * (|r - s| + ‖y - x‖) := mul_le_mul_of_nonneg_left hn hM0

/-- The transformed reference field on `[s, T]` with clamping removed. -/
lemma trkCK_refField_apply {T ν : ℝ} {E : ℝ → Pos → Pos} (hT : 0 ≤ T)
    (w : C(ℝ≥0, Pos)) (s : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (y : Phase) :
    trkS2_refField T ν E w s r y = (y.2 + trkS2_noise ν w s r, E r y.1) := by
  unfold trkS2_refField
  dsimp only
  rw [trkS2_clamp_eq hT hr]

/-- Integral equations of the chosen reference flow, componentwise, on `[s, T]`. -/
lemma trkCK_flow_eqs {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hE : trkS2_FieldData T C₀ E)
    (hT : 0 ≤ T) (hν : 0 ≤ ν) (w : C(ℝ≥0, Pos)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (z : Phase)
    {u : ℝ} (hu : u ∈ Icc s T) :
    (trkS2_refFlow hE hT hν w s z u).1 =
        z.1 + ∫ r in s..u, ((trkS2_refFlow hE hT hν w s z r).2 + trkS2_noise ν w s r) ∧
      (trkS2_refFlow hE hT hν w s z u).2 =
        z.2 + ∫ r in s..u, E r (trkS2_refFlow hE hT hν w s z r).1 := by
  obtain ⟨hsol, hstart, -⟩ := trkS2_refFlow_spec hE hT hν w hs z
  obtain ⟨-, hcont, hint, heq⟩ := hsol
  have hu' := heq u hu
  rw [hstart] at hu'
  have hsub : ∀ r ∈ uIcc s u, r ∈ Icc (0 : ℝ) T := fun r hr => by
    rw [uIcc_of_le hu.1] at hr
    exact ⟨hs.1.trans hr.1, hr.2.trans hu.2⟩
  have hint' : IntervalIntegrable (fun r => trkS2_refField T ν E w s r
      (trkS2_refFlow hE hT hν w s z r)) volume s u :=
    hint.mono_set (uIcc_subset_uIcc (left_mem_uIcc) (mem_uIcc_of_le hu.1 hu.2))
  have e1 : (∫ r in s..u, trkS2_refField T ν E w s r (trkS2_refFlow hE hT hν w s z r)).1 =
      ∫ r in s..u, ((trkS2_refFlow hE hT hν w s z r).2 + trkS2_noise ν w s r) := by
    rw [trkS2_integral_fst hint']
    exact intervalIntegral.integral_congr fun r hr => by
      rw [trkCK_refField_apply hT w s (hsub r hr)]
  have e2 : (∫ r in s..u, trkS2_refField T ν E w s r (trkS2_refFlow hE hT hν w s z r)).2 =
      ∫ r in s..u, E r (trkS2_refFlow hE hT hν w s z r).1 := by
    rw [trkS2_integral_snd hint']
    exact intervalIntegral.integral_congr fun r hr => by
      rw [trkCK_refField_apply hT w s (hsub r hr)]
  constructor
  · rw [hu', Prod.fst_add, e1]
  · rw [hu', Prod.snd_add, e2]

/-- The chosen flow map is the reference flow evaluated at `s+h`, plus the noise shift. -/
lemma trkCK_flowMap_formula {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hE : trkS2_FieldData T C₀ E)
    (hT : 0 ≤ T) (hν : 0 ≤ ν) (w : C(ℝ≥0, Pos)) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T)
    (ht : t ∈ Icc s T) (z : Phase) :
    trkS2_flowMap hE hT hν w s t z =
      ((trkS2_refFlow hE hT hν w s z t).1,
        (trkS2_refFlow hE hT hν w s z t).2 + trkS2_noise ν w s t) := by
  unfold trkS2_flowMap
  rw [dif_pos ⟨hs, ht⟩]

/-- Integrability of the velocity-field composite along the reference flow. -/
lemma trkCK_flow_int {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hE : trkS2_FieldData T C₀ E)
    (hT : 0 ≤ T) (hν : 0 ≤ ν) (w : C(ℝ≥0, Pos)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (z : Phase)
    {u : ℝ} (hu : u ∈ Icc s T) :
    IntervalIntegrable (fun r => E r (trkS2_refFlow hE hT hν w s z r).1) volume s u := by
  obtain ⟨hsol, -, -⟩ := trkS2_refFlow_spec hE hT hν w hs z
  obtain ⟨-, -, hint, -⟩ := hsol
  have hint' := hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hu.1 hu.2))
  have hsnd := trkS2_intervals_snd hint'
  rw [intervalIntegrable_iff] at hsnd ⊢
  refine hsnd.congr_fun (fun r hr => ?_) measurableSet_uIoc
  have hr' : r ∈ Icc (0 : ℝ) T := by
    have h1 := Set.uIoc_subset_uIcc hr
    rw [uIcc_of_le hu.1] at h1
    exact ⟨hs.1.trans h1.1, h1.2.trans hu.2⟩
  dsimp only
  rw [trkCK_refField_apply hT w s hr']

/-- The one-step remainder: the flow map differs from the first-order approximation
`z + (0, n(s+h)) + h • (v, E s x)` by at most `K₁ (h² + ∫_s^{s+h} ‖n r‖ dr)`. -/
lemma trkCK_R_bound {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hE : trkS2_FieldData T C₀ E)
    (hT : 0 ≤ T) (hν : 0 ≤ ν)
    {M : ℝ}
    (hM : ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ 1 (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M)
    (hS : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (w : C(ℝ≥0, Pos)) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (hh1 : h ≤ 1) (hsT : s + h ≤ T)
    (z : Phase) :
    ‖trkS2_flowMap hE hT hν w s (s + h) z -
        (z + ((0 : Pos), trkS2_noise ν w s (s + h)) + h • (z.2, E s z.1))‖
      ≤ (C₀ + M * (1 + ‖z.2‖ + C₀) + (1 + M)) * (h ^ 2 + ∫ r in s..s + h, ‖trkS2_noise ν w s r‖) := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans (hE.bounded 0 ⟨le_rfl, hT⟩ 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) ⟨⟨le_rfl, hT⟩, mem_univ _⟩)
  have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs, by linarith⟩
  have htI : s + h ∈ Icc s T := ⟨by linarith, hsT⟩
  have hsub : ∀ {r : ℝ}, r ∈ Icc s (s + h) → r ∈ Icc (0 : ℝ) T :=
    fun hr => ⟨hs.trans hr.1, hr.2.trans hsT⟩
  have hIoc : ∀ {r : ℝ}, r ∈ Icc s (s + h) → ∀ x ∈ Set.uIoc s r, x ∈ Icc s (s + h) := by
    intro r hr x hx
    have hx' := Set.uIoc_subset_uIcc hx
    rw [uIcc_of_le hr.1] at hx'
    exact ⟨hx'.1, hx'.2.trans hr.2⟩
  have E1 : ∀ u ∈ Icc s T, (trkS2_refFlow hE hT hν w s z u).1 =
      z.1 + ∫ r in s..u, ((trkS2_refFlow hE hT hν w s z r).2 + trkS2_noise ν w s r) :=
    fun u hu => (trkCK_flow_eqs hE hT hν w hsI z hu).1
  have E2 : ∀ u ∈ Icc s T, (trkS2_refFlow hE hT hν w s z u).2 =
      z.2 + ∫ r in s..u, E r (trkS2_refFlow hE hT hν w s z r).1 :=
    fun u hu => (trkCK_flow_eqs hE hT hν w hsI z hu).2
  have hc : ContinuousOn (trkS2_refFlow hE hT hν w s z) (Icc s T) :=
    (trkS2_refFlow_spec hE hT hν w hsI z).1.2.1
  have hEi := trkCK_flow_int hE hT hν w hsI z htI
  have hflow := trkCK_flowMap_formula hE hT hν w hsI htI z
  rw [hflow]
  generalize trkS2_refFlow hE hT hν w s z = γ at E1 E2 hc hEi ⊢
  have hnc : Continuous (fun r : ℝ => trkS2_noise ν w s r) := trkS2_noise_continuous ν w s
  have hnI : ∀ a b : ℝ, IntervalIntegrable (fun r => ‖trkS2_noise ν w s r‖) volume a b :=
    fun a b => hnc.norm.intervalIntegrable a b
  have hJ0 : 0 ≤ ∫ r in s..s + h, ‖trkS2_noise ν w s r‖ :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
  have hc0 : 0 ≤ C₀ + ‖z.2‖ := add_nonneg hC₀ (norm_nonneg _)
  -- velocity closeness
  have hv : ∀ r ∈ Icc s (s + h), ‖(γ r).2 - z.2‖ ≤ C₀ * h := by
    intro r hr
    have hrT : r ∈ Icc s T := ⟨hr.1, hr.2.trans htI.2⟩
    have hr' : r - s ≤ h := by linarith [hr.2]
    rw [E2 r hrT, add_sub_cancel_left]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := r) (C := C₀)
      (f := fun x => E x (γ x).1) (fun x hx => hE.bounded x (hsub (hIoc hr x hx)) _)
    calc _ ≤ C₀ * |r - s| := this
      _ = C₀ * (r - s) := by rw [abs_of_nonneg (by linarith [hr.1])]
      _ ≤ C₀ * h := mul_le_mul_of_nonneg_left hr' hC₀
  -- position closeness
  have hp : ∀ r ∈ Icc s (s + h), ‖(γ r).1 - z.1‖ ≤
      (C₀ + ‖z.2‖) * h + ∫ x in s..s + h, ‖trkS2_noise ν w s x‖ := by
    intro r hr
    have hrT : r ∈ Icc s T := ⟨hr.1, hr.2.trans htI.2⟩
    have hr' : r - s ≤ h := by linarith [hr.2]
    rw [E1 r hrT, add_sub_cancel_left]
    have hle : ‖∫ x in s..r, ((γ x).2 + trkS2_noise ν w s x)‖ ≤
        ∫ x in s..r, ((C₀ + ‖z.2‖) + ‖trkS2_noise ν w s x‖) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (g := fun x => (C₀ + ‖z.2‖) +
        ‖trkS2_noise ν w s x‖) hr.1 (Filter.Eventually.of_forall fun x hx => ?_)
        (intervalIntegrable_const.add (hnI s r))
      have hxI : x ∈ Icc s (s + h) := ⟨hx.1.le, hx.2.trans hr.2⟩
      have h1 := hv x hxI
      have h2 : ‖(γ x).2 + trkS2_noise ν w s x‖ ≤
          ‖(γ x).2 - z.2‖ + ‖z.2‖ + ‖trkS2_noise ν w s x‖ := by
        have e : (γ x).2 + trkS2_noise ν w s x = ((γ x).2 - z.2) + z.2 + trkS2_noise ν w s x := by
          abel
        rw [e]
        linarith [norm_add_le ((γ x).2 - z.2 + z.2) (trkS2_noise ν w s x),
          norm_add_le ((γ x).2 - z.2) z.2]
      have h3 : C₀ * h ≤ C₀ := mul_le_of_le_one_right hC₀ hh1
      linarith
    have hint : ∫ x in s..r, ((C₀ + ‖z.2‖) + ‖trkS2_noise ν w s x‖) =
        (C₀ + ‖z.2‖) * (r - s) + ∫ x in s..r, ‖trkS2_noise ν w s x‖ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hnI s r),
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hmono : ∫ x in s..r, ‖trkS2_noise ν w s x‖ ≤ ∫ x in s..s + h, ‖trkS2_noise ν w s x‖ :=
      intervalIntegral.integral_mono_interval le_rfl hr.1 (by linarith [hr.2])
        (Filter.Eventually.of_forall fun x => norm_nonneg _) (hnI s (s + h))
    rw [hint] at hle
    exact hle.trans (add_le_add (mul_le_mul_of_nonneg_left hr' hc0) hmono)
  have hg2 : IntervalIntegrable (fun x => (γ x).2) volume s (s + h) := by
    have hcont : ContinuousOn (fun x => (γ x).2) (Icc s (s + h)) :=
      (hc.mono (Icc_subset_Icc le_rfl htI.2)).snd
    exact hcont.intervalIntegrable_of_Icc (by linarith)
  have hn : IntervalIntegrable (fun x => trkS2_noise ν w s x) volume s (s + h) :=
    hnc.intervalIntegrable _ _
  -- first component
  have hR1id : (γ (s + h)).1 - (z.1 + 0 + h • z.2) =
      (∫ x in s..s + h, ((γ x).2 - z.2)) + ∫ x in s..s + h, trkS2_noise ν w s x := by
    rw [E1 (s + h) htI]
    have hid : (∫ x in s..s + h, ((γ x).2 + trkS2_noise ν w s x)) - h • z.2 =
        (∫ x in s..s + h, ((γ x).2 - z.2)) + ∫ x in s..s + h, trkS2_noise ν w s x := by
      rw [intervalIntegral.integral_add hg2 hn,
        intervalIntegral.integral_sub hg2 intervalIntegrable_const,
        intervalIntegral.integral_const, add_sub_cancel_left]
      abel
    rw [← hid]
    abel
  have hR1 : ‖(γ (s + h)).1 - (z.1 + 0 + h • z.2)‖ ≤
      C₀ * h ^ 2 + ∫ x in s..s + h, ‖trkS2_noise ν w s x‖ := by
    rw [hR1id]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s + h)
        (C := C₀ * h) (f := fun x => (γ x).2 - z.2)
        (fun x hx => hv x (hIoc (r := s + h) ⟨by linarith, le_rfl⟩ x hx))
      calc _ ≤ C₀ * h * |s + h - s| := h1
        _ = C₀ * h ^ 2 := by rw [add_sub_cancel_left, abs_of_pos hh]; ring
    · exact intervalIntegral.norm_integral_le_integral_norm (by linarith)
  -- second component
  have hR2id : (γ (s + h)).2 + trkS2_noise ν w s (s + h) -
      (z.2 + trkS2_noise ν w s (s + h) + h • E s z.1) =
      ∫ x in s..s + h, (E x (γ x).1 - E s z.1) := by
    rw [E2 (s + h) htI]
    have hid2 : (∫ x in s..s + h, E x (γ x).1) - h • E s z.1 =
        ∫ x in s..s + h, (E x (γ x).1 - E s z.1) := by
      rw [intervalIntegral.integral_sub hEi intervalIntegrable_const,
        intervalIntegral.integral_const, add_sub_cancel_left]
    rw [← hid2]
    abel
  have hR2 : ‖(γ (s + h)).2 + trkS2_noise ν w s (s + h) -
      (z.2 + trkS2_noise ν w s (s + h) + h • E s z.1)‖ ≤
      M * (h + ((C₀ + ‖z.2‖) * h + ∫ x in s..s + h, ‖trkS2_noise ν w s x‖)) * h := by
    rw [hR2id]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s + h)
      (C := M * (h + ((C₀ + ‖z.2‖) * h + ∫ x in s..s + h, ‖trkS2_noise ν w s x‖)))
      (f := fun x => E x (γ x).1 - E s z.1) (fun x hx => by
        have hxI := hIoc (r := s + h) ⟨by linarith, le_rfl⟩ x hx
        have hxT : x ∈ Icc (0 : ℝ) T := hsub hxI
        have hl := trkCK_E_lip hS hM hxT hsI z.1 (γ x).1
        have hd : |x - s| ≤ h := by
          rw [abs_of_nonneg (by linarith [hxI.1])]
          linarith [hxI.2]
        have hp' := hp x hxI
        have hMl : M * (|x - s| + ‖(γ x).1 - z.1‖) ≤
            M * (h + ((C₀ + ‖z.2‖) * h + ∫ x in s..s + h, ‖trkS2_noise ν w s x‖)) :=
          mul_le_mul_of_nonneg_left (by linarith) hM0
        exact hl.trans hMl)
    calc _ ≤ _ := h1
      _ = _ := by rw [add_sub_cancel_left, abs_of_pos hh]
  -- combine
  set K1 := C₀ + M * (1 + ‖z.2‖ + C₀) + (1 + M) with hK1
  have hMc : 0 ≤ M * (1 + ‖z.2‖ + C₀) := mul_nonneg hM0 (by linarith [norm_nonneg z.2])
  have hK1a : C₀ ≤ K1 := by rw [hK1]; linarith
  have hK1b : 1 ≤ K1 := by rw [hK1]; linarith
  have hK1c : M * (1 + ‖z.2‖ + C₀) ≤ K1 := by rw [hK1]; linarith
  have hK1d : M ≤ K1 := by rw [hK1]; linarith
  have hsq : 0 ≤ h ^ 2 := sq_nonneg h
  have hA : ‖(γ (s + h)).1 - (z.1 + 0 + h • z.2)‖ ≤ K1 * (h ^ 2 + ∫ r in s..s + h, ‖trkS2_noise ν w s r‖) := by
    have e1 := mul_le_mul_of_nonneg_right hK1a hsq
    have e2 := le_mul_of_one_le_left hJ0 hK1b
    nlinarith [hR1]
  have hB : ‖(γ (s + h)).2 + trkS2_noise ν w s (s + h) -
      (z.2 + trkS2_noise ν w s (s + h) + h • E s z.1)‖ ≤
      K1 * (h ^ 2 + ∫ r in s..s + h, ‖trkS2_noise ν w s r‖) := by
    have hexp : M * (h + ((C₀ + ‖z.2‖) * h + ∫ x in s..s + h, ‖trkS2_noise ν w s x‖)) * h =
        M * (1 + ‖z.2‖ + C₀) * h ^ 2 + M * h * ∫ x in s..s + h, ‖trkS2_noise ν w s x‖ := by
      ring
    have hMJ : M * h * ∫ x in s..s + h, ‖trkS2_noise ν w s x‖ ≤
        M * ∫ x in s..s + h, ‖trkS2_noise ν w s x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM0 hh1) hJ0
    have e1 := mul_le_mul_of_nonneg_right hK1c hsq
    have e2 := mul_le_mul_of_nonneg_right hK1d hJ0
    nlinarith [hR2, hexp, hMJ, e1, e2]
  -- assemble the max norm
  have hfst : ((γ (s + h)).1, (γ (s + h)).2 + trkS2_noise ν w s (s + h)) -
      (z + ((0 : Pos), trkS2_noise ν w s (s + h)) + h • (z.2, E s z.1)) =
      ((γ (s + h)).1 - (z.1 + 0 + h • z.2),
        (γ (s + h)).2 + trkS2_noise ν w s (s + h) -
          (z.2 + trkS2_noise ν w s (s + h) + h • E s z.1)) := rfl
  rw [hfst, Prod.norm_def]
  exact max_le hA hB
end VPFPChaos.Tracking.Core
