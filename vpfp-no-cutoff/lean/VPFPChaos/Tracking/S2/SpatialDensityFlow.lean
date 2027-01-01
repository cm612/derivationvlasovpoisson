module

public import VPFPChaos.Tracking.Interface.S2
public import VPFPChaos.Tracking.S2.GlobalFlow
public import VPFPChaos.Tracking.S2.RefFlow
public import VPFPChaos.Tracking.S2.Variational
public import VPFPChaos.Tracking.S2.DerivativeBound
public import VPFPChaos.Tracking.X2.OmegaEstimates
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Group.Prod
public import VPFPChaos.Tracking.S2.SpatialDensityBasic

/-!
# Block S2: spatial image densities and masses — time reversal and bijectivity of the flow

This file is part of the proof of the spatial-image density and mass statements
`trkS2WeightDensity` and `trkS2FInDensity` of `VPFPChaos.Tracking.Interface.S2`.
The fixed-noise reference flow is used through its flow equation and through the
external regularity hypotheses (continuity and phase-volume preservation) supplied by
the `C^1`/volume part of block S2.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S2

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-! ## Time reversal and the backward solution -/

/-- The time-reversed field `(u,z) ↦ -F(t-u,z)` used to solve the integral equation
backwards from time `t`. -/
noncomputable def trkS2_backField (F : ℝ → Phase → Phase) (t : ℝ) : ℝ → Phase → Phase :=
  fun u z => - F (t - u) z

/-- A uniform Carathéodory bound on `F` over `[0,T]` gives a bound on the time-reversed
field over `[0,t-s]`. -/
lemma trkS2_backField_fieldBound {F : ℝ → Phase → Phase} {T L M s t : ℝ}
    (hFB : trkS2_FieldBound F T L M) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    trkS2_FieldBound (trkS2_backField F t) (t - s) L M := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) (t - s), t - u ∈ Icc (0 : ℝ) T := by
    intro u hu
    exact ⟨by linarith [hu.2], by linarith [hu.1, hs, hst, htT]⟩
  refine ⟨?_, ?_, ?_, hFB.L_nonneg⟩
  · constructor
    · intro z
      have hsub : Measurable (fun u : ℝ => t - u) := measurable_const.sub measurable_id
      exact ((hFB.carath.1 z).comp hsub).neg
    · intro u
      exact (hFB.carath.2 (t - u)).neg
  · intro u hu z z'
    have h := hFB.lip (t - u) (hmem u hu) z z'
    change ‖-F (t - u) z - (-F (t - u) z')‖ ≤ L * ‖z - z'‖
    have hneg : -F (t - u) z - (-F (t - u) z') = -(F (t - u) z - F (t - u) z') := by
      abel
    rw [hneg, norm_neg]
    exact h
  · intro u hu
    have h := hFB.base (t - u) (hmem u hu)
    simpa [trkS2_backField] using h

/-- Reversing time turns a solution of `F` on `[s,t]` into a solution of the reversed
field on `[0,t-s]`. -/
lemma trkS2_solOn_reverse {F : ℝ → Phase → Phase} {T L M s t : ℝ}
    (hFB : trkS2_FieldBound F T L M) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    {η : ℝ → Phase} (hη : trkS2_IsSolOn F s t η) :
    trkS2_IsSolOn (trkS2_backField F t) 0 (t - s) (fun u => η (t - u)) := by
  have h0ts : 0 ≤ t - s := by linarith
  let β : ℝ → Phase := fun u => η (t - u)
  have hmemT : ∀ u ∈ Icc (0 : ℝ) (t - s), t - u ∈ Icc s t := by
    intro u hu
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hβcont : ContinuousOn β (Icc 0 (t - s)) := by
    have hlin : ContinuousOn (fun u : ℝ => t - u) (Icc 0 (t - s)) :=
      (continuous_const.sub continuous_id).continuousOn
    exact hη.continuousOn.comp hlin (fun u hu => hmemT u hu)
  have hInt_base : IntervalIntegrable (fun r : ℝ => F r (η r)) volume s t :=
    hη.integrable
  have hInt_comp : IntervalIntegrable (fun x : ℝ => F (t - x) (η (t - x)))
      volume (t - s) (t - t) :=
    hInt_base.comp_sub_left t
  have hInt_comp' : IntervalIntegrable (fun x : ℝ => F (t - x) (η (t - x)))
      volume 0 (t - s) := by
    simpa using hInt_comp.symm
  have hInt : IntervalIntegrable (fun r : ℝ => trkS2_backField F t r (β r))
      volume 0 (t - s) := by
    have hneg : IntervalIntegrable (fun x : ℝ => -F (t - x) (η (t - x)))
        volume 0 (t - s) := hInt_comp'.neg
    simpa [trkS2_backField, β] using hneg
  refine ⟨h0ts, hβcont, hInt, ?_⟩
  intro u hu
  have hv : t - u ∈ Icc s t := hmemT u hu
  have hfull : η t = η s + ∫ r in s..t, F r (η r) :=
    trkS2_IsSolOn.eq hη ⟨hst, le_rfl⟩
  have hpart : η (t - u) = η s + ∫ r in s..t - u, F r (η r) :=
    trkS2_IsSolOn.eq hη hv
  have hsub1 : IntervalIntegrable (fun r : ℝ => F r (η r)) volume s (t - u) :=
    hInt_base.mono_set (by
      rw [uIcc_of_le hv.1, uIcc_of_le hst]
      exact Icc_subset_Icc le_rfl (by linarith [hu.1]))
  have hsub2 : IntervalIntegrable (fun r : ℝ => F r (η r)) volume (t - u) t :=
    hInt_base.mono_set (by
      rw [uIcc_of_le (by linarith [hu.1]), uIcc_of_le hst]
      exact Icc_subset_Icc (by linarith [hu.2]) le_rfl)
  have hsplit : (∫ r in s..t, F r (η r)) =
      (∫ r in s..t - u, F r (η r)) + ∫ r in t - u..t, F r (η r) := by
    exact (intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2).symm
  have hdiff : η (t - u) = η t - ∫ r in t - u..t, F r (η r) := by
    rw [hpart, hfull, hsplit]
    abel
  have hH_int : (∫ x in 0..u, trkS2_backField F t x (β x)) =
      - ∫ r in t - u..t, F r (η r) := by
    have hfun : (fun x : ℝ => trkS2_backField F t x (β x)) =
        fun x => -(F (t - x) (η (t - x))) := by
      funext x
      rfl
    rw [hfun, intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_comp_sub_left
      (f := fun r => F r (η r)) (a := 0) (b := u) (d := t)]
    have htsub : t - u = t - u := rfl
    simp only [sub_zero]
  have hβ0 : β 0 = η t := by simp [β]
  calc β u = η t - ∫ r in t - u..t, F r (η r) := hdiff
    _ = β 0 + (- ∫ r in t - u..t, F r (η r)) := by rw [hβ0]; abel
    _ = β 0 + ∫ x in 0..u, trkS2_backField F t x (β x) := by rw [hH_int]

/-- Reversing time again turns a solution of the reversed field into a solution of `F`
on `[s,t]`. -/
lemma trkS2_reverse_to_solOn {F : ℝ → Phase → Phase} {T L M s t : ℝ}
    (hFB : trkS2_FieldBound F T L M) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    {β : ℝ → Phase} (hβ : trkS2_IsSolOn (trkS2_backField F t) 0 (t - s) β) :
    trkS2_IsSolOn F s t (fun u => β (t - u)) := by
  have h0ts : 0 ≤ t - s := by linarith
  let η : ℝ → Phase := fun u => β (t - u)
  have hmemT : ∀ u ∈ Icc s t, t - u ∈ Icc 0 (t - s) := by
    intro u hu
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hηcont : ContinuousOn η (Icc s t) := by
    have hlin : ContinuousOn (fun u : ℝ => t - u) (Icc s t) :=
      (continuous_const.sub continuous_id).continuousOn
    exact hβ.continuousOn.comp hlin (fun u hu => hmemT u hu)
  have hIntH : IntervalIntegrable (fun r : ℝ => trkS2_backField F t r (β r))
      volume 0 (t - s) := hβ.integrable
  have hInt_comp := hIntH.comp_sub_left t
  have hInt_eq : IntervalIntegrable (fun x : ℝ => trkS2_backField F t (t - x) (β (t - x)))
      volume s t := by
    have h := hInt_comp.symm
    have h1 : t - (t - s) = s := by ring
    have h2 : t - 0 = t := by ring
    rwa [h1, h2] at h
  have hInt : IntervalIntegrable (fun r : ℝ => F r (η r)) volume s t := by
    have hneg : IntervalIntegrable
        (fun x : ℝ => -trkS2_backField F t (t - x) (β (t - x))) volume s t :=
      hInt_eq.neg
    have hfun : (fun x : ℝ => F x (η x)) =
        fun x => -trkS2_backField F t (t - x) (β (t - x)) := by
      funext x
      simp [trkS2_backField, η]
    rw [hfun]
    exact hneg
  refine ⟨hst, hηcont, hInt, ?_⟩
  intro u hu
  have hvu : t - u ∈ Icc 0 (t - s) := hmemT u hu
  have hfull := trkS2_IsSolOn.eq hβ (show t - s ∈ Icc 0 (t - s) from ⟨h0ts, le_rfl⟩)
  have hpart := trkS2_IsSolOn.eq hβ hvu
  have hsub1 : IntervalIntegrable (fun r : ℝ => trkS2_backField F t r (β r))
      volume 0 (t - u) :=
    hIntH.mono_set (by
      rw [uIcc_of_le h0ts, uIcc_of_le (show 0 ≤ t - u by linarith [hu.2])]
      exact Icc_subset_Icc (by linarith [hu.1]) (by linarith [hu.1]))
  have hsub2 : IntervalIntegrable (fun r : ℝ => trkS2_backField F t r (β r))
      volume (t - u) (t - s) :=
    hIntH.mono_set (by
      rw [uIcc_of_le (show t - u ≤ t - s by linarith [hu.1]), uIcc_of_le h0ts]
      intro r hr
      exact ⟨by linarith [hr.1, hu.2], hr.2⟩)
  have hsplit : (∫ r in 0..t - s, trkS2_backField F t r (β r)) =
      (∫ r in 0..t - u, trkS2_backField F t r (β r)) +
        ∫ r in t - u..t - s, trkS2_backField F t r (β r) := by
    exact (intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2).symm
  have hdiff : β (t - u) - β (t - s) =
      ∫ r in t - u..t - s, F (t - r) (β r) := by
    have h1 : β (t - u) - β (t - s) =
        - ∫ r in t - u..t - s, trkS2_backField F t r (β r) := by
      rw [hpart, hfull, hsplit]
      abel
    rw [h1]
    have hfun : (fun r : ℝ => trkS2_backField F t r (β r)) =
        fun r => -(F (t - r) (β r)) := by
      funext r
      rfl
    rw [hfun, intervalIntegral.integral_neg, neg_neg]
  have hsubst : (∫ r in t - u..t - s, F (t - r) (β r)) =
      ∫ x in s..u, F x (β (t - x)) := by
    let g : ℝ → Phase := fun x => F x (β (t - x))
    have hg : (fun r : ℝ => F (t - r) (β r)) = fun r => g (t - r) := by
      funext r
      simp [g]
    rw [hg]
    rw [intervalIntegral.integral_comp_sub_left (f := g) (a := t - u) (b := t - s) (d := t)]
    congr 2 <;> ring
  have hβ0 : β (t - s) = (fun u => β (t - u)) s := rfl
  have hfinal : β (t - u) = β (t - s) + ∫ r in t - u..t - s, F (t - r) (β r) := by
    rw [← hdiff]
    abel
  calc (fun u => β (t - u)) u = β (t - u) := rfl
    _ = β (t - s) + ∫ r in t - u..t - s, F (t - r) (β r) := hfinal
    _ = (fun u => β (t - u)) s + ∫ x in s..u, F x ((fun u => β (t - u)) x) := by
        rw [hβ0, hsubst]

/-- Existence of a transformed solution on `[s,t]` with prescribed endpoint. -/
lemma trkS2_exists_solOn_end {F : ℝ → Phase → Phase} {T L M s t : ℝ}
    (hFB : trkS2_FieldBound F T L M) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (y : Phase) :
    ∃ η : ℝ → Phase, trkS2_IsSolOn F s t η ∧ η t = y := by
  have h0ts : 0 ≤ t - s := by linarith
  have hHB : trkS2_FieldBound (trkS2_backField F t) (t - s) L M :=
    trkS2_backField_fieldBound hFB hs hst htT
  obtain ⟨β, hβ, hβ0, -⟩ := trkS2_exists_globalSol hHB le_rfl h0ts y
  refine ⟨fun u => β (t - u), ?_, ?_⟩
  · exact trkS2_reverse_to_solOn hFB hs hst htT hβ
  · show β (t - t) = y
    rw [sub_self]
    exact hβ0


/-- Any family satisfying the reference flow equation is a bijection in the initial phase. -/
lemma trkS2_flowEq_bijective {ν C₀ T : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hν : 0 ≤ ν) (hT : 0 ≤ T)
    {Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase}
    (hΦ : trkS2FlowEq ν E T Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    Function.Bijective (Φ p s t) := by
  obtain ⟨L, M, hFB⟩ := trkS2_refField_fieldBound hT hν hE p hs (by linarith)
  have h0ts : 0 ≤ t - s := by linarith
  constructor
  · -- injectivity
    intro z₁ z₂ hzeq
    obtain ⟨γ₁, h₁, hΦ₁⟩ := hΦ p s t hs hst htT z₁
    obtain ⟨γ₂, h₂, hΦ₂⟩ := hΦ p s t hs hst htT z₂
    have hγt : γ₁ t = γ₂ t := by
      rw [← hΦ₁, ← hΦ₂]
      exact hzeq
    let η₁ : ℝ → Phase := fun u => ((γ₁ u).1, (γ₁ u).2 - trkS2_noise ν p s u)
    let η₂ : ℝ → Phase := fun u => ((γ₂ u).1, (γ₂ u).2 - trkS2_noise ν p s u)
    have hη₁ : trkS2_IsSolOn (trkS2_refField T ν E p s) s t η₁ :=
      trkS2_refFrom_to_solOn hT hs hst htT h₁
    have hη₂ : trkS2_IsSolOn (trkS2_refField T ν E p s) s t η₂ :=
      trkS2_refFrom_to_solOn hT hs hst htT h₂
    let β₁ : ℝ → Phase := fun u => η₁ (t - u)
    let β₂ : ℝ → Phase := fun u => η₂ (t - u)
    have hβ₁ : trkS2_IsSolOn (trkS2_backField (trkS2_refField T ν E p s) t) 0 (t - s) β₁ :=
      trkS2_solOn_reverse hFB hs hst htT hη₁
    have hβ₂ : trkS2_IsSolOn (trkS2_backField (trkS2_refField T ν E p s) t) 0 (t - s) β₂ :=
      trkS2_solOn_reverse hFB hs hst htT hη₂
    have hHB : trkS2_FieldBound (trkS2_backField (trkS2_refField T ν E p s) t) (t - s) L M :=
      trkS2_backField_fieldBound hFB hs hst htT
    let y' : Phase := ((γ₁ t).1, (γ₁ t).2 - trkS2_noise ν p s t)
    have hinit₁ : β₁ 0 = y' := by
      simp [β₁, η₁, y']
    have hinit₂ : β₂ 0 = y' := by
      have hγt' : γ₂ t = γ₁ t := hγt.symm
      simp [β₂, η₂, y', hγt']
    have hβeq := trkS2_sol_unique_on hHB (le_refl (0 : ℝ)) h0ts le_rfl
      hβ₁ hβ₂ y' hinit₁ hinit₂
    have hpt : β₁ (t - s) = β₂ (t - s) :=
      hβeq (t - s) ⟨h0ts, le_rfl⟩
    have hpt' : η₁ s = η₂ s := by
      have hsub : t - (t - s) = s := by ring
      simpa [β₁, β₂, hsub] using hpt
    have hηs1 : η₁ s = z₁ := by
      apply Prod.ext
      · simp [η₁, h₁.2.2.1]
      · simp [η₁, h₁.2.2.1, trkS2_noise_zero]
    have hηs2 : η₂ s = z₂ := by
      apply Prod.ext
      · simp [η₂, h₂.2.2.1]
      · simp [η₂, h₂.2.2.1, trkS2_noise_zero]
    calc z₁ = η₁ s := hηs1.symm
      _ = η₂ s := hpt'
      _ = z₂ := hηs2
  · -- surjectivity
    intro y
    let y' : Phase := (y.1, y.2 - trkS2_noise ν p s t)
    obtain ⟨η, hη, hηt⟩ := trkS2_exists_solOn_end hFB hs hst htT y'
    have hΓ : trkS2IsRefFrom ν E s t (η s) p
        (fun u => ((η u).1, (η u).2 + trkS2_noise ν p s u)) :=
      trkS2_solOn_to_refFrom hT hs hst htT hη
    obtain ⟨γ, hγ, hΦγ⟩ := hΦ p s t hs hst htT (η s)
    have hEq := trkS2_refFrom_unique hFB hT hs hst htT hγ hΓ
    have hγt := hEq t ⟨hst, le_rfl⟩
    refine ⟨η s, ?_⟩
    rw [hΦγ, hγt]
    show ((η t).1, (η t).2 + trkS2_noise ν p s t) = y
    rw [hηt]
    apply Prod.ext
    · rfl
    · show (y.2 - trkS2_noise ν p s t) + trkS2_noise ν p s t = y.2
      exact sub_add_cancel _ _

/-- Velocity displacement formula for any family satisfying the reference flow equation:
the initial velocity differs from the shifted endpoint velocity by at most `C₀ (t-s)`. -/
lemma trkS2_flowEq_velocity_shift {ν C₀ T : ℝ} {E : ℝ → Pos → Pos}
    {Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase}
    (hC₀ : 0 ≤ C₀)
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    (hΦ : trkS2FlowEq ν E T Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (z : Phase) :
    ‖z.2 - ((Φ p s t z).2 - trkS2_noise ν p s t)‖ ≤ C₀ * (t - s) := by
  obtain ⟨γ, hγ, hΦz⟩ := hΦ p s t hs hst htT z
  have hΦsnd : (Φ p s t z).2 = (γ t).2 := by
    rw [hΦz]
  have hv : (γ t).2 = z.2 + (∫ r in s..t, E r (γ r).1) + trkS2_noise ν p s t :=
    hγ.2.2.2.2 t ⟨hst, le_rfl⟩
  have hz : z.2 - ((Φ p s t z).2 - trkS2_noise ν p s t) =
      -(∫ r in s..t, E r (γ r).1) := by
    rw [hΦsnd, hv]
    abel
  rw [hz, norm_neg]
  have hint : ‖∫ r in s..t, E r (γ r).1‖ ≤ C₀ * (t - s) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun r => E r (γ r).1) (a := s) (b := t) (C := C₀) ?_
    · rwa [abs_of_nonneg (by linarith)] at h
    · intro r hr
      rw [uIoc_of_le hst] at hr
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1.le, hr.2.trans htT⟩
      exact hE_bdd r hrT (γ r).1
  exact hint


/-- Any family satisfying the reference flow equation agrees with the constructed
canonical flow map, by uniqueness of reference solutions on `[s,t]`. -/
lemma trkS2_flowEq_eq_flowMap {ν C₀ T : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν : 0 ≤ ν)
    {Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase}
    (hΦ : trkS2FlowEq ν E T Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    Φ p s t = trkS2_flowMap hE hT hν p s t := by
  funext z
  obtain ⟨γ, hγ, hΦz⟩ := hΦ p s t hs hst htT z
  have hΦ0eq : trkS2FlowEq ν E T (trkS2_flowMap hE hT hν) :=
    trkS2_flowMap_flowEq hE hT hν
  obtain ⟨γ₀, hγ₀, hΦ0z⟩ := hΦ0eq p s t hs hst htT z
  obtain ⟨L, M, hFB⟩ := trkS2_refField_fieldBound hT hν hE p hs (by linarith)
  have hEq := trkS2_refFrom_unique hFB hT hs hst htT hγ hγ₀
  have hval : γ t = γ₀ t := hEq t ⟨hst, le_rfl⟩
  rw [hΦz, hΦ0z, hval]


/-- Uniform Lipschitz (hence continuity) of any family satisfying the reference flow
equation in its initial phase, with constant `exp (L T)` independent of the noise path,
of `s,t` and of `ν`. -/
lemma trkS2_flowEq_lipschitz {ν C₀ T : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hν : 0 ≤ ν) (hT : 0 ≤ T)
    {Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase}
    (hΦ : trkS2FlowEq ν E T Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z₁ z₂ : Phase,
      ‖Φ p s t z₁ - Φ p s t z₂‖ ≤ C * ‖z₁ - z₂‖ := by
  obtain ⟨L, M, hFB⟩ := trkS2_refField_fieldBound hT hν hE p hs (by linarith)
  refine ⟨Real.exp (L * T), (Real.exp_pos _).le, ?_⟩
  intro z₁ z₂
  obtain ⟨γ₁, h₁, hΦ₁⟩ := hΦ p s t hs hst htT z₁
  obtain ⟨γ₂, h₂, hΦ₂⟩ := hΦ p s t hs hst htT z₂
  let η₁ : ℝ → Phase := fun u => ((γ₁ u).1, (γ₁ u).2 - trkS2_noise ν p s u)
  let η₂ : ℝ → Phase := fun u => ((γ₂ u).1, (γ₂ u).2 - trkS2_noise ν p s u)
  have hη₁ : trkS2_IsSolOn (trkS2_refField T ν E p s) s t η₁ :=
    trkS2_refFrom_to_solOn hT hs hst htT h₁
  have hη₂ : trkS2_IsSolOn (trkS2_refField T ν E p s) s t η₂ :=
    trkS2_refFrom_to_solOn hT hs hst htT h₂
  have hinit₁ : η₁ s = z₁ := by
    apply Prod.ext
    · simp [η₁, h₁.2.2.1]
    · simp [η₁, h₁.2.2.1, trkS2_noise_zero]
  have hinit₂ : η₂ s = z₂ := by
    apply Prod.ext
    · simp [η₂, h₂.2.2.1]
    · simp [η₂, h₂.2.2.1, trkS2_noise_zero]
  have hlip := trkS2_sol_lip (hFB.mono_right htT) hs hη₁ hη₂ z₁ z₂ hinit₁ hinit₂
    t ⟨hst, le_rfl⟩
  have hdiff : Φ p s t z₁ - Φ p s t z₂ = η₁ t - η₂ t := by
    rw [hΦ₁, hΦ₂]
    apply Prod.ext
    · rfl
    · show (γ₁ t).2 - (γ₂ t).2 =
        ((γ₁ t).2 - trkS2_noise ν p s t) - ((γ₂ t).2 - trkS2_noise ν p s t)
      abel
  rw [hdiff]
  have hexp : Real.exp (L * (t - s)) ≤ Real.exp (L * T) := by
    apply Real.exp_le_exp.mpr
    have hL := hFB.L_nonneg
    have hts : t - s ≤ T := by linarith
    nlinarith
  calc ‖η₁ t - η₂ t‖ ≤ ‖z₁ - z₂‖ * Real.exp (L * (t - s)) := hlip
    _ ≤ ‖z₁ - z₂‖ * Real.exp (L * T) :=
        mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
    _ = Real.exp (L * T) * ‖z₁ - z₂‖ := mul_comm _ _

/-- Any family satisfying the reference flow equation is continuous in the initial phase. -/
lemma trkS2_flowEq_continuous {ν C₀ T : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hν : 0 ≤ ν) (hT : 0 ≤ T)
    {Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase}
    (hΦ : trkS2FlowEq ν E T Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    Continuous (Φ p s t) := by
  obtain ⟨C, hC, hbound⟩ := trkS2_flowEq_lipschitz hE hν hT hΦ p hs hst htT
  have hLip : LipschitzWith ⟨C, hC⟩ (Φ p s t) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro z₁ z₂
    rw [dist_eq_norm, dist_eq_norm]
    exact hbound z₁ z₂
  exact hLip.continuous

end VPFPChaos.Tracking.S2
