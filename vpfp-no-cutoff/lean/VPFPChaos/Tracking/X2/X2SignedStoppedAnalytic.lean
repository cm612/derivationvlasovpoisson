module

public import VPFPChaos.Tracking.X2.X2SignedStoppedF
public import VPFPChaos.Tracking.X2.DynkinSigned

/-!
# X2: real Dynkin identity and analytic continuation for stopped Dynkin

This module factors the real-parameter Dynkin identity and the entire-function
uniqueness step out of the long stopped signed Dynkin proof.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- Real-parameter identity and analytic continuation for the stopped signed
Dynkin argument. -/
lemma trkX2_signed_analytic_facts
    {U : Type*} [MeasurableSpace U] {k N : ℕ} {hk : k ≤ N} {σ : ℝ}
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W)
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hσ : 0 ≤ σ)
    {ψ : (Fin k → Phase) → ℝ} (hψ : IsC3b ψ K)
    {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} (hCc : 0 ≤ Cc)
    (hcm : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2)
    (hcb : ∀ u p, |c u p| ≤ Cc)
    {A : ℝ≥0 → Samp U N → ℝ}
    (hAdef : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ),
      if live (ζ p) u then c u.toNNReal p else 0)
    (hAad : ∀ t, Measurable[filt (U := U) (N := N) t] (A t))
    {s t : ℝ≥0} (hst : s ≤ t)
    {G : Samp U N → ℝ} (hG : Measurable[filt (U := U) (N := N) s] G)
    {B : ℝ} (hB : ∀ p, |G p| ≤ B) :
    let P : Measure (Samp U N) := Pr ν W
    let S : ℝ≥0 → Samp U N → ℝ := trkX2_stopClock hk hS
    let Lfun : ℝ≥0 → Samp U N → ℝ := fun r p =>
      G p * (Real.exp (-A r p) * ψ (Z r p))
    let muT : Measure ℝ := volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))
    let mu : Measure (ℝ × Samp U N) := muT.prod P
    let Sprod : ℝ × Samp U N → ℝ := fun q =>
      if q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) then S q.1.toNNReal q.2 else 0
    let realUmain : ℝ × Samp U N → ℝ := fun q =>
      if q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) then
        if live (ζ q.2) q.1 then
          G q.2 * Real.exp (-A q.1.toNNReal q.2) *
            (genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
              - c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2))
        else 0
      else 0
    let Umain : ℝ × Samp U N → ℂ := fun q => ((realUmain q : ℝ) : ℂ)
    let realUshift : ℝ × Samp U N → ℝ := fun q =>
      if q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) then
        if live (ζ q.2) q.1 then
          G q.2 * Real.exp (-A q.1.toNNReal q.2) * ψ (Z q.1.toNNReal q.2)
        else 0
      else 0
    let Ushift : ℝ × Samp U N → ℂ := fun q => ((realUshift q : ℝ) : ℂ)
    let IL : ℝ≥0 → ℂ → ℂ := fun r C =>
      ∫ p, ((Lfun r p : ℝ) : ℂ) * Complex.exp (-C * (S r p : ℂ)) ∂P
    let Rmain : ℂ → ℂ := fun C =>
      ∫ q, Umain q * Complex.exp (-C * (Sprod q : ℂ)) ∂mu
    let Rshift : ℂ → ℂ := fun C =>
      ∫ q, Ushift q * Complex.exp (-C * (Sprod q : ℂ)) ∂mu
    let Rfun : ℂ → ℂ := fun C => IL t C - IL s C - Rmain C + C * Rshift C
    let F1j : ℝ → ℝ × Samp U N → ℝ := fun x q =>
      if live (ζ q.2) q.1 then
        Real.exp (-(A q.1.toNNReal q.2 + x * S q.1.toNNReal q.2)) *
          (genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
            - c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2))
      else 0
    let F2j : ℝ → ℝ × Samp U N → ℝ := fun x q =>
      if live (ζ q.2) q.1 then
        Real.exp (-(A q.1.toNNReal q.2 + x * S q.1.toNNReal q.2)) *
          ψ (Z q.1.toNNReal q.2)
      else 0
    (∀ (x : ℝ) (p : Samp U N), Integrable (fun u : ℝ => F1j x (u, p)) muT) →
    (∀ (x : ℝ) (p : Samp U N), Integrable (fun u : ℝ => F2j x (u, p)) muT) →
    (∀ x : ℝ, (∫ q, realUmain q * Real.exp (-x * Sprod q) ∂mu)
        = ∫ p, G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F1j x (u, p) ∂volume) ∂P) →
    (∀ x : ℝ, (∫ q, realUshift q * Real.exp (-x * Sprod q) ∂mu)
        = ∫ p, G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F2j x (u, p) ∂volume) ∂P) →
    (∀ (x : ℝ) (p : Samp U N),
      (∫ u, realUmain (u, p) * Real.exp (-x * Sprod (u, p)) ∂muT)
        = G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F1j x (u, p) ∂volume)) →
    (∀ (x : ℝ) (p : Samp U N),
      (∫ u, realUshift (u, p) * Real.exp (-x * Sprod (u, p)) ∂muT)
        = G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F2j x (u, p) ∂volume)) →
    (∀ x : ℝ, Integrable (fun q => realUmain q * Real.exp (-x * Sprod q)) mu) →
    (∀ x : ℝ, Integrable (fun q => realUshift q * Real.exp (-x * Sprod q)) mu) →
    (∀ C0 : ℂ, DifferentiableAt ℂ Rfun C0) →
    (∀ (x : ℝ) (r : ℝ≥0), IL r (x : ℂ) =
      ((∫ p, Lfun r p * Real.exp (-x * S r p) ∂P : ℝ) : ℂ)) →
    (∀ x : ℝ, Rmain (x : ℂ) =
      ((∫ q, realUmain q * Real.exp (-x * Sprod q) ∂mu : ℝ) : ℂ)) →
    (∀ x : ℝ, Rshift (x : ℂ) =
      ((∫ q, realUshift q * Real.exp (-x * Sprod q) ∂mu : ℝ) : ℂ)) →
    (∀ x : ℝ, max Cc 0 ≤ x → Rfun (x : ℂ) = 0) ∧
    AnalyticOnNhd ℂ Rfun Set.univ ∧
    (∀ C : ℂ, Rfun C = 0) := by
  dsimp only
  intro hF1j_int hF2j_int hFmain_eq hFshift_eq houter_main_eq houter_shift_eq
    hFmain_int hFshift_int hRfun_diff hIL_cast hRmain_cast hRshift_cast
  let P : Measure (Samp U N) := Pr ν W
  let S : ℝ≥0 → Samp U N → ℝ := trkX2_stopClock hk hS
  let Lfun : ℝ≥0 → Samp U N → ℝ := fun r p =>
    G p * (Real.exp (-A r p) * ψ (Z r p))
  let muT : Measure ℝ := volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))
  let mu : Measure (ℝ × Samp U N) := muT.prod P
  let Sprod : ℝ × Samp U N → ℝ := fun q =>
    if q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) then S q.1.toNNReal q.2 else 0
  let realUmain : ℝ × Samp U N → ℝ := fun q =>
    if q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) then
      if live (ζ q.2) q.1 then
        G q.2 * Real.exp (-A q.1.toNNReal q.2) *
          (genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
            - c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2))
      else 0
    else 0
  let Umain : ℝ × Samp U N → ℂ := fun q => ((realUmain q : ℝ) : ℂ)
  let realUshift : ℝ × Samp U N → ℝ := fun q =>
    if q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) then
      if live (ζ q.2) q.1 then
        G q.2 * Real.exp (-A q.1.toNNReal q.2) * ψ (Z q.1.toNNReal q.2)
      else 0
    else 0
  let Ushift : ℝ × Samp U N → ℂ := fun q => ((realUshift q : ℝ) : ℂ)
  let IL : ℝ≥0 → ℂ → ℂ := fun r C =>
    ∫ p, ((Lfun r p : ℝ) : ℂ) * Complex.exp (-C * (S r p : ℂ)) ∂P
  let Rmain : ℂ → ℂ := fun C =>
    ∫ q, Umain q * Complex.exp (-C * (Sprod q : ℂ)) ∂mu
  let Rshift : ℂ → ℂ := fun C =>
    ∫ q, Ushift q * Complex.exp (-C * (Sprod q : ℂ)) ∂mu
  let Rfun : ℂ → ℂ := fun C => IL t C - IL s C - Rmain C + C * Rshift C
  let F1j : ℝ → ℝ × Samp U N → ℝ := fun x q =>
    if live (ζ q.2) q.1 then
      Real.exp (-(A q.1.toNNReal q.2 + x * S q.1.toNNReal q.2)) *
        (genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
          - c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2))
    else 0
  let F2j : ℝ → ℝ × Samp U N → ℝ := fun x q =>
    if live (ζ q.2) q.1 then
      Real.exp (-(A q.1.toNNReal q.2 + x * S q.1.toNNReal q.2)) *
        ψ (Z q.1.toNNReal q.2)
    else 0
  haveI hWprob : IsProbabilityMeasure W := hW.isProbabilityMeasure
  haveI hPprob : IsProbabilityMeasure P := by
    dsimp [P, Pr]
    infer_instance
  haveI hmuTfin : IsFiniteMeasure muT := by
    dsimp [muT]
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  haveI hmufin : IsFiniteMeasure mu := inferInstance
  have hIL_cast' : ∀ (x : ℝ) (r : ℝ≥0), IL r (x : ℂ) =
      ((∫ p, Lfun r p * Real.exp (-x * S r p) ∂P : ℝ) : ℂ) :=
    fun x r => hIL_cast x r
  have hRmain_cast' : ∀ x : ℝ, Rmain (x : ℂ) =
      ((∫ q, realUmain q * Real.exp (-x * Sprod q) ∂mu : ℝ) : ℂ) :=
    fun x => hRmain_cast x
  have hRshift_cast' : ∀ x : ℝ, Rshift (x : ℂ) =
      ((∫ q, realUshift q * Real.exp (-x * Sprod q) ∂mu : ℝ) : ℂ) :=
    fun x => hRshift_cast x
  have hDynReal : ∀ x : ℝ, max Cc 0 ≤ x →
      (∫ p, Lfun t p * Real.exp (-x * S t p) ∂P)
        - (∫ p, Lfun s p * Real.exp (-x * S s p) ∂P)
      = (∫ q, realUmain q * Real.exp (-x * Sprod q) ∂mu)
        - x * (∫ q, realUshift q * Real.exp (-x * Sprod q) ∂mu) := by
    intro x hx
    let κx := trkX2_killRate_shift hS hCc hcm hcb hAdef hAad (x := x) hx
    have hdk := Dynkin.dynkin_killed hW hS hσ κx hψ hst hG hB
    have hLHS_t : (∫ p, G p * (Real.exp (-(A t p + x * S t p)) * ψ (Z t p)) ∂P)
        = ∫ p, Lfun t p * Real.exp (-x * S t p) ∂P := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      unfold Lfun
      rw [show -(A t p + x * S t p) = -A t p + -(x * S t p) by ring, Real.exp_add]
      ring
    have hLHS_s : (∫ p, G p * (Real.exp (-(A s p + x * S s p)) * ψ (Z s p)) ∂P)
        = ∫ p, Lfun s p * Real.exp (-x * S s p) ∂P := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      unfold Lfun
      rw [show -(A s p + x * S s p) = -A s p + -(x * S s p) by ring, Real.exp_add]
      ring
    have hinner_split : ∀ p : Samp U N,
        (∫ u in Set.Ioc (s : ℝ) (t : ℝ),
            if live (ζ p) u then
              Real.exp (-(A u.toNNReal p + x * S u.toNNReal p)) *
                (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                  - (c u.toNNReal p + x) * ψ (Z u.toNNReal p))
            else 0 ∂volume)
          = (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F1j x (u, p) ∂volume)
            - x * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F2j x (u, p) ∂volume) := by
      intro p
      have hpt : Set.EqOn
          (fun u : ℝ => if live (ζ p) u then
              Real.exp (-(A u.toNNReal p + x * S u.toNNReal p)) *
                (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                  - (c u.toNNReal p + x) * ψ (Z u.toNNReal p))
            else 0)
          (fun u : ℝ => F1j x (u, p) - x * F2j x (u, p))
          (Set.Ioc (s : ℝ) (t : ℝ)) := by
        intro u hu
        dsimp only
        unfold F1j F2j
        by_cases hl : live (ζ p) u
        · rw [if_pos hl, if_pos hl, if_pos hl]
          ring
        · rw [if_neg hl, if_neg hl, if_neg hl]
          ring
      rw [setIntegral_congr_fun measurableSet_Ioc hpt]
      have hmuT : muT = volume.restrict (Set.Ioc (s : ℝ) (t : ℝ)) := rfl
      rw [← hmuT]
      rw [integral_sub (hF1j_int x p) ((hF2j_int x p).const_mul x), integral_const_mul]
    have hRHSdyn : (∫ p, G p * (∫ u in (s : ℝ)..(t : ℝ),
        if live (ζ p) u then
          Real.exp (-(A u.toNNReal p + x * S u.toNNReal p)) *
            (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
              - (c u.toNNReal p + x) * ψ (Z u.toNNReal p))
        else 0 ∂volume) ∂P)
        = (∫ p, G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F1j x (u, p) ∂volume) ∂P)
          - x * (∫ p, G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F2j x (u, p) ∂volume) ∂P) := by
      have hInt1 : Integrable (fun p => G p *
          (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F1j x (u, p) ∂volume)) P := by
        have h := (hFmain_int x).integral_prod_right
        refine h.congr (Filter.Eventually.of_forall fun p => ?_)
        exact houter_main_eq x p
      have hInt2 : Integrable (fun p => G p *
          (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F2j x (u, p) ∂volume)) P := by
        have h := (hFshift_int x).integral_prod_right
        refine h.congr (Filter.Eventually.of_forall fun p => ?_)
        exact houter_shift_eq x p
      have hrew : (∫ p, G p * (∫ u in (s : ℝ)..(t : ℝ),
          if live (ζ p) u then
            Real.exp (-(A u.toNNReal p + x * S u.toNNReal p)) *
              (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                - (c u.toNNReal p + x) * ψ (Z u.toNNReal p))
          else 0 ∂volume) ∂P)
          = ∫ p, (G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F1j x (u, p) ∂volume)
              - x * (G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F2j x (u, p) ∂volume))) ∂P := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        dsimp only
        rw [intervalIntegral.integral_of_le (by exact_mod_cast hst)]
        rw [hinner_split p]
        ring
      rw [hrew, integral_sub hInt1 (hInt2.const_mul x), integral_const_mul]
    calc (∫ p, Lfun t p * Real.exp (-x * S t p) ∂P)
          - (∫ p, Lfun s p * Real.exp (-x * S s p) ∂P)
        = (∫ p, G p * (Real.exp (-(A t p + x * S t p)) * ψ (Z t p)) ∂P)
          - (∫ p, G p * (Real.exp (-(A s p + x * S s p)) * ψ (Z s p)) ∂P) := by
            rw [hLHS_t, hLHS_s]
      _ = (∫ p, G p * (∫ u in (s : ℝ)..(t : ℝ),
              if live (ζ p) u then
                Real.exp (-(A u.toNNReal p + x * S u.toNNReal p)) *
                  (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                    - (c u.toNNReal p + x) * ψ (Z u.toNNReal p))
              else 0 ∂volume) ∂P) := hdk
      _ = (∫ p, G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F1j x (u, p) ∂volume) ∂P)
          - x * (∫ p, G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F2j x (u, p) ∂volume) ∂P) := hRHSdyn
      _ = (∫ q, realUmain q * Real.exp (-x * Sprod q) ∂mu)
          - x * (∫ q, realUshift q * Real.exp (-x * Sprod q) ∂mu) := by
            rw [← hFmain_eq x, ← hFshift_eq x]
  have hRfun_real_zero : ∀ x : ℝ, max Cc 0 ≤ x → Rfun (x : ℂ) = 0 := by
    intro x hx
    have hD := hDynReal x hx
    have hRfuneq : Rfun (x : ℂ) =
        (((∫ p, Lfun t p * Real.exp (-x * S t p) ∂P)
          - (∫ p, Lfun s p * Real.exp (-x * S s p) ∂P)
          - (∫ q, realUmain q * Real.exp (-x * Sprod q) ∂mu)
          + x * (∫ q, realUshift q * Real.exp (-x * Sprod q) ∂mu) : ℝ) : ℂ) := by
      unfold Rfun
      simp only [hIL_cast' x t, hIL_cast' x s, hRmain_cast' x, hRshift_cast' x]
      push_cast
      ring
    rw [hRfuneq]
    have hz : ((∫ p, Lfun t p * Real.exp (-x * S t p) ∂P)
          - (∫ p, Lfun s p * Real.exp (-x * S s p) ∂P)
          - (∫ q, realUmain q * Real.exp (-x * Sprod q) ∂mu)
          + x * (∫ q, realUshift q * Real.exp (-x * Sprod q) ∂mu) : ℝ) = 0 := by
      rw [hD]
      ring
    rw [hz, Complex.ofReal_zero]
  have hRfun_analytic : AnalyticOnNhd ℂ Rfun Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr (fun z => hRfun_diff z)
  have hRfun_zero : ∀ C : ℂ, Rfun C = 0 := by
    have hcl : (((Cc + 1 : ℝ) : ℂ) : ℂ) ∈
        closure ({z : ℂ | Rfun z = 0} \ {((Cc + 1 : ℝ) : ℂ)}) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := min (ε / 2) (1 / 2)
      have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
      let y : ℝ := Cc + 1 + δ
      have hy_ge : max Cc 0 ≤ y := by
        rw [max_eq_left hCc]
        dsimp [y]
        linarith [hδpos]
      have hy_ne : ((y : ℂ) ≠ ((Cc + 1 : ℝ) : ℂ)) := by
        intro h
        have h' : y = Cc + 1 := by exact_mod_cast h
        dsimp [y] at h'
        linarith
      refine ⟨(y : ℂ), ⟨?_, hy_ne⟩, ?_⟩
      · exact hRfun_real_zero y hy_ge
      · have hdiff : ((Cc + 1 : ℝ) : ℂ) - (y : ℂ) = ((-δ : ℝ) : ℂ) := by
          dsimp [y]
          push_cast
          ring
        rw [dist_eq_norm, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδpos]
        have hle : δ ≤ ε / 2 := min_le_left _ _
        linarith
    intro C
    exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure
        (f := Rfun) (U := Set.univ) hRfun_analytic
        PreconnectedSpace.isPreconnected_univ (Set.mem_univ _) hcl (Set.mem_univ C)
  exact ⟨hRfun_real_zero, hRfun_analytic, hRfun_zero⟩

end VPFPChaos.Tracking.X2
