module

public import VPFPChaos.Tracking.X2.X2SignedStoppedSetup

/-!
# X2: integral and parameter-differentiability facts for stopped Dynkin

This module factors the analytic integral identities and differentiability
estimates out of the long stopped signed Dynkin proof.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- Integral, swap and parameter-differentiability facts for the stopped signed
Dynkin argument. -/
lemma trkX2_signed_integral_facts
    {U : Type*} [MeasurableSpace U] {k N : ℕ} {hk : k ≤ N} {σ : ℝ}
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W)
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M)
    (ψ : (Fin k → Phase) → ℝ) (c : ℝ≥0 → Samp U N → ℝ)
    {A : ℝ≥0 → Samp U N → ℝ} (s t : ℝ≥0) (hst : s ≤ t)
    (G : Samp U N → ℝ) (B Cc K BoundMain BoundShift : ℝ)
    (hBoundMain_nonneg : 0 ≤ BoundMain) (hBoundShift_nonneg : 0 ≤ BoundShift)
    (hK0 : 0 ≤ K) :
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
    (∀ r, Measurable (S r)) →
    (∀ r, Measurable (Lfun r)) →
    (∀ r p, |Lfun r p| ≤ |B| * (Real.exp (Cc * (r : ℝ)) * K)) →
    (∀ r, Integrable (fun p => ((Lfun r p : ℝ) : ℂ)) P) →
    Measurable Sprod → (∀ q, |Sprod q| ≤ (t : ℝ)) →
    Measurable realUmain → Measurable realUshift →
    Measurable Umain → Measurable Ushift →
    (∀ q, ‖Umain q‖ ≤ BoundMain) → (∀ q, ‖Ushift q‖ ≤ BoundShift) →
    Integrable Umain mu → Integrable Ushift mu →
    (∀ x : ℝ, Integrable (fun q => realUmain q * Real.exp (-x * Sprod q)) mu) ∧
    (∀ x : ℝ, Integrable (fun q => realUshift q * Real.exp (-x * Sprod q)) mu) ∧
    (∀ C0 : ℂ, DifferentiableAt ℂ Rfun C0) ∧
    (∀ (x : ℝ) (r : ℝ≥0), IL r (x : ℂ) =
      ((∫ p, Lfun r p * Real.exp (-x * S r p) ∂P : ℝ) : ℂ)) ∧
    (∀ x : ℝ, Rmain (x : ℂ) =
      ((∫ q, realUmain q * Real.exp (-x * Sprod q) ∂mu : ℝ) : ℂ)) ∧
    (∀ x : ℝ, Rshift (x : ℂ) =
      ((∫ q, realUshift q * Real.exp (-x * Sprod q) ∂mu : ℝ) : ℂ)) ∧
    (∀ x : ℝ, (∫ q, realUmain q * Real.exp (-x * Sprod q) ∂mu) =
      ∫ p, (∫ u in Set.Ioc (s : ℝ) (t : ℝ),
          realUmain (u, p) * Real.exp (-x * Sprod (u, p)) ∂volume) ∂P) ∧
    (∀ x : ℝ, (∫ q, realUshift q * Real.exp (-x * Sprod q) ∂mu) =
      ∫ p, (∫ u in Set.Ioc (s : ℝ) (t : ℝ),
          realUshift (u, p) * Real.exp (-x * Sprod (u, p)) ∂volume) ∂P) ∧
    (∀ (x : ℝ) (p : Samp U N),
      (∫ u in Set.Ioc (s : ℝ) (t : ℝ),
          realUmain (u, p) * Real.exp (-x * Sprod (u, p)) ∂volume)
        = G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ),
            if live (ζ p) u then
              Real.exp (-A u.toNNReal p) *
                (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                  - c u.toNNReal p * ψ (Z u.toNNReal p)) *
                Real.exp (-x * S u.toNNReal p)
            else 0 ∂volume)) ∧
    (∀ (x : ℝ) (p : Samp U N),
      (∫ u in Set.Ioc (s : ℝ) (t : ℝ),
          realUshift (u, p) * Real.exp (-x * Sprod (u, p)) ∂volume)
        = G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ),
            if live (ζ p) u then
              Real.exp (-A u.toNNReal p) * ψ (Z u.toNNReal p) *
                Real.exp (-x * S u.toNNReal p)
            else 0 ∂volume)) := by
  dsimp only
  intro hSmeas hLmeas hL_bound hL_int hSprod_meas hSprod_bd
    hrealUmain_meas hrealUshift_meas hUmain_meas hUshift_meas
    hUmain_bound hUshift_bound hUmain_int hUshift_int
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
  haveI hWprob : IsProbabilityMeasure W := hW.isProbabilityMeasure
  haveI hPprob : IsProbabilityMeasure P := by
    dsimp [P, Pr]
    infer_instance
  haveI hmuTfin : IsFiniteMeasure muT := by
    dsimp [muT]
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  haveI hmufin : IsFiniteMeasure mu := inferInstance
  have hS_bound_self : ∀ r p, |S r p| ≤ (r : ℝ) := by
    intro r p
    have hnn := trkX2_stopClock_nonneg hk hS r p
    rw [abs_of_nonneg hnn]
    exact trkX2_stopClock_le hk hS r p
  have hRfun_diff : ∀ C0 : ℂ, DifferentiableAt ℂ Rfun C0 := by
    intro C0
    have hLt : DifferentiableAt ℂ (IL t) C0 :=
      trkX2_differentiableAt_integral_cexp (μ := P) (S := S t)
        (f := fun p => ((Lfun t p : ℝ) : ℂ)) (hSmeas t)
        (Complex.continuous_ofReal.measurable.comp (hLmeas t))
        ⟨(t : ℝ), t.2, fun p => hS_bound_self t p⟩ (hL_int t)
    have hLs : DifferentiableAt ℂ (IL s) C0 :=
      trkX2_differentiableAt_integral_cexp (μ := P) (S := S s)
        (f := fun p => ((Lfun s p : ℝ) : ℂ)) (hSmeas s)
        (Complex.continuous_ofReal.measurable.comp (hLmeas s))
        ⟨(s : ℝ), s.2, fun p => hS_bound_self s p⟩ (hL_int s)
    have hSprod_sb : ∃ T : ℝ, 0 ≤ T ∧ ∀ q, |Sprod q| ≤ T :=
      ⟨(t : ℝ), t.2, hSprod_bd⟩
    have hRm : DifferentiableAt ℂ Rmain C0 :=
      trkX2_differentiableAt_integral_cexp (μ := mu) (S := Sprod)
        (f := Umain) hSprod_meas hUmain_meas hSprod_sb hUmain_int
    have hRsMul : DifferentiableAt ℂ (fun C => C * Rshift C) C0 :=
      trkX2_differentiableAt_mul_integral_cexp (μ := mu) (S := Sprod)
        (f := Ushift) hSprod_meas hUshift_meas hSprod_sb hUshift_int
    have h1 := hLt.sub hLs
    have h2 := h1.sub hRm
    exact h2.add hRsMul
  have hrealUmain_abs : ∀ q, |realUmain q| ≤ BoundMain := by
    intro q
    simpa [Umain, realUmain, Complex.norm_real, Real.norm_eq_abs] using hUmain_bound q
  have hrealUshift_abs : ∀ q, |realUshift q| ≤ BoundShift := by
    intro q
    simpa [Ushift, realUshift, Complex.norm_real, Real.norm_eq_abs] using hUshift_bound q
  have hSprod_exp_bd : ∀ (x : ℝ) (q : ℝ × Samp U N),
      Real.exp (-x * Sprod q) ≤ Real.exp (|x| * (t : ℝ)) := by
    intro x q
    apply Real.exp_le_exp.mpr
    have hS := hSprod_bd q
    have h1 : -x * Sprod q ≤ |x * Sprod q| := by
      simpa [neg_mul] using neg_le_abs (x * Sprod q)
    have h2 : |x * Sprod q| ≤ |x| * (t : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hS (abs_nonneg x)
    linarith
  have hFmain_int : ∀ x : ℝ,
      Integrable (fun q => realUmain q * Real.exp (-x * Sprod q)) mu := by
    intro x
    have hmeas : Measurable fun q : ℝ × Samp U N =>
        realUmain q * Real.exp (-x * Sprod q) :=
      hrealUmain_meas.mul (Real.measurable_exp.comp (measurable_const.mul hSprod_meas))
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (BoundMain * Real.exp (|x| * (t : ℝ))) (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hrealUmain_abs q) (hSprod_exp_bd x q) (Real.exp_pos _).le hBoundMain_nonneg
  have hFshift_int : ∀ x : ℝ,
      Integrable (fun q => realUshift q * Real.exp (-x * Sprod q)) mu := by
    intro x
    have hmeas : Measurable fun q : ℝ × Samp U N =>
        realUshift q * Real.exp (-x * Sprod q) :=
      hrealUshift_meas.mul (Real.measurable_exp.comp (measurable_const.mul hSprod_meas))
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (BoundShift * Real.exp (|x| * (t : ℝ))) (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hrealUshift_abs q) (hSprod_exp_bd x q) (Real.exp_pos _).le hBoundShift_nonneg
  have hLint_x : ∀ (r : ℝ≥0) (x : ℝ),
      Integrable (fun p => Lfun r p * Real.exp (-x * S r p)) P := by
    intro r x
    have hmeas : Measurable fun p : Samp U N =>
        Lfun r p * Real.exp (-x * S r p) :=
      (hLmeas r).mul (Real.measurable_exp.comp (measurable_const.mul (hSmeas r)))
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (|B| * (Real.exp (Cc * (r : ℝ)) * K) * Real.exp (|x| * (r : ℝ)))
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hSb : |S r p| ≤ (r : ℝ) := hS_bound_self r p
    have hexp_le : Real.exp (-x * S r p) ≤ Real.exp (|x| * (r : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h1 : -x * S r p ≤ |x * S r p| := by
        simpa [neg_mul] using neg_le_abs (x * S r p)
      have h2 : |x * S r p| ≤ |x| * (r : ℝ) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hSb (abs_nonneg x)
      linarith
    have hL := hL_bound r p
    have hLnn : 0 ≤ |B| * (Real.exp (Cc * (r : ℝ)) * K) :=
      mul_nonneg (abs_nonneg B) (mul_nonneg (Real.exp_pos _).le hK0)
    exact mul_le_mul hL hexp_le (Real.exp_pos _).le hLnn

  have hcomplex_exp_eq : ∀ (x r : ℝ),
      Complex.exp (-(x : ℂ) * (r : ℂ)) = ((Real.exp (-x * r) : ℝ) : ℂ) := by
    intro x r
    have h : (-(x : ℂ) * (r : ℂ)) = ((-x * r : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.ofReal_exp]
  have hIL_cast : ∀ (x : ℝ) (r : ℝ≥0), IL r (x : ℂ) =
      ((∫ p, Lfun r p * Real.exp (-x * S r p) ∂P : ℝ) : ℂ) := by
    intro x r
    unfold IL
    have hpt : (fun p : Samp U N => ((Lfun r p : ℝ) : ℂ) *
        Complex.exp (-(x : ℂ) * (S r p : ℂ)))
        = fun p : Samp U N => (((Lfun r p * Real.exp (-x * S r p) : ℝ)) : ℂ) := by
      funext p
      rw [hcomplex_exp_eq x (S r p), ← Complex.ofReal_mul]
    rw [hpt]
    exact integral_ofReal
  have hRmain_cast : ∀ x : ℝ, Rmain (x : ℂ) =
      ((∫ q, realUmain q * Real.exp (-x * Sprod q) ∂mu : ℝ) : ℂ) := by
    intro x
    unfold Rmain
    have hpt : (fun q : ℝ × Samp U N => ((realUmain q : ℝ) : ℂ) *
        Complex.exp (-(x : ℂ) * (Sprod q : ℂ)))
        = fun q : ℝ × Samp U N => (((realUmain q * Real.exp (-x * Sprod q) : ℝ)) : ℂ) := by
      funext q
      rw [hcomplex_exp_eq x (Sprod q), ← Complex.ofReal_mul]
    rw [hpt]
    exact integral_ofReal
  have hRshift_cast : ∀ x : ℝ, Rshift (x : ℂ) =
      ((∫ q, realUshift q * Real.exp (-x * Sprod q) ∂mu : ℝ) : ℂ) := by
    intro x
    unfold Rshift
    have hpt : (fun q : ℝ × Samp U N => ((realUshift q : ℝ) : ℂ) *
        Complex.exp (-(x : ℂ) * (Sprod q : ℂ)))
        = fun q : ℝ × Samp U N => (((realUshift q * Real.exp (-x * Sprod q) : ℝ)) : ℂ) := by
      funext q
      rw [hcomplex_exp_eq x (Sprod q), ← Complex.ofReal_mul]
    rw [hpt]
    exact integral_ofReal
  have hFmain_swap : ∀ x : ℝ,
      (∫ q, realUmain q * Real.exp (-x * Sprod q) ∂mu)
        = ∫ p, (∫ u in Set.Ioc (s : ℝ) (t : ℝ),
            realUmain (u, p) * Real.exp (-x * Sprod (u, p)) ∂volume) ∂P := by
    intro x
    have h := integral_prod_symm (μ := muT) (ν := P)
      (f := fun q : ℝ × Samp U N => realUmain q * Real.exp (-x * Sprod q))
      (hFmain_int x)
    simpa [mu, muT] using h
  have hFshift_swap : ∀ x : ℝ,
      (∫ q, realUshift q * Real.exp (-x * Sprod q) ∂mu)
        = ∫ p, (∫ u in Set.Ioc (s : ℝ) (t : ℝ),
            realUshift (u, p) * Real.exp (-x * Sprod (u, p)) ∂volume) ∂P := by
    intro x
    have h := integral_prod_symm (μ := muT) (ν := P)
      (f := fun q : ℝ × Samp U N => realUshift q * Real.exp (-x * Sprod q))
      (hFshift_int x)
    simpa [mu, muT] using h
  have hinner_main : ∀ (x : ℝ) (p : Samp U N),
      (∫ u in Set.Ioc (s : ℝ) (t : ℝ),
          realUmain (u, p) * Real.exp (-x * Sprod (u, p)) ∂volume)
        = G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ),
            if live (ζ p) u then
              Real.exp (-A u.toNNReal p) *
                (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                  - c u.toNNReal p * ψ (Z u.toNNReal p)) *
                Real.exp (-x * S u.toNNReal p)
            else 0 ∂volume) := by
    intro x p
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hSprod_u : Sprod (u, p) = S u.toNNReal p := by
      unfold Sprod
      rw [if_pos hu]
    rw [hSprod_u]
    unfold realUmain
    rw [if_pos hu]
    by_cases hl : live (ζ p) u
    · rw [if_pos hl, if_pos hl]
      ring
    · rw [if_neg hl, if_neg hl]
      simp
  have hinner_shift : ∀ (x : ℝ) (p : Samp U N),
      (∫ u in Set.Ioc (s : ℝ) (t : ℝ),
          realUshift (u, p) * Real.exp (-x * Sprod (u, p)) ∂volume)
        = G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ),
            if live (ζ p) u then
              Real.exp (-A u.toNNReal p) * ψ (Z u.toNNReal p) *
                Real.exp (-x * S u.toNNReal p)
            else 0 ∂volume) := by
    intro x p
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hSprod_u : Sprod (u, p) = S u.toNNReal p := by
      unfold Sprod
      rw [if_pos hu]
    rw [hSprod_u]
    unfold realUshift
    rw [if_pos hu]
    by_cases hl : live (ζ p) u
    · rw [if_pos hl, if_pos hl]
      ring
    · rw [if_neg hl, if_neg hl]
      simp
  exact ⟨hFmain_int, hFshift_int, hRfun_diff, hIL_cast, hRmain_cast, hRshift_cast,
    hFmain_swap, hFshift_swap, hinner_main, hinner_shift⟩

end VPFPChaos.Tracking.X2
