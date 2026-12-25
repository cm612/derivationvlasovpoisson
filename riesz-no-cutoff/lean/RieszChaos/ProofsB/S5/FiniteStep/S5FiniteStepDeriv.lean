module

public import RieszChaos.ProofsB.S5.Limit.S5LimitDetBound
public import RieszChaos.ProofsB.S5.Base.S5BaseUpdate
public import RieszChaos.ProofsB.S4.S4S1First
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepBasic

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

lemma continuousOn_const_smul_fun_gen {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set X} {f : X → E}
    (h : ContinuousOn f s) (c : ℝ) :
    ContinuousOn (fun x => c • f x) s := by
  have h' := h.const_smul c
  change ContinuousOn (fun x => c • f x) s at h'
  exact h'

/-! ## General continuity of the force derivatives along a path family -/

/-- General form of `continuousOn_iteratedFDeriv_scaledPredictionQ_independent_one`:
if `γ` is time-continuous with continuous time-derivative and `C¹` in the
initial phase, then the derivatives (up to order one in the pair variable)
of `Q̃ ∘ scaledRelativePath γ B` are continuous in time. -/
lemma continuousOn_iteratedFDeriv_scaledPredictionQ_gen_one
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ}
    {lval b h : ℝ}
    (hχ : SmoothCutoff χ) (hN : 1 ≤ N) (hl : 0 < lval)
    {γ : ℝ → Phase → Phase} {B : ℝ → Phase}
    (hγcont : ∀ z : Phase, ContinuousOn (fun r : ℝ => scaledPath b h γ r z)
      (Set.Icc (0 : ℝ) h))
    (hγcd : ∀ r ∈ Set.Icc (0 : ℝ) h,
      ContDiff ℝ 1 (scaledPath b h γ r))
    (hJcont : ∀ z : Phase, ContinuousOn (fun r : ℝ =>
      fderiv ℝ (scaledPath b h γ r) z) (Set.Icc (0 : ℝ) h))
    (hB : ContinuousOn B (Set.Icc (0 : ℝ) h))
    (w : Phase × Phase) :
    ∀ i, i ≤ 1 → ContinuousOn (fun r : ℝ =>
      iteratedFDeriv ℝ i
        (fun w' : Phase × Phase =>
          scaledPredictionQ α χ row N lval b h
            (scaledRelativePath b h γ (fun r _ => B r) r w')) w)
      (Set.Icc (0 : ℝ) h) := by
  let Q : Phase → Pos := fun q => scaledPredictionQ α χ row N lval b h q
  have hQcd : ContDiff ℝ (⊤ : ℕ∞) Q :=
    contDiff_scaledPredictionQ hχ row hN hl b h
  have hQfcont : Continuous (fun q : Phase => fderiv ℝ Q q) :=
    hQcd.continuous_fderiv (by simp)
  have hscale_cont : Continuous (scalePhase b h) :=
    continuous_scalePhase_fun b h
  have hCcont : ContinuousOn (fun r : ℝ => scalePhase b h (B r))
      (Set.Icc (0 : ℝ) h) :=
    hscale_cont.comp_continuousOn hB
  have hrel_eq : ∀ (r : ℝ) (w' : Phase × Phase),
      scaledRelativePath b h γ (fun r _ => B r) r w' =
        scaledPath b h γ r w'.1 - scalePhase b h (B r) := by
    intro r w'
    rw [scaledRelativePath, scaledPath_const_apply]
  have hrel_cont : ContinuousOn (fun r : ℝ =>
      scaledRelativePath b h γ (fun r _ => B r) r w) (Set.Icc (0 : ℝ) h) := by
    have hPcont : ContinuousOn (fun r : ℝ => scaledPath b h γ r w.1)
        (Set.Icc (0 : ℝ) h) := hγcont w.1
    have hsub := hPcont.sub hCcont
    refine hsub.congr ?_
    intro r hr
    exact (hrel_eq r w).symm
  have hPfder_cont : ContinuousOn (fun r : ℝ =>
      fderiv ℝ (scaledPath b h γ r) w.1) (Set.Icc (0 : ℝ) h) :=
    hJcont w.1
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · have hQrel_cont : ContinuousOn (fun r : ℝ =>
        scaledPredictionQ α χ row N lval b h
          (scaledRelativePath b h γ (fun r _ => B r) r w)) (Set.Icc (0 : ℝ) h) :=
      hQcd.continuous.comp_continuousOn hrel_cont
    exact continuousOn_iteratedFDeriv_zero_of_continuous hQrel_cont
  · refine continuousOn_iteratedFDeriv_one_of_fderiv ?_
    have hQrel_cont : ContinuousOn (fun r : ℝ =>
        fderiv ℝ Q (scaledRelativePath b h γ (fun r _ => B r) r w))
        (Set.Icc (0 : ℝ) h) :=
      hQfcont.comp_continuousOn hrel_cont
    let fstCLM : Phase × Phase →L[ℝ] Phase := ContinuousLinearMap.fst ℝ Phase Phase
    have hInner : ContinuousOn (fun r : ℝ =>
        (fderiv ℝ (scaledPath b h γ r) w.1).comp fstCLM)
        (Set.Icc (0 : ℝ) h) :=
      hPfder_cont.clm_comp continuousOn_const
    have hRHS_cont : ContinuousOn (fun r : ℝ =>
        (fderiv ℝ Q (scaledRelativePath b h γ (fun r _ => B r) r w)).comp
          ((fderiv ℝ (scaledPath b h γ r) w.1).comp fstCLM))
        (Set.Icc (0 : ℝ) h) :=
      hQrel_cont.clm_comp hInner
    refine hRHS_cont.congr ?_
    intro r hr
    have hPdiff : DifferentiableAt ℝ (scaledPath b h γ r) w.1 :=
      (hγcd r hr).differentiable (by norm_num) w.1
    have hfun : (fun w'' : Phase × Phase =>
        scaledRelativePath b h γ (fun r _ => B r) r w'') =
        fun w'' => scaledPath b h γ r w''.1 - scalePhase b h (B r) := by
      funext w''
      exact hrel_eq r w''
    have hreldiff : DifferentiableAt ℝ (fun w' : Phase × Phase =>
        scaledRelativePath b h γ (fun r _ => B r) r w') w := by
      rw [hfun]
      exact (hPdiff.comp w differentiableAt_fst).sub (differentiableAt_const _)
    have hQdiff : DifferentiableAt ℝ Q
        (scaledRelativePath b h γ (fun r _ => B r) r w) :=
      hQcd.differentiable (by simp) _
    have hfder_rel : fderiv ℝ (fun w' : Phase × Phase =>
        scaledRelativePath b h γ (fun r _ => B r) r w') w =
        (fderiv ℝ (scaledPath b h γ r) w.1).comp fstCLM := by
      rw [hfun]
      have hPcomp : DifferentiableAt ℝ
          (fun w'' : Phase × Phase => scaledPath b h γ r w''.1) w :=
        hPdiff.comp w differentiableAt_fst
      have hconst : DifferentiableAt ℝ
          (fun _ : Phase × Phase => scalePhase b h (B r)) w :=
        differentiableAt_const _
      rw [fderiv_sub_const]
      have hcomp_eq : (fun w'' : Phase × Phase => scaledPath b h γ r w''.1) =
          (scaledPath b h γ r) ∘ Prod.fst := rfl
      rw [hcomp_eq, fderiv_comp w hPdiff differentiableAt_fst, fderiv_fst]
    change fderiv ℝ (Q ∘ fun w' : Phase × Phase =>
        scaledRelativePath b h γ (fun r _ => B r) r w') w = _
    rw [fderiv_comp w hQdiff hreldiff, hfder_rel]

/-- Global majorant comparability with the uniform upper bound `Mbar`. -/
lemma majorantComparable_global
    {row : ScalesRow} (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {b h : ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (γ₁ γ₂ : ℝ → Phase → Phase) (s : ℝ) (w₀ : Phase × Phase) :
    MajorantComparable row N lval b h
      (1 + max 1 (lval ^ (-(3 - (row.d : ℝ))))) Φ γ₁ γ₂ s w₀ := by
  intro r hr
  let K : ℝ := 1 + max 1 (lval ^ (-(3 - (row.d : ℝ))))
  have hK0 : 0 ≤ K := by
    dsimp [K]
    have h : 0 ≤ lval ^ (-(3 - (row.d : ℝ))) := Real.rpow_nonneg hl.le _
    positivity
  have hU := predictionMScaled_le_Mbar row hd hN hl hlh b h
    (scaledRelativePath b h γ₁ γ₂ r w₀)
  have hM1 : 1 ≤ predictionM row N lval
      (position (independentRel Φ s r (unscalePhase b h w₀.1)
        (unscalePhase b h w₀.2)))
      (velocity (independentRel Φ s r (unscalePhase b h w₀.1)
        (unscalePhase b h w₀.2))) :=
    predictionM_ge_one row hN hl _ _
  have hMge : K ≤ K * predictionMAt row N lval Φ s r
      (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) := by
    have h := mul_le_mul_of_nonneg_left hM1 hK0
    simpa [predictionMAt, independentRel, independentPath] using h
  exact hU.trans hMge

/-- Continuity of the primitive `u ↦ ∫_0^u F` for `F` continuous on `[0,h]`. -/
lemma continuousOn_intervalIntegral_primitive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {h : ℝ} (hh : 0 ≤ h)
    (hF : ContinuousOn F (Set.Icc (0 : ℝ) h)) :
    ContinuousOn (fun u : ℝ => ∫ q in (0 : ℝ)..u, F q) (Set.Icc (0 : ℝ) h) := by
  have hF' : ContinuousOn F (Set.uIcc (0 : ℝ) h) := by
    rwa [Set.uIcc_of_le hh]
  have hint : IntervalIntegrable F volume (0 : ℝ) h := hF'.intervalIntegrable
  have hprim := intervalIntegral.continuousOn_primitive_interval' hint
    (Set.left_mem_uIcc (a := (0 : ℝ)) (b := h))
  rwa [Set.uIcc_of_le hh] at hprim

/-- Continuity in `u` of the first-variable derivative of the scaled summand update. -/
lemma continuousOn_fderivScaledSummandUpdate
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval b h : ℝ}
    (hχ : SmoothCutoff χ) (hN : 1 ≤ N) (hl : 0 < lval) (hh : 0 < h)
    {γ : ℝ → Phase → Phase} {B : ℝ → Phase} {w₂ : Phase}
    (hγcont : ∀ z : Phase, ContinuousOn (fun r : ℝ => scaledPath b h γ r z)
      (Set.Icc (0 : ℝ) h))
    (_hγcd : ∀ r ∈ Set.Icc (0 : ℝ) h, ContDiff ℝ 1 (scaledPath b h γ r))
    (hJcont : ∀ z : Phase, ContinuousOn (fun r : ℝ =>
      fderiv ℝ (scaledPath b h γ r) z) (Set.Icc (0 : ℝ) h))
    (hB : ContinuousOn B (Set.Icc (0 : ℝ) h)) (z : Phase) :
    ContinuousOn (fun u : ℝ =>
      fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
        (lval := lval) (b := b) (h := h) (γ := γ) (B := B) (w₂ := w₂) u z)
      (Set.Icc (0 : ℝ) h) := by
  let Q : Phase → Pos := fun q => scaledPredictionQ α χ row N lval b h q
  have hQcd : ContDiff ℝ (⊤ : ℕ∞) Q :=
    contDiff_scaledPredictionQ hχ row hN hl b h
  have hQfcont : Continuous (fun q : Phase => fderiv ℝ Q q) :=
    hQcd.continuous_fderiv (by simp)
  have hscale_cont : Continuous (scalePhase b h) := continuous_scalePhase_fun b h
  have hCcont : ContinuousOn (fun q : ℝ => scalePhase b h (B q))
      (Set.Icc (0 : ℝ) h) := hscale_cont.comp_continuousOn hB
  have hrel_cont : ContinuousOn (fun q : ℝ =>
      scaledRelativePath b h γ (fun r _ => B r) q (z, w₂)) (Set.Icc (0 : ℝ) h) := by
    have hsub := (hγcont z).sub hCcont
    refine hsub.congr ?_
    intro q hq
    simp [scaledRelativePath, scaledPath]
  let F : ℝ → (Phase →L[ℝ] Pos) := fun q =>
    (fderiv ℝ Q (scaledRelativePath b h γ (fun r _ => B r) q (z, w₂))).comp
      (fderiv ℝ (scaledPath b h γ q) z)
  have hFcont : ContinuousOn F (Set.Icc (0 : ℝ) h) := by
    have h1 : ContinuousOn (fun q : ℝ =>
        fderiv ℝ Q (scaledRelativePath b h γ (fun r _ => B r) q (z, w₂)))
        (Set.Icc (0 : ℝ) h) := hQfcont.comp_continuousOn hrel_cont
    exact h1.clm_comp (hJcont z)
  have hFprim : ContinuousOn (fun u : ℝ => ∫ q in (0 : ℝ)..u, F q)
      (Set.Icc (0 : ℝ) h) :=
    continuousOn_intervalIntegral_primitive hh.le hFcont
  have hvel : ContinuousOn (fun u : ℝ =>
      (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, F q) (Set.Icc (0 : ℝ) h) :=
    continuousOn_const_smul_fun_gen hFprim ((N : ℝ)⁻¹)
  have hinner : ContinuousOn (fun r : ℝ =>
      (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, F q) (Set.Icc (0 : ℝ) h) := hvel
  have houter : ContinuousOn (fun u : ℝ =>
      ∫ r in (0 : ℝ)..u, (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, F q)
      (Set.Icc (0 : ℝ) h) :=
    continuousOn_intervalIntegral_primitive hh.le hinner
  have hpos : ContinuousOn (fun u : ℝ =>
      (h⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, F q)
      (Set.Icc (0 : ℝ) h) :=
    continuousOn_const_smul_fun_gen houter (h⁻¹)
  have hpair : ContinuousOn (fun u : ℝ =>
      ((((h⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, F q)).prod
        ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, F q)))
      (Set.Icc (0 : ℝ) h) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn (hpos.prodMk hvel)
  simpa [fderivScaledSummandUpdate, F] using hpair

end RieszChaos
