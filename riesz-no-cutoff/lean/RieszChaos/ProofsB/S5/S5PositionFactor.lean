module

public import RieszChaos.ProofsB.S5.S5OneStep

/-!
# The `h/u` position factor in the scaled path norm (S5 part (i))

The scaled coordinates of the prediction estimates are `(X, hV) / b`.
When the starting positions of two paths coincide, the position difference
at offset `u` is the integral of the velocity difference, so at offset
`u > 0` one gains the additional factor `h / u` on the position component
(TeX 1381-1383).  This module defines the resulting weighted scaled phase
`scalePhaseHu`, proves the general integral position representation and the
deduction of the `h/u` bound from the accepted scaled bound, and states the
corresponding refined one-step update estimate.

At `u = 0` the factor `h / u` is not defined; we set its weight to `0` in
`huPositionWeight` and record separately that the paths actually coincide
(`integralUpdate_sub_independentPath_zero`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-! ## The `h/u`-weighted scaled phase -/

/-- The weight applied to the position difference at offset `u`: `h / u`
for `u ≠ 0`, and `0` at `u = 0`.  The case `u = 0` carries no position
information; there the position difference itself is zero when the starting
positions coincide. -/
noncomputable def huPositionWeight (h u : ℝ) : ℝ :=
  if u = 0 then 0 else h / u

@[simp] lemma huPositionWeight_zero (h : ℝ) : huPositionWeight h 0 = 0 := by
  simp [huPositionWeight]

lemma huPositionWeight_of_ne {h u : ℝ} (hu : u ≠ 0) :
    huPositionWeight h u = h / u := by
  simp [huPositionWeight, hu]

lemma huPositionWeight_nonneg {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) :
    0 ≤ huPositionWeight h u := by
  unfold huPositionWeight
  split_ifs with h0
  · exact le_refl 0
  · exact div_nonneg hh hu

/-- The scaled phase `(X, hV) / b` with the additional position factor
`h / u` at offset `u ≠ 0`.  At `u = 0` the position component is set to
zero; see `scalePhaseHu_zero`. -/
noncomputable def scalePhaseHu (b h u : ℝ) (z : Phase) : Phase :=
  (((huPositionWeight h u) / b : ℝ) • position z, ((h / b : ℝ)) • velocity z)

lemma scalePhaseHu_of_ne {b h u : ℝ} (hu : u ≠ 0) (z : Phase) :
    scalePhaseHu b h u z =
      (((h / u) / b : ℝ) • position z, ((h / b : ℝ)) • velocity z) := by
  simp [scalePhaseHu, huPositionWeight_of_ne hu]

@[simp] lemma scalePhaseHu_zero (b h : ℝ) (z : Phase) :
    scalePhaseHu b h 0 z = (0, ((h / b : ℝ)) • velocity z) := by
  simp [scalePhaseHu, huPositionWeight_zero]

lemma norm_scalePhase_eq {b h : ℝ} (hb : 0 < b) (hh : 0 < h) (z : Phase) :
    ‖scalePhase b h z‖ = max (‖position z‖ / b) ((h / b) * ‖velocity z‖) := by
  rw [scalePhase, Prod.norm_def]
  change max ‖((b⁻¹ : ℝ) • position z)‖ ‖((h / b : ℝ) • velocity z)‖ =
    max (‖position z‖ / b) ((h / b) * ‖velocity z‖)
  have h1 : ‖((b⁻¹ : ℝ) • position z)‖ = ‖position z‖ / b := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb), div_eq_inv_mul]
  have h2 : ‖((h / b : ℝ) • velocity z)‖ = (h / b) * ‖velocity z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hh hb)]
  rw [h1, h2]

lemma norm_scalePhaseHu_eq {b h u : ℝ} (hb : 0 < b) (hh : 0 < h)
    (hu : 0 < u) (z : Phase) :
    ‖scalePhaseHu b h u z‖ =
      max ((h / u) * (‖position z‖ / b)) ((h / b) * ‖velocity z‖) := by
  rw [scalePhaseHu_of_ne hu.ne', Prod.norm_def]
  have h1 : ‖(((h / u) / b : ℝ) • position z)‖ =
      (h / u) * (‖position z‖ / b) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (div_pos hh hu) hb)]
    ring
  have h2 : ‖((h / b : ℝ) • velocity z)‖ = (h / b) * ‖velocity z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hh hb)]
  rw [h1, h2]

lemma position_norm_div_le_norm_scalePhase {b h : ℝ} (hb : 0 < b) (hh : 0 < h)
    (z : Phase) :
    ‖position z‖ / b ≤ ‖scalePhase b h z‖ := by
  rw [norm_scalePhase_eq hb hh]
  exact le_max_left _ _

lemma velocity_norm_mul_le_norm_scalePhase {b h : ℝ} (hb : 0 < b) (hh : 0 < h)
    (z : Phase) :
    (h / b) * ‖velocity z‖ ≤ ‖scalePhase b h z‖ := by
  rw [norm_scalePhase_eq hb hh]
  exact le_max_right _ _

/-- The `h/u`-weighted norm dominates the accepted scaled norm whenever
`0 < u ≤ h`; thus the refined estimates below genuinely strengthen the
accepted ones. -/
lemma norm_scalePhase_le_norm_scalePhaseHu {b h u : ℝ} (hb : 0 < b) (hh : 0 < h)
    (hu0 : 0 < u) (huh : u ≤ h) (z : Phase) :
    ‖scalePhase b h z‖ ≤ ‖scalePhaseHu b h u z‖ := by
  rw [norm_scalePhase_eq hb hh, norm_scalePhaseHu_eq hb hh hu0]
  refine max_le_max ?_ (le_refl _)
  have hle : 1 ≤ h / u := (one_le_div hu0).mpr huh
  calc ‖position z‖ / b = 1 * (‖position z‖ / b) := (one_mul _).symm
    _ ≤ (h / u) * (‖position z‖ / b) :=
        mul_le_mul_of_nonneg_right hle (div_nonneg (norm_nonneg _) hb.le)

/-- Component extraction: the `h/u`-weighted bound controls the position
component with the explicit factor `h/u`. -/
lemma position_factor_le_of_norm_scalePhaseHu_le
    {b h u ε : ℝ} (hb : 0 < b) (hh : 0 < h) (hu : 0 < u)
    {z : Phase} (hbound : ‖scalePhaseHu b h u z‖ ≤ ε) :
    (h / u) * (‖position z‖ / b) ≤ ε := by
  rw [norm_scalePhaseHu_eq hb hh hu] at hbound
  exact (le_max_left _ _).trans hbound

/-- Component extraction: the `h/u`-weighted bound controls the velocity
component at the usual scaled rate `h/b`. -/
lemma velocity_le_of_norm_scalePhaseHu_le
    {b h u ε : ℝ} (hb : 0 < b) (hh : 0 < h) (hu : 0 < u)
    {z : Phase} (hbound : ‖scalePhaseHu b h u z‖ ≤ ε) :
    (h / b) * ‖velocity z‖ ≤ ε := by
  rw [norm_scalePhaseHu_eq hb hh hu] at hbound
  exact (le_max_right _ _).trans hbound

/-! ## Integral position representation and the `h/u` bound -/

/-- If two integrated updates start at the same position (not necessarily at
the same velocity), the position difference at time `u ≥ 0` is the integral
of the velocity difference. -/
lemma position_eq_integral_velocity_of_integralUpdate_sub
    {rhs₁ rhs₂ : ℝ → Pos} {z₁ z₂ : Phase} {u : ℝ} (hu0 : 0 ≤ u)
    (hpos : position z₁ = position z₂)
    (hcont₁ : ContinuousOn (fun r : ℝ => integralUpdate rhs₁ z₁ r)
      (Set.Icc (0 : ℝ) u))
    (hcont₂ : ContinuousOn (fun r : ℝ => integralUpdate rhs₂ z₂ r)
      (Set.Icc (0 : ℝ) u)) :
    position (integralUpdate rhs₁ z₁ u - integralUpdate rhs₂ z₂ u) =
      ∫ r in (0 : ℝ)..u,
        velocity (integralUpdate rhs₁ z₁ r - integralUpdate rhs₂ z₂ r) := by
  have hproj : Continuous (fun p : Phase => velocity p) := by
    simpa [velocity] using (continuous_snd : Continuous fun p : Pos × Pos => p.2)
  have hvel₁ : ContinuousOn (fun r : ℝ => velocity (integralUpdate rhs₁ z₁ r))
      (Set.Icc (0 : ℝ) u) := hproj.comp_continuousOn hcont₁
  have hvel₂ : ContinuousOn (fun r : ℝ => velocity (integralUpdate rhs₂ z₂ r))
      (Set.Icc (0 : ℝ) u) := hproj.comp_continuousOn hcont₂
  have hint₁ : IntervalIntegrable (fun r : ℝ => velocity (integralUpdate rhs₁ z₁ r))
      volume (0 : ℝ) u := by
    have h' : ContinuousOn (fun r : ℝ => velocity (integralUpdate rhs₁ z₁ r))
        (Set.uIcc (0 : ℝ) u) := by rwa [uIcc_of_le hu0]
    exact h'.intervalIntegrable
  have hint₂ : IntervalIntegrable (fun r : ℝ => velocity (integralUpdate rhs₂ z₂ r))
      volume (0 : ℝ) u := by
    have h' : ContinuousOn (fun r : ℝ => velocity (integralUpdate rhs₂ z₂ r))
        (Set.uIcc (0 : ℝ) u) := by rwa [uIcc_of_le hu0]
    exact h'.intervalIntegrable
  have hL₁ : position (integralUpdate rhs₁ z₁ u) =
      position z₁ + ∫ r in (0 : ℝ)..u, velocity (integralUpdate rhs₁ z₁ r) := by
    simp [integralUpdate, position, velocity]
  have hL₂ : position (integralUpdate rhs₂ z₂ u) =
      position z₂ + ∫ r in (0 : ℝ)..u, velocity (integralUpdate rhs₂ z₂ r) := by
    simp [integralUpdate, position, velocity]
  have hdiff : position (integralUpdate rhs₁ z₁ u - integralUpdate rhs₂ z₂ u) =
      position (integralUpdate rhs₁ z₁ u) - position (integralUpdate rhs₂ z₂ u) := rfl
  rw [hdiff, hL₁, hL₂, ← hpos]
  have habel : (position z₁ + ∫ r in (0 : ℝ)..u, velocity (integralUpdate rhs₁ z₁ r)) -
      (position z₁ + ∫ r in (0 : ℝ)..u, velocity (integralUpdate rhs₂ z₂ r)) =
      (∫ r in (0 : ℝ)..u, velocity (integralUpdate rhs₁ z₁ r)) -
        ∫ r in (0 : ℝ)..u, velocity (integralUpdate rhs₂ z₂ r) := by
    abel
  rw [habel, ← intervalIntegral.integral_sub hint₁ hint₂]
  refine intervalIntegral.integral_congr ?_
  intro r _
  rfl

/-- Core `h/u` estimate: if a path difference has zero position at time
zero (or more generally a position representation as an integral of the
velocity difference) and its velocity is bounded by `(h/b)⁻¹ ε`, then the
`h/u`-weighted scaled phase at time `u > 0` is bounded by the same `ε`. -/
lemma norm_scalePhaseHu_le_of_velocity_bound
    {b h u ε : ℝ} (hb : 0 < b) (hh : 0 < h) (hu0 : 0 < u)
    {γ η : ℝ → Phase}
    (hvelcont : ContinuousOn (fun r : ℝ => velocity (γ r - η r))
      (Set.Icc (0 : ℝ) u))
    (hrepr : position (γ u - η u) =
      ∫ r in (0 : ℝ)..u, velocity (γ r - η r))
    (hclose : ∀ r ∈ Set.Icc (0 : ℝ) u,
      ‖scalePhase b h (γ r - η r)‖ ≤ ε) :
    ‖scalePhaseHu b h u (γ u - η u)‖ ≤ ε := by
  have hcont_norm : ContinuousOn (fun r : ℝ => ‖velocity (γ r - η r)‖)
      (Set.Icc (0 : ℝ) u) := hvelcont.norm
  have hintnorm : IntervalIntegrable (fun r : ℝ => ‖velocity (γ r - η r)‖)
      volume (0 : ℝ) u := by
    have h' : ContinuousOn (fun r : ℝ => ‖velocity (γ r - η r)‖)
        (Set.uIcc (0 : ℝ) u) := by rw [uIcc_of_le hu0.le]; exact hcont_norm
    exact h'.intervalIntegrable
  have hvel_bound : ∀ r ∈ Set.Icc (0 : ℝ) u,
      ‖velocity (γ r - η r)‖ ≤ (b / h) * ε := by
    intro r hr
    have h1 : (h / b) * ‖velocity (γ r - η r)‖ ≤ ε :=
      (velocity_norm_mul_le_norm_scalePhase hb hh _).trans (hclose r hr)
    have hbh : 0 < b / h := div_pos hb hh
    have h2 : ‖velocity (γ r - η r)‖ =
        (b / h) * ((h / b) * ‖velocity (γ r - η r)‖) := by
      field_simp [hb.ne', hh.ne']
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 hbh.le
  have hpos_bound : ‖position (γ u - η u)‖ ≤ u * ((b / h) * ε) := by
    rw [hrepr]
    have h1 : ‖∫ r in (0 : ℝ)..u, velocity (γ r - η r)‖ ≤
        ∫ r in (0 : ℝ)..u, ‖velocity (γ r - η r)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hu0.le
    have h2 : ∫ r in (0 : ℝ)..u, ‖velocity (γ r - η r)‖ ≤
        ∫ r in (0 : ℝ)..u, (b / h) * ε := by
      refine intervalIntegral.integral_mono_on hu0.le hintnorm intervalIntegrable_const ?_
      intro r hr
      exact hvel_bound r hr
    have h3 : ∫ r in (0 : ℝ)..u, (b / h) * ε = u * ((b / h) * ε) := by
      rw [intervalIntegral.integral_const]
      ring
    exact h1.trans (h2.trans_eq h3)
  rw [norm_scalePhaseHu_eq hb hh hu0, max_le_iff]
  constructor
  · have hdiv : ‖position (γ u - η u)‖ / b ≤ (u * ((b / h) * ε)) / b :=
      div_le_div_of_nonneg_right hpos_bound hb.le
    have hhu_nn : 0 ≤ h / u := (div_pos hh hu0).le
    have hle : (h / u) * (‖position (γ u - η u)‖ / b) ≤
        (h / u) * ((u * ((b / h) * ε)) / b) :=
      mul_le_mul_of_nonneg_left hdiv hhu_nn
    have heq : (h / u) * ((u * ((b / h) * ε)) / b) = ε := by
      field_simp [hb.ne', hh.ne', hu0.ne']
    exact hle.trans_eq heq
  · exact (velocity_norm_mul_le_norm_scalePhase hb hh _).trans
      (hclose u ⟨hu0.le, le_refl u⟩)

/-- The `h/u` refinement of an integral-update comparison: if two integrated
updates with `position z₁ = position z₂` are within `ε` in the accepted scaled
norm on `[0,h]`, then at every offset `0 < u ≤ h` their difference is within
`ε` in the `h/u`-weighted scaled norm. -/
lemma norm_scalePhaseHu_le_of_integralUpdate_sub
    {b h u ε : ℝ} (hb : 0 < b) (hh : 0 < h)
    (hu0 : 0 < u) (huh : u ≤ h)
    {rhs₁ rhs₂ : ℝ → Pos} {z₁ z₂ : Phase}
    (hpos : position z₁ = position z₂)
    (hcont₁ : ContinuousOn (fun r : ℝ => integralUpdate rhs₁ z₁ r)
      (Set.Icc (0 : ℝ) h))
    (hcont₂ : ContinuousOn (fun r : ℝ => integralUpdate rhs₂ z₂ r)
      (Set.Icc (0 : ℝ) h))
    (hclose : ∀ r ∈ Set.Icc (0 : ℝ) h,
      ‖scalePhase b h (integralUpdate rhs₁ z₁ r - integralUpdate rhs₂ z₂ r)‖ ≤ ε) :
    ‖scalePhaseHu b h u (integralUpdate rhs₁ z₁ u - integralUpdate rhs₂ z₂ u)‖ ≤ ε := by
  have hcont₁u : ContinuousOn (fun r : ℝ => integralUpdate rhs₁ z₁ r)
      (Set.Icc (0 : ℝ) u) :=
    hcont₁.mono (by intro r hr; exact ⟨hr.1, le_trans hr.2 huh⟩)
  have hcont₂u : ContinuousOn (fun r : ℝ => integralUpdate rhs₂ z₂ r)
      (Set.Icc (0 : ℝ) u) :=
    hcont₂.mono (by intro r hr; exact ⟨hr.1, le_trans hr.2 huh⟩)
  have hrepr := position_eq_integral_velocity_of_integralUpdate_sub hu0.le hpos hcont₁u hcont₂u
  have hproj : Continuous (fun p : Phase => velocity p) := by
    simpa [velocity] using (continuous_snd : Continuous fun p : Pos × Pos => p.2)
  have hvelcont : ContinuousOn
      (fun r : ℝ => velocity (integralUpdate rhs₁ z₁ r - integralUpdate rhs₂ z₂ r))
      (Set.Icc (0 : ℝ) u) :=
    hproj.comp_continuousOn (hcont₁u.sub hcont₂u)
  have hcloseu : ∀ r ∈ Set.Icc (0 : ℝ) u,
      ‖scalePhase b h (integralUpdate rhs₁ z₁ r - integralUpdate rhs₂ z₂ r)‖ ≤ ε :=
    fun r hr => hclose r ⟨hr.1, le_trans hr.2 huh⟩
  exact norm_scalePhaseHu_le_of_velocity_bound hb hh hu0 hvelcont hrepr hcloseu

/-- Boundary case `u = 0`: an integrated update with the same starting phase
as the independent characteristic equals it at offset zero. -/
lemma integralUpdate_sub_independentPath_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (rhs : ℝ → Pos) (z : Phase) :
    integralUpdate rhs z 0 - independentPath Φ s 0 z = 0 := by
  rw [integralUpdate_zero]
  have hs_mem : s ∈ profileTimeInterval T := mem_profileTimeInterval_of_mem_Icc hT hs
  have h0 : independentPath Φ s 0 z = z := by
    simp [independentPath, hΦ.identity s hs_mem z]
  rw [h0, sub_self]

/-- **The `h/u`-weighted one-step update estimate of S5 (TeX 1377-1455).**
Under the same hypotheses as `prediction_update_step_close`, for every offset
`0 < u ≤ h` the updated path differs from the independent characteristic by
the forcing term plus the `eq:links` contraction in the `h/u`-weighted scaled
norm.  For `u = 0`, see `integralUpdate_sub_independentPath_zero`. -/
theorem prediction_update_step_close_hu
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hgood : PredictionGood C α T f χ flow s N Z)
    (j : Fin 2)
    (hQ : PredictionScaledForceDerivInput α χ row N (predictionRadii row N j) 1)
    (c a a' : Fin N)
    (γ : Fin N → ℝ → Phase)
    (hγcont : ∀ k : Fin N, ContinuousOn (γ k) (Set.Icc (0 : ℝ) (signH row N)))
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hγclose : ∀ k : Fin N, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scalePhase (signBPrime row N) (signH row N)
        (γ k r - independentPath flow.Φ s r (Z k))‖ ≤ ε)
    (hεmaj : signBPrime row N * (2 * ε) * (predictionP row + 1) ≤
      predictionRadii row N j / 2)
    (hEcont : ContinuousOn
      (fun r : ℝ => rieszField α f (s + r)
        (position (independentPath flow.Φ s r (Z c))))
      (Set.Icc (0 : ℝ) (signH row N))) :
    ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
      ‖scalePhaseHu (signBPrime row N) (signH row N) u
        (integralUpdate
            (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ predictionOmitIndex c a a',
              predictionQ α χ row N (predictionRadii row N j)
                (position (γ c r - γ p' r)) (velocity (γ c r - γ p' r)))
            (Z c) u - independentPath flow.Φ s u (Z c))‖ ≤
        (predictionRadii row N j / signBPrime row N) *
            (C * predictionTarget row N j) +
          18 * (hQ.C 1) * (C * predictionTarget row N j) * ε := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let lval : ℝ := predictionRadii row N j
  let S : Finset (Fin N) := predictionOmitIndex c a a'
  let rhsA : ℝ → Pos := fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ S,
    predictionQ α χ row N lval
      (position (γ c r - γ p' r)) (velocity (γ c r - γ p' r))
  let rhsE : ℝ → Pos := fun r =>
    rieszField α f (s + r) (position (independentPath flow.Φ s r (Z c)))
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hcontA : ContinuousOn rhsA (Set.Icc (0 : ℝ) h) := by
    have hQsum : ContinuousOn (fun r : ℝ => ∑ p' ∈ S,
        predictionQ α χ row N lval
          (position (γ c r - γ p' r)) (velocity (γ c r - γ p' r)))
        (Set.Icc (0 : ℝ) h) := by
      refine continuousOn_finsetSum S (fun p' hp' => ?_)
      exact continuousOn_predictionQ_comp hχ ((hγcont c).sub (hγcont p'))
    simpa [rhsA] using continuousOn_smul_const_fun hQsum ((N : ℝ)⁻¹)
  have hcontE : ContinuousOn rhsE (Set.Icc (0 : ℝ) h) := by
    simpa [rhsE] using hEcont
  have hcontU₁ : ContinuousOn (fun r : ℝ => integralUpdate rhsA (Z c) r)
      (Set.Icc (0 : ℝ) h) :=
    continuousOn_integralUpdate rhsA (Z c) hhpos.le hcontA
  have hcontU₂ : ContinuousOn (fun r : ℝ => integralUpdate rhsE (Z c) r)
      (Set.Icc (0 : ℝ) h) :=
    continuousOn_integralUpdate rhsE (Z c) hhpos.le hcontE
  intro u hu
  have hu_pos : 0 < u := hu.1
  have hu_le : u ≤ h := hu.2
  have hind_eq_u : independentPath flow.Φ s u (Z c) = integralUpdate rhsE (Z c) u := by
    refine independentPath_eq_integralUpdate flow.characteristic hs hT hu_pos.le
      (le_trans hu_le hhle) (Z c) ?_
    exact hEcont.mono (by intro r hr; exact ⟨hr.1, le_trans hr.2 hu_le⟩)
  have hclose : ∀ r ∈ Set.Icc (0 : ℝ) h,
      ‖scalePhase b h (integralUpdate rhsA (Z c) r - integralUpdate rhsE (Z c) r)‖ ≤
        (predictionRadii row N j / signBPrime row N) *
            (C * predictionTarget row N j) +
          18 * (hQ.C 1) * (C * predictionTarget row N j) * ε := by
    intro r hr
    have hstep := prediction_update_step_close (flow := flow) (s := s) (C := C)
      (N := N) (Z := Z) hχ hrow hd hN hs hT hC hgood j hQ c a a'
      γ hγcont (u := r) (ε := ε) hr hε0 hγclose hεmaj hEcont
    have hind_eq_r : independentPath flow.Φ s r (Z c) = integralUpdate rhsE (Z c) r := by
      refine independentPath_eq_integralUpdate flow.characteristic hs hT hr.1
        (le_trans hr.2 hhle) (Z c) ?_
      exact hEcont.mono (by intro q hq; exact ⟨hq.1, le_trans hq.2 hr.2⟩)
    rw [← hind_eq_r]
    simpa [b, h, lval, rhsA, S] using hstep
  have hmain := norm_scalePhaseHu_le_of_integralUpdate_sub (b := b) (h := h) (u := u)
    (ε := (predictionRadii row N j / signBPrime row N) *
            (C * predictionTarget row N j) +
          18 * (hQ.C 1) * (C * predictionTarget row N j) * ε)
    hbpos hhpos hu_pos hu_le rfl hcontU₁ hcontU₂ hclose
  rw [hind_eq_u]
  simpa [b, h, lval, rhsA, S, rhsE] using hmain

end RieszChaos
