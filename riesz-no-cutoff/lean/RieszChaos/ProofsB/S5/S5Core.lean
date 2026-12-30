module

public import RieszChaos.ProofsB.S5.S5Independent

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-! ## Difference of two integrated updates -/

/-- Difference of two integrated updates with the same initial value is the
integrated update with the difference of the accelerations and zero initial
value. -/
lemma integralUpdate_sub_eq
    (rhs₁ rhs₂ : ℝ → Pos) (z0 : Phase) {u : ℝ} (hu0 : 0 ≤ u)
    (hcont₁ : ContinuousOn rhs₁ (Set.Icc (0 : ℝ) u))
    (hcont₂ : ContinuousOn rhs₂ (Set.Icc (0 : ℝ) u)) :
    integralUpdate rhs₁ z0 u - integralUpdate rhs₂ z0 u =
      integralUpdate (fun r => rhs₁ r - rhs₂ r) (0 : Phase) u := by
  let d : ℝ → Pos := fun r => rhs₁ r - rhs₂ r
  have hint₁_u : IntervalIntegrable rhs₁ volume (0 : ℝ) u := by
    have h' : ContinuousOn rhs₁ (Set.uIcc (0 : ℝ) u) := by rwa [uIcc_of_le hu0]
    exact h'.intervalIntegrable
  have hint₂_u : IntervalIntegrable rhs₂ volume (0 : ℝ) u := by
    have h' : ContinuousOn rhs₂ (Set.uIcc (0 : ℝ) u) := by rwa [uIcc_of_le hu0]
    exact h'.intervalIntegrable
  have hdcont : ContinuousOn d (Set.Icc (0 : ℝ) u) := hcont₁.sub hcont₂
  have hintd_u : IntervalIntegrable d volume (0 : ℝ) u := by
    have h' : ContinuousOn d (Set.uIcc (0 : ℝ) u) := by rwa [uIcc_of_le hu0]
    exact h'.intervalIntegrable
  -- primitives
  have hprim₁_cont : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, rhs₁ q)
      (Set.Icc (0 : ℝ) u) := by
    have h' := intervalIntegral.continuousOn_primitive_interval' hint₁_u
      (left_mem_uIcc (a := (0 : ℝ)) (b := u))
    rwa [uIcc_of_le hu0] at h'
  have hprim₂_cont : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, rhs₂ q)
      (Set.Icc (0 : ℝ) u) := by
    have h' := intervalIntegral.continuousOn_primitive_interval' hint₂_u
      (left_mem_uIcc (a := (0 : ℝ)) (b := u))
    rwa [uIcc_of_le hu0] at h'
  have hprimd_cont : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, d q)
      (Set.Icc (0 : ℝ) u) := by
    have h' := intervalIntegral.continuousOn_primitive_interval' hintd_u
      (left_mem_uIcc (a := (0 : ℝ)) (b := u))
    rwa [uIcc_of_le hu0] at h'
  have hV₁_cont : ContinuousOn (fun r : ℝ => velocity z0 + ∫ q in (0 : ℝ)..r, rhs₁ q)
      (Set.Icc (0 : ℝ) u) := continuousOn_const.add hprim₁_cont
  have hV₂_cont : ContinuousOn (fun r : ℝ => velocity z0 + ∫ q in (0 : ℝ)..r, rhs₂ q)
      (Set.Icc (0 : ℝ) u) := continuousOn_const.add hprim₂_cont
  have hVd_cont : ContinuousOn (fun r : ℝ => velocity (0 : Phase) + ∫ q in (0 : ℝ)..r, d q)
      (Set.Icc (0 : ℝ) u) := continuousOn_const.add hprimd_cont
  have hV₁_int : IntervalIntegrable (fun r : ℝ => velocity z0 + ∫ q in (0 : ℝ)..r, rhs₁ q)
      volume (0 : ℝ) u := by
    have h' : ContinuousOn (fun r : ℝ => velocity z0 + ∫ q in (0 : ℝ)..r, rhs₁ q)
        (Set.uIcc (0 : ℝ) u) := by rwa [uIcc_of_le hu0]
    exact h'.intervalIntegrable
  have hV₂_int : IntervalIntegrable (fun r : ℝ => velocity z0 + ∫ q in (0 : ℝ)..r, rhs₂ q)
      volume (0 : ℝ) u := by
    have h' : ContinuousOn (fun r : ℝ => velocity z0 + ∫ q in (0 : ℝ)..r, rhs₂ q)
        (Set.uIcc (0 : ℝ) u) := by rwa [uIcc_of_le hu0]
    exact h'.intervalIntegrable
  have hVd_int : IntervalIntegrable (fun r : ℝ => velocity (0 : Phase) + ∫ q in (0 : ℝ)..r, d q)
      volume (0 : ℝ) u := by
    have h' : ContinuousOn (fun r : ℝ => velocity (0 : Phase) + ∫ q in (0 : ℝ)..r, d q)
        (Set.uIcc (0 : ℝ) u) := by rwa [uIcc_of_le hu0]
    exact h'.intervalIntegrable
  have hprim₁_int : IntervalIntegrable (fun r : ℝ => ∫ q in (0 : ℝ)..r, rhs₁ q)
      volume (0 : ℝ) u := by
    have h' : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, rhs₁ q) (Set.uIcc (0 : ℝ) u) := by
      rwa [uIcc_of_le hu0]
    exact h'.intervalIntegrable
  have hprim₂_int : IntervalIntegrable (fun r : ℝ => ∫ q in (0 : ℝ)..r, rhs₂ q)
      volume (0 : ℝ) u := by
    have h' : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, rhs₂ q) (Set.uIcc (0 : ℝ) u) := by
      rwa [uIcc_of_le hu0]
    exact h'.intervalIntegrable
  have hprimd_int : IntervalIntegrable (fun r : ℝ => ∫ q in (0 : ℝ)..r, d q)
      volume (0 : ℝ) u := by
    have h' : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, d q) (Set.uIcc (0 : ℝ) u) := by
      rwa [uIcc_of_le hu0]
    exact h'.intervalIntegrable
  -- pointwise primitive difference
  have hprim_diff : ∀ r ∈ Set.Icc (0 : ℝ) u,
      (∫ q in (0 : ℝ)..r, rhs₁ q) - (∫ q in (0 : ℝ)..r, rhs₂ q) =
        ∫ q in (0 : ℝ)..r, d q := by
    intro r hr
    have hsub : Set.uIcc (0 : ℝ) r ⊆ Set.uIcc (0 : ℝ) u := by
      rw [uIcc_of_le hr.1, uIcc_of_le hu0]
      intro x hx
      exact ⟨hx.1, le_trans hx.2 hr.2⟩
    have h1 : IntervalIntegrable rhs₁ volume (0 : ℝ) r := hint₁_u.mono_set hsub
    have h2 : IntervalIntegrable rhs₂ volume (0 : ℝ) r := hint₂_u.mono_set hsub
    exact (intervalIntegral.integral_sub h1 h2).symm
  have hRHSpos : position (integralUpdate d (0 : Phase) u) =
      ∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r, d q := by
    simp [integralUpdate, position, velocity]
  have hRHSvel : velocity (integralUpdate d (0 : Phase) u) =
      ∫ r in (0 : ℝ)..u, d r := by
    simp [integralUpdate, velocity]
  apply Prod.ext
  · -- position component
    change position (integralUpdate rhs₁ z0 u) - position (integralUpdate rhs₂ z0 u) =
      position (integralUpdate d (0 : Phase) u)
    have h1 : position (integralUpdate rhs₁ z0 u) =
        position z0 + ∫ r in (0 : ℝ)..u, (velocity z0 + ∫ q in (0 : ℝ)..r, rhs₁ q) := rfl
    have h2 : position (integralUpdate rhs₂ z0 u) =
        position z0 + ∫ r in (0 : ℝ)..u, (velocity z0 + ∫ q in (0 : ℝ)..r, rhs₂ q) := rfl
    rw [h1, h2, hRHSpos]
    have hsplit : (position z0 + ∫ r in (0 : ℝ)..u,
          (velocity z0 + ∫ q in (0 : ℝ)..r, rhs₁ q)) -
        (position z0 + ∫ r in (0 : ℝ)..u,
          (velocity z0 + ∫ q in (0 : ℝ)..r, rhs₂ q)) =
        ∫ r in (0 : ℝ)..u, ((velocity z0 + ∫ q in (0 : ℝ)..r, rhs₁ q) -
          (velocity z0 + ∫ q in (0 : ℝ)..r, rhs₂ q)) := by
      rw [show (position z0 + ∫ r in (0 : ℝ)..u,
            (velocity z0 + ∫ q in (0 : ℝ)..r, rhs₁ q)) -
          (position z0 + ∫ r in (0 : ℝ)..u,
            (velocity z0 + ∫ q in (0 : ℝ)..r, rhs₂ q)) =
          (∫ r in (0 : ℝ)..u, (velocity z0 + ∫ q in (0 : ℝ)..r, rhs₁ q)) -
          (∫ r in (0 : ℝ)..u, (velocity z0 + ∫ q in (0 : ℝ)..r, rhs₂ q)) from by abel]
      exact (intervalIntegral.integral_sub hV₁_int hV₂_int).symm
    rw [hsplit]
    have hcongr : (∫ r in (0 : ℝ)..u, ((velocity z0 + ∫ q in (0 : ℝ)..r, rhs₁ q) -
          (velocity z0 + ∫ q in (0 : ℝ)..r, rhs₂ q))) =
        ∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r, d q := by
      refine intervalIntegral.integral_congr ?_
      intro r hr
      dsimp only
      rw [uIcc_of_le hu0] at hr
      have hVdiff : (velocity z0 + ∫ q in (0 : ℝ)..r, rhs₁ q) -
          (velocity z0 + ∫ q in (0 : ℝ)..r, rhs₂ q) =
          (∫ q in (0 : ℝ)..r, rhs₁ q) - (∫ q in (0 : ℝ)..r, rhs₂ q) := by
        abel
      rw [hVdiff, hprim_diff r hr]
    rw [hcongr]
  · -- velocity component
    change velocity (integralUpdate rhs₁ z0 u) - velocity (integralUpdate rhs₂ z0 u) =
      velocity (integralUpdate d (0 : Phase) u)
    have h1 : velocity (integralUpdate rhs₁ z0 u) =
        velocity z0 + ∫ r in (0 : ℝ)..u, rhs₁ r := rfl
    have h2 : velocity (integralUpdate rhs₂ z0 u) =
        velocity z0 + ∫ r in (0 : ℝ)..u, rhs₂ r := rfl
    rw [h1, h2, hRHSvel]
    rw [show (velocity z0 + ∫ r in (0 : ℝ)..u, rhs₁ r) -
          (velocity z0 + ∫ r in (0 : ℝ)..u, rhs₂ r) =
        (∫ r in (0 : ℝ)..u, rhs₁ r) - (∫ r in (0 : ℝ)..u, rhs₂ r) from by abel]
    exact (intervalIntegral.integral_sub hint₁_u hint₂_u).symm

lemma position_integralUpdate_zero (d : ℝ → Pos) (u : ℝ) :
    position (integralUpdate d (0 : Phase) u) =
      ∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r, d q := by
  simp [integralUpdate, position, velocity]

lemma velocity_integralUpdate_zero (d : ℝ → Pos) (u : ℝ) :
    velocity (integralUpdate d (0 : Phase) u) =
      ∫ r in (0 : ℝ)..u, d r := by
  simp [integralUpdate, velocity]

/-- Difference of two integrated updates with equal initial value, scaled by
`(X,hV)/b`: the scaled phase is bounded by the supremum of the primitive of
the acceleration difference. -/
lemma scaled_integralUpdate_sub_of_forcing
    {rhsI rhsE : ℝ → Pos} {z0 Ipath : Phase} {u b h M : ℝ}
    (hu0 : 0 ≤ u) (hub : u ≤ h) (hb : 0 < b) (hh : 0 < h)
    (hcontI : ContinuousOn rhsI (Set.Icc (0 : ℝ) u))
    (hcontE : ContinuousOn rhsE (Set.Icc (0 : ℝ) u))
    (hI : Ipath = integralUpdate rhsE z0 u)
    (hF : ∀ r ∈ Set.Icc (0 : ℝ) u,
      ‖∫ q in (0 : ℝ)..r, (rhsI q - rhsE q)‖ ≤ M) :
    ‖scalePhase b h (integralUpdate rhsI z0 u - Ipath)‖ ≤ (h / b) * M := by
  let d : ℝ → Pos := fun r => rhsI r - rhsE r
  have hdcont : ContinuousOn d (Set.Icc (0 : ℝ) u) := hcontI.sub hcontE
  have hsub : integralUpdate rhsI z0 u - Ipath =
      integralUpdate d (0 : Phase) u := by
    rw [hI, integralUpdate_sub_eq rhsI rhsE z0 hu0 hcontI hcontE]
  rw [hsub]
  have hpos := position_integralUpdate_zero d u
  have hvel := velocity_integralUpdate_zero d u
  have hMnonneg : 0 ≤ M := by
    have h := hF 0 ⟨le_refl 0, hu0⟩
    have h0 : (∫ q in (0 : ℝ)..(0 : ℝ), d q) = 0 := by simp
    rw [h0] at h
    simpa using h
  have hvel_bound : ‖velocity (integralUpdate d (0 : Phase) u)‖ ≤ M := by
    rw [hvel]
    simpa [d] using hF u ⟨hu0, le_refl u⟩
  have hpos_bound : ‖position (integralUpdate d (0 : Phase) u)‖ ≤ u * M := by
    rw [hpos]
    have hprim_cont : ContinuousOn (fun r : ℝ => ‖∫ q in (0 : ℝ)..r, d q‖)
        (Set.Icc (0 : ℝ) u) := by
      have hintd_u : IntervalIntegrable d volume (0 : ℝ) u := by
        have h' : ContinuousOn d (Set.uIcc (0 : ℝ) u) := by rwa [uIcc_of_le hu0]
        exact h'.intervalIntegrable
      have hcont := intervalIntegral.continuousOn_primitive_interval' hintd_u
        (left_mem_uIcc (a := (0 : ℝ)) (b := u))
      have hcont' : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, d q)
          (Set.Icc (0 : ℝ) u) := by rwa [uIcc_of_le hu0] at hcont
      exact hcont'.norm
    have hint_norm : IntervalIntegrable (fun r : ℝ => ‖∫ q in (0 : ℝ)..r, d q‖)
        volume (0 : ℝ) u := by
      have h' : ContinuousOn (fun r : ℝ => ‖∫ q in (0 : ℝ)..r, d q‖)
          (Set.uIcc (0 : ℝ) u) := by rwa [uIcc_of_le hu0]
      exact h'.intervalIntegrable
    have h1 : ‖∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r, d q‖ ≤
        ∫ r in (0 : ℝ)..u, ‖∫ q in (0 : ℝ)..r, d q‖ :=
      intervalIntegral.norm_integral_le_integral_norm hu0
    have h2 : ∫ r in (0 : ℝ)..u, ‖∫ q in (0 : ℝ)..r, d q‖ ≤
        ∫ r in (0 : ℝ)..u, M := by
      refine intervalIntegral.integral_mono_on hu0 hint_norm intervalIntegrable_const ?_
      intro r hr
      exact hF r hr
    have h3 : ∫ r in (0 : ℝ)..u, M = u * M := by
      simp [intervalIntegral.integral_const]
    exact h1.trans (h2.trans_eq h3)
  rw [show scalePhase b h (integralUpdate d (0 : Phase) u) =
      ((b⁻¹ : ℝ) • position (integralUpdate d (0 : Phase) u),
       ((h / b : ℝ)) • velocity (integralUpdate d (0 : Phase) u)) from rfl]
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb)]
    have h1 : b⁻¹ * ‖position (integralUpdate d (0 : Phase) u)‖ ≤ b⁻¹ * (u * M) :=
      mul_le_mul_of_nonneg_left hpos_bound (inv_nonneg.mpr hb.le)
    have h2 : b⁻¹ * (u * M) ≤ (h / b) * M := by
      have hule : u * M ≤ h * M := mul_le_mul_of_nonneg_right hub hMnonneg
      calc b⁻¹ * (u * M) ≤ b⁻¹ * (h * M) :=
            mul_le_mul_of_nonneg_left hule (inv_nonneg.mpr hb.le)
        _ = (h / b) * M := by field_simp [hb.ne']
    exact h1.trans h2
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hh hb)]
    calc (h / b) * ‖velocity (integralUpdate d (0 : Phase) u)‖
        ≤ (h / b) * M := mul_le_mul_of_nonneg_left hvel_bound (div_nonneg hh.le hb.le)
      _ = (h / b) * M := rfl

/-- Finite-sum version of the scaled difference estimate: a difference of
integrated updates whose acceleration difference is a finite sum of summands
is bounded, after scaling by `(X,hV)/b`, by the sum of the summand bounds on
the primitives. -/
lemma scalePhase_integralUpdate_sub_le_finset
    {ι : Type*} (S : Finset ι)
    (rhsA rhsI : ℝ → Pos) (diff : ι → ℝ → Pos) (z0 : Phase)
    {u b h : ℝ} (hu0 : 0 ≤ u) (hub : u ≤ h) (hb : 0 < b) (hh : 0 < h)
    (hcontA : ContinuousOn rhsA (Set.Icc (0 : ℝ) u))
    (hcontI : ContinuousOn rhsI (Set.Icc (0 : ℝ) u))
    (hdiffcont : ∀ p' ∈ S, ContinuousOn (diff p') (Set.Icc (0 : ℝ) u))
    (hsplit : ∀ r : ℝ, rhsA r - rhsI r = ∑ p' ∈ S, diff p' r)
    (bnd : ι → ℝ) (hbnd : ∀ p' ∈ S, 0 ≤ bnd p')
    (hprim : ∀ p' ∈ S, ∀ r ∈ Set.Icc (0 : ℝ) u,
      ‖∫ q in (0 : ℝ)..r, diff p' q‖ ≤ (b / h) * bnd p') :
    ‖scalePhase b h (integralUpdate rhsA z0 u - integralUpdate rhsI z0 u)‖ ≤
      ∑ p' ∈ S, bnd p' := by
  have hBsum : 0 ≤ ∑ p' ∈ S, bnd p' := Finset.sum_nonneg hbnd
  have hsub : integralUpdate rhsA z0 u - integralUpdate rhsI z0 u =
      integralUpdate (fun r => rhsA r - rhsI r) (0 : Phase) u :=
    integralUpdate_sub_eq rhsA rhsI z0 hu0 hcontA hcontI
  rw [hsub]
  have hpos := position_integralUpdate_zero (fun r => rhsA r - rhsI r) u
  have hvel := velocity_integralUpdate_zero (fun r => rhsA r - rhsI r) u
  have hint_diff : ∀ p' ∈ S, IntervalIntegrable (diff p') volume (0 : ℝ) u := by
    intro p' hp'
    have h' : ContinuousOn (diff p') (Set.uIcc (0 : ℝ) u) := by
      rw [uIcc_of_le hu0]
      exact hdiffcont p' hp'
    exact h'.intervalIntegrable
  -- velocity component: integral of the finite sum
  have hvel_eq : (∫ r in (0 : ℝ)..u, (rhsA r - rhsI r)) =
      ∑ p' ∈ S, ∫ r in (0 : ℝ)..u, diff p' r := by
    rw [show (fun r : ℝ => rhsA r - rhsI r) = fun r => ∑ p' ∈ S, diff p' r from by
      funext r; exact hsplit r]
    exact intervalIntegral.integral_finsetSum hint_diff
  have hvel_bound : ‖velocity (integralUpdate (fun r => rhsA r - rhsI r) (0 : Phase) u)‖ ≤
      (b / h) * ∑ p' ∈ S, bnd p' := by
    rw [hvel, hvel_eq]
    refine (norm_sum_le _ _).trans ?_
    have hsum : ∑ p' ∈ S, ‖∫ r in (0 : ℝ)..u, diff p' r‖ ≤
        ∑ p' ∈ S, (b / h) * bnd p' := by
      refine Finset.sum_le_sum ?_
      intro p' hp'
      exact hprim p' hp' u ⟨hu0, le_refl u⟩
    calc ∑ p' ∈ S, ‖∫ r in (0 : ℝ)..u, diff p' r‖
        ≤ ∑ p' ∈ S, (b / h) * bnd p' := hsum
      _ = (b / h) * ∑ p' ∈ S, bnd p' := by rw [Finset.mul_sum]
  -- pointwise bound on primitives of `rhsA - rhsI`
  have hprim_point : ∀ r ∈ Set.Icc (0 : ℝ) u,
      ‖∫ q in (0 : ℝ)..r, (rhsA q - rhsI q)‖ ≤ (b / h) * ∑ p' ∈ S, bnd p' := by
    intro r hr
    have hint_r : ∀ p' ∈ S, IntervalIntegrable (diff p') volume (0 : ℝ) r := by
      intro p' hp'
      have hsubu : Set.uIcc (0 : ℝ) r ⊆ Set.uIcc (0 : ℝ) u := by
        rw [uIcc_of_le hr.1, uIcc_of_le hu0]
        intro x hx
        exact ⟨hx.1, le_trans hx.2 hr.2⟩
      exact (hint_diff p' hp').mono_set hsubu
    have hcongr : (∫ q in (0 : ℝ)..r, (rhsA q - rhsI q)) =
        ∑ p' ∈ S, ∫ q in (0 : ℝ)..r, diff p' q := by
      rw [show (fun q : ℝ => rhsA q - rhsI q) = fun q => ∑ p' ∈ S, diff p' q from by
        funext q; exact hsplit q]
      exact intervalIntegral.integral_finsetSum hint_r
    rw [hcongr]
    refine (norm_sum_le _ _).trans ?_
    have hsum : ∑ p' ∈ S, ‖∫ q in (0 : ℝ)..r, diff p' q‖ ≤
        ∑ p' ∈ S, (b / h) * bnd p' := by
      refine Finset.sum_le_sum ?_
      intro p' hp'
      exact hprim p' hp' r hr
    calc ∑ p' ∈ S, ‖∫ q in (0 : ℝ)..r, diff p' q‖
        ≤ ∑ p' ∈ S, (b / h) * bnd p' := hsum
      _ = (b / h) * ∑ p' ∈ S, bnd p' := by rw [Finset.mul_sum]
  -- position component: integrate the primitive bound
  have hpos_bound : ‖position (integralUpdate (fun r => rhsA r - rhsI r) (0 : Phase) u)‖ ≤
      u * ((b / h) * ∑ p' ∈ S, bnd p') := by
    rw [hpos]
    have hcont_prim : ContinuousOn
        (fun r : ℝ => ‖∫ q in (0 : ℝ)..r, (rhsA q - rhsI q)‖) (Set.Icc (0 : ℝ) u) := by
      have hdcont : ContinuousOn (fun r : ℝ => rhsA r - rhsI r) (Set.Icc (0 : ℝ) u) :=
        hcontA.sub hcontI
      have hintd : IntervalIntegrable (fun r : ℝ => rhsA r - rhsI r) volume (0 : ℝ) u := by
        have h' : ContinuousOn (fun r : ℝ => rhsA r - rhsI r) (Set.uIcc (0 : ℝ) u) := by
          rwa [uIcc_of_le hu0]
        exact h'.intervalIntegrable
      have hcont := intervalIntegral.continuousOn_primitive_interval' hintd
        (left_mem_uIcc (a := (0 : ℝ)) (b := u))
      have hcont' : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, (rhsA q - rhsI q))
          (Set.Icc (0 : ℝ) u) := by rwa [uIcc_of_le hu0] at hcont
      exact hcont'.norm
    have hint_norm : IntervalIntegrable
        (fun r : ℝ => ‖∫ q in (0 : ℝ)..r, (rhsA q - rhsI q)‖) volume (0 : ℝ) u := by
      have h' : ContinuousOn
          (fun r : ℝ => ‖∫ q in (0 : ℝ)..r, (rhsA q - rhsI q)‖)
          (Set.uIcc (0 : ℝ) u) := by rwa [uIcc_of_le hu0]
      exact h'.intervalIntegrable
    have h1 : ‖∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r, (rhsA q - rhsI q)‖ ≤
        ∫ r in (0 : ℝ)..u, ‖∫ q in (0 : ℝ)..r, (rhsA q - rhsI q)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hu0
    have h2 : ∫ r in (0 : ℝ)..u, ‖∫ q in (0 : ℝ)..r, (rhsA q - rhsI q)‖ ≤
        ∫ r in (0 : ℝ)..u, ((b / h) * ∑ p' ∈ S, bnd p') := by
      refine intervalIntegral.integral_mono_on hu0 hint_norm intervalIntegrable_const ?_
      intro r hr
      exact hprim_point r hr
    have h3 : ∫ r in (0 : ℝ)..u, ((b / h) * ∑ p' ∈ S, bnd p') =
        u * ((b / h) * ∑ p' ∈ S, bnd p') := by
      simp [intervalIntegral.integral_const]
      ring
    exact h1.trans (h2.trans_eq h3)
  -- conclude by the product norm
  rw [show scalePhase b h (integralUpdate (fun r => rhsA r - rhsI r) (0 : Phase) u) =
      ((b⁻¹ : ℝ) • position (integralUpdate (fun r => rhsA r - rhsI r) (0 : Phase) u),
       ((h / b : ℝ)) • velocity (integralUpdate (fun r => rhsA r - rhsI r) (0 : Phase) u))
      from rfl]
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb)]
    have h1 : b⁻¹ * ‖position (integralUpdate (fun r => rhsA r - rhsI r) (0 : Phase) u)‖ ≤
        b⁻¹ * (u * ((b / h) * ∑ p' ∈ S, bnd p')) :=
      mul_le_mul_of_nonneg_left hpos_bound (inv_nonneg.mpr hb.le)
    have h2 : b⁻¹ * (u * ((b / h) * ∑ p' ∈ S, bnd p')) ≤ ∑ p' ∈ S, bnd p' := by
      calc b⁻¹ * (u * ((b / h) * ∑ p' ∈ S, bnd p'))
          = (u / h) * ∑ p' ∈ S, bnd p' := by field_simp [hb.ne', hh.ne']
        _ ≤ 1 * ∑ p' ∈ S, bnd p' := by
            gcongr
            exact (div_le_one hh).mpr hub
        _ = ∑ p' ∈ S, bnd p' := one_mul _
    exact h1.trans h2
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hh hb)]
    have h1 : (h / b) * ‖velocity (integralUpdate (fun r => rhsA r - rhsI r) (0 : Phase) u)‖ ≤
        (h / b) * ((b / h) * ∑ p' ∈ S, bnd p') :=
      mul_le_mul_of_nonneg_left hvel_bound (div_nonneg hh.le hb.le)
    have h2 : (h / b) * ((b / h) * ∑ p' ∈ S, bnd p') = ∑ p' ∈ S, bnd p' := by
      field_simp [hb.ne', hh.ne']
    exact h1.trans_eq h2

/-- Continuity of an integrated update in the upper time limit, for a
continuous acceleration. -/
lemma continuousOn_integralUpdate (rhs : ℝ → Pos) (z0 : Phase) {u : ℝ} (hu0 : 0 ≤ u)
    (hrhs : ContinuousOn rhs (Set.Icc (0 : ℝ) u)) :
    ContinuousOn (fun v : ℝ => integralUpdate rhs z0 v) (Set.Icc (0 : ℝ) u) := by
  have hint_rhs : IntervalIntegrable rhs volume (0 : ℝ) u := by
    have h' : ContinuousOn rhs (Set.uIcc (0 : ℝ) u) := by rwa [uIcc_of_le hu0]
    exact h'.intervalIntegrable
  have hprim_rhs : ContinuousOn (fun v : ℝ => ∫ r in (0 : ℝ)..v, rhs r)
      (Set.Icc (0 : ℝ) u) := by
    have h' := intervalIntegral.continuousOn_primitive_interval' hint_rhs
      (left_mem_uIcc (a := (0 : ℝ)) (b := u))
    rwa [uIcc_of_le hu0] at h'
  have hVcont : ContinuousOn (fun v : ℝ => velocity z0 + ∫ r in (0 : ℝ)..v, rhs r)
      (Set.Icc (0 : ℝ) u) := continuousOn_const.add hprim_rhs
  have hint_V : IntervalIntegrable (fun r : ℝ => velocity z0 + ∫ q in (0 : ℝ)..r, rhs q)
      volume (0 : ℝ) u := by
    have h' : ContinuousOn (fun r : ℝ => velocity z0 + ∫ q in (0 : ℝ)..r, rhs q)
        (Set.uIcc (0 : ℝ) u) := by rwa [uIcc_of_le hu0]
    exact h'.intervalIntegrable
  have hXprim : ContinuousOn
      (fun v : ℝ => ∫ r in (0 : ℝ)..v, (velocity z0 + ∫ q in (0 : ℝ)..r, rhs q))
      (Set.Icc (0 : ℝ) u) := by
    have h' := intervalIntegral.continuousOn_primitive_interval' hint_V
      (left_mem_uIcc (a := (0 : ℝ)) (b := u))
    rwa [uIcc_of_le hu0] at h'
  have hXcont : ContinuousOn
      (fun v : ℝ => position z0 + ∫ r in (0 : ℝ)..v,
        (velocity z0 + ∫ q in (0 : ℝ)..r, rhs q)) (Set.Icc (0 : ℝ) u) :=
    continuousOn_const.add hXprim
  have hpair := hXcont.prodMk hVcont
  simpa [integralUpdate] using hpair


end RieszChaos
