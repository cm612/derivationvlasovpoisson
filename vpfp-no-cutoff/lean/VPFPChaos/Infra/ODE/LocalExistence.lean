module

public import VPFPChaos.Infra.ODE.Field

/-!
# Local existence for the particle ODE

Picard-Lindelöf (Mathlib `IsPicardLindelof`) for the phase-space particle field `partField` on a
closed ball of `Config N` contained in the collision-free set `𝒪` (decision C4, PLAN D2). The
solution is returned together with the information that it stays in the ball, hence in `𝒪`.

Main declarations: `exists_sol_mem_ball` (Picard with the solution in the ball),
`exists_local_partSol` (local solution from any admissible state, with a positive time step).
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

section Picard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The Picard solution from `x` stays in the closed ball of radius `a` and has the derivative. -/
theorem exists_sol_mem_ball {f : ℝ → E → E} {tmin tmax : ℝ} (t₀ : Icc tmin tmax) (x₀ x : E)
    {a r L K : ℝ≥0} (hf : IsPicardLindelof f t₀ x₀ a r L K) (hx : x ∈ closedBall x₀ r) :
    ∃ α : ℝ → E, α t₀ = x ∧ (∀ t ∈ Icc tmin tmax, α t ∈ closedBall x₀ a) ∧
      ∀ t ∈ Icc tmin tmax, HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t := by
  obtain ⟨β, hβ⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx
  refine ⟨β.compProj, ?_, fun t _ => β.compProj_mem_closedBall hf.mul_max_le, ?_⟩
  · rw [ODE.FunSpace.compProj_val, ← hβ, ODE.FunSpace.next_apply₀]
  · intro t ht
    apply (ODE.hasDerivWithinAt_picard_Icc t₀.property hf.continuousOn_uncurry
      β.continuous_compProj.continuousOn (fun _ _ => β.compProj_mem_closedBall hf.mul_max_le) x ht).congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hβ]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

end Picard

/-- Local existence for the particle ODE. From a state `x0` in the collision-free set `𝒪` at time
`τ`, there is a positive time step `h` and a solution `S` on `[τ, τ + h]` with `S τ = x0`, which
stays in `𝒪` and has derivative `partField`. The step `h` depends on `x0` (through the distance to
the boundary of `𝒪`) and on the bound of the field, and is at most `1`. -/
theorem exists_local_partSol (I : Interaction) (N : ℕ) (w : Fin N → C(ℝ≥0, Pos)) (τ : ℝ)
    (x0 : Config N) (hx0 : x0 ∈ collisionFree I.geom N) :
    ∃ h : ℝ, 0 < h ∧ ∃ S : ℝ → Config N, S τ = x0 ∧
      ∀ t ∈ Icc τ (τ + h), S t ∈ collisionFree I.geom N ∧
        HasDerivWithinAt S (partField I N w t (S t)) (Icc τ (τ + h)) t := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_collisionFree I.geom N) x0 hx0
  set a : ℝ := ε / 2 with ha_def
  have ha : 0 < a := by positivity
  have hKsub : closedBall x0 a ⊆ collisionFree I.geom N :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hKc : IsCompact (closedBall x0 a) := isCompact_closedBall x0 a
  obtain ⟨M, hM⟩ := partField_lipschitzOn I N w hKc hKsub
  have hcont := partField_continuousOn I N w
  have hI : IsCompact (Icc τ (τ + 1) ×ˢ closedBall x0 a) := isCompact_Icc.prod hKc
  have hcontK : ContinuousOn (fun p : ℝ × Config N => partField I N w p.1 p.2)
      (Icc τ (τ + 1) ×ˢ closedBall x0 a) :=
    hcont.mono fun p hp => ⟨mem_univ _, hKsub hp.2⟩
  obtain ⟨Cb, hCb⟩ := hI.exists_bound_of_continuousOn hcontK
  set Cb' : ℝ := max Cb 0 with hCb'
  have hCb'0 : 0 ≤ Cb' := le_max_right _ _
  set h : ℝ := min 1 ((a / 2) / (Cb' + 1)) with hh
  have hpos : 0 < h := by
    refine lt_min one_pos (div_pos (by linarith) (by linarith))
  have hh1 : h ≤ 1 := min_le_left _ _
  have hhb : h ≤ (a / 2) / (Cb' + 1) := min_le_right _ _
  have hCh : Cb' * h ≤ a / 2 := by
    have h1 : Cb' * h ≤ Cb' * ((a / 2) / (Cb' + 1)) :=
      mul_le_mul_of_nonneg_left hhb hCb'0
    have h2 : Cb' * ((a / 2) / (Cb' + 1)) ≤ a / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  -- The Picard data, with the radii and constants as `ℝ≥0`.
  set a' : ℝ≥0 := Real.toNNReal a with ha'
  set r' : ℝ≥0 := Real.toNNReal (a / 2) with hr'
  set L' : ℝ≥0 := Real.toNNReal Cb' with hL'
  have ha'c : (a' : ℝ) = a := Real.coe_toNNReal _ ha.le
  have hr'c : (r' : ℝ) = a / 2 := Real.coe_toNNReal _ (by linarith)
  have hL'c : (L' : ℝ) = Cb' := Real.coe_toNNReal _ hCb'0
  let t₀ : Icc τ (τ + h) := ⟨τ, left_mem_Icc.2 (by linarith)⟩
  have hf : IsPicardLindelof (fun t x => partField I N w t x) t₀ x0 a' r' L' M :=
    { lipschitzOnWith := fun t _ => by
        rw [ha'c]
        exact hM t
      continuousOn := fun x hx => by
        rw [ha'c] at hx
        have hxc : x ∈ collisionFree I.geom N := hKsub hx
        have : ContinuousOn (fun t : ℝ => ((t, x) : ℝ × Config N)) (Icc τ (τ + h)) :=
          continuousOn_id.prodMk continuousOn_const
        exact (hcont.comp this fun t _ => ⟨mem_univ _, hxc⟩)
      norm_le := fun t ht x hx => by
        rw [ha'c] at hx
        have htI : t ∈ Icc τ (τ + 1) := ⟨ht.1, by linarith [ht.2]⟩
        have := hCb (t, x) ⟨htI, hx⟩
        rw [hL'c]
        exact this.trans (le_max_left _ _)
      mul_max_le := by
        rw [ha'c, hr'c, hL'c]
        have hmax : max (τ + h - τ) (τ - τ) = h := by
          simp only [add_sub_cancel_left, sub_self]
          exact max_eq_left hpos.le
        rw [hmax]
        linarith }
  obtain ⟨α, hα0, hαmem, hαd⟩ :=
    exists_sol_mem_ball t₀ x0 x0 hf (mem_closedBall_self (by rw [hr'c]; linarith))
  refine ⟨h, hpos, α, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · simpa [t₀] using hα0
  · exact hKsub (by rw [← ha'c]; exact hαmem t ht)
  · exact hαd t ht

end VPFPChaos
