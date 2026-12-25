module

public import RieszChaos.ProofsB.I1ZeroEmpiricalAux

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.I1

open RieszChaos

/-- Local copy of the empirical limit value of
`Variants/ZeroDensity.lean` (identical body). -/
noncomputable def zEmpLimitAt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    {m : ℕ} (φ : Fin m → ProcessTest f T) (ω : W.Ω)
    (t : processTimeInterval T) : Fin m → ℝ := by
  letI : MeasurableSpace W.Ω := W.mΩ
  exact fun k : Fin m => W.W (adjointTestClass D (φ k) t.1) ω

/-- Local copy of `ZeroEmpiricalLimitModel` (identical fields). -/
structure ZEmpLimitModel {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    {m : ℕ} (φ : Fin m → ProcessTest f T) where
  path : W.Ω → C(processTimeInterval T, Fin m → ℝ)
  measurable : letI : MeasurableSpace W.Ω := W.mΩ; Measurable path
  ae_eq : letI : MeasurableSpace W.Ω := W.mΩ
    ∀ t : processTimeInterval T, ∀ᵐ ω ∂W.μ,
      path ω t = zEmpLimitAt D W φ ω t

/-- **Existence of the empirical-only continuous modification** (I1 node
`exists_zeroEmpiricalLimitModel`). -/
theorem exists_zeroEmpiricalLimitModel_I1 {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    {m : ℕ} (φ : Fin m → ProcessTest f T) :
    Nonempty (ZEmpLimitModel D W φ) := by
  classical
  by_cases hTneg : T < 0
  · have hnot : ¬ (0 ≤ T) := not_le.mpr hTneg
    refine ⟨⟨fun _ => 0, ?_, ?_⟩⟩
    · letI : MeasurableSpace W.Ω := W.mΩ
      exact measurable_const
    · intro t
      exfalso
      exact hnot (le_trans t.2.1 t.2.2)
  · have hT0 : 0 ≤ T := le_of_not_gt hTneg
    letI : MeasurableSpace W.Ω := W.mΩ
    haveI : IsProbabilityMeasure W.μ := W.prob
    let Xk : Fin m → ℝ → W.Ω → ℝ := fun k t ω =>
      W.W (adjointTestClass D (φ k) (clamp0T hT0 t)) ω
    have hXk_meas : ∀ k : Fin m, ∀ t : ℝ, Measurable (fun ω => Xk k t ω) := by
      intro k t
      exact W.isonormal.measurable_coord _
    have hExists : ∀ k : Fin m,
        ∃ Y : W.Ω → C(Set.Icc (0 : ℝ) T, ℝ),
          Measurable Y ∧ ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T),
            ∀ᵐ ω ∂W.μ, Y ω ⟨t, ht⟩ = Xk k t ω := by
      intro k
      obtain ⟨L, hL0, hL⟩ := adjointTestClass_lipschitz D hT0 (φ k)
      have hint : ∀ s t : ℝ, Integrable (fun ω =>
          |Xk k s ω - Xk k t ω| ^ 4) W.μ := by
        intro s t
        exact isonormal_abs_pow_four_integrable (W := W.W) W.isonormal _ _
      have h4 : ∀ s t : ℝ, ∫ ω, |Xk k s ω - Xk k t ω| ^ 4 ∂W.μ ≤
          ((L ^ 2) ^ 2 * RieszChaos.ProofsB.Wiener.gaussFourth) * |s - t| ^ 4 := by
        intro s t
        let a := adjointTestClass D (φ k) (clamp0T hT0 s)
        let b := adjointTestClass D (φ k) (clamp0T hT0 t)
        have hsub := isonormal_fourth_sub (W := W.W) W.isonormal a b
        have hnorm : ‖a - b‖ ≤ L * |s - t| := by
          have h1 := hL (clamp0T hT0 t) (clamp0T_mem hT0 t)
            (clamp0T hT0 s) (clamp0T_mem hT0 s)
          have h2 := clamp0T_lipschitz hT0 s t
          calc ‖a - b‖ ≤ L * |clamp0T hT0 s - clamp0T hT0 t| := h1
            _ ≤ L * |s - t| := mul_le_mul_of_nonneg_left h2 hL0
        have hnorm_sq : ‖a - b‖ ^ 2 ≤ (L * |s - t|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        have hsquare : (‖a - b‖ ^ 2) ^ 2 ≤ ((L * |s - t|) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hnorm_sq 2
        have hgf : 0 ≤ RieszChaos.ProofsB.Wiener.gaussFourth :=
          RieszChaos.ProofsB.Wiener.gaussFourth_nonneg
        have hfun : (fun ω => |Xk k s ω - Xk k t ω| ^ 4) =
            fun ω => |W.W a ω - W.W b ω| ^ 4 := by
          funext ω
          simp [Xk, a, b]
        rw [hfun, hsub]
        calc (‖a - b‖ ^ 2) ^ 2 * RieszChaos.ProofsB.Wiener.gaussFourth
            ≤ ((L * |s - t|) ^ 2) ^ 2 * RieszChaos.ProofsB.Wiener.gaussFourth :=
              mul_le_mul_of_nonneg_right hsquare hgf
          _ = ((L ^ 2) ^ 2 * RieszChaos.ProofsB.Wiener.gaussFourth) *
              |s - t| ^ 4 := by ring
      obtain ⟨Y, hYmeas, hYae⟩ := exists_continuous_modification_scalar
        (Xk k) (hXk_meas k) hT0
        (mul_nonneg (sq_nonneg _) RieszChaos.ProofsB.Wiener.gaussFourth_nonneg)
        hint h4
      exact ⟨Y, hYmeas, hYae⟩
    let Y : Fin m → W.Ω → C(Set.Icc (0 : ℝ) T, ℝ) :=
      fun k => Classical.choose (hExists k)
    have hYmeas : ∀ k : Fin m, Measurable (Y k) :=
      fun k => (Classical.choose_spec (hExists k)).1
    have hYae : ∀ k : Fin m, ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T),
        ∀ᵐ ω ∂W.μ, Y k ω ⟨t, ht⟩ = Xk k t ω :=
      fun k => (Classical.choose_spec (hExists k)).2
    let path : W.Ω → C(processTimeInterval T, Fin m → ℝ) := fun ω =>
      ⟨fun t k => Y k ω t, by
        refine continuous_pi fun k => ?_
        exact (Y k ω).continuous⟩
    have hpath_meas : Measurable path := by
      apply ContinuousMap.measurable_iff_eval.2
      intro t
      rw [measurable_pi_iff]
      intro k
      have heval : Measurable (fun f : C(Set.Icc (0 : ℝ) T, ℝ) => f t) :=
        ContinuousMap.measurable_eval t
      exact heval.comp (hYmeas k)
    refine ⟨⟨path, hpath_meas, ?_⟩⟩
    intro t
    have hae : ∀ k : Fin m, ∀ᵐ ω ∂W.μ, Y k ω t = Xk k t.1 ω :=
      fun k => hYae k t.1 t.2
    filter_upwards [MeasureTheory.ae_all_iff.2 hae] with ω hω
    funext k
    have hval := hω k
    have hclamp : clamp0T hT0 t.1 = t.1 := clamp0T_of_mem hT0 t.2
    change (Y k ω) t = zEmpLimitAt D W φ ω t k
    simpa [zEmpLimitAt, Xk, hclamp] using hval

end RieszChaos.I1
