module

public import VPFPChaos.Tracking.Interface.H3
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# M6: the velocity-gradient test field of the H3 flux pairing

For a smooth compactly supported multi-phase test `ψ : (Fin k → Phase) → ℝ`,
the vector field
`Y_i(z) = ∇_{v_i} ψ(z_1, …, v_i, …, z_k)`
is measurable, uniformly bounded, and is the test field used in `trkH3_Jrepr`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The velocity-slice update map is 1-Lipschitz on `Pos`. -/
lemma trkH3_m6_update_slice_norm_sub_le {k : ℕ} (i : Fin k) (z : Fin k → Phase) (v w : Pos) :
    ‖Function.update z i ((z i).1, v) - Function.update z i ((z i).1, w)‖ ≤ ‖v - w‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (v - w))]
  intro j
  by_cases hj : j = i
  · subst hj
    rw [Pi.sub_apply, Function.update_self, Function.update_self]
    have hsub : (((z j).1, v) : Phase) - ((z j).1, w) = ((0 : Pos), v - w) := by
      simp
    rw [hsub, Prod.norm_def]
    simp
  · rw [Pi.sub_apply, Function.update_of_ne hj, Function.update_of_ne hj]
    simp

/-- Joint smoothness of the velocity slice `(z, v) ↦ ψ(update z i (x_i, v))`. -/
lemma trkH3_m6_slice_update_contDiff {k : ℕ} {ψ : (Fin k → Phase) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (i : Fin k) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin k → Phase) × Pos =>
      ψ (Function.update p.1 i ((p.1 i).1, p.2))) := by
  refine hψ.comp ?_
  rw [contDiff_pi]
  intro j
  by_cases hj : j = i
  · subst hj
    have hfun : (fun p : (Fin k → Phase) × Pos =>
        Function.update p.1 j ((p.1 j).1, p.2) j) = fun p => ((p.1 j).1, p.2) := by
      funext p; simp [Function.update]
    rw [hfun]; fun_prop
  · have hfun : (fun p : (Fin k → Phase) × Pos =>
        Function.update p.1 i ((p.1 i).1, p.2) j) = fun p => p.1 j := by
      funext p; simp [Function.update, hj]
    rw [hfun]; fun_prop

/-- The velocity-gradient test field `Y_i(z)` is measurable. -/
lemma trkH3_m6_slice_grad_measurable {k : ℕ} {ψ : (Fin k → Phase) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (i : Fin k) :
    Measurable (fun z : Fin k → Phase =>
      gradient (fun v : Pos => ψ (Function.update z i ((z i).1, v))) (z i).2) := by
  have hjoint : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun (z : Fin k → Phase) (v : Pos) =>
      ψ (Function.update z i ((z i).1, v))) := by
    simpa [Function.uncurry_def] using trkH3_m6_slice_update_contDiff hψ i
  have hcont : Continuous (fun z : Fin k → Phase =>
      fderiv ℝ (fun v : Pos => ψ (Function.update z i ((z i).1, v))) (z i).2) :=
    Continuous.fderiv (f := fun (z : Fin k → Phase) (v : Pos) =>
      ψ (Function.update z i ((z i).1, v)))
      (g := fun z : Fin k → Phase => (z i).2) hjoint
      (continuous_snd.comp (continuous_apply i)) (by simp)
  have heq : (fun z : Fin k → Phase =>
      gradient (fun v : Pos => ψ (Function.update z i ((z i).1, v))) (z i).2) =
      fun z => (InnerProductSpace.toDual ℝ Pos).symm
        (fderiv ℝ (fun v : Pos => ψ (Function.update z i ((z i).1, v))) (z i).2) := by
    rfl
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.continuous.measurable).comp
    hcont.measurable

/-- The velocity-gradient test field is uniformly bounded for compactly supported
smooth `ψ`. -/
lemma trkH3_m6_slice_grad_bound {k : ℕ} {ψ : (Fin k → Phase) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcs : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin k) (z : Fin k → Phase),
      ‖gradient (fun v : Pos => ψ (Function.update z i ((z i).1, v))) (z i).2‖ ≤ C := by
  classical
  have hψ_diff : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hfd_cont : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (𝕜 := ℝ) (by simp)
  obtain ⟨Cf, hCf⟩ := hfd_cont.bounded_above_of_compact_support (hcs.fderiv (𝕜 := ℝ))
  let C : ℝ := max Cf 0
  have hCnn : 0 ≤ C := le_max_right _ _
  have hfd_bound : ∀ x : Fin k → Phase, ‖fderiv ℝ ψ x‖ ≤ C :=
    fun x => le_trans (hCf x) (le_max_left _ _)
  have hψ_mv : ∀ x y : Fin k → Phase, ‖ψ y - ψ x‖ ≤ C * ‖y - x‖ := by
    intro x y
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := ψ) (s := Set.univ)
      (fun x _ => hψ_diff.differentiableAt) (fun x _ => hfd_bound x) convex_univ
      (Set.mem_univ x) (Set.mem_univ y)
  refine ⟨C, hCnn, fun i z => ?_⟩
  let v : Pos := (z i).2
  let g : Pos → ℝ := fun w => ψ (Function.update z i ((z i).1, w))
  have hg_lip : ∀ w : Pos, ‖g w - g v‖ ≤ C * ‖w - v‖ := by
    intro w
    calc ‖g w - g v‖ = ‖ψ (Function.update z i ((z i).1, w)) -
          ψ (Function.update z i ((z i).1, v))‖ := rfl
      _ ≤ C * ‖Function.update z i ((z i).1, w) -
            Function.update z i ((z i).1, v)‖ := hψ_mv _ _
      _ ≤ C * ‖w - v‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hCnn
          exact trkH3_m6_update_slice_norm_sub_le i z w v
  have hfd_g : ‖fderiv ℝ g v‖ ≤ C :=
    norm_fderiv_le_of_lip' ℝ hCnn (Filter.Eventually.of_forall hg_lip)
  have hgrad_eq : gradient g v =
      (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ g v) := rfl
  rw [hgrad_eq, (InnerProductSpace.toDual ℝ Pos).symm.norm_map]
  exact hfd_g

/-- Integrability of a finite sum of inner products when both vector fields are
bounded (one by `K h`). -/
lemma trkH3_flux_integrable_inner_sum_of_bound
    {X : Type*} [MeasureSpace X] {k : ℕ}
    {J Y : Fin k → X → Pos}
    (hJm : ∀ i, Measurable (J i)) (hYm : ∀ i, Measurable (Y i))
    {h : X → ℝ} (hh_int : Integrable h (volume : Measure X)) (hh_nn : ∀ z, 0 ≤ h z)
    {K CY : ℝ} (hK : 0 ≤ K) (hCY : 0 ≤ CY)
    (hJb : ∀ᵐ z ∂(volume : Measure X), ∀ i, ‖J i z‖ ≤ K * h z)
    (hYb : ∀ i z, ‖Y i z‖ ≤ CY) :
    Integrable (fun z : X => ∑ i : Fin k, inner ℝ (J i z) (Y i z))
      (volume : Measure X) := by
  classical
  have hterm : ∀ i : Fin k, Integrable (fun z : X => inner ℝ (J i z) (Y i z))
      (volume : Measure X) := by
    intro i
    have hmeas : Measurable (fun z : X => inner ℝ (J i z) (Y i z)) :=
      continuous_inner.measurable.comp ((hJm i).prodMk (hYm i))
    refine Integrable.mono' ((hh_int.const_mul K).mul_const CY) hmeas.aestronglyMeasurable ?_
    filter_upwards [hJb] with z hz
    rw [Real.norm_eq_abs]
    calc |inner ℝ (J i z) (Y i z)|
        ≤ ‖J i z‖ * ‖Y i z‖ := abs_real_inner_le_norm _ _
      _ ≤ (K * h z) * CY := mul_le_mul (hz i) (hYb i z) (norm_nonneg _)
          (mul_nonneg hK (hh_nn z))
      _ = ((K * h z)) * CY := rfl
      _ ≤ ((K * h z) * CY) := le_rfl
  have hterm' : ∀ i : Fin k, Integrable (fun z : X => inner ℝ (J i z) (Y i z))
      (volume : Measure X) := hterm
  exact integrable_finsetSum Finset.univ (fun i _ => hterm' i)

end VPFPChaos.Tracking.H3
