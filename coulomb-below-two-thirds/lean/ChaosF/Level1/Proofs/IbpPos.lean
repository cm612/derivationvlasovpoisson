module

public import ChaosF.Level1.Proofs.IbpFin3

@[expose] public section

/-! Integration by parts on `EuclideanSpace ℝ (Fin 3)` (the type of `Pos`), for a function vanishing
outside the Euclidean ball of radius `ρ` and differentiable off `0`. Transfer of `ibp_fin3`. -/

open MeasureTheory Set

namespace ChaosF.Proofs

theorem ibp_pos {ρ : ℝ} (hρ : 0 < ρ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (φ' : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
    (hc : Continuous φ) (hφ0 : ∀ x, ρ < ‖x‖ → φ x = 0)
    (hd : ∀ x, x ≠ 0 → HasFDerivAt φ (φ' x) x) (u : EuclideanSpace ℝ (Fin 3))
    (hint : Integrable (fun x => φ' x u)) :
    ∫ x, φ' x u = 0 := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have he : ∀ y, e y = WithLp.toLp 2 y := fun y => rfl
  have hmp : MeasurePreserving e := by
    have : (e : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 := funext he
    rw [this]; exact PiLp.volume_preserving_toLp _
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  -- sup norm versus Euclidean norm
  have hsup : ∀ y : Fin 3 → ℝ, ‖y‖ ≤ ‖e y‖ := by
    intro y
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    have h := PiLp.norm_apply_le (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 3)) i
    simpa [he] using h
  have hint' : Integrable (fun y => φ' (e y) u) := by
    have : (fun y => φ' (e y) u) = (fun x => φ' x u) ∘ e := rfl
    rw [this]
    exact (hmp.integrable_comp_emb hemb).2 hint
  have key := ibp_fin3 (fun y => φ (e y))
    (fun y => (φ' (e y)).comp (e : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (2 * ρ) (by linarith)
    (hc.comp e.continuous)
    (fun y hy => hφ0 _ (lt_of_lt_of_le (by linarith) (le_trans hy (hsup y))))
    (fun y hy => by
      have hey : e y ≠ 0 := fun h => hy (e.injective (h.trans (map_zero e).symm))
      exact (hd (e y) hey).comp y e.hasFDerivAt)
    (e.symm u) (by
      simpa [ContinuousLinearMap.comp_apply] using hint')
  have hcomp : ∫ y, φ' (e y) u = ∫ x, φ' x u := by
    have := hmp.integral_comp hemb (fun x => φ' x u)
    exact this
  rw [← hcomp]
  simpa [ContinuousLinearMap.comp_apply] using key

end ChaosF.Proofs
