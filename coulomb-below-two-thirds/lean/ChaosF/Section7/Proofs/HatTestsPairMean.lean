module

public import ChaosF.Section7.Proofs.ArrVisitMean

/-! # The free coarse mark and the weighted conditional mean -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6
open scoped ENNReal

/-- The same measurable coarse-tube envelope is used regardless of
which endpoint of the ordered pair is kept fixed. -/
theorem hat_tests_pair_coarse_mean {F : Pred} {N : ℕ} (s : ℝ) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hpad : scTau N ≤ pad / 2) (hsmall : Cf*scTau N^2 ≤ 1/4)
    (μ : Measure Phase) [SFinite μ] (A : ℝ) (hA : 0 ≤ A)
    (hμ : μ ≤ ENNReal.ofReal A • RepulsiveChaos.markLaw F.E.f s)
    (U : ℝ) (hU : 0 < U) (hdrop : 2*Cf*scTau N ≤ U)
    (hsize : 20*scRf N ≤ scTau N*(5*U)) (w : Phase) :
    μ {x | ‖(F.E.φ F.α s w - F.E.φ F.α s x).2‖ ≤ 4*U ∧
      ∃ t ∈ Icc F.α F.θ, ‖(F.E.φ t s w - F.E.φ t s x).1‖ ≤ 20*scRf N} ≤
      ENNReal.ofReal ((216*A*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)
        *20^2*5^4) * (scTau N*scRf N^2*U^4)) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) h.two)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hw (j : ℝ) (hj : j ∈ Icc F.α (F.α+scTau N)) :
      j ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start,hj.1,h.env.data.pad_pos],
      by linarith [h.ok.order,h.ok.stop,hj.2,hpad,h.env.data.pad_pos]⟩
  have hwin : Icc F.α F.θ ⊆ Icc F.α (F.α+scTau N) :=
    fun _ ht => ⟨ht.1, by linarith [ht.2,h.ok.length]⟩
  let G := {x | ‖(F.E.φ F.α s w - F.E.φ F.α s x).2‖ ≤ 4*U ∧
    ∃ t ∈ Icc F.α F.θ, ‖(F.E.φ t s w - F.E.φ t s x).1‖ ≤ 20*scRf N}
  have hsub : G ⊆ {x : Phase | ∃ t ∈ Icc F.α (F.α+scTau N),
      ‖(F.E.φ t s w).1-(F.E.φ t s x).1‖ ≤ 20*scRf N ∧
      ‖(F.E.φ t s w).2-(F.E.φ t s x).2‖ ≤ 5*U} := by
    rintro x ⟨hv,t,ht,hd⟩
    have hvel := arr_visit_velocity s P Bs T pad Cf cf h w x t ht
    have H := norm_sub_le ((F.E.φ t s w - F.E.φ t s x).2 -
      (F.E.φ F.α s w - F.E.φ F.α s x).2)
      (- (F.E.φ F.α s w - F.E.φ F.α s x).2)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at H
    refine ⟨t,hwin ht,hd,?_⟩
    change ‖(F.E.φ t s w - F.E.φ t s x).2‖ ≤ _
    linarith
  have hsmall' : Cf*(F.α+scTau N-F.α)^2 ≤ 1/4 := by rwa [add_sub_cancel_left]
  have hsize' : 20*scRf N ≤ (F.α+scTau N-F.α)*(5*U) := by rwa [add_sub_cancel_left]
  have H := S7.signed_tube_mass h.env.data h.env.flow (hw s (hwin h.mem)) (fun _ ht => hw _ ht)
    hsmall' (by positivity) (by positivity) hsize' μ A hA hμ w
  refine ((measure_mono hsub).trans H).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [add_sub_cancel_left]
  have hD : 0 ≤ coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2 :=
    add_nonneg (coarseMassK_nonneg Cf cf h.env.data.C_pos.le) (by positivity [h.env.data.C_pos.le])
  calc
    _ ≤ 216*A*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*
        (scTau N*(20*scRf N)^2*(5*U)*((5*U)^3)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity [hR.le,hτ.le,hU.le]))
        (by positivity)
    _ = _ := by ring

/-- Integrate the conditional hit bound only over the measurable coarse
envelope. The two powers of the coarse radius cancel before multiplying
by the nonnegative visit price. -/
theorem hat_tests_weighted_fiber {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (G : Set X) (hG : MeasurableSet G) (m : X → ℝ≥0∞)
    (z R τ U A C price : ℝ) (hR : 0 < R)
    (hz : 0 ≤ z) (hτ : 0 ≤ τ) (hU : 0 ≤ U)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hp : 0 ≤ price)
    (hm : ∀ x ∈ G, m x ≤ ENNReal.ofReal (C*(z/R)^2))
    (hzero : ∀ x ∉ G, m x = 0)
    (hmean : μ G ≤ ENNReal.ofReal (A*(τ*R^2*U^4))) :
    ∫⁻ x, ENNReal.ofReal price * m x ∂μ ≤
      ENNReal.ofReal (A*C*(τ*z^2*U^4)*price) := by
  have qC : 0 ≤ C*(z/R)^2 := by positivity
  have qA : 0 ≤ A*(τ*R^2*U^4) := by positivity
  calc
    _ ≤ ∫⁻ x, G.indicator (fun _ => ENNReal.ofReal price * ENNReal.ofReal (C*(z/R)^2)) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ G
      · rw [indicator_of_mem hx]
        exact mul_le_mul' le_rfl (hm x hx)
      · simp [hzero x hx,hx]
    _ = ENNReal.ofReal price * ENNReal.ofReal (C*(z/R)^2) * μ G := by
      rw [lintegral_indicator hG,lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal price * ENNReal.ofReal (C*(z/R)^2) * ENNReal.ofReal (A*(τ*R^2*U^4)) :=
      mul_le_mul' le_rfl hmean
    _ = _ := by
      rw [← ENNReal.ofReal_mul hp,← ENNReal.ofReal_mul (mul_nonneg hp qC)]
      congr 1
      field_simp [hR.ne']
      <;> ring

end ChaosF.Proofs
