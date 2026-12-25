module

public import RieszChaos.ProofsB.VarSup.CommonSquare
public import RieszChaos.ProofsB.VarSup.CommonSeries
public import RieszChaos.ProofsB.VarSup.RealSquare

/-! # An endpoint majorant chosen before the kernel and its measure -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function Set
open scoped ENNReal

theorem varSup_common_majorant {α τ : ℝ} (hα : 2 < α ∧ α < 3) (hτ : 0 < τ)
    (D R : ℝ≥0∞) (hD : D < ⊤) (hR : R < ⊤) :
    ∃ t ∈ Ioc 0 τ, ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (K : ℝ → X → X → ℝ≥0∞), VarSupRows μ K α t R →
        (∫⁻ p : X × X, varSupMajorant μ (varSupP K t) D p.1 p.2 ^ 2 ∂μ.prod μ) ≤ M := by
  let c : ℝ≥0∞ := 2*D*R
  have hc : c < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hD) hR
  let e : ℝ := 1 / (2*(c.toReal+1))
  have he : 0 < e := by unfold e; positivity
  let t := min τ e
  have ht : t ∈ Ioc 0 e := ⟨lt_min hτ he,min_le_right _ _⟩
  obtain ⟨B,hB,hb⟩ := varSup_common_square hα ht.1 hR
  have hcoef : (3*D^2)^2 < ⊤ :=
    ENNReal.pow_lt_top (ENNReal.mul_lt_top (by simp) (ENNReal.pow_lt_top hD))
  refine ⟨t,⟨ht.1,min_le_left _ _⟩,_,ENNReal.mul_lt_top (show (4 : ℝ≥0∞) < ⊤ by simp)
    (ENNReal.mul_lt_top hcoef hB),?_⟩
  intro X _ μ _ K h
  let P := varSupP K t
  have hp : Measurable (uncurry P) :=
    varSupKernel_integral_meas (volume.restrict (Icc 0 t)) K h.meas
  have hs (x y : X) : P x y = P y x := lintegral_congr fun s => h.symm s x y
  have hsmall : 2*D*(ENNReal.ofReal t * R) ≤ 1/2 := by
    have ht' : t ≤ e := ht.2
    have heq : e*(2*(c.toReal+1)) = 1 := div_mul_cancel₀ _ (by positivity)
    have hbound := mul_le_mul_of_nonneg_right ht' (show 0 ≤ 2*(c.toReal+1) by positivity)
    rw [heq] at hbound
    have hreal : t*c.toReal ≤ 1/2 := by linarith [ht.1]
    calc
      _ = ENNReal.ofReal t * c := by unfold c; ac_rfl
      _ = ENNReal.ofReal (t*c.toReal) := by rw [ENNReal.ofReal_mul ht.1.le, ENNReal.ofReal_toReal hc.ne]
      _ ≤ ENNReal.ofReal (1/2) := ENNReal.ofReal_le_ofReal hreal
      _ = _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  refine (varSupMajorant_bound μ P hp hs _ (varSupP_row h ht.1) D hD hsmall
    ((hb μ K h).trans_lt hB)).trans ?_
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hb μ K h))

end RieszChaos.ProofsB
