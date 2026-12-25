module

public import RieszChaos.ProofsB.VarSup.Physical
public import RieszChaos.ProofsB.VarSup.RealSquare
public import RieszChaos.ProofsB.VarSup.Majorant

/-! # The finite square moment of the remainder majorant in the Vlasov frame -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Function Set
open scoped ENNReal

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- On a sufficiently short interval the Vlasov row bound sums the entire majorant. -/
theorem varSup_frame_majorant (hf : BaseProfile α T f) (hΦ : IsVlasovFrame α T f Φ)
    (hα : 2 < α ∧ α < 3) (D : ℝ≥0∞) (hD : D < ⊤) :
    ∃ δ ∈ Ioc 0 T, ∀ t ∈ Ioc 0 δ,
      let μ := vlasovMeasure f 0
      let P := varSupP (varSupFrameKernel α T Φ) t
      (∫⁻ p : Phase × Phase, varSupMajorant μ P D p.1 p.2 ^ 2 ∂μ.prod μ) < ⊤ := by
  obtain ⟨τ,hτ,R,hR,hrows⟩ := varSup_frame_rows hf hΦ hα
  let c : ℝ≥0∞ := 2*D*R
  have hc : c < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hD) hR
  let e : ℝ := 1 / (2*(c.toReal+1))
  have he : 0 < e := by unfold e; positivity
  refine ⟨min τ e, ⟨lt_min hτ.1 he, (min_le_left _ _).trans hτ.2⟩, ?_⟩
  intro t ht
  let μ := vlasovMeasure f 0
  let : IsProbabilityMeasure μ := isProbabilityMeasure_vlasovMeasure_zero hf
  let K := varSupFrameKernel α T Φ
  let P := varSupP K t
  have h := hrows t ⟨ht.1.le, ht.2.trans (min_le_left _ _)⟩
  have hp : Measurable (uncurry P) :=
    varSupKernel_integral_meas (volume.restrict (Icc 0 t)) K h.meas
  have hs (x y : Phase) : P x y = P y x := lintegral_congr fun s => h.symm s x y
  have hsmall : 2*D*(ENNReal.ofReal t * R) ≤ 1/2 := by
    have ht' : t ≤ e := ht.2.trans (min_le_right _ _)
    have heq : e*(2*(c.toReal+1)) = 1 := div_mul_cancel₀ _ (by positivity)
    have hbound := mul_le_mul_of_nonneg_right ht' (show 0 ≤ 2*(c.toReal+1) by positivity)
    rw [heq] at hbound
    have hreal : t*c.toReal ≤ 1/2 := by linarith [ht.1]
    calc
      _ = ENNReal.ofReal t * c := by unfold c; ac_rfl
      _ = ENNReal.ofReal (t*c.toReal) := by rw [ENNReal.ofReal_mul ht.1.le, ENNReal.ofReal_toReal hc.ne]
      _ ≤ ENNReal.ofReal (1/2) := ENNReal.ofReal_le_ofReal hreal
      _ = _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  exact varSupMajorant_finite μ P hp hs (ENNReal.ofReal t * R) (varSupP_row h ht.1)
    D hD hsmall (varSupSquare_HS h hα ht.1 hR).1

end RieszChaos.ProofsB
