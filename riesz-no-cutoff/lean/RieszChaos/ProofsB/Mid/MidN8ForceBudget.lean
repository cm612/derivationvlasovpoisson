module
public import RieszChaos.ProofsB.Mid.MidN8ForceSplitTriple
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
/-- Pointwise form of the three-missing-means split. -/
theorem mid_force_norm_budget {N : ℕ} (hN : 0<N) (U J K E Δ : Pos) {CE : ℝ}
    (hE : ‖E‖≤CE) (hs : Δ=U+(N:ℝ)⁻¹•(J+K-3•E)) :
    ENNReal.ofReal ‖Δ‖≤ENNReal.ofReal ‖U‖+
      (N:ℝ≥0∞)⁻¹*(ENNReal.ofReal ‖J‖+ENNReal.ofReal ‖K‖+ENNReal.ofReal (3*CE)) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hCE : 0≤CE := (norm_nonneg _).trans hE
  have hnorm : ‖Δ‖≤‖U‖+(N:ℝ)⁻¹*(‖J‖+‖K‖+3*CE) := by
    rw [hs]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
    refine (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
    rw [←Nat.cast_smul_eq_nsmul ℝ,norm_smul]
    norm_num
    exact hE
  refine (ENNReal.ofReal_le_ofReal hnorm).trans_eq ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity),ENNReal.ofReal_mul (inv_nonneg.mpr hn.le),ENNReal.ofReal_inv_of_pos hn]
  simp only [ENNReal.ofReal_natCast]
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
/-- Nonnegative integral budget, with the singular discrepancy
split into four terms and measurable nonnegative coefficient. -/
theorem mid_force_lintegral_budget {X : Type} [MeasurableSpace X] {μ : Measure X}
    (B U J K V : X→ℝ≥0∞) (hB : Measurable B) (hU : Measurable U) (hJ : Measurable J) (hK : Measurable K)
    (a E RU RJ RK RB : ℝ≥0∞)
    (hp : ∀ x,V x≤U x+a*(J x+K x+E))
    (hUr : ∫⁻ x,B x*U x ∂μ≤RU)
    (hJr : ∫⁻ x,B x*J x ∂μ≤RJ)
    (hKr : ∫⁻ x,B x*K x ∂μ≤RK)
    (hBr : ∫⁻ x,B x ∂μ≤RB) :
    ∫⁻ x,B x*V x ∂μ≤RU+a*(RJ+RK+E*RB) := by
  have hpoint (x : X) : B x*V x≤B x*U x+a*(B x*J x+B x*K x+E*B x) := by
    refine (mul_le_mul_of_nonneg_left (hp x) bot_le).trans_eq ?_
    simp only [mul_add,add_mul]
    ac_rfl
  refine (lintegral_mono hpoint).trans ?_
  have hBU : Measurable (fun x=>B x*U x) := hB.mul hU
  have hBJ : Measurable (fun x=>B x*J x) := hB.mul hJ
  have hBK : Measurable (fun x=>B x*K x) := hB.mul hK
  have hBJK : Measurable (fun x=>B x*J x+B x*K x) := hBJ.add hBK
  have hsum : Measurable (fun x=>B x*J x+B x*K x+E*B x) := hBJK.add (measurable_const.mul hB)
  rw [lintegral_add_left hBU,lintegral_const_mul _ hsum,lintegral_add_left hBJK,lintegral_add_left hBJ,lintegral_const_mul _ hB]
  exact add_le_add hUr (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hJr hKr) (mul_le_mul_of_nonneg_left hBr bot_le)) bot_le)
end RieszChaos.ProofsB
