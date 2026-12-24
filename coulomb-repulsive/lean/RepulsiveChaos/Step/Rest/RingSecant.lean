module
public import RepulsiveChaos.Step.Rest.ExteriorSecant

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

noncomputable def ringKernel (χ : ℝ → ℝ) (ε σ R side : ℝ) (x : Pos) : Pos :=
  radialForce χ (coreForce ε σ) R x-radialForce χ (coreForce ε σ) (side/4) x

/-- Ring kernel is a difference of two exterior kernels. Its secant is
controlled by the smaller cutoff scale at both endpoint positions. -/
theorem ring_secant_uniform (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε σ R side : ℝ, 0 < ε → 0 < σ → σ < 1 → 0 < side → side ≤ 4*R →
    ∀ x y : Pos, ‖ringKernel χ ε σ R side x-ringKernel χ ε σ R side y‖ ≤
      C*‖x-y‖*((max side ‖x‖)^(-3:ℝ)+(max side ‖y‖)^(-3:ℝ)) := by
  obtain ⟨C,hC,h⟩ := smallExterior_secant_uniform χ hχ
  refine ⟨2*C,by positivity,?_⟩
  intro ε σ R side hε hσ hσ' hside hsR x y
  have hEq (x : Pos) : ringKernel χ ε σ R side x =
      smallExteriorKernel χ ε σ side x-smallExteriorKernel χ ε σ (4*R) x := by
    unfold ringKernel smallExteriorKernel
    rw [show 4*R/4=R by ring]
    abel
  have h1 := h ε σ side hε hσ hσ' hside x y
  have h2 := h ε σ (4*R) hε hσ hσ' (hside.trans_le hsR) x y
  have hh (z : Pos) : (max (4*R) ‖z‖)^(-3:ℝ) ≤ (max side ‖z‖)^(-3:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (hside.trans_le (le_max_left _ _)) (max_le_max hsR le_rfl) (by norm_num)
  have h2' := h2.trans (mul_le_mul_of_nonneg_left (add_le_add (hh x) (hh y)) (by positivity : 0 ≤ C*‖x-y‖))
  rw [hEq,hEq,show smallExteriorKernel χ ε σ side x-smallExteriorKernel χ ε σ (4*R) x-
      (smallExteriorKernel χ ε σ side y-smallExteriorKernel χ ε σ (4*R) y) =
      (smallExteriorKernel χ ε σ side x-smallExteriorKernel χ ε σ side y)-
      (smallExteriorKernel χ ε σ (4*R) x-smallExteriorKernel χ ε σ (4*R) y) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2').trans_eq (by ring))

theorem ringKernel_odd (χ : ℝ → ℝ) (ε σ R side : ℝ) (x : Pos) :
    ringKernel χ ε σ R side (-x) = -ringKernel χ ε σ R side x := by
  unfold ringKernel radialForce
  rw [norm_neg,coreForce_odd_proof,smul_neg,smul_neg,neg_sub_neg,neg_sub]

theorem ringKernel_continuous (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε σ R side : ℝ)
    (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) : Continuous (ringKernel χ ε σ R side) := by
  have hk := (coreForce_bound_proof hε hσ hσ').1
  exact ((hχ.smooth.continuous.comp (continuous_norm.div_const R)).smul hk).sub
    ((hχ.smooth.continuous.comp (continuous_norm.div_const (side/4))).smul hk)

end RepulsiveChaos.StepRest
