module
public import ChaosF.Section4.Proofs.SquareExteriorSecant
public import ChaosF.Section4.Proofs.MissSecant
public import ChaosF.Section4.Proofs.RatioGeometry

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- The far-pair secant on comparable radii, for both force choices.
The larger radial cutoff is handled as a second exterior force. -/
theorem fdiff_far_secant (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ,0<C ∧ ∀ {N : ℕ},2≤N → ∀ (E : Env) {pad Cf cf : ℝ},E.Good pad Cf cf →
      ∀ R : ℝ,0<R → E.ε N≤R/2 → E.ε N ≤ scTau N/4 →
      ∀ x y : Pos,R≤‖y‖ → ‖x-y‖≤‖y‖/2 →
      ∀ K∈({E.K N,nearK E χ N} : Set (Pos → Pos)),
        ‖K x-K y‖≤C*‖x-y‖/(max R ‖y‖)^3 := by
  obtain ⟨C,hC,hsec⟩ := square_exterior_secant χ hχ
  refine ⟨36+9*C,by positivity,?_⟩
  intro N hN E pad Cf cf hE R hR heR heτ x y hy hxy K hK
  have hy0 : 0<‖y‖ := hR.trans_le hy
  have hx : ‖y‖/2≤‖x‖ := by
    have h := norm_sub_norm_le y x
    rw [norm_sub_rev] at h
    linarith
  have hx0 : 0<‖x‖ := (half_pos hy0).trans_le hx
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have he : 0<E.ε N := by
    unfold Env.ε coreRadius
    positivity
  have h1 : E.ε N≤‖x‖ := by linarith
  have h2 : E.ε N≤‖y‖ := by linarith
  have hxinv : (‖x‖^3)⁻¹≤8*(‖y‖^3)⁻¹ := by
    calc
      _ ≤ ((‖y‖/2)^3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hx 3)
      _ = _ := by field_simp; norm_num
  have hfull : ‖E.K N x-E.K N y‖≤36*‖x-y‖/‖y‖^3 := by
    unfold Env.K
    rw [xt_coreForce_far hE.cut he h1,xt_coreForce_far hE.cut he h2]
    refine (miss_coulomb_secant x y hx0 hy0).trans ?_
    rw [div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_right hxinv (norm_nonneg (x-y))]
  have hτ : 0<scTau N := by unfold scTau powScale; positivity
  have hout : ‖outForce χ E.ζ (E.ε N) (4*scTau N) x-outForce χ E.ζ (E.ε N) (4*scTau N) y‖≤9*C*‖x-y‖/‖y‖^3 := by
    have h := hsec E.ζ hE.cut (E.ε N) (4*scTau N) he (by positivity) (by linarith) x y
    have h1' : (max (4*scTau N) ‖x‖^3)⁻¹≤(‖x‖^3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hx0.le (le_max_right _ _) 3)
    have h2' : (max (4*scTau N) ‖y‖^3)⁻¹≤(‖y‖^3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hy0.le (le_max_right _ _) 3)
    rw [div_eq_mul_inv]
    exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add (h1'.trans hxinv) h2') (by positivity)).trans_eq (by ring))
  rw [max_eq_right hy]
  rcases hK with hK|hK
  · subst K
    exact hfull.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (by positivity))
  · have hK' : K=nearK E χ N := by simpa using hK
    subst K
    have heq (z : Pos) : nearK E χ N z=E.K N z-outForce χ E.ζ (E.ε N) (4*scTau N) z := by
      unfold nearK Env.K outForce
      rw [show 4*scTau N/4=scTau N by ring]
      abel
    rw [heq,heq,show E.K N x-outForce χ E.ζ (E.ε N) (4*scTau N) x-
        (E.K N y-outForce χ E.ζ (E.ε N) (4*scTau N) y)=
        (E.K N x-E.K N y)-(outForce χ E.ζ (E.ε N) (4*scTau N) x-outForce χ E.ζ (E.ε N) (4*scTau N) y) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add hfull hout).trans_eq (by ring))
end ChaosF.Proofs
