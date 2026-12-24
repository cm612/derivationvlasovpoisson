import Mathlib
import ThermalChaos.Final.Divergence
import ThermalChaos.Final.Assembly

/-! # Gate E2b, Part E main part: proof plan of the Final block (blueprint, NOT part of the library).

Plain file, namespace `ThermalChaos.FinalProofs`.  The three headline theorems of `Setting/Law.lean`
(`attraction`, `repulsive_entropy`, `paths`) have the same statements as `attraction_of_lemmas`,
`repulsive_entropy_of_lemmas`, `paths_of_lemmas` of `Final/Assembly.lean` (already PROVED there from the E2b
lemmas): the three `*_from_lemmas` below check this by `type_of%` (compiled: the statements agree) and are PROVED.
Only `attractive_gibbs_diverges` (Final/Divergence.lean) needs a plan; it is split into three lemmas. -/

namespace ThermalChaos.FinalProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal
set_option linter.unusedVariables false

/-- `attraction` = `attraction_of_lemmas` (PROVED; checks the statement is the same). -/
theorem attraction_from_lemmas : type_of% @ThermalChaos.attraction := @ThermalChaos.attraction_of_lemmas

/-- `repulsive_entropy` = `repulsive_entropy_of_lemmas` (PROVED). -/
theorem repulsive_entropy_from_lemmas : type_of% @ThermalChaos.repulsive_entropy :=
  @ThermalChaos.repulsive_entropy_of_lemmas

/-- `paths` = `paths_of_lemmas` (PROVED). -/
theorem paths_from_lemmas : type_of% @ThermalChaos.paths := @ThermalChaos.paths_of_lemmas

/-- Radial divergence: `∫_{|x| < a} |x|^{-3} dx = ∞` (the borderline case of Part A
`CoulombCutoff.integral_rpow_norm_ball`, which holds for `s < 3`).  Route (no polar coordinates needed): dyadic annuli
`A_k = {2^{-k-1} a ≤ |x| < 2^{-k} a}` are disjoint, `A_k ⊆ ball`, `|x|^{-3} ≥ (2^{-k} a)^{-3}` on `A_k`,
`vol A_k = (1 - 2^{-3}) (2^{-k} a)^3 vol B_1` (`Measure.addHaar_ball`), so each annulus contributes `≥ c > 0`
independent of `k`; `lintegral_iUnion` (or `lintegral_mono_set` + `lintegral_tsum`), `ENNReal.tsum_const_eq_top_of_ne_zero`.
Mathlib has no `lintegral` polar formula (`integral_fun_norm_addHaar` is Bochner, would give `0` for the divergent
integral).  45 lines [R: annulus bookkeeping]. -/
theorem gd_radial_divergence (a : ℝ) (ha : 0 < a) :
    ∫⁻ x in Metric.ball (0 : Pos) a, ENNReal.ofReal (‖x‖ ^ (-3 : ℝ)) = ⊤ := by
  sorry

/-- The attractive weight dominates `‖x_1 - x_2‖^{-3}` near coincidence: `exp(βq G(x)) ≥ c ‖x‖^{-3}` for `0 < ‖x‖ ≤ a`
(`exp u ≥ u³/6`, `G(x) ≥ 1/(2 d(x,0))` near `0` from `green_bounds`/`TorusGreenSpec.singular`; trap `G = 1/r`).
For both geometries; the distance replaces `‖x‖` on the torus (`geometry_facts` 7, 8).  35 lines. -/
theorem gd_weight_lower (g : Geometry) (hg : ValidGeometry g) (β : ℝ) (hβ : 0 < β) (N : ℕ) (hN : 2 ≤ N) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ x : Pos, x ∉ singularSet g → distance g x 0 ≤ a →
      c * (distance g x 0) ^ (-3 : ℝ) ≤ Real.exp (β * q N * green g x) := by
  sorry

/-- Fubini on a good region (`configMeasure = Measure.pi (phaseMeasure)`): restrict to `{x_1 - x_2 ∈ B_a(0)} ×` a
fixed positive-measure set `K` for the other particles (other positions separated from `x_1, x_2` and from each other,
trap: in a compact set; velocities in a ball) on which all other factors of `e^{-βℋ}` are `≥ c'` (`green ≥ -C`,
`W ≥ 0`, Gaussian velocity factor `> 0`); the `(x_1, x_2)` integral is `gd_radial_divergence` after the change of variables
`(x_1, x_2) ↦ (x_1 - x_2, x_2)`.  `lintegral_prod`, `lintegral_const_mul`.  100 lines [R: product/region bookkeeping,
torus vs trap]. -/
theorem gd_region (g : Geometry) (hg : ValidGeometry g) (β : ℝ) (hβ : 0 < β) (N : ℕ) (i j : Fin N)
    (hij : i ≠ j) :
    ∃ (R : Set (Config g N)) (c : ℝ), MeasurableSet R ∧ 0 < c ∧
      (∀ Z ∈ R, c * (distance g (Z i).1.val (Z j).1.val) ^ (-3 : ℝ) ≤
        Real.exp (-β * hamiltonian g .attract Z)) ∧
      ∫⁻ Z in R, ENNReal.ofReal ((distance g (Z i).1.val (Z j).1.val) ^ (-3 : ℝ))
        ∂configMeasure g N = ⊤ := by
  sorry

/-- `attractive_gibbs_diverges` from `gd_region` (`lintegral_mono`, `ENNReal.ofReal_le_ofReal`, `top_le_iff`).
`gd_weight_lower` is used inside `gd_region`.  15 lines on top. -/
theorem attractive_gibbs_diverges_of_plan (g : Geometry) (hg : ValidGeometry g) (β : ℝ) (hβ : 0 < β)
    (N : ℕ) (hN : 2 ≤ N) :
    ∫⁻ Z, ENNReal.ofReal (Real.exp (-β * hamiltonian g .attract Z)) ∂configMeasure g N = ⊤ := by
  have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by
    intro h; exact absurd (congrArg Fin.val h) (by simp)
  obtain ⟨R, c, hR, hc, hlow, hdiv⟩ := gd_region g hg β hβ N _ _ hne
  have key : ∀ Z ∈ R, ENNReal.ofReal ((distance g (Z ⟨0, by omega⟩).1.val (Z ⟨1, by omega⟩).1.val) ^ (-3 : ℝ))
      ≤ ENNReal.ofReal (c⁻¹) * ENNReal.ofReal (Real.exp (-β * hamiltonian g .attract Z)) := by
    intro Z hZ
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hlow Z hZ
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    linarith
  have h1 : (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal (c⁻¹) *
      ∫⁻ Z, ENNReal.ofReal (Real.exp (-β * hamiltonian g .attract Z)) ∂configMeasure g N := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hdiv]
    exact (setLIntegral_mono' hR key).trans (setLIntegral_le_lintegral R _)
  rw [top_le_iff, ENNReal.mul_eq_top] at h1
  rcases h1 with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h ENNReal.ofReal_ne_top

end ThermalChaos.FinalProofs
