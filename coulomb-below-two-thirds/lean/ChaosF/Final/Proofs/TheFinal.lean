module

public import ChaosF.Final.Proofs.TheJoint
public import ChaosF.Setting.Basic
public import ChaosF.Final.Proofs.TheSco1
public import ChaosF.Final.Proofs.TheDatB

/-! # The thermal datum: `ThermalData` from the setup of a general datum `g`

* `the_density_decay_sum`, `the_field_bounds`: copies of `ex_density_decay_sum` and the field bounds (proved from `TheSetup`);
* `the_thermal_score` (in `TheSco1`, open): the bounds `‖D_z^j (score f_t - γ v)‖ ≤ C`, `j ≤ 3`, on the padded window;
* `the_thermal_data`: `ThermalData γ 1 (1/2) C c f` from `TheSetup` and `the_thermal_score`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- Density decay in the form of `ThermalData` (copy of `ex_density_decay_sum`). -/
theorem the_density_decay_sum {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t ∈ I2, ∀ z : Phase, ∀ j ≤ 3,
      ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖)) := by
  obtain ⟨C, c, hc, H⟩ := the_density_decay hS (m := 4) (by norm_num) (the_ladder hS 4 (by norm_num)).1
  refine ⟨max C 1, c / 2, lt_max_of_lt_right one_pos, by positivity, fun t ht z j hj => ?_⟩
  have h1 := (H t ht).2 j (by omega) z
  have h2 : expW c z ≤ Real.exp (-(c / 2) * (‖z.1‖ + ‖z.2‖)) := by
    unfold expW
    apply Real.exp_le_exp.mpr
    have : ‖z.1‖ + ‖z.2‖ ≤ 2 * ‖z‖ := by
      rw [Prod.norm_def]
      have := le_max_left ‖z.1‖ ‖z.2‖
      have := le_max_right ‖z.1‖ ‖z.2‖
      linarith
    nlinarith
  calc ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * expW c z := h1
    _ ≤ max C 1 * expW c z := by
        apply mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 1 * Real.exp (-(c / 2) * (‖z.1‖ + ‖z.2‖)) := by
        apply mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one (le_max_right _ _))

/-- Bounded derivatives of the field `E_t` through order `3` on `I2` (from the ladder at level `3`). -/
theorem the_field_bounds {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ) :
    ∃ C : ℝ, ∀ t ∈ I2, ∀ x : Pos, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (E f t) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (the_ladder hS 3 (by norm_num)).1
  exact ⟨C, fun t ht x j hj => (hC t ht).1.2 j hj x⟩

/-- The thermal datum (copy of the assembly of `exa_data`, with `main_thermal_example`'s conditions). -/
theorem the_thermal_data {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    (γ : ℝ)
    (hg : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∃ B : ℝ, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun w : Phase => Real.log (g w) + γ / 2 * ‖w.2‖ ^ 2) z‖ ≤ B) :
    ∃ C c : ℝ, ThermalData γ 1 (1 / 2) C c f := by
  obtain ⟨C2, c2, hC2, hc2, hdec⟩ := the_density_decay_sum hS
  obtain ⟨C3, hC3⟩ := the_field_bounds hS
  obtain ⟨C4, hC4⟩ := the_thermal_score hS γ hg
  have hwin : ∀ t ∈ paddedWindow 1 (1 / 2), t ∈ I2 ∧ t ∈ Ioo (-1 : ℝ) 2 := by
    intro t ht
    simp only [paddedWindow, mem_Ioo] at ht
    exact ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩
  set K : ℝ := max (max (max C2 C3) C4) 1 with hK
  have hK2 : C2 ≤ K := (le_max_left C2 C3).trans ((le_max_left _ C4).trans (le_max_left _ 1))
  have hK3 : C3 ≤ K := (le_max_right C2 C3).trans ((le_max_left _ C4).trans (le_max_left _ 1))
  have hK4 : C4 ≤ K := (le_max_right _ C4).trans (le_max_left _ 1)
  have hKpos : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨K, c2, ?_⟩
  exact
    { T_pos := one_pos
      pad_pos := by norm_num
      C_pos := hKpos
      c_pos := hc2
      smooth := (the_smooth hS).mono (fun p hp => ⟨(hwin p.1 hp.1).2, mem_univ _⟩)
      positive := fun t _ z => by
        rw [the_f_eq hS t z]
        exact hS.pos _
      probability := fun t _ => hS.mass t
      equation := fun t _ z => hS.sol.equation t z.1 z.2
      density_derivatives := fun t ht z j hj => by
        refine (hdec t (hwin t ht).1 z j hj).trans ?_
        exact mul_le_mul_of_nonneg_right hK2 (Real.exp_pos _).le
      field_derivatives := fun t ht z j hj => (hC3 t (hwin t ht).1 z.1 j hj).trans hK3
      thermal_score_derivatives := fun t ht z j hj => (hC4 t ht z j hj).trans hK4 }

end ChaosF.Proofs
