module

public import RieszChaos.ProofsB.Sign.SignSwitchVisit

/-!
# The switch-variable expectation under the `N`-particle product law
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos

theorem switchS_productLaw_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ i j : Fin N, i ≠ j →
        (∫ Z : Config N, switchS row N (Z i) (Z j) ∂(productLaw f s N))
          ≤ C * signM row N := by
  obtain ⟨Cs, hCs0, hCs⟩ := switchS_volume_integral_le hf row hrow
  obtain ⟨Cw, hCw0, hCw⟩ := phase_velocity_weight_integral_le hf
  let C : ℝ := Cs * Cw
  have hC0 : 0 ≤ C := mul_nonneg hCs0 hCw0
  have hsignM0 : ∀ N : ℕ, 1 ≤ N → 0 ≤ signM row N := by
    intro N hN
    unfold signM
    exact mul_nonneg (signm_pos row hN).le (sq_nonneg _)
  refine ⟨C, hC0, ?_⟩
  intro N hN s hs i j hij
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hf.hT]⟩
  have hS_abs_le : ∀ z z' : Phase, |switchS row N z z'| ≤ 1 := by
    intro z z'
    unfold switchS
    split_ifs <;> norm_num
  have hP_meas : Measurable (Function.uncurry (fun z z' : Phase => switchS row N z z')) := by
    have hG : Measurable (fun p : Phase × Phase => switchS row N p.1 p.2) :=
      measurable_switchS row hN
    have heq : Function.uncurry (fun z z' : Phase => switchS row N z z') =
        fun p : Phase × Phase => switchS row N p.1 p.2 := by
      rfl
    rwa [heq]
  have hP_bdd : ∃ Cc : ℝ, 0 ≤ Cc ∧
      ∀ z z' : Phase, |switchS row N z z'| ≤ Cc :=
    ⟨1, zero_le_one, hS_abs_le⟩
  have hpair := integral_pair_productLaw (α := α) (T := T) (f := f)
    hα hf hsprof hN hij hP_meas hP_bdd
  have hfint_abs : Integrable (fun z : Phase => |f s z|) volume := by
    have h := (hf.toBaseProfile.classical).integrable s hsprof
    simpa [Real.norm_eq_abs] using h.norm
  have hf_meas_s : Measurable (fun z : Phase => f s z) :=
    (hf.toBaseProfile.toC2.contDiff_two s hsprof).continuous.measurable
  let Q : Phase → Phase → ℝ := fun z z' =>
    f s z * f s z' * switchS row N z z'
  have hQ_meas : Measurable (fun p : Phase × Phase => Q p.1 p.2) := by
    have h12 : Measurable (fun p : Phase × Phase => f s p.1 * f s p.2) :=
      (hf_meas_s.comp measurable_fst).mul (hf_meas_s.comp measurable_snd)
    exact h12.mul hP_meas
  have hQ_int : Integrable (fun p : Phase × Phase => Q p.1 p.2)
      ((volume : Measure Phase).prod (volume : Measure Phase)) := by
    have hmaj : Integrable (fun p : Phase × Phase => |f s p.1| * |f s p.2|)
        ((volume : Measure Phase).prod (volume : Measure Phase)) :=
      hfint_abs.mul_prod hfint_abs
    refine hmaj.mono' hQ_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    have h1 : |Q p.1 p.2| = |f s p.1| * |f s p.2| * |switchS row N p.1 p.2| := by
      dsimp [Q]; simp [abs_mul]
    rw [h1]
    have hS := hS_abs_le p.1 p.2
    have hf1 : 0 ≤ |f s p.1| := abs_nonneg _
    have hf2 : 0 ≤ |f s p.2| := abs_nonneg _
    calc |f s p.1| * |f s p.2| * |switchS row N p.1 p.2|
        ≤ |f s p.1| * |f s p.2| * 1 := by
          apply mul_le_mul_of_nonneg_left hS (mul_nonneg hf1 hf2)
      _ = |f s p.1| * |f s p.2| := mul_one _
  let Jz : Phase → ℝ := fun z => ∫ z' : Phase, Q z z' ∂volume
  have hJz_int : Integrable Jz volume := by
    have h := hQ_int.integral_prod_left
    simpa [Jz, Q] using h
  have hinner_eq : ∀ z : Phase,
      Jz z = f s z * ∫ z' : Phase, f s z' * switchS row N z z' ∂volume := by
    intro z
    dsimp [Jz, Q]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z' => by ring
  have hinner_le : ∀ z : Phase,
      Jz z ≤ f s z * (Cs * (1 + ‖velocity z‖) * signM row N) := by
    intro z
    rw [hinner_eq z]
    exact mul_le_mul_of_nonneg_left (hCs N hN s hs z).2
      (hf.toBaseProfile.positive s hsprof z).le
  have hCwin := (hCw s hsprof).1
  have hCwbound := (hCw s hsprof).2
  have hRint : Integrable (fun z : Phase =>
      f s z * (Cs * (1 + ‖velocity z‖) * signM row N)) volume := by
    have h := hCwin.const_mul (Cs * signM row N)
    convert h using 1
    funext z
    ring
  calc ∫ Z : Config N, switchS row N (Z i) (Z j) ∂(productLaw f s N)
      = ∫ z : Phase, ∫ z' : Phase, Q z z' ∂volume ∂volume := by
        rw [hpair]
    _ = ∫ z : Phase, Jz z ∂volume := rfl
    _ ≤ ∫ z : Phase, f s z * (Cs * (1 + ‖velocity z‖) * signM row N) ∂volume :=
        integral_mono hJz_int hRint hinner_le
    _ = (Cs * signM row N) * ∫ z : Phase, f s z * (1 + ‖velocity z‖) ∂volume := by
        have hfun : (fun z : Phase => f s z * (Cs * (1 + ‖velocity z‖) * signM row N)) =
            fun z : Phase => (Cs * signM row N) * (f s z * (1 + ‖velocity z‖)) := by
          funext z; ring
        rw [hfun, integral_const_mul]
    _ ≤ (Cs * signM row N) * Cw := by
        apply mul_le_mul_of_nonneg_left hCwbound
        exact mul_nonneg hCs0 (hsignM0 N hN)
    _ = C * signM row N := by dsimp [C]; ring


end RieszChaos
