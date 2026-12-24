module

public import RepulsiveChaos.Final.Example.JointStage
public import RepulsiveChaos.Final.Example.JointField
public import RepulsiveChaos.Final.Example.Ladder
public import RepulsiveChaos.Final.Example.ZReg
public import RepulsiveChaos.Final.Example.ScoreBounds

/-! # The regularity of the example (FE6): assembly

Any classical solution with the datum of the example satisfies `RepulsiveData` with `T = 1`, `pad = 1/2`. -/

@[expose] public section

namespace RepulsiveChaos.ExampleSplit

open MeasureTheory Set
open scoped ContDiff

/-- (J8) Joint `C^4` of `f` with weighted bounds: three applications of J7 starting from J1. -/
theorem ex_joint_smooth {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) :
    ∃ c : ℝ, 0 < c ∧ JointW c 4 f := by
  obtain ⟨c0, hc0, hz0⟩ := ex_zreg hS (ex_ladder_four hS)
  have hM1 : MS f φ 1 := by
    obtain ⟨C, hC⟩ := (ex_ladder_four hS).1
    exact ⟨C, fun t ht => ⟨⟨(hC t ht).1.1.of_le (by norm_num), fun j hj => (hC t ht).1.2 j (by omega)⟩,
      fun s hs => ⟨((hC t ht).2 s hs).1.of_le (by norm_num),
        fun j hj1 hj2 => ((hC t ht).2 s hs).2 j hj1 (by omega)⟩⟩⟩
  obtain ⟨c1, hc1, hJ1⟩ := ex_joint_one hS hM1
  set c := min c0 c1 with hcdef
  have hcpos : 0 < c := lt_min hc0 hc1
  have hz : ZReg 4 c f := zreg_mono (min_le_left _ _) le_rfl hz0
  have hJ1' : JointW c 1 f := jointW_mono (min_le_right _ _) hJ1
  obtain ⟨c2, hc2, hle2, hJ2⟩ := ex_joint_stage hS.sol hcpos le_rfl (by norm_num) hz hJ1'
  obtain ⟨c3, hc3, hle3, hJ3⟩ :=
    ex_joint_stage hS.sol hc2 (by norm_num) (by norm_num) (zreg_mono hle2 le_rfl hz) hJ2
  obtain ⟨c4, hc4, hle4, hJ4⟩ :=
    ex_joint_stage hS.sol hc3 (by norm_num) (by norm_num) (zreg_mono hle3 le_rfl (zreg_mono hle2 le_rfl hz)) hJ3
  exact ⟨c4, hc4, hJ4⟩

/-- (A3) Density decay in the form used by `RepulsiveData`. -/
theorem ex_density_decay_sum {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t ∈ I2, ∀ z : Phase, ∀ j ≤ 3,
      ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖)) := by
  obtain ⟨C, c, hc, H⟩ := ex_density_decay hS (m := 4) (by norm_num) le_rfl (ex_ladder_four hS).1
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

/-- (A4) Field and score bounds in the form used by `RepulsiveData`. -/
theorem ex_field_score_final {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ I2, ∀ z : Phase, ∀ j ≤ 3,
      ‖iteratedFDeriv ℝ j (E f t) z.1‖ + ‖iteratedFDeriv ℝ j (score f t) z‖ ≤ C := by
  obtain ⟨CE, hCE⟩ := (ex_ladder_four hS).1
  obtain ⟨CS, hCS⟩ := ex_score_bounds hS (ex_ladder_four hS).1
  refine ⟨|CE| + |CS| + 1, by positivity, fun t ht z j hj => ?_⟩
  have h1 := (hCE t ht).1.2 j (by omega) z.1
  have h2 := hCS t ht z j hj
  have := le_abs_self CE
  have := le_abs_self CS
  linarith

/-- (A5) The assembly.  Window `T = 1`, `pad = 1/2`, i.e. `paddedWindow 1 (1/2) = (-1/2, 3/2) ⊂ (-1, 2) ⊂ [-1, 2]`.
Part A supplies: positivity (`vpSolution_pos`), integrability (`hf.integrable`), mass one (`vp_mass_eq_one`), the equation (`hf.equation`;
`E f t z.1` is `selfField 1 f t z.1` by `rfl`).  Streams V, J, A supply the rest. -/
theorem example_data_class_of_plan {f : ℝ → Phase → ℝ} (hf : CoulombCutoff.IsClassicalVPSolution 1 f)
    (h0 : f 0 = exampleDensity) : ∃ T pad C c : ℝ, RepulsiveData T pad C c f := by
  obtain ⟨M, hM⟩ := ex_isShortDatum
  obtain ⟨φ, hS⟩ := ex_setup hf h0
  obtain ⟨c1, hc1, hJ⟩ := ex_joint_smooth hS
  obtain ⟨C2, c2, hC2, hc2, hdec⟩ := ex_density_decay_sum hS
  obtain ⟨C3, hC3, hfs⟩ := ex_field_score_final hS
  have hω : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hwin : ∀ t ∈ paddedWindow 1 (1 / 2), t ∈ I2 ∧ t ∈ Ioo (-1 : ℝ) 2 := by
    intro t ht
    simp only [paddedWindow, mem_Ioo] at ht
    exact ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩
  refine ⟨1, 1 / 2, max C2 C3, c2, ?_⟩
  exact
    { T_pos := one_pos
      pad_pos := by norm_num
      C_pos := lt_max_of_lt_left hC2
      c_pos := hc2
      smooth := by
        refine hJ.1.mono ?_
        rintro ⟨t, z⟩ ⟨ht, hz⟩
        exact ⟨(hwin t ht).2, hz⟩
      positive := fun t _ z => CoulombCutoff.vpSolution_pos hω hM hf h0 t z
      probability := fun t _ => ⟨hf.integrable t, CoulombCutoff.vp_mass_eq_one hω hM hf h0 t⟩
      equation := fun t _ z => hf.equation t z.1 z.2
      density_derivatives := fun t ht z j hj => by
        refine (hdec t (hwin t ht).1 z j hj).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      field_score_derivatives := fun t ht z j hj =>
        (hfs t (hwin t ht).1 z j hj).trans (le_max_right _ _) }

/-- (A6) FE6, the regularity of the example. -/
theorem example_data_class_plan {f : ℝ → Phase → ℝ} (hf : CoulombCutoff.IsClassicalVPSolution 1 f)
    (h0 : f 0 = exampleDensity) : ∃ T pad C c : ℝ, RepulsiveData T pad C c f :=
  example_data_class_of_plan hf h0

end RepulsiveChaos.ExampleSplit
