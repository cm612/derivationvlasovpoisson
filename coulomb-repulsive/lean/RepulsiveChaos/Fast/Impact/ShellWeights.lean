module
public import RepulsiveChaos.Fast.Impact.GoodRanks
public import RepulsiveChaos.Fast.Impact.TripleCube
public import RepulsiveChaos.Fast.Impact.ShellGridTime

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

theorem fastExteriorGood_symm {n : ℕ} (a : StressPaths n) (H c : ℝ) (i j : Fin n) (e : ℝ × ℝ) :
    fastExteriorGood a H c i j e ↔ fastExteriorGood a H c j i e := by
  unfold fastExteriorGood
  simp only [add_comm ‖a.f _ i‖ ‖a.f _ j‖]

theorem goodDuration_symm {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ) (i j : Fin n) :
    goodDuration p a H s rho c τ i j = goodDuration p a H s rho c τ j i := by
  unfold goodDuration activeGoodDurationENN
  congr 1
  apply tsum_congr
  intro e
  by_cases h : i=j
  · subst j; rfl
  · simp [h,Ne.symm h,retainedExcursion_symm a H s rho i j e,
      fastPassage_symm p a H c i j e,fastExteriorGood_symm a H c i j e]

/-- The weighted shell tensor sum is bounded by three projected pressure minors. -/
theorem fast_shell_bin_bound {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H τ L : ℝ) (hL : 0 ≤ L) (b : Frame) (m : Finset (Fin n))
    (q : Fin n → Fin n → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (hr : ∀ i ∈ m, (∑ j ∈ m,q i j) ≤ L) (hc : ∀ j ∈ m, (∑ i ∈ m,q i j) ≤ L)
    (w : Fin n → Fin n → Fin n → ℝ) (hw0 : ∀ i j l, 0 ≤ w i j l)
    (hw : ∀ i j l, w i j l ≤ q i j * crossNorm (scaledW a H τ i j) (stressYVec p a H τ i l)) :
    (∑ i ∈ m, ∑ j ∈ m, ∑ l ∈ m, ENNReal.ofReal (w i j l)) ≤
      ENNReal.ofReal (12*L)*(∑ k : Fin 3, ENNReal.ofReal ((cubeMatrix p a (pressurePlane k) H τ b m).det^(1/2:ℝ))) := by
  have h₁ (i j : Fin n) : (∑ l ∈ m, ENNReal.ofReal (w i j l)) =
      ENNReal.ofReal (∑ l ∈ m,w i j l) :=
    (ENNReal.ofReal_sum_of_nonneg fun l _ => hw0 i j l).symm
  have h₂ (i : Fin n) : (∑ j ∈ m, ENNReal.ofReal (∑ l ∈ m,w i j l)) =
      ENNReal.ofReal (∑ j ∈ m,∑ l ∈ m,w i j l) :=
    (ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun l _ => hw0 i j l).symm
  simp_rw [h₁,h₂]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => hw0 i j l)]
  have hdet (k : Fin 3) : 0 ≤ (cubeMatrix p a (pressurePlane k) H τ b m).det^(1/2:ℝ) :=
    Real.rpow_nonneg (pressure_PSD_det_nonneg (pressure_cubeMatrix_PSD p a ha.valid _ H τ b m)) _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hdet k), ← ENNReal.ofReal_mul (by positivity : 0 ≤ 12*L)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i ∈ m, ∑ j ∈ m, ∑ l ∈ m, q i j * crossNorm (scaledW a H τ i j) (stressYVec p a H τ i l) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hw i j l
    _ ≤ 12*L*Real.sqrt (mixedTrace (cubeVel a H τ m) (cubeForce p a H τ m)) :=
      triple_cube_bound p a H τ L hL m q hq hr hc
    _ ≤ _ := mul_le_mul_of_nonneg_left (pressure_three_planes_pointwise p a ha.valid H τ b m) (by positivity)

end RepulsiveChaos
