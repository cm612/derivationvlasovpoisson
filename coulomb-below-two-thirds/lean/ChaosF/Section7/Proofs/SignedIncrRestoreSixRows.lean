module

public import ChaosF.Section7.Proofs.SignedIncrRestoreSixTests
public import ChaosF.Section7.Proofs.SignedIncrRestoreSpatialTime

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal NNReal

def restoreSixBase {α : Type*} (x y : α) : Fin 6 → α := ![x,x,x,x,x,y]

def restoreSixShift {α : Type*} (q r : α) : Fin 6 → α := ![q,q,q,r,r,r]

def restoreSixFraction (u : ℝ) : Fin 6 → ℝ := ![1,0,1,1,u,u]

theorem restore_six_fraction_measurable (k : Fin 6) : Measurable (fun u => restoreSixFraction u k) := by
  fin_cases k <;> first | exact measurable_const | exact measurable_id

theorem restore_six_fraction_bound (k : Fin 6) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
    |restoreSixFraction u k| ≤ 1 := by
  have hu' : |u| ≤ 1 := by rw [abs_of_nonneg hu.1]; exact hu.2
  fin_cases k <;> first | exact hu' | exact (by norm_num : |(1:ℝ)|≤1) | exact (by norm_num : |(0:ℝ)|≤1)

theorem restore_six_args_eq (x y q r : Pos) (u : ℝ) (k : Fin 6) :
    (1-(0:ℝ)) • restoreSixBase x y k + (0:ℝ) • restoreSixBase x y k +
      restoreSixFraction u k • restoreSixShift q r k = restoreSixArgs x y q r u k := by
  fin_cases k
  all_goals
    simp [restoreSixBase,restoreSixShift,restoreSixFraction,restoreSixArgs] <;> rfl

end ChaosF.S7
