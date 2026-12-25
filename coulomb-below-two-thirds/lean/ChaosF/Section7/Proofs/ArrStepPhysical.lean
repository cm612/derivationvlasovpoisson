module

public import ChaosF.Section7.Proofs.ArrStepCover
public import ChaosF.Section4.Proofs.MissPath

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory

/-- A physical trajectory is covered by radius-`h` balls counted by its integrated speed. -/
theorem arr_step_physical {N : ℕ} (E : Env) (Z : ℝ → Config N) (hZ : E.Solution Z)
    (a b h : ℝ) (hab : a ≤ b) (hh : 0 < h) (k : Fin N) :
    ∃ C : Finset Pos, (C.card : ℝ) ≤ 1 + h⁻¹ * (∫ u in a..b, ‖(Z u k).2‖) ∧
      ∀ t ∈ Icc a b, ∃ c ∈ C, ‖(Z t k).1 - c‖ ≤ h := by
  let g := fun t => ‖(Z t k).2‖
  let f := fun t => ∫ u in a..t, g u
  have hZc : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hZ.2 t).continuousAt
  have hg : Continuous g := (continuous_snd.comp ((continuous_apply k).comp hZc)).norm
  have hf : ContinuousOn f (Icc a b) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      (hg.intervalIntegrable (μ := volume) a b) left_mem_uIcc
    simpa only [f, uIcc_of_le hab] using hprim
  have hm : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      ‖(Z v k).1 - (Z u k).1‖ ≤ f v - f u := by
    intro u _ v _ huv
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) a u) (hg.intervalIntegrable (μ := volume) u v)
    have hdiff : (∫ t in u..v, g t) = f v - f u := by
      dsimp only [f]
      linarith only [hsum]
    exact (miss_physical_move E Z hZ u v u v ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ k).trans_eq hdiff
  obtain ⟨C, hC, hcover⟩ := arr_step_cover (fun t => (Z t k).1) a b h hab hh f hf hm
  refine ⟨C, ?_, hcover⟩
  simpa only [f, g, intervalIntegral.integral_same, sub_zero, div_eq_mul_inv, mul_comm] using hC

end ChaosF.Proofs
