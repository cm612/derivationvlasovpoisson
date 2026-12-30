module

public import RieszChaos.Proofs.BeInstance

@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

/-- The regularised backward pair kernel is uniformly Lipschitz in its
terminal time on the profile interval. -/
theorem varSup_reg_time {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (D : RegularisedBackwardData α T f χ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      ∀ u ∈ profileTimeInterval T, ∀ x y : Phase,
        |D.Pkernel s t x y - D.Pkernel s u x y| ≤ L * |t-u| := by
  obtain ⟨q, hq, _, _, hrep⟩ := Proofs.be_terminal_data hα hf hχ hR D
  obtain ⟨L, hL, hbound⟩ := hq.bdd
  refine ⟨L, hL, ?_⟩
  intro s hs t ht u hu x y
  have hmap : Continuous (fun r : ℝ => ((s,r), (x,y))) :=
    (continuous_const.prodMk continuous_id).prodMk continuous_const
  have hcont := hq.cont.comp hmap
  dsimp only [Function.comp_def] at hcont
  rw [hrep s hs t ht x y, hrep s hs u hu x y,
    intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable s t)
      (hcont.intervalIntegrable s u)]
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := t)
      (f := fun r => q s r x y) (C := L) fun r _ => by
        rw [Real.norm_eq_abs]
        exact hbound (s, r) x y)

end RieszChaos.ProofsB
