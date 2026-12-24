module
public import RieszChaos.Proofs.PosteriorCubeVolume

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set
open scoped ENNReal

theorem measurableSet_cube_pairs {ell : ℕ} (r : ℝ) :
    MeasurableSet {p : Euc ell × Euc ell | p.2∈cube p.1 r} := by
  have he : {p : Euc ell × Euc ell | p.2∈cube p.1 r} =
      ⋂ i : Fin ell, {p | |p.2 i-p.1 i|≤r} := by ext p; simp [cube]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_le (by fun_prop) measurable_const

/-- Continuous averaging over all local centres: every parameter in the
original box belongs to precisely one cube-volume of trimmed neighbourhoods. -/
theorem cube_average_lower {ell : ℕ} (a d r : ℝ) (hr : 0≤r) (hrd : r≤d)
    (H : Euc ell → ℝ≥0∞) (hH : Measurable H) :
    (ENNReal.ofReal (2*r))^ell*(∫⁻ x in cube (0:Euc ell) a, H x) ≤
      ∫⁻ o in cube (0:Euc ell) (a+d), ∫⁻ x in cube o r, H x := by
  let A := cube (0:Euc ell) a
  let C := cube (0:Euc ell) (a+d)
  let F : Euc ell × Euc ell → ℝ≥0∞ :=
    {p : Euc ell × Euc ell | p.2∈cube p.1 r}.indicator (fun p => H p.2)
  have hF : Measurable F := (hH.comp measurable_snd).indicator (measurableSet_cube_pairs r)
  have hinner (o : Euc ell) :
      (∫⁻ x, F (o,x)) = ∫⁻ x in cube o r, H x := by
    have he : (fun x => F (o,x)) = (cube o r).indicator H := by
      funext x; simp [F,indicator]
    rw [he,lintegral_indicator (cube_closed o r).measurableSet]
  calc
    _ = ∫⁻ x in A, (ENNReal.ofReal (2*r))^ell*H x := (lintegral_const_mul _ hH).symm
    _ = ∫⁻ x in A, ∫⁻ o in C, F (o,x) := by
      apply setLIntegral_congr_fun (cube_closed _ _).measurableSet
      intro x hx
      change (ENNReal.ofReal (2*r))^ell*H x = ∫⁻ o in C, F (o,x)
      have he : (fun o => F (o,x)) = (cube x r).indicator (fun _ => H x) := by
        funext o
        dsimp [F]
        have hh : x∈cube o r ↔ o∈cube x r := by
          constructor <;> intro h i <;> rw [abs_sub_comm] <;> exact h i
        simp only [indicator,mem_setOf_eq]; split_ifs <;> tauto
      rw [he,lintegral_indicator_const (cube_closed x r).measurableSet]
      have hsub : cube x r ⊆ C := by
        intro o ho
        have hh : o∈{o : Euc ell | o∈cube 0 (a+d) ∧ x∈cube o r} := by
          rw [cube_center_set a d r hrd x hx]; exact ho
        exact hh.1
      rw [Measure.restrict_apply (cube_closed x r).measurableSet,inter_eq_left.mpr hsub,cube_volume x r hr,mul_comm]
    _ = ∫⁻ o in C, ∫⁻ x in A, F (o,x) := (lintegral_lintegral_swap (μ := volume.restrict C) (ν := volume.restrict A) (f := fun o x => F (o,x)) hF.aemeasurable).symm
    _ ≤ ∫⁻ o in C, ∫⁻ x, F (o,x) := lintegral_mono fun o => lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := lintegral_congr hinner

end RieszChaos.Proofs
