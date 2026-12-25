module
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.S7
open Set
open scoped ContDiff

/-- With a fixed impulse, the zeroth through second jets of the
displaced flow retain one full factor of the impulse. -/
theorem signed_incr_fixed_shift_jets {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (G : X → Y) (a : X) (hG : ContDiff ℝ 3 G) (C : ℝ)
    (hC : ∀ x, ∀ j : ℕ, 1≤j → j≤3 → ‖iteratedFDeriv ℝ j G x‖ ≤ C) :
    let F := fun x => G (x+a)-G x
    ContDiff ℝ 2 F ∧ ∀ x, ∀ j ≤ (2:ℕ), ‖iteratedFDeriv ℝ j F x‖ ≤ C*‖a‖ := by
  let Ga := fun x => G (x+a)
  have hGa : ContDiff ℝ 3 Ga := hG.comp (contDiff_id.add contDiff_const)
  have hF : ContDiff ℝ 3 (fun x => Ga x-G x) := hGa.sub hG
  refine ⟨hF.of_le (by norm_num),?_⟩
  intro x j hj
  have hJ : (j : ℕ∞ω)≤3 := by exact_mod_cast (hj.trans (by decide : 2≤3))
  have hJd : (j : ℕ∞ω)+1≤3 := by exact_mod_cast (by omega : j+1≤3)
  let g := iteratedFDeriv ℝ j G
  have hgd : Differentiable ℝ g :=
    hG.differentiable_iteratedFDeriv (by exact_mod_cast (by omega : j<3))
  have hgb (y : X) : ‖fderiv ℝ g y‖ ≤ C := by
    unfold g
    rw [norm_fderiv_iteratedFDeriv]
    exact hC y (j+1) (by omega) (by omega)
  have hx := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f:=g) (s:=univ) (fun y _ => hgd y) (fun y _ => hgb y)
    (convex_univ : Convex ℝ (univ : Set X)) (mem_univ x) (mem_univ (x+a))
  have he : iteratedFDeriv ℝ j (fun y => Ga y-G y) x =
      iteratedFDeriv ℝ j Ga x-iteratedFDeriv ℝ j G x :=
    iteratedFDeriv_sub_apply (hGa.of_le hJ).contDiffAt (hG.of_le hJ).contDiffAt
  change ‖iteratedFDeriv ℝ j (fun y => Ga y-G y) x‖ ≤ _
  rw [he]
  unfold Ga
  rw [iteratedFDeriv_comp_add_right]
  simpa [g] using hx

end ChaosF.S7
