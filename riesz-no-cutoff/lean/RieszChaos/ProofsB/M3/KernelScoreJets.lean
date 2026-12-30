module

public import RieszChaos.Proofs.RegKernelVelocity
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

namespace RieszChaos.ProofsB

open RieszChaos.Proofs
open scoped BigOperators ContDiff

/-- A score jet is a phase log-density jet of one higher order, restricted
in one slot to velocity directions and then identified with a vector. -/
theorem mthree_score_jets {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T,
      ContDiff ℝ 4 (velocityScore f t) ∧
      ∀ m : ℕ, m ≤ 3 → ∀ z : Phase, ‖iteratedFDeriv ℝ m (velocityScore f t) z‖ ≤ C := by
  let L := rkTheta.comp rkVelRestr
  choose A hA hAb using fun m : ℕ => hf.strong_log_derivatives.bound (m + 1) (by omega)
  let C := ∑ m ∈ Finset.range 4, A m
  have hC : 0 ≤ C := Finset.sum_nonneg fun m _ => hA m
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg L) hC, fun t ht => ?_⟩
  let g : Phase → ℝ := fun z => Real.log (f t z)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.toBaseProfile.log_contDiff t ht
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := (contDiff_infty_iff_fderiv.mp hg).2
  have heq : velocityScore f t = L ∘ fderiv ℝ g := by
    funext z
    rw [velocityScore_of_pos f t z (hf.toBaseProfile.positive t ht z), gradient]
    have hline : HasFDerivAt (fun v : Pos => ((z.1, v) : Phase)) rkVel z.2 :=
      hasFDerivAt_prodMk_right z.1 z.2
    have hfd : fderiv ℝ (fun v : Pos => Real.log (f t (z.1, v))) z.2 =
        (fderiv ℝ g z).comp rkVel :=
      by
        rw [show (fun v : Pos => Real.log (f t (z.1, v))) =
            g ∘ (fun v : Pos => ((z.1, v) : Phase)) from rfl]
        exact ((hg.differentiable (by simp) z).hasFDerivAt.comp z.2 hline).fderiv
    rw [hfd]
    simp [L, rkTheta_apply, rkVelRestr_apply]
  rw [heq]
  refine ⟨(L.contDiff.comp hD).of_le (by simp), fun m hm z => ?_⟩
  have hAm : A m ≤ C :=
    Finset.single_le_sum (fun i _ => hA i) (Finset.mem_range.2 (by omega))
  refine (L.norm_iteratedFDeriv_comp_left hD.contDiffAt
    (by simp : (m : ℕ∞ω) ≤ (⊤ : ℕ∞))).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left ((hAb m t ht z).trans hAm) (norm_nonneg L)

end RieszChaos.ProofsB
