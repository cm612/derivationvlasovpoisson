module

public import RieszChaos.Proofs.RegKernelVelocity
public import RieszChaos.Setting.ProfileDefs
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

open Set Function
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- The velocity score and all its jets are bounded by the next log jet. -/
theorem sge_factor_score {f : ℝ → Phase → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ (f t)) (hp : ∀ z, 0 < f t z) :
    ContDiff ℝ ∞ (velocityScore f t) ∧
      ∀ j z,
        ‖iteratedFDeriv ℝ j (velocityScore f t) z‖ ≤
          ‖Proofs.rkTheta.comp Proofs.rkVelRestr‖ * ‖iteratedFDeriv ℝ (j+1) (fun x => Real.log (f t x)) z‖ := by
  let L := Proofs.rkTheta.comp Proofs.rkVelRestr
  let g := fun z => Real.log (f t z)
  have hlog : ContDiff ℝ ∞ g := hf.log (fun z => (hp z).ne')
  have h₁ : ContDiff ℝ 1 (f t) := hf.of_le (by simp)
  have heq : velocityScore f t = L ∘ fderiv ℝ g := by
    funext z
    have hd := ((h₁.differentiable (by simp) z).hasFDerivAt.log (hp z).ne').fderiv
    rw [Proofs.rk_velocityScore_eq h₁ hp]
    simp [L, g, hd]
  have hder : ContDiff ℝ ∞ (fderiv ℝ g) := hlog.fderiv_right (by simp)
  refine ⟨heq ▸ L.contDiff.comp hder, fun j z => ?_⟩
  rw [heq, ← norm_iteratedFDeriv_fderiv]
  exact L.norm_iteratedFDeriv_comp_left hder.contDiffAt (by simp)

/-- Uniform fixed-order bounds for all positive log jets through a finite order. -/
theorem sge_factor_strong_log {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : UniformLogDerivativeBounds T f) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ M, ∀ t ∈ profileTimeInterval T, ∀ z,
      ‖iteratedFDeriv ℝ (j+1) (fun x => Real.log (f t x)) z‖ ≤ B := by
  have hj (j : ℕ) := h.bound (j+1) (Nat.succ_pos j)
  choose C hC hjet using hj
  refine ⟨∑ j ∈ Finset.range (M+1), C j, Finset.sum_nonneg (fun j _ => hC j), ?_⟩
  intro j hj t ht z
  exact (hjet j t ht z).trans
    (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_range.mpr (by omega)))

#print axioms sge_factor_score
#print axioms sge_factor_strong_log

end RieszChaos.ProofsB
