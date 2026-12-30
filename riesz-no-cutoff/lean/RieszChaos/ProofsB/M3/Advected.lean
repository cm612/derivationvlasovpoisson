module

public import RieszChaos.ProofsB.M3.Majorant
public import RieszChaos.ProofsB.Mid.MidPrimitiveJointReg

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- The clamped transported shell, before the triangular time weight. -/
noncomputable def mthree_advected (T α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s u : ℝ) (i j : Phase) : ℝ :=
  shellSymmetrisedKernel α χ r f (micClamp T (s+u))
    (Φ (micClamp T (s+u)) s i) (Φ (micClamp T (s+u)) s j)

theorem mthree_advected_continuous {α T r s : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α) (hΦ : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) (hr : 0 < r) (hs : s ∈ profileTimeInterval T) :
    Continuous (fun q : ℝ × Phase × Phase =>
      mthree_advected T α χ r f Φ s q.1 q.2.1 q.2.2) := by
  have H := mshF_continuous hf.hT hΦ 0 (msh_shell_continuousOn hα hf hχ hr)
  have h := H.comp (show Continuous (fun q : ℝ × Phase × Phase =>
    (s, q.2, q.1)) by fun_prop)
  simpa only [Function.comp_def, mshF, div_zero, sub_zero, one_mul, micClamp_of_mem hs,
    mthree_advected] using h

/-- The input shared by the primitive and drift estimates. -/
def mthree_velocity_bound (α T : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (χ : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ s ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x y : Pos,
    let F := fun v : Pos × Pos => mthree_advected T α χ r f Φ s u (x,v.1) (y,v.2)
    ContDiff ℝ 3 F ∧ ∀ k ≤ 3, ∀ q, ‖iteratedFDeriv ℝ k F q‖ ≤
      mthree_major α C r Φ s (x,q.1) (y,q.2) k u

end RieszChaos.ProofsB
