module

public import RieszChaos.ProofsB.MicShellP

/-!
# The averaged shell kernel (TeX eq:lag): definitions

`shlP` is the triangular average `p_r`, `shlHint` is `h` times the plain average, `shlGrad` the norm of the velocity
gradient of `p_r` in its first variable.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

/-- The triangular average `p_r` of the shell kernel, started at time `s` (TeX eq:lag). -/
noncomputable def shlP (T h α : ℝ) (χ : ℝ → ℝ) (r : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) : Phase → Phase → ℝ :=
  micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s

/-- `∫_0^h b_{s+u,r}(Φ z, Φ z') du = h · b̄_r` (TeX eq:lag). -/
noncomputable def shlHint (T h α : ℝ) (χ : ℝ → ℝ) (r : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) : ℝ :=
  ∫ u in (0 : ℝ)..h,
    shellSymmetrisedKernel α χ r f (micClamp T (s + u))
      (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z')

/-- The velocity derivative of `p_r(·, zj)` in the first variable, as a norm (TeX `|g_{ij}|`). -/
noncomputable def shlGrad (T h α : ℝ) (χ : ℝ → ℝ) (r : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (zi zj : Phase) : ℝ :=
  ‖fderiv ℝ (fun w : Pos => shlP T h α χ r f Φ s (position zi, w) zj) (velocity zi)‖

end RieszChaos.ProofsB
