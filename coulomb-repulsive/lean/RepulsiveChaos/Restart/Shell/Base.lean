module
public import RepulsiveChaos.Step.Comparison

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- Shell of the actual near force. The exceptional interface shell at epsilon
is represented separately. All support/envelope facts are proved for this
decomposition, never assumed for the headline. -/
structure RestartShell where
  r : ℝ
  kernel : Pos → Pos
  crossesCore : Bool

def RestartShell.Valid (δ σ : ℝ) (N : ℕ) (C : ℝ) (sh : RestartShell) : Prop :=
  0 < sh.r ∧ sh.r ≤ radiusR δ N ∧ (N:ℝ)^(-5:ℝ) ≤ sh.r ∧
  Continuous sh.kernel ∧ (∀ x, sh.kernel (-x) = -sh.kernel x) ∧
  (∀ x, 4*sh.r < ‖x‖ → sh.kernel x = 0) ∧
  (∀ x, ‖sh.kernel x‖ ≤ C/(max sh.r (coreRadius δ N))^2) ∧
  (sh.crossesCore = true ↔ sh.r = coreRadius δ N) ∧
  (∀ x, ‖x‖ < sh.r/4 → sh.kernel x=0) ∧
  ContDiffOn ℝ 2 sh.kernel {x | ‖x‖ ≠ coreRadius δ N} ∧
  (sh.crossesCore = false → ContDiff ℝ 2 sh.kernel) ∧
  (∀ x, x ≠ 0 → ‖x‖ ≠ coreRadius δ N →
    ∀ n : ℕ, n ≤ 2 →
      ‖iteratedFDeriv ℝ n sh.kernel x‖ ≤ C/(sh.r^n*(max sh.r (coreRadius δ N))^2)) ∧
  (∀ x y, ‖sh.kernel x-sh.kernel y‖ ≤ C*‖x-y‖/(sh.r*(max sh.r (coreRadius δ N))^2))


noncomputable def lagStart (δ : ℝ) (N : ℕ) (late : Bool) : ℝ :=
  if late then radiusR δ N else 0

noncomputable def lagEnd (δ : ℝ) (N : ℕ) (late : Bool) : ℝ :=
  if late then avgTau δ N else radiusR δ N

noncomputable def shellU (δ : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  charge N*r/(max r (coreRadius δ N))^2

noncomputable def shellEll (δ : ℝ) (N : ℕ) (late : Bool) (r : ℝ) : ℝ :=
  r/lagEnd δ N late

noncomputable def shellMass (δ : ℝ) (N : ℕ) (late : Bool) (r : ℝ) : ℝ :=
  (N:ℝ)*lagEnd δ N late*r^2

noncomputable def shellPrimitive (δ : ℝ) (N : ℕ) (late : Bool)
    (sh : RestartShell) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) : ℝ :=
  charge N * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
    (1-u/avgTau δ N)*centredScore f sh.kernel (t+u) (φ (t+u) t z) (φ (t+u) t z')

noncomputable def relRefPos (φ : ℝ → ℝ → Phase → Phase)
    (t u : ℝ) (z z' : Phase) : Pos := (φ (t+u) t z).1-(φ (t+u) t z').1

noncomputable def relRefVel (φ : ℝ → ℝ → Phase → Phase)
    (t u : ℝ) (z z' : Phase) : Pos := (φ (t+u) t z).2-(φ (t+u) t z').2

noncomputable def shellVisit (δ : ℝ) (N : ℕ) (late : Bool)
    (r ball : ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) : ℝ :=
  shellMass δ N late r/N + r⁻¹ * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
    (if ‖relRefPos φ t u z z'‖ ≤ ball*r then
      shellEll δ N late r+min 1 (r+‖relRefVel φ t u z z'‖) else 0)

noncomputable def shellAnnulus (δ : ℝ) (N : ℕ) (late : Bool)
    (sh : RestartShell) (ball : ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
    (z z' : Phase) (w : ℝ) : ℝ :=
  if sh.crossesCore then sh.r⁻¹ *
    ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
      (if |‖relRefPos φ t u z z'‖-sh.r| ≤ ball*sh.r*w ∧
          ‖relRefPos φ t u z z'‖ ≤ ball*sh.r then
        shellEll δ N late sh.r+min 1 (sh.r+‖relRefVel φ t u z z'‖) else 0)
  else 0

noncomputable def shellTaylorCost (δ : ℝ) (N : ℕ) (late : Bool)
    (sh : RestartShell) (ball : ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
    (z z' : Phase) (w : ℝ) : ℝ :=
  shellU δ N sh.r*w*(min w 1*shellVisit δ N late sh.r ball φ t z z' +
    shellAnnulus δ N late sh ball φ t z z' (min w 1))

noncomputable def stepUnscale (N : ℕ) (e : Phase) : Phase :=
  (spacingD N • e.1,e.2)

/-- Genuine scaled derivative in the first mark; at exceptional reference pairs
the default fderiv is not used as a genuine derivative (see shell_taylor). -/
noncomputable def shellGradient (δ : ℝ) (N : ℕ) (late : Bool)
    (sh : RestartShell) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) : Phase →L[ℝ] ℝ :=
  fderiv ℝ (fun e : Phase =>
    shellPrimitive δ N late sh f φ t (z+stepUnscale N e) z') 0


end RepulsiveChaos
