module

public import ChaosF.Setting.Basic
public import RepulsiveChaos.Final.Example.JetDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # ADJ: definitions (verbatim copies with prefix `adj_`) and the statements J1-J6 of the adjoint equation

The definitions `adj_timeTransport` … `adj_ExtraRegularity` are verbatim copies of `ChaosF.timeTransport`, …,
`ChaosF.ExtraRegularity` (`Extras.lean`, `Further.lean`), which cannot be imported here (they contain open statements).
`adj_Data` collects the hypotheses of `weak:clt` on the datum except the reference flow `Φ`, which is an explicit argument.
The statements `adj_J1Stmt` … `adj_J6Stmt` take `Φ : ℝ → ℝ → Phase → Phase` (`RepulsiveChaos.ReferenceFlow T pad f Φ`),
with `Φ u t z` the position at time `u` of the trajectory which is at `z` at time `t`.
The window is `adj_I T pad = Icc (-pad/2) (T + pad/2)`; `adj_WI T pad` is its subtype. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- `[a,b]` with `a = -pad/2`, `b = T + pad/2`: the closed window of the adjoint problem. -/
noncomputable def adj_I (T pad : ℝ) : Set ℝ := Icc (-(pad / 2)) (T + pad / 2)

/-! ## Verbatim copies of the definitions of `Extras.lean` and `Further.lean` -/

/-- Copy of `ChaosF.timeTransport`: `D_0 φ = ∂_t φ + v·∇_x φ` at `(t,z)`. -/
noncomputable def adj_timeTransport (φ : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (t, z) (1, (z.2, 0))

/-- Copy of `ChaosF.velocityGrad`: `∇_v φ_t (x,v)`. -/
noncomputable def adj_velocityGrad (φ : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : Pos :=
  gradient (fun v : Pos => φ t (z.1, v)) z.2

/-- Copy of `ChaosF.velocityHessian`: `D_v² φ_t (x,v)` as a bilinear map. -/
noncomputable def adj_velocityHessian (φ : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) :
    Pos [×2]→L[ℝ] ℝ :=
  iteratedFDeriv ℝ 2 (fun v : Pos => φ t (z.1, v)) z.2

/-- Copy of `ChaosF.WeakTest`: the class of tests with bound `K`. -/
structure adj_WeakTest (T pad K : ℝ) (φ : ℝ → Phase → ℝ) : Prop where
  K_pos : 0 < K
  smooth_phase : ∀ t ∈ paddedWindow T pad, ContDiff ℝ 4 (φ t)
  bounded : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 4 → ‖iteratedFDeriv ℝ j (φ t) z‖ ≤ K
  time_C1 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => φ p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase))
  hessian_time_C1 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => adj_velocityHessian φ p.1 p.2)
    (paddedWindow T pad ×ˢ (univ : Set Phase))
  D0_bound : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, |adj_timeTransport φ t z| ≤ K * (1 + ‖z.2‖)
  D0_hessian_bound : ∀ t ∈ paddedWindow T pad, ∀ z : Phase,
    ‖fderiv ℝ (fun p : ℝ × Phase => adj_velocityHessian φ p.1 p.2) (t, z) (1, (z.2, 0))‖ ≤ K

/-- Copy of `ChaosF.testCurrent`: `J_{φ,t}(x) = ∫ f_t(x,v) ∇_vφ_t(x,v) dv`. -/
noncomputable def adj_testCurrent (f φ : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  ∫ v : Pos, f t (x, v) • adj_velocityGrad φ t (x, v)

/-- Copy of `ChaosF.kernelConvolution`: `(K * J)(x) = ∫ K(x-y)·J(y) dy`. -/
noncomputable def adj_kernelConvolution (J : Pos → Pos) (x : Pos) : ℝ :=
  ∫ y : Pos, inner ℝ (CoulombCutoff.coulombKernel 1 (x - y)) (J y)

/-- Copy of `ChaosF.linearisedGenerator`: `L_f φ = D_0φ + E_t·∇_vφ - K * J_{φ,t}`. -/
noncomputable def adj_linearisedGenerator (f φ : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  adj_timeTransport φ t z + inner ℝ (RepulsiveChaos.E f t z.1) (adj_velocityGrad φ t z) -
    adj_kernelConvolution (adj_testCurrent f φ t) z.1

/-- Copy of `ChaosF.CbFour`: `C_b^4(ℝ⁶)`. -/
def adj_CbFour (ψ : Phase → ℝ) : Prop :=
  ContDiff ℝ 4 ψ ∧ ∃ K : ℝ, ∀ (z : Phase) (j : ℕ), j ≤ 4 → ‖iteratedFDeriv ℝ j ψ z‖ ≤ K

/-- Copy of `ChaosF.ExtraRegularity`. -/
def adj_ExtraRegularity (T pad : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 5 →
    ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖))) ∧
  ∃ C : ℝ, ∀ t ∈ paddedWindow T pad, ∀ (x : Pos) (j : ℕ), j ≤ 4 →
    ‖iteratedFDeriv ℝ j (RepulsiveChaos.E f t) x‖ ≤ C

/-- Copy of `ChaosF.AdjointSolution`: `φ_τ = ψ`, `φ` in the class `WeakTest` on a padded window of width `pad' ≤ pad`, and
`L_f φ = 0` there. -/
def adj_AdjointSolution (T pad : ℝ) (f : ℝ → Phase → ℝ) (τ : ℝ) (ψ : Phase → ℝ) (φ : ℝ → Phase → ℝ) : Prop :=
  φ τ = ψ ∧ ∃ pad' K : ℝ, 0 < pad' ∧ pad' ≤ pad ∧ adj_WeakTest T pad' K φ ∧
    ∀ t ∈ paddedWindow T pad', ∀ z, adj_linearisedGenerator f φ t z = 0

/-! ## The datum -/

/-- The hypotheses of `weak:clt` on the datum `f` (without the reference flow): smoothness on the padded window, positivity,
normalisation, the equation `eq:vp` with `E = K * rho`, and `adj_ExtraRegularity`. -/
structure adj_Data (T pad : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase))
  positive : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, 0 < f t z
  probability : ∀ t ∈ paddedWindow T pad, Integrable (f t) volume ∧ ∫ z, f t z = 1
  equation : ∀ t ∈ paddedWindow T pad, ∀ z : Phase,
    fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (1, (z.2, RepulsiveChaos.E f t z.1)) = 0
  extra : adj_ExtraRegularity T pad f

/-! ## The statements J1-J6

`WI` is the closed window `adj_I T pad`; the jets are `JetH` with weight `unitW` and `β = 0` (bounded, continuous). -/

/-- **J1** (flow regularity): `(u,t,z) ↦ Φ u t z` is a jet of order four on the window. -/
def adj_J1Stmt (T pad : ℝ) (Φ : ℝ → ℝ → Phase → Phase) : Prop :=
  JetH unitW 0 4 Phase (fun (p : ↥(adj_I T pad) × ↥(adj_I T pad)) (z : Phase) => Φ (p.1 : ℝ) (p.2 : ℝ) z)

/-- **J2** (the operator `G_φ u x = K * J_{φ,u}(x)`):
(i) for a `C^4` test `h` with derivatives of order `≤ 4` bounded by `M`, `x ↦ K * J_{h,u}(x)` is `C^4` with derivatives
bounded by `C₀ M`, uniformly in `u ∈ I`; (ii) for `φ` bounded with `JetH` on the window, `G_φ` is a jet on the window;
(iii) order zero: for `h ∈ C^1` with `|h| ≤ M`, `|K * J_{h,u}| ≤ C₀ M`. -/
def adj_J2Stmt (T pad : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    (∀ u ∈ adj_I T pad, ∀ (h : Phase → ℝ) (M : ℝ), ContDiff ℝ 4 h → (∀ j ≤ 4, ∀ z, ‖iteratedFDeriv ℝ j h z‖ ≤ M) →
      ContDiff ℝ 4 (fun x : Pos => adj_kernelConvolution (adj_testCurrent f (fun _ => h) u) x) ∧
      ∀ j ≤ 4, ∀ x : Pos,
        ‖iteratedFDeriv ℝ j (fun x : Pos => adj_kernelConvolution (adj_testCurrent f (fun _ => h) u) x) x‖ ≤ C₀ * M) ∧
    (∀ φ : ℝ → Phase → ℝ, (∃ B : ℝ, ∀ u ∈ adj_I T pad, ∀ z : Phase, |φ u z| ≤ B) →
      JetH unitW 0 4 ℝ (fun (u : ↥(adj_I T pad)) (z : Phase) => φ (u : ℝ) z) →
      JetH unitW 0 4 ℝ (fun (u : ↥(adj_I T pad)) (x : Pos) => adj_kernelConvolution (adj_testCurrent f φ (u : ℝ)) x)) ∧
    (∀ u ∈ adj_I T pad, ∀ (h : Phase → ℝ) (M : ℝ), ContDiff ℝ 1 h → (∀ z, |h z| ≤ M) →
      ∀ x : Pos, |adj_kernelConvolution (adj_testCurrent f (fun _ => h) u) x| ≤ C₀ * M)

/-- **J3** (time integral along the flow): there is `C₁` (depending on the flow only) such that for every `g` with
`JetH` on the window and derivative bounds `‖D^j g_u‖ ≤ m u` (`m ≥ 0` continuous), the function
`(t,z) ↦ ∫_t^τ g_u(X_{u,t} z) du` is a jet on the window and its `D^j`, `j ≤ 4`, are bounded by `C₁ ∫_t^τ m`. -/
def adj_J3Stmt (T pad : ℝ) (Φ : ℝ → ℝ → Phase → Phase) : Prop :=
  ∃ C₁ : ℝ, ∀ (g : ℝ → Pos → ℝ) (m : ℝ → ℝ), ContinuousOn m (adj_I T pad) → (∀ u ∈ adj_I T pad, 0 ≤ m u) →
    JetH unitW 0 4 ℝ (fun (u : ↥(adj_I T pad)) (x : Pos) => g (u : ℝ) x) →
    (∀ u ∈ adj_I T pad, ∀ j ≤ 4, ∀ x : Pos, ‖iteratedFDeriv ℝ j (g u) x‖ ≤ m u) →
    ∀ τ ∈ adj_I T pad,
      JetH unitW 0 4 ℝ (fun (t : ↥(adj_I T pad)) (z : Phase) => ∫ u in (t : ℝ)..τ, g u (Φ u t z).1) ∧
      ∀ t ∈ adj_I T pad, ∀ z : Phase, ∀ j ≤ 4,
        ‖iteratedFDeriv ℝ j (fun z : Phase => ∫ u in t..τ, g u (Φ u t z).1) z‖ ≤ C₁ * |(∫ u in t..τ, m u)|

/-- The Picard map: `φ_t(z) = ψ(Φ τ t z) - ∫_t^τ G_φ(u)(X_{u,t} z) du` for `t ∈ I`. -/
def adj_PicardEq (T pad : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (τ : ℝ) (ψ : Phase → ℝ)
    (φ : ℝ → Phase → ℝ) : Prop :=
  ∀ t ∈ adj_I T pad, ∀ z : Phase,
    φ t z = ψ (Φ τ t z) - (∫ u in t..τ, adj_kernelConvolution (adj_testCurrent f φ u) (Φ u t z).1)

/-- **J4** (existence of the Picard solution): for `τ ∈ [0,T]` and `ψ ∈ C_b^4`, there is `φ` solving `adj_PicardEq` with
`JetH` on the window (the Picard iterates converge with all derivatives). -/
def adj_J4Stmt (T pad : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) : Prop :=
  ∀ τ ∈ Icc 0 T, ∀ ψ : Phase → ℝ, adj_CbFour ψ →
    ∃ φ : ℝ → Phase → ℝ, adj_PicardEq T pad f Φ τ ψ φ ∧
      (∃ B : ℝ, ∀ t ∈ adj_I T pad, ∀ z : Phase, |φ t z| ≤ B) ∧
      JetH unitW 0 4 ℝ (fun (t : ↥(adj_I T pad)) (z : Phase) => φ (t : ℝ) z)

/-- **J5** (the Picard solution is an adjoint solution): a jet solution of `adj_PicardEq` is an `adj_AdjointSolution`
(differentiation along characteristics, time derivative from `L_f φ = 0`, and the two bounds `D_0`, `D_0 D_v²`). -/
def adj_J5Stmt (T pad : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) : Prop :=
  ∀ τ ∈ Icc 0 T, ∀ ψ : Phase → ℝ, adj_CbFour ψ → ∀ φ : ℝ → Phase → ℝ, adj_PicardEq T pad f Φ τ ψ φ →
    (∃ B : ℝ, ∀ t ∈ adj_I T pad, ∀ z : Phase, |φ t z| ≤ B) →
    JetH unitW 0 4 ℝ (fun (t : ↥(adj_I T pad)) (z : Phase) => φ (t : ℝ) z) →
    adj_AdjointSolution T pad f τ ψ φ

/-- **J6** (uniqueness): two adjoint solutions agree on `[0,T]`. -/
def adj_J6Stmt (T pad : ℝ) (f : ℝ → Phase → ℝ) (_Φ : ℝ → ℝ → Phase → Phase) : Prop :=
  ∀ τ ∈ Icc 0 T, ∀ ψ : Phase → ℝ, adj_CbFour ψ → ∀ φ φ' : ℝ → Phase → ℝ,
    adj_AdjointSolution T pad f τ ψ φ → adj_AdjointSolution T pad f τ ψ φ' → ∀ t ∈ Icc 0 T, φ' t = φ t

end ChaosF.Proofs
