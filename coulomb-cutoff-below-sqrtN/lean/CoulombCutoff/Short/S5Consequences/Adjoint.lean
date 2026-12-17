module

public import CoulombCutoff.Setting.VlasovPoisson
public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Setting.Densities
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import CoulombCutoff.Infra.VP.Characteristics
public import CoulombCutoff.Short.S2Log.Bounds

/-!
# Remark 7: the adjoint linearised equation

Realises the first sentence of the sketch of Remark 7 (rev4 L796-831, R4.5.3; node A.S5.9): for
`t ∈ [0, T]` and a test function `φ`, the adjoint linearised equation
`(∂_s + v·∇_x + E_s·∇_v) b_s(x,v) = -∫ K(y - x)·∇_w b_s(y,w) f_s(y,w) dy dw`, `b_t = φ`,
has a solution with `b_s ∈ C_b²` on `[-1, T+1]`, with bounds depending only on `ω, T, c, M, B`
and the `C²_b` norm of `φ` ("iteration along characteristics and Poisson estimates").

Lean form: `IsAdjointEquation` is the equation (for `s ∈ (-1, T+1)`, `b` jointly `C¹` there),
`IsAdjointSolution` adds `b_t = φ`; `AdjointC2b T Λ b` says `b_s ∈ C²` with
`‖∇^k b_s‖ ≤ Λ` for `k ≤ 2`, `s ∈ [-1, T+1]`; `adjoint_solution_C2b` is existence in this class.
`vGrad b s z = ∇_v b_s(z)` is the test field `ψ_s` of step (2).
Differs from the paper: the equation is on the open window `(-1, T+1)` (so that `fderiv` is the
two-sided derivative); uniqueness of `b` is not claimed (not needed: later statements quantify
over every such `b`); `φ ∈ C²` with `C²_b` norm `≤ Λ` suffices (the paper takes `C_c^∞`); the
derivative of `b` in `(s, z)` is the Fréchet derivative along `(1, (v, E_s(x)))` as in
`IsClassicalVPSolution`.

Proof route (DECOMPOSE, harness/notes/A.S5.9-11.md): the mild (Duhamel) form along the
characteristics `χ` of `eq:vp`, `b_s(z) = φ(χ_{t,s} z) + ∫_s^t A_r(X_{r,s} z) dr` (`adjointMild`),
`A = adjointSource`; Poisson estimates give `‖A_r‖_{C²} ≲ ‖b_r‖_{C²}` (`adjointSource_C2b`), the
characteristics are `C²` with bounds (`characteristic_C2b`), so the mild operator is a Volterra
operator on `C²_b` (`adjointMild_volterra`), Picard iteration gives a fixed point
(`adjointMild_fixedPoint`), and a fixed point solves the equation (`adjointMild_isAdjointSolution`).

Main declarations: `vGrad`, `adjointSource`, `IsAdjointEquation`, `IsAdjointSolution`,
`AdjointC2b`, `adjoint_solution_C2b`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The velocity gradient `∇_v b_s(x, v)` of a time-dependent function (A.S5.9); with
`ψ_s = vGrad b s` it is the family used in Proposition 3 for Remark 7. -/
noncomputable def vGrad (b : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) : Pos :=
  gradient (fun w : Pos => b s (z.1, w)) z.2

/-- The source `∫ K(y - x)·∇_w b_s(y,w) f_s(y,w) dy dw` of the adjoint equation (A.S5.9). -/
noncomputable def adjointSource (ω : ℝ) (f b : ℝ → Phase → ℝ) (s : ℝ) (x : Pos) : ℝ :=
  ∫ z', inner ℝ (coulombKernel ω (z'.1 - x)) (vGrad b s z') * f s z'

/-- The adjoint linearised equation of Remark 7 on the window `(-1, T+1)` (A.S5.9):
`(∂_s + v·∇_x + E_s·∇_v) b = -∫ K(y - x)·∇_w b f_s dy dw`, `b` jointly `C¹` there. -/
structure IsAdjointEquation (ω : ℝ) (f : ℝ → Phase → ℝ) (T : ℝ) (b : ℝ → Phase → ℝ) :
    Prop where
  /-- Joint `C¹` regularity on the window. -/
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => b p.1 p.2)
    (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ)
  /-- The equation. -/
  equation : ∀ s ∈ Set.Ioo (-1 : ℝ) (T + 1), ∀ x v : Pos,
    fderiv ℝ (fun p : ℝ × Phase => b p.1 p.2) (s, (x, v)) (1, (v, selfField ω f s x)) =
      -adjointSource ω f b s x

/-- A solution of the adjoint equation with `b_t = φ` (A.S5.9). -/
structure IsAdjointSolution (ω : ℝ) (f : ℝ → Phase → ℝ) (T t : ℝ) (φ : Phase → ℝ)
    (b : ℝ → Phase → ℝ) : Prop extends IsAdjointEquation ω f T b where
  /-- Terminal condition. -/
  terminal : b t = φ

/-- `b_s ∈ C_b²` on `[-1, T+1]` with `‖∇^k b_s‖ ≤ Λ` for `k ≤ 2` (A.S5.9). -/
structure AdjointC2b (T Λ : ℝ) (b : ℝ → Phase → ℝ) : Prop where
  /-- `C²` in the phase variable. -/
  contDiff : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ContDiff ℝ 2 (b s)
  /-- Bounds on the derivatives of order `0, 1, 2`. -/
  bound : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ k : ℕ, k ≤ 2 → ∀ z,
    ‖iteratedFDeriv ℝ k (b s) z‖ ≤ Λ

/-- `g ∈ C²` with `‖∇^k g‖ ≤ Λ` for `k ≤ 2` (the `C²_b` ball of radius `Λ`; A.S5.9 helper). -/
def IsC2Bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Λ : ℝ) (g : E → ℝ) :
    Prop :=
  ContDiff ℝ 2 g ∧ ∀ k : ℕ, k ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ k g z‖ ≤ Λ

/-- The mild (Duhamel) operator of the adjoint equation along the characteristics `χ` of
`eq:vp` (`χ r s z` is the point at time `r` of the characteristic through `z` at time `s`):
`(𝓜 b)_s(z) = φ(χ_{t,s} z) + ∫_s^t A_r(X_{r,s} z) dr`, `A = adjointSource` (A.S5.9 helper). -/
noncomputable def adjointMild (ω : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ → Phase → Phase) (t : ℝ)
    (φ : Phase → ℝ) (b : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) : ℝ :=
  φ (χ t s z) + ∫ r in s..t, adjointSource ω f b r (χ r s z).1

/-- A.S5.9 piece (Poisson estimates, rev4 L806-808): if `b_r ∈ C²_b` with radius `Λ`, then the
source `A_r = adjointSource ω f b r` is `C²_b` with radius `C_A Λ`, `C_A` depending only on
`ω, T, c, M, B`. Route: Fubini, `A_r = -∑_k (K ∗ j_k)_k` with the current
`j(y) = ∫ ∇_w b_r(y,w) f_r(y,w) dw`; `∇j = ∫ (∂_w b ∇_y f - ∇_y b ∂_w f) dw` after one
integration by parts in `w`, hence `j ∈ C^{1,1}`, and `norm_kernelConv_le`,
`fderiv_kernelConv_apply`, `norm_iteratedFDeriv_two_kernelConv_le` apply. -/
theorem adjointSource_C2b :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ CA : ℝ, 0 ≤ CA ∧
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ (b : ℝ → Phase → ℝ) (Λ : ℝ), IsC2Bounded Λ (b r) →
          IsC2Bounded (CA * Λ) (adjointSource ω f b r) := by
  sorry

/-- A.S5.9 piece (linearity of the source): for `b_r, b'_r ∈ C²_b`,
`A[b - b']_r = A[b]_r - A[b']_r` (both integrands integrable: `|K(y - x)| ρ_r(y)` integrable). -/
theorem adjointSource_sub {ω T c M B : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T) (hc : 0 < c)
    {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) (T + 1))
    {b b' : ℝ → Phase → ℝ} {Λ : ℝ} (hb : IsC2Bounded Λ (b r)) (hb' : IsC2Bounded Λ (b' r)) :
    adjointSource ω f (b - b') r = adjointSource ω f b r - adjointSource ω f b' r := by
  sorry

/-- A.S5.9 piece (time continuity of the source): if `∇_v b` is jointly continuous and `b_r` is
`C²_b` uniformly on `[-1, T+1]`, then `(r, x) ↦ A_r(x)` is continuous there (dominated
convergence, dominating function `Λ |K(y - x)| sup_r f_r`). -/
theorem adjointSource_continuousOn {ω T c M B : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    (hc : 0 < c) {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {b : ℝ → Phase → ℝ} {Λ : ℝ}
    (hb : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), IsC2Bounded Λ (b r))
    (hcont : ContinuousOn (fun p : ℝ × Phase => vGrad b p.1 p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × Pos => adjointSource ω f b p.1 p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) := by
  sorry

/-- A.S5.9 piece (characteristics in `C²`, rev4 L290-292): on `[-1, T+1]²` the maps `χ_{r,s}`
are `C²` with `‖Dχ_{r,s}‖, ‖D²χ_{r,s}‖ ≤ C_χ`, `C_χ` depending only on `ω, T, c, M, B` (first
and second variation equations, `‖∇E‖, ‖∇²E‖ ≤ C` from `vp_bounds_holds`, Grönwall). -/
theorem characteristic_C2b :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ Cχ : ℝ, 1 ≤ Cχ ∧
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ χ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f χ →
        ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1),
          ContDiff ℝ 2 (χ r s) ∧
          ∀ z, ‖fderiv ℝ (χ r s) z‖ ≤ Cχ ∧ ‖iteratedFDeriv ℝ 2 (χ r s) z‖ ≤ Cχ := by
  sorry

/-- A.S5.9 piece (Volterra estimate for the mild operator): `φ ∘ χ_{t,s}` is `C²_b` with radius
`C_V Λ`, and if `b_r - b'_r` is `C²_b` with radius `Δ r` (`Δ` continuous) for `r ∈ [-1, T+1]`,
then `(𝓜 b)_s - (𝓜 b')_s` is `C²_b` with radius `C_V |∫_s^t Δ|`
(chain rule with `characteristic_C2b`, `adjointSource_C2b`, `adjointSource_sub`, and
differentiation under `∫ dr` on a compact interval). -/
theorem adjointMild_volterra :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ CV : ℝ, 0 ≤ CV ∧
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ χ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f χ →
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (φ : Phase → ℝ) (Λ : ℝ), IsC2Bounded Λ φ →
        ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1),
          IsC2Bounded (CV * Λ) (fun z => φ (χ t s z)) ∧
          ∀ (b b' : ℝ → Phase → ℝ) (Δ : ℝ → ℝ), Continuous Δ →
            (∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), IsC2Bounded (Δ r) (b r - b' r)) →
            (∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∃ Λ' : ℝ, IsC2Bounded Λ' (b r) ∧
              IsC2Bounded Λ' (b' r)) →
            IsC2Bounded (CV * |∫ r in s..t, Δ r|)
              (fun z => adjointMild ω f χ t φ b s z - adjointMild ω f χ t φ b' s z) := by
  sorry

/-- A.S5.9 piece (Picard iteration, "iteration along characteristics", rev4 L805): the mild
equation `b = 𝓜 b` has a solution on `[-1, T+1]` with `b_s ∈ C²_b` of radius `C`
(`C = C_V Λ e^{C_V (T+2)}`, depending only on `ω, T, c, M, B, Λ`) and `∇_v b` jointly
continuous, as is `∇_z b`. From `adjointMild_volterra`: the iterates satisfy
`‖b^{n+1}_s - b^n_s‖_{C²} ≤ C_V Λ (C_V |s - t|)^n / n!`, so they converge in `C²` uniformly in `s`
(`hasFDerivAt_of_tendstoUniformly` for the limit derivatives), and the mild equation passes to
the limit by linearity and `adjointSource_C2b`. -/
theorem adjointMild_fixedPoint :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Λ : ℝ, ∃ C : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ χ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f χ →
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ φ : Phase → ℝ, IsC2Bounded Λ φ →
        ∃ b : ℝ → Phase → ℝ, AdjointC2b T C b ∧
          ContinuousOn (fun p : ℝ × Phase => vGrad b p.1 p.2)
            (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) ∧
          ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (b p.1) p.2)
            (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) ∧
          ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, b s z = adjointMild ω f χ t φ b s z := by
  sorry

/-- A.S5.9 piece (mild ⇒ classical): a `C²_b` fixed point of `𝓜` with `∇_v b` jointly continuous
solves the adjoint equation on `(-1, T+1)` with `b_t = φ`. Along a characteristic,
`b_u(χ_{u,s} z) = φ(χ_{t,s} z) + ∫_u^t A_r(X_{r,s} z) dr` (flow property
`IsVlasovCharacteristic.comp`), whose `u`-derivative at `u = s` is `-A_s(x)`; joint `C¹` of
`(s, z) ↦ b_s(z)` follows from the mild formula (`adjointSource_continuousOn`, joint `C¹` of
`χ`), and the derivative along `(1, (v, E_s(x)))` is the derivative along the characteristic. -/
theorem adjointMild_isAdjointSolution {ω T c M B : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    (hc : 0 < c) {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {χ : ℝ → ℝ → Phase → Phase}
    (hχ : IsVlasovCharacteristic ω f χ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {φ : Phase → ℝ}
    {Λ C : ℝ} (hφ : IsC2Bounded Λ φ) {b : ℝ → Phase → ℝ} (hbC : AdjointC2b T C b)
    (hcont : ContinuousOn (fun p : ℝ × Phase => vGrad b p.1 p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ))
    (hcont' : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (b p.1) p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ))
    (hfix : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, b s z = adjointMild ω f χ t φ b s z) :
    IsAdjointSolution ω f T t φ b := by
  sorry

/-- **Remark 7, step (1)** (rev4 L805-808; A.S5.9): for `t ∈ [0, T]` and `φ ∈ C²` with
`‖∇^k φ‖ ≤ Λ` (`k ≤ 2`) the adjoint equation has a solution `b` with `b_s ∈ C_b²` on `[-1, T+1]`,
bound `C` depending only on `ω, T, c, M, B, Λ`. -/
theorem adjoint_solution_C2b :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Λ : ℝ, ∃ C : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ φ : Phase → ℝ, ContDiff ℝ 2 φ →
          (∀ k : ℕ, k ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ k φ z‖ ≤ Λ) →
          ∃ b : ℝ → Phase → ℝ, IsAdjointSolution ω f T t φ b ∧ AdjointC2b T C b := by
  intro ω hω T hT c hc M B Λ
  obtain ⟨C, hC⟩ := adjointMild_fixedPoint ω hω T hT c hc M B Λ
  refine ⟨C, fun fin hfin f hf h0 t ht φ hφ hφb => ?_⟩
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨χ, hχ⟩ := exists_vlasovCharacteristic hω' hf
  obtain ⟨b, hbC, hcont, hcont', hfix⟩ := hC fin hfin f hf h0 χ hχ t ht φ ⟨hφ, hφb⟩
  exact ⟨b, adjointMild_isAdjointSolution hω hT hc hfin hf h0 hχ ht ⟨hφ, hφb⟩ hbC hcont hcont'
    hfix,
    hbC⟩

end CoulombCutoff
