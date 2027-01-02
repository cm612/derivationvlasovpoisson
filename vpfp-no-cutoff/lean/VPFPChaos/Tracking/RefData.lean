module

public import VPFPChaos.Tracking.Statements
public import VPFPChaos.Tracking.Interface.S2
public import VPFPChaos.Tracking.S2.RefFlow
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import VPFPChaos.Infra.Dynkin.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# P3 common interface: `RefData` and the repaired `Backward` predicate

This file is the common P3 repair of the tracking interfaces (chief answer of
2027-01-01, P3).  It introduces

* `trkP3_RefData`, the regular data of H2, H3, H4, F2, F3 and of the non-terminal
  parts of V, R, X: the fields of frozen `IsData` without `field_eq`, with `E` smooth
  in `(t,x)` and with the defect bound `‖K * ρ_t - E_t‖ ≤ C₀' N^{-1/3}`;
* `trkP3_Backward`, the repaired backward-test predicate: joint `C²` regularity on
  `[0,t] × Phase`, the backward equation on `Ioo 0 t`, `G = ∇_v u`, and uniform
  bounds for `u` and `∇_v u` on `[0,t] × Phase`;
* the two P3 obligations as propositions: `trkP3_IsDataApprox` (every `IsData` datum
  is approximated by `RefData`, with time mollification) and
  `trkP3_Backward_of_RefData` (for `RefData`, `P_{s,t} J_a` satisfies `Backward`).

There are no proofs of the two obligations in this file; it only fixes the names and
statements used by the block interfaces.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.S2
open scoped NNReal ENNReal

/-- The spatial law `ρ_t` of the reference position at time `t`. -/
noncomputable def trkP3_rho (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ) : Measure Pos :=
  (oneLaw fIn W).map fun p => (γ p t).1

/-- `K * ρ`, the Coulomb convolution of a finite measure `ρ` on `Pos`. -/
noncomputable def trkP3_conv (ρ : Measure Pos) (x : Pos) : Pos :=
  ∫ y, kC (x - y) ∂ρ

/-- A smooth radial probability density supported in `B_{1/2}`. -/
structure trkP3_Mollifier (φ : Pos → ℝ) : Prop where
  /-- Nonnegativity. -/
  nonneg : ∀ x, 0 ≤ φ x
  /-- Radial symmetry. -/
  radial : ∃ f : ℝ → ℝ, ∀ x, φ x = f ‖x‖
  /-- Smoothness. -/
  contDiff : ContDiff ℝ (⊤ : ℕ∞) φ
  /-- Support in the ball of radius `1/2`. -/
  support : ∀ x, φ x ≠ 0 → ‖x‖ ≤ 1 / 2
  /-- Unit mass. -/
  integral : ∫ x, φ x = 1

/-- `φ_a = a^{-3} φ(·/a)`. -/
noncomputable def trkP3_phiA (φ : Pos → ℝ) (a : ℝ) (x : Pos) : ℝ :=
  (a ^ 3)⁻¹ * φ (a⁻¹ • x)

/-- `K * ψ` for a scalar density `ψ`. -/
noncomputable def trkP3_kernelConv (ψ : Pos → ℝ) (x : Pos) : Pos :=
  ∫ y, (ψ y) • kC (x - y)

/-- `L = log(e+N)`. -/
noncomputable def trkP3_L (N : ℕ) : ℝ := Real.log (Real.exp 1 + (N : ℝ))

/-- `a = (L^2/N)^{1/3}`. -/
noncomputable def trkP3_a (N : ℕ) : ℝ := ((trkP3_L N) ^ 2 / (N : ℝ)) ^ (1 / 3 : ℝ)

/-- One component of `(K * φ_a)(y - x)`, the function `J_a` of the backward test. -/
noncomputable def trkP3_Ja (φ : Pos → ℝ) (a : ℝ) (y x : Pos) (jc : Fin 3) : ℝ :=
  (trkP3_kernelConv (trkP3_phiA φ a) (y - x)) jc

/-- P3 regular data.  The fields of frozen `IsData` without `field_eq`, with `E` smooth
in `(t,x)` and with the defect bound `‖K * ρ_t - E_t‖ ≤ C₀' N^{-1/3}` on `[0,T]`. -/
structure trkP3_RefData (T C₀ m κ ν C₀' : ℝ) (N : ℕ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) : Prop where
  /-- `W` is a Wiener measure. -/
  wiener : IsWienerMeasure W
  /-- The initial density is measurable. -/
  measurable : Measurable fIn
  /-- The initial density is nonnegative. -/
  nonneg : ∀ z, 0 ≤ fIn z
  /-- The initial density has total mass one. -/
  mass : ∫⁻ z, ENNReal.ofReal (fIn z) = 1
  /-- The initial density has the frozen Gaussian decay bound. -/
  bound : ∀ z, fIn z ≤ C₀ * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2))
  /-- `γ` solves the reference equation for the smooth field `E` almost surely. -/
  solves : ∀ᵐ p ∂(oneLaw fIn W), IsRef ν E T p.1 p.2 (γ p)
  /-- Measurability of the reference position at each time. -/
  aemeasurable : ∀ t ∈ Icc 0 T, AEMeasurable (fun p => γ p t) (oneLaw fIn W)
  /-- The field `E` is smooth in `(t,x)`. -/
  E_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2)
  /-- Every joint derivative of `E` is bounded on `[0,T] × Pos`, qualitatively. -/
  E_deriv_bounded : ∀ j : ℕ, ∃ M : ℝ,
    ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M
  /-- The field is bounded by `C₀` on `[0,T]`. -/
  field_le : ∀ t ∈ Icc 0 T, ∀ x, ‖E t x‖ ≤ C₀
  /-- The field is `C₀`-Lipschitz in `x` on `[0,T]`. -/
  field_lip : ∀ t ∈ Icc 0 T, ∀ x y, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖
  /-- The defect bound `‖K * ρ_t - E_t‖ ≤ C₀' N^{-1/3}` on `[0,T]`. -/
  defect : ∀ t ∈ Icc 0 T, ∀ x,
    ‖trkP3_conv (trkP3_rho fIn W γ t) x - E t x‖ ≤ C₀' * (N : ℝ) ^ (-(1 / 3 : ℝ))
  /-- Uniform `1/4`-Hölder modulus of `E` in time on `[0,T]`. -/
  time_holder : ∃ Cfin : ℝ, 0 ≤ Cfin ∧
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖E s x - E t x‖ ≤ Cfin * |s - t| ^ (1 / 4 : ℝ)

/-- The repaired backward-test predicate: joint `C²` on `[0,t] × Phase`, the backward
equation on `Ioo 0 t`, `G = ∇_v u`, and uniform bounds for `u` and `∇_v u` on
`[0,t] × Phase`. -/
structure trkP3_Backward (ν t : ℝ) (E : ℝ → Pos → Pos) (u : ℝ → Phase → ℝ)
    (Gfun : ℝ → Phase → Pos) : Prop where
  /-- Joint `C²` regularity on the slab `[0,t] × Phase`. -/
  contDiffOn : ContDiffOn ℝ 2 (fun p : ℝ × Phase => u p.1 p.2) (Icc 0 t ×ˢ univ)
  /-- The backward equation on `Ioo 0 t`. -/
  pde : ∀ s ∈ Ioo (0 : ℝ) t, ∀ z : Phase,
    fderiv ℝ (fun r : ℝ => u r z) s 1
      + inner ℝ z.2 (gradient (fun x => u s (x, z.2)) z.1)
      + inner ℝ (E s z.1) (gradient (fun v => u s (z.1, v)) z.2)
      + ν * Laplacian.laplacian (fun v => u s (z.1, v)) z.2 = 0
  /-- `G` is the velocity gradient of `u`. -/
  grad_eq : ∀ s z, Gfun s z = gradient (fun v => u s (z.1, v)) z.2
  /-- Uniform bound of `u` on `[0,t] × Phase`. -/
  u_bounded : ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase, |u s z| ≤ M
  /-- Uniform bound of `G = ∇_v u` on `[0,t] × Phase`. -/
  grad_bounded : ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase, ‖Gfun s z‖ ≤ M
  /-- Qualitative regularity in phase (repair P9): `u s` is `C³` with derivatives of orders
  `1, 2, 3` bounded on `[0,t] × Phase` by one constant. -/
  phase_reg : ∃ K : ℝ, ∀ s ∈ Icc (0 : ℝ) t, ContDiff ℝ 3 (u s) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ z : Phase, ‖iteratedFDeriv ℝ j (u s) z‖ ≤ K

/-- Every time slice is `C³` on phase space (part of `phase_reg`). -/
theorem trkP3_Backward.contDiff_z {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (h : trkP3_Backward ν t E u Gfun) :
    ∀ s ∈ Icc (0 : ℝ) t, ContDiff ℝ 3 (u s) := by
  obtain ⟨_, hK⟩ := h.phase_reg
  exact fun s hs => (hK s hs).1

/-- `RefData` fields give a jointly measurable field. -/
lemma trkP3_RefData_field_measurable {T C₀ m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (h : trkP3_RefData T C₀ m κ ν C₀' N fIn W E γ) :
    Measurable (fun p : ℝ × Pos => E p.1 p.2) :=
  h.E_smooth.continuous.measurable

/-- `RefData` fields are smooth in `x` at every time. -/
lemma trkP3_RefData_field_contDiff_x {T C₀ m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (h : trkP3_RefData T C₀ m κ ν C₀' N fIn W E γ) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => E t x) := by
  have hline : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => (t, x)) :=
    contDiff_const.prodMk contDiff_id
  exact h.E_smooth.comp hline

/-- `RefData` fields are jointly continuous. -/
lemma trkP3_RefData_field_continuous {T C₀ m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (h : trkP3_RefData T C₀ m κ ν C₀' N fIn W E γ) :
    Continuous (fun p : ℝ × Pos => E p.1 p.2) :=
  h.E_smooth.continuous

/-- `RefData` fields are continuous in `x` at every time. -/
lemma trkP3_RefData_field_continuous_x {T C₀ m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (h : trkP3_RefData T C₀ m κ ν C₀' N fIn W E γ) (t : ℝ) :
    Continuous (fun x : Pos => E t x) :=
  (trkP3_RefData_field_contDiff_x h t).continuous

/-- A `trkP3_RefData` datum satisfies the smooth-data predicate of block S3. -/
lemma trkP3_RefData_s3 {T C₀ m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (h : trkP3_RefData T C₀ m κ ν C₀' N fIn W E γ) :
    (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => E t x)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) ∧
      (∀ᵐ p ∂(oneLaw fIn W), IsRef ν E T p.1 p.2 (γ p)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, AEMeasurable (fun p => γ p t) (oneLaw fIn W)) :=
  ⟨fun t _ => trkP3_RefData_field_contDiff_x h t, h.field_le, h.field_lip, h.solves,
    h.aemeasurable⟩

/-- **P3 obligation (i).** Every `IsData` datum is approximated by `RefData`: for every
`N ≥ 2`, every `C₀' > 0` and every tolerance `η > 0` there are a smooth field `E'`
(hence smooth in `(t,x)`) and an associated reference process `γ'` whose law solves the
reference equation for `E'`, with defect at most `C₀' N^{-1/3}`, with `E'` uniformly
`η`-close to `E` on `[0,T]`, and with the reference positions `η`-close in `L¹`.
The constant `C` depends only on `T, C₀, m, κ`. -/
def trkP3_IsDataApprox : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (C₀' η : ℝ), 0 < C₀' → 0 < η →
        ∀ (ν : ℝ), 0 ≤ ν → ν ≤ 1 →
          ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
            (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
            IsData T C₀ m κ ν fIn W E γ →
            ∃ (E' : ℝ → Pos → Pos) (γ' : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
              trkP3_RefData T C₀ m κ ν C₀' N fIn W E' γ' ∧
                (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E' t x - E t x‖ ≤ η) ∧
                (∀ t ∈ Icc (0 : ℝ) T,
                  ∫⁻ p : Phase × C(ℝ≥0, Pos),
                      ENNReal.ofReal ‖(γ' p t).1 - (γ p t).1‖ ∂(oneLaw fIn W)
                    ≤ ENNReal.ofReal (C * η))

/-- **P3 obligation (ii).** For `RefData`, the canonical S2 reference flow `Φ` of the
smooth field `E`, and the backward test
`u(s,z) = ∫ J_a(y, (Φ w s t z)_t) dW` with `Φ w s t z` the endpoint `trkS2_flowMap`,
the pair `(u, ∇_v u)` satisfies the repaired `Backward` predicate on `[0,t] × Phase`. -/
def trkP3_Backward_of_RefData : Prop :=
  ∀ (T C₀ m κ ν C₀' : ℝ) (N : ℕ) (hT : 0 < T),
    3 < m → 0 < κ → 2 ≤ N →
      ∀ (φ : Pos → ℝ), trkP3_Mollifier φ →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          trkP3_RefData T C₀ m κ ν C₀' N fIn W E γ →
          ∀ (hField : trkS2_FieldData T C₀ E) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1),
          ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T → ∀ (y : Pos) (jc : Fin 3),
            trkP3_Backward ν t E
              (fun s z => ∫ w : C(ℝ≥0, Pos),
                trkP3_Ja φ (trkP3_a N) y
                  (trkS2_flowMap hField hT.le hν0 w s t z).1 jc ∂W)
              (fun s z => gradient (fun v : Pos => ∫ w : C(ℝ≥0, Pos),
                trkP3_Ja φ (trkP3_a N) y
                  (trkS2_flowMap hField hT.le hν0 w s t (z.1, v)).1 jc ∂W) z.2)

end VPFPChaos.Tracking.Interface
