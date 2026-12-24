module

public import VPFPChaos.Limit.EquationPart
public import VPFPChaos.Limit.Field
public import VPFPChaos.Forward.Part
public import VPFPChaos.Endgame.EntropyRange

/-! # Remark 3 of `VPFP-rev1.tex` (L295-323): identification with a prescribed smooth solution

Statements only (`sorry` proofs); the plan, the repair of the sketch and the library theorems used are in
`harness/blueprint/REMARK3.md`. Everything is stated for both geometries (torus: periodic functions, integrals over
`G.domain = cell × ℝ³`).

* `IsSmoothProbSolution`: the prescribed solution `h` of the Remark ("smooth probability solution as in [FW, Thm 1.3],
  with local `L¹` initial trace"), with the field `E[h] = K * ρ_h` (`fieldOf`), the equation holding for a.e. `z`.
* `remark3`: the conclusion of the Remark: `h ≤ ‖f_in‖_∞` (i.e. `h = u`), bounded tenth moment, bounded `E[h]`, and `h = f`.
* `remark3_forward`: the convergence assertion recovered in the intro (L172-176), in total variation.
* `ForwardRangePart`: the forward equation in the range `k = o(N^{1/3})`.
-/

@[expose] public section

namespace VPFPChaos.Remark3

open CoulombCutoff MeasureTheory Set Filter Topology Asymptotics
open VPFPChaos
open scoped NNReal ENNReal

/-! ## Definitions -/

/-- The measure with density `h t` on the domain `Ω` (the cell × `ℝ³` on the torus). -/
noncomputable def hDens (G : Geometry) (h : ℝ → Phase → ℝ) (t : ℝ) : Measure Phase :=
  (volume.restrict G.domain).withDensity (fun z => ENNReal.ofReal (h t z))

/-- The curve of measures of `h` with the initial datum at `t = 0`. -/
noncomputable def hFam (I : Interaction) (fIn : Phase → ℝ) (h : ℝ → Phase → ℝ) (t : ℝ) : Measure Phase :=
  if t ≤ 0 then initialMeasure fIn else hDens I.geom h t

/-- The field `E[h]` as a field on all times: `K * ρ_h` for `0 < t < T`, `0` otherwise. -/
noncomputable def Efield (I : Interaction) (T : ℝ≥0) (h : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  if t ∈ Ioo (0 : ℝ) T then fieldOf I h t x else 0

/-- **The prescribed solution of Remark 3** (L295-297: "a prescribed smooth probability solution `h` as in
[FW, Thm 1.3], with local `L¹` initial trace"). `h` is smooth for `0 < t < T`, nonnegative, periodic in `x` on the torus,
of unit mass on `Ω`, solves `∂_t h + v·∇_x h + E[h]·∇_v h = σ Δ_v h` (with `E[h] = K * ρ_h`, defined a.e.; the equation is
asked for a.e. `z` at each time, which is all that `E[h] ∈ L¹_loc` gives), and `h_t → f_in` in `L¹_loc` as `t → 0`. -/
structure IsSmoothProbSolution (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) (h : ℝ → Phase → ℝ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => h p.1 p.2) (Ioo (0 : ℝ) T ×ˢ (univ : Set Phase))
  nonneg : ∀ t ∈ Ioo (0 : ℝ) T, ∀ z, 0 ≤ h t z
  periodic : ∀ t ∈ Ioo (0 : ℝ) T, IsPeriodicPhase I.geom (h t)
  mass : ∀ t ∈ Ioo (0 : ℝ) T, ∫⁻ z in I.geom.domain, ENNReal.ofReal (h t z) = 1
  equation : ∀ t ∈ Ioo (0 : ℝ) T, ∀ᵐ z : Phase,
    deriv (fun s => h s z) t + inner ℝ z.2 (gradient (fun x => h t (x, z.2)) z.1)
      + inner ℝ (fieldOf I h t z.1) (gradient (fun v => h t (z.1, v)) z.2)
      = I.σ * Laplacian.laplacian (fun v => h t (z.1, v)) z.2
  trace : ∀ R : ℝ, Tendsto (fun t => ∫⁻ z in I.geom.domain ∩ {z : Phase | ‖z‖ ≤ R},
      ENNReal.ofReal |h t z - fIn z|) (𝓝[>] 0) (𝓝 0)

/-- The weight `(R^{10} - |v|^{10})_+` of `m_R` (L305-306). -/
noncomputable def phiR (R : ℝ) (z : Phase) : ℝ := max 0 (R ^ 10 - ‖z.2‖ ^ 10)

/-- The truncation `q = u 1_{|v|<R}`, `u = h ∧ Λ` (L299-301). -/
noncomputable def qTr (Λ R : ℝ) (h : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  if ‖z.2‖ < R then min (h t z) Λ else 0

/-- `j(x) = ∫ |v|^9 q dv` (L300). -/
noncomputable def jTr (Λ R : ℝ) (h : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : ℝ :=
  ∫ v : Pos, ‖v‖ ^ 9 * qTr Λ R h t (x, v)

/-- `m_R(t) = R^{10} - ∫ (R^{10} - |v|^{10})_+ u` (L303-306). -/
noncomputable def mR (G : Geometry) (Λ R : ℝ) (h : ℝ → Phase → ℝ) (t : ℝ) : ℝ :=
  R ^ 10 - ∫ z in G.domain, phiR R z * min (h t z) Λ

/-- The right-hand side of the differential inequality for `m_R` at time `τ` (L307-308):
`10 ∫|E[h]| j + 110 σ ∫ |v|^8 q`. -/
noncomputable def mRate (I : Interaction) (Λ R : ℝ) (h : ℝ → Phase → ℝ) (τ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal 10 * (∫⁻ x in I.geom.cell, ‖fieldOf I h τ x‖ₑ * ENNReal.ofReal (jTr Λ R h τ x))
    + ENNReal.ofReal (110 * I.σ) * (∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 8 * qTr Λ R h τ z))

variable {I : Interaction} {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}

/-! ## R3.1 The initial trace in `L¹` (replaces "tightness gives the initial test", L318) -/

/-- Local `L¹` convergence plus equal unit masses give global `L¹` convergence at `t → 0`. -/
theorem trace_L1 {α Mα Λ : ℝ} (hfI : IsInitialDensity I.geom α Mα Λ fIn)
    (hS : IsSmoothProbSolution I T fIn h) (hT : 0 < T) :
    Tendsto (fun t => ∫⁻ z in I.geom.domain, ENNReal.ofReal |h t z - fIn z|) (𝓝[>] 0) (𝓝 0) := by
  sorry

/-! ## R3.2-R3.6 The field `E[h] = K * ρ_h` (L296-297, L309-312) -/

/-- `E[h]` is locally integrable at each time and jointly measurable ("the field is locally integrable in space",
L296). -/
theorem field_basic (hS : IsSmoothProbSolution I T fIn h) :
    (∀ t ∈ Ioo (0 : ℝ) T, LocallyIntegrable (fieldOf I h t) volume) ∧
      Measurable (fun p : ℝ × Pos => Efield I T h p.1 p.2) := by
  sorry

/-- Tonelli: `∫ |K * ρ| j ≤ ∫ ρ(y) (|K| * j)(y) dy` for `ρ ≥ 0`. -/
theorem field_tonelli (I : Interaction) (ρ : Pos → ℝ) (hρ : Measurable ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (j : Pos → ℝ≥0∞) (hj : Measurable j) :
    ∫⁻ x in I.geom.cell, ‖kconv I ρ x‖ₑ * j x ≤
      ∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * ∫⁻ x in I.geom.cell, ‖I.K (x - y)‖ₑ * j x := by
  sorry

/-- `|K| * j ≲ r ‖j‖_∞ + r^{-2} ‖j‖_1` (split at `r`; L311, with `r = R^{-2}`). -/
theorem kernel_test_bound (I : Interaction) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
    ∀ j : Pos → ℝ≥0∞, Measurable j → ∀ J : ℝ, 0 ≤ J → (∀ x, j x ≤ ENNReal.ofReal J) → ∀ y : Pos,
      ∫⁻ x in I.geom.cell, ‖I.K (x - y)‖ₑ * j x ≤
        ENNReal.ofReal (C * r * J) + ENNReal.ofReal (C * (r⁻¹) ^ 2) * ∫⁻ x in I.geom.cell, j x := by
  sorry

/-- `‖ρ_q‖_{13/3}^{13/3} ≲ Λ^{10/3} ∫ |v|^{10} q` (L309: `‖ρ_q‖_{13/3} ≲ m_R^{3/13}`). -/
theorem rho_L13_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : ℝ) (G : Geometry), 0 < Λ → ∀ q : Phase → ℝ, Measurable q →
    (∀ z, 0 ≤ q z) → (∀ z, q z ≤ Λ) →
      ∫⁻ x in G.cell, ENNReal.ofReal (rhoOf q x) ^ (13 / 3 : ℝ) ≤
        ENNReal.ofReal (C * Λ ^ (10 / 3 : ℝ)) * ∫⁻ z in G.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * q z) := by
  sorry

/-- `‖E[q]‖_∞ ≲ 1 + Λ^{10/13} J^{3/13}` for `q ≤ Λ`, mass `≤ 1`, tenth moment `≤ J` (L309-310); absolutely
convergent at every `x`. Hölder with `K ∈ L^{13/10}_loc`. -/
theorem field_sup_bound (I : Interaction) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ : ℝ, 0 < Λ → ∀ q : Phase → ℝ, Measurable q →
    (∀ z, 0 ≤ q z) → (∀ z, q z ≤ Λ) → ∫⁻ z in I.geom.domain, ENNReal.ofReal (q z) ≤ 1 →
    ∀ J : ℝ, 0 ≤ J → ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * q z) ≤ ENNReal.ofReal J →
    ∀ x : Pos, Integrable (fun y => rhoOf q y • I.K (x - y)) (volume.restrict I.geom.cell) ∧
      ‖kconv I (rhoOf q) x‖ ≤ C * (1 + Λ ^ (10 / 13 : ℝ) * J ^ (3 / 13 : ℝ)) := by
  sorry

/-! ## R3.7 The supersolution property of `u = h ∧ Λ` (L297-298: "by smooth concave approximation") -/

/-- Pointwise chain rule: for `Θ` smooth, `(∂_t + v·∇_x + E·∇_v - σΔ_v) Θ(h) = -σ Θ''(h) |∇_v h|²`. -/
theorem concave_chain (hS : IsSmoothProbSolution I T fIn h) (Θ : ℝ → ℝ) (hΘ : ContDiff ℝ (⊤ : ℕ∞) Θ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (z : Phase)
    (hz : deriv (fun s => h s z) t + inner ℝ z.2 (gradient (fun x => h t (x, z.2)) z.1)
      + inner ℝ (fieldOf I h t z.1) (gradient (fun v => h t (z.1, v)) z.2)
      = I.σ * Laplacian.laplacian (fun v => h t (z.1, v)) z.2) :
    deriv (fun s => Θ (h s z)) t + inner ℝ z.2 (gradient (fun x => Θ (h t (x, z.2))) z.1)
      + inner ℝ (fieldOf I h t z.1) (gradient (fun v => Θ (h t (z.1, v))) z.2)
      - I.σ * Laplacian.laplacian (fun v => Θ (h t (z.1, v))) z.2
      = - I.σ * iteratedDeriv 2 Θ (h t z) * ‖gradient (fun v => h t (z.1, v)) z.2‖ ^ 2 := by
  sorry

/-- Integration by parts in `x`: `∫ v·∇_x(ΨW) = 0` (compact support, or periodicity on the torus). -/
theorem ibp_x (G : Geometry) (Ψ W : Phase → ℝ) (hΨ : IsPhaseTest G Ψ)
    (hW : ContDiff ℝ (⊤ : ℕ∞) W) (hWp : IsPeriodicPhase G W) :
    ∫ z in G.domain, inner ℝ z.2 (gradient (fun x => Ψ (x, z.2) * W (x, z.2)) z.1) = 0 := by
  sorry

/-- Integration by parts in `v` (first order, constant vector `e`; compact support in `v`). -/
theorem ibp_v_grad (e : Pos) (Ψ' W' : Pos → ℝ) (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ')
    (hΨc : HasCompactSupport Ψ') (hW : ContDiff ℝ (⊤ : ℕ∞) W') :
    ∫ v : Pos, inner ℝ e (gradient (fun v => Ψ' v * W' v) v) = 0 := by
  sorry

/-- Green's identity in `v` (compact support): `∫ Ψ ΔW = ∫ W ΔΨ`. -/
theorem ibp_v_lap (Ψ' W' : Pos → ℝ) (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ')
    (hΨc : HasCompactSupport Ψ') (hW : ContDiff ℝ (⊤ : ℕ∞) W') :
    ∫ v : Pos, Ψ' v * Laplacian.laplacian W' v = ∫ v : Pos, W' v * Laplacian.laplacian Ψ' v := by
  sorry

/-- The adjoint identity `∫ Ψ (-v·∇_x W - E·∇_v W + σ Δ_v W) = ∫ W pdeOp E Ψ`, for a locally integrable field `E`. -/
theorem ibp_pdeOp (I : Interaction) (E : Pos → Pos) (hE : LocallyIntegrable E volume)
    (Ψ W : Phase → ℝ) (hΨ : IsPhaseTest I.geom Ψ) (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hWp : IsPeriodicPhase I.geom W) :
    ∫ z in I.geom.domain, Ψ z * (- inner ℝ z.2 (gradient (fun x => W (x, z.2)) z.1)
        - inner ℝ (E z.1) (gradient (fun v => W (z.1, v)) z.2)
        + I.σ * Laplacian.laplacian (fun v => W (z.1, v)) z.2)
      = ∫ z in I.geom.domain, W z * pdeOp I E Ψ z := by
  sorry

/-- **Weak supersolution inequality** for `Θ(h)`, `Θ` smooth and concave, tested with `Ψ ≥ 0`, between two positive times
(`d/dt ∫ Ψ Θ(h) ≥ ∫ pdeOp(E[h]) Ψ · Θ(h)`). -/
theorem weak_super_time (hS : IsSmoothProbSolution I T fIn h) (Θ : ℝ → ℝ) (hΘ : ContDiff ℝ (⊤ : ℕ∞) Θ)
    (hconc : ∀ r, iteratedDeriv 2 Θ r ≤ 0) (Ψ : Phase → ℝ) (hΨ : IsPhaseTest I.geom Ψ) (hΨ0 : ∀ z, 0 ≤ Ψ z)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T) :
    IntervalIntegrable (fun τ => ∫ z in I.geom.domain, pdeOp I (fieldOf I h τ) Ψ z * Θ (h τ z)) volume s t ∧
      (∫ z in I.geom.domain, Ψ z * Θ (h s z))
        + ∫ τ in s..t, ∫ z in I.geom.domain, pdeOp I (fieldOf I h τ) Ψ z * Θ (h τ z)
      ≤ ∫ z in I.geom.domain, Ψ z * Θ (h t z) := by
  sorry

/-- The same for `Θ = id` and any test function: the weak equation on `[s,t] ⊂ (0,T)`. -/
theorem weak_eq_pos (hS : IsSmoothProbSolution I T fIn h) (Ψ : Phase → ℝ) (hΨ : IsPhaseTest I.geom Ψ)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T) :
    IntervalIntegrable (fun τ => ∫ z in I.geom.domain, pdeOp I (fieldOf I h τ) Ψ z * h τ z) volume s t ∧
      (∫ z in I.geom.domain, Ψ z * h s z)
        + ∫ τ in s..t, ∫ z in I.geom.domain, pdeOp I (fieldOf I h τ) Ψ z * h τ z
      = ∫ z in I.geom.domain, Ψ z * h t z := by
  sorry

/-! ## R3.13-R3.16 Approximations and the differential inequality for `m_R` (L299-308) -/

/-- Smooth concave approximations of `r ↦ min(r, Λ)`, uniformly. -/
theorem trunc_approx (Λ : ℝ) (n : ℕ) : ∃ Θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Θ ∧ (∀ r, iteratedDeriv 2 Θ r ≤ 0) ∧
    ∀ r, |Θ r - min r Λ| ≤ 1 / ((n : ℝ) + 1) := by
  sorry

/-- Smooth convex nondecreasing approximations of `s ↦ s_+`, vanishing on `s ≤ 0` ("convex approximation of the positive
part", L307). -/
theorem phi_approx (n : ℕ) : ∃ Φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ ∧ (∀ s, s ≤ 0 → Φ s = 0) ∧
    (∀ s, 0 ≤ deriv Φ s ∧ deriv Φ s ≤ 1) ∧ (∀ s, 0 ≤ iteratedDeriv 2 Φ s) ∧
    ∀ s, |Φ s - max 0 s| ≤ 1 / ((n : ℝ) + 1) := by
  sorry

/-- Pointwise lower bound for `pdeOp` of the test `χ(x) Φ(R^{10} - |v|^{10})`: the Laplacian of the test has the favourable
sign on the boundary (`Φ'' ≥ 0`) and `Δ|v|^{10} = 110 |v|^8`. -/
theorem pdeOp_lower (I : Interaction) (R : ℝ) (hR : 0 ≤ R) (Φ : ℝ → ℝ) (E : Pos → Pos) (χ' : Pos → ℝ)
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : ∀ s, s ≤ 0 → Φ s = 0) (hΦ1 : ∀ s, 0 ≤ deriv Φ s ∧ deriv Φ s ≤ 1)
    (hΦ2 : ∀ s, 0 ≤ iteratedDeriv 2 Φ s) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ') (hχ0 : ∀ x, 0 ≤ χ' x) (hχ1 : ∀ x, χ' x ≤ 1)
    (z : Phase) :
    -(if ‖z.2‖ < R then R ^ 11 * ‖gradient χ' z.1‖ + 10 * ‖E z.1‖ * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8 else 0)
      ≤ pdeOp I E (fun w : Phase => χ' w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)) z := by
  sorry

/-- **The integral inequality for `m_R`** between positive times (L303-308: "testing yields
`m_R' ≲ 1 + m_R + ∫|E[h]| j`", with the spatial cut-off removed at fixed `R`). -/
theorem mR_integral_ineq (hS : IsSmoothProbSolution I T fIn h) {Λ : ℝ} (hΛ : 0 < Λ) {R : ℝ} (hR : 2 ≤ R)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T) :
    ENNReal.ofReal (mR I.geom Λ R h t) ≤ ENNReal.ofReal (mR I.geom Λ R h s) +
      ∫⁻ τ in Ioc s t, mRate I Λ R h τ := by
  sorry

/-! ## R3.17-R3.19 The bounds on `m_R` (L309-314) -/

/-- Elementary facts on `m_R`: `0 ≤ m_R ≤ R^{10}`, `∫ q ≤ 1`, `∫ |v|^{10} q ≤ m_R`, `R^{10} ∫ (h - q) ≤ m_R`
(L303-304: the two expressions of `m_R`). -/
theorem mR_bounds (hS : IsSmoothProbSolution I T fIn h) {Λ : ℝ} (hΛ : 0 < Λ) {R : ℝ} (hR : 2 ≤ R)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    0 ≤ mR I.geom Λ R h t ∧ mR I.geom Λ R h t ≤ R ^ 10 ∧
      ∫⁻ z in I.geom.domain, ENNReal.ofReal (qTr Λ R h t z) ≤ 1 ∧
      ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * qTr Λ R h t z) ≤ ENNReal.ofReal (mR I.geom Λ R h t) ∧
      ENNReal.ofReal (R ^ 10) * ∫⁻ z in I.geom.domain, ENNReal.ofReal (h t z - qTr Λ R h t z)
        ≤ ENNReal.ofReal (mR I.geom Λ R h t) := by
  sorry

/-- **`m_R' ≲ (1 + m_R)²`** (L313-314): the rate is bounded by `C (1 + m_R)²`, `C` depending on `I` and `Λ` only. The
splitting `E[h] = E[q] + E[h - q]`; `‖E[q]‖_∞` by `field_sup_bound`; `∫|E[h-q]| j` by `field_tonelli`, `kernel_test_bound`
with `r = R^{-2}`, `‖j‖_∞ ≤ (π/3) Λ R^{12}`, `‖j‖_1 ≤ 1 + m_R` (the bound that the TeX uses without stating it). -/
theorem mR_rate_bound (I : Interaction) {Λ : ℝ} (hΛ : 0 < Λ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ≥0) (fIn : Phase → ℝ)
    (h : ℝ → Phase → ℝ), IsSmoothProbSolution I T fIn h → ∀ R : ℝ, 2 ≤ R → ∀ τ ∈ Ioo (0 : ℝ) T,
      mRate I Λ R h τ ≤ ENNReal.ofReal (C * (1 + mR I.geom Λ R h τ) ^ 2) := by
  sorry

/-- `t ↦ m_R(t)` is continuous on `(0,T)` (Scheffé: `h_s → h_t` pointwise, equal masses). -/
theorem mR_continuousOn (hS : IsSmoothProbSolution I T fIn h) (Λ R : ℝ) :
    ContinuousOn (mR I.geom Λ R h) (Ioo (0 : ℝ) T) := by
  sorry

/-- The initial value of `m_R` (L318: "uniformly bounded initial values"): `m_R(t) → ∫ min(R^{10}, |v|^{10}) f_in` as
`t → 0`, by `trace_L1` and `f_in ≤ Λ` (so `f_in ∧ Λ = f_in`). -/
theorem mR_initial {α Mα Λ : ℝ} (hfI : IsInitialDensity I.geom α Mα Λ fIn)
    (hS : IsSmoothProbSolution I T fIn h) (hT : 0 < T) (R : ℝ) :
    Tendsto (mR I.geom Λ R h) (𝓝[>] 0)
      (𝓝 (∫ z in I.geom.domain, min (R ^ 10) (‖z.2‖ ^ 10) * fIn z)) := by
  sorry

/-- The moment bound `∫ |v|^{10} f_in ≤ C_α M_α` (so `m_R(0^+) ≤ C_α M_α` uniformly in `R`). -/
theorem moment10_le {α : ℝ} (hα : 0 < α) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Geometry) (Mα Λ : ℝ) (fIn : Phase → ℝ),
    IsInitialDensity G α Mα Λ fIn → ∫ z in G.domain, ‖z.2‖ ^ 10 * fIn z ≤ C * Mα := by
  sorry

/-- **Riccati comparison** (L318: "`m_R' ≲ (1 + m_R)²` with uniformly bounded initial values", on a short interval). -/
theorem riccati_bound {m : ℝ → ℝ} {T C M0 m0 : ℝ} (hC : 0 < C) (hM0 : 0 ≤ M0)
    (hcont : ContinuousOn m (Ioo 0 T)) (hnn : ∀ t ∈ Ioo 0 T, 0 ≤ m t) (hbdd : ∃ B, ∀ t ∈ Ioo 0 T, m t ≤ B)
    (hint : ∀ s t : ℝ, 0 < s → s < t → t < T → m t ≤ m s + C * ∫ τ in s..t, (1 + m τ) ^ 2)
    (h0 : Tendsto m (𝓝[>] 0) (𝓝 m0)) (hm0 : m0 ≤ M0) :
    ∀ t ∈ Ioo 0 T, t ≤ 1 / (4 * C * (1 + M0)) → 1 + m t ≤ 2 * (1 + M0) := by
  sorry

/-! ## R3.20-R3.21 `R → ∞`: `h = u`, tenth moment, bounded field (L318-320) -/

/-- If `m_R(t) ≤ B` for all `R ≥ 2` then `h_t ≤ Λ` everywhere and `∫ |v|^{10} h_t ≤ B`. -/
theorem limit_R (hS : IsSmoothProbSolution I T fIn h) {Λ B : ℝ} (hΛ : 0 < Λ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    (hB : ∀ R : ℝ, 2 ≤ R → mR I.geom Λ R h t ≤ B) :
    (∀ z, h t z ≤ Λ) ∧ ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * h t z) ≤ ENNReal.ofReal B := by
  sorry

/-- Where `h_t ≤ Λ` and `∫|v|^{10} h_t ≤ B`, `E[h]` is bounded and absolutely convergent at every `x`: this is
`field_sup_bound` for `q = h_t` (L320: "so `E[h]` is bounded"). -/
theorem field_bounded_of (I : Interaction) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ B : ℝ), 0 < Λ → 0 ≤ B → ∀ (T : ℝ≥0) (fIn : Phase → ℝ)
    (h : ℝ → Phase → ℝ), IsSmoothProbSolution I T fIn h → ∀ t ∈ Ioo (0 : ℝ) T, (∀ z, h t z ≤ Λ) →
      ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * h t z) ≤ ENNReal.ofReal B →
      ∀ x : Pos, ‖fieldOf I h t x‖ ≤ C * (1 + Λ ^ (10 / 13 : ℝ) * B ^ (3 / 13 : ℝ)) := by
  sorry

/-! ## R3.22-R3.23 `h` is a probability solution on a short interval (L320-322) -/

/-- The weak equation down to `t = 0` once `h ≤ Λ` and `E[h]` is bounded on `(0,T']` (the initial test, via `trace_L1`;
the TeX's "tightness"). -/
theorem weak_form_zero {α Mα Λ : ℝ} (hfI : IsInitialDensity I.geom α Mα Λ fIn)
    (hS : IsSmoothProbSolution I T fIn h) {T' : ℝ≥0} (hT' : (T' : ℝ) < T) {CE : ℝ}
    (hh : ∀ t ∈ Ioc (0 : ℝ) T', ∀ z, h t z ≤ Λ) (hE : ∀ t ∈ Ioc (0 : ℝ) T', ∀ x, ‖fieldOf I h t x‖ ≤ CE)
    (Ψ : Phase → ℝ) (hΨ : IsPhaseTest I.geom Ψ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T') :
    IntervalIntegrable (fun s => ∫ z, pdeOp I (Efield I T h s) Ψ z ∂(hFam I fIn h s)) volume 0 t ∧
      ∫ z, Ψ z ∂(hFam I fIn h t) = ∫ z, Ψ z ∂(initialMeasure fIn)
        + ∫ s in (0 : ℝ)..t, ∫ z, pdeOp I (Efield I T h s) Ψ z ∂(hFam I fIn h s) := by
  sorry

/-- Probability, support, initial value and narrow continuity of the curve `hFam` on `[0,T']` (Scheffé on `(0,T)`, and
`trace_L1` at `t = 0`). -/
theorem hFam_basic {α Mα Λ : ℝ} (hfI : IsInitialDensity I.geom α Mα Λ fIn)
    (hS : IsSmoothProbSolution I T fIn h) {T' : ℝ≥0} (hT' : (T' : ℝ) < T) :
    (∀ t ∈ Icc (0 : ℝ) T', IsProbabilityMeasure (hFam I fIn h t)) ∧
      (∀ t ∈ Icc (0 : ℝ) T', hFam I fIn h t I.geom.domainᶜ = 0) ∧ hFam I fIn h 0 = initialMeasure fIn ∧
      ∀ φ : Phase → ℝ, IsPhaseBCF I.geom φ →
        ContinuousOn (fun t => ∫ z, φ z ∂(hFam I fIn h t)) (Icc (0 : ℝ) T') := by
  sorry

/-- The field of `hFam` is the canonical field of the position marginal: `Efield = fieldOf = canonicalField` for
`0 < t < T` and every `x` (`canonicalField_eq`, with the unit mass of `h t`), and `Efield` is bounded and Borel on
`[0,T']`. This is the `fieldIdentified`, `fieldBounded` and `fieldBorel` fields of `IsProbSolution`. -/
theorem Efield_identified (hS : IsSmoothProbSolution I T fIn h) {T' : ℝ≥0} (hT' : (T' : ℝ) < T) {CE : ℝ}
    (hCE : 0 ≤ CE) (hE : ∀ t ∈ Ioc (0 : ℝ) T', ∀ x, ‖fieldOf I h t x‖ ≤ CE) :
    (∀ t ∈ Ioc (0 : ℝ) T', ∀ x : Pos, Efield I T h t x = canonicalField I (hFam I fIn h) t x) ∧
      (∀ t ∈ Icc (0 : ℝ) T', ∀ x : Pos, ‖Efield I T h t x‖ ≤ CE) := by
  sorry

/-- **`h` is a probability solution of (eq:pde) on `[0,T']`** with the bounded Borel field `E[h]`, given the bounds. -/
theorem smooth_isProbSolution {α Mα Λ : ℝ} (hfI : IsInitialDensity I.geom α Mα Λ fIn)
    (hS : IsSmoothProbSolution I T fIn h) {T' : ℝ≥0} (hT' : (T' : ℝ) < T) {CE : ℝ}
    (hh : ∀ t ∈ Ioc (0 : ℝ) T', ∀ z, h t z ≤ Λ) (hE : ∀ t ∈ Ioc (0 : ℝ) T', ∀ x, ‖fieldOf I h t x‖ ≤ CE) :
    IsProbSolution I T' fIn (hFam I fIn h) (Efield I T h) := by
  sorry

/-! ## R3.24 The Remark -/

/-- **Remark 3** (L295-323). There are `T₁ > 0` and `C_E`, depending only on `(I, α, M_α, ‖f_in‖_∞ ≤ Λ)`, such that for
every initial density of the class and every prescribed smooth probability solution `h` (on `(0,T)`): on `(0, min(T,T₁))`,
`h ≤ Λ` (`h = u`), the tenth moment is bounded, `E[h]` is bounded; and `h = f` for the probability solution `f` of
Theorem 1(a) on every `[0,T']`, `T' < T`, `T' ≤ T₁` ("Reducing `T` accordingly, uniqueness gives `h = f`"). -/
theorem remark3 (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ (T₁ : ℝ≥0) (CE : ℝ), 0 < T₁ ∧ 0 ≤ CE ∧ ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      ∀ (T : ℝ≥0) (h : ℝ → Phase → ℝ), IsSmoothProbSolution I T fIn h →
        (∀ t ∈ Ioo (0 : ℝ) T, t ≤ T₁ → (∀ Λ' : ℝ, 0 < Λ' → Λ' ≤ Λ → (∀ z, fIn z ≤ Λ') → ∀ z, h t z ≤ Λ') ∧
          ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * h t z) ≤ ENNReal.ofReal CE ∧
          ∀ x, ‖fieldOf I h t x‖ ≤ CE) ∧
        ∀ T' : ℝ≥0, (T' : ℝ) < T → T' ≤ T₁ → ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos),
          IsProbSolution I T' fIn f E → ∀ t ∈ Ioc (0 : ℝ) T', f t = hDens I.geom h t := by
  sorry

/-! ## R3.25 The convergence assertion recovered from [FW, Thm 1.3] (L172-176) -/

/-- **Corollary** (intro L172-176): for a prescribed smooth probability solution `h` as in Remark 3 and symmetric initial
laws of bounded entropy relative to `f_in^{⊗N}`, every forward solution `ν_N` (equation imposed on `𝒪` only) satisfies, for
every `k = k(N) = o(N^{8/25})`, `sup_{t ≤ T'} ‖ν_{N,t}^{(k)} - h_t^{⊗k}‖_TV → 0`. This is Theorem 1(d) (`ForwardPart`) with
`f = h` (Remark 3). [FW]'s own hypotheses are not in the TeX; this is the strongest form (total variation, forward equation on
`𝒪`, `k` growing). The same with `1/3` in place of `8/25` follows from `forward_range_part_of` below. -/
theorem remark3_forward (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ T₁ : ℝ≥0, 0 < T₁ ∧ ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      ∀ (T : ℝ≥0) (h : ℝ → Phase → ℝ), IsSmoothProbSolution I T fIn h →
        ∀ T' : ℝ≥0, (T' : ℝ) < T → T' ≤ T₁ →
          ∀ μ : ∀ N : ℕ, Measure (Config N), (∀ N, IsProbabilityMeasure (μ N)) → (∀ N, IsSymmetric (μ N)) →
            HasBoundedEntropy fIn μ → ∀ ν : ∀ N : ℕ, ℝ → Measure (Config N),
              (∀ N, IsForwardSol I T' (μ N) (ν N)) →
              ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N),
                (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ (8 / 25 : ℝ)) →
                ∀ ε > 0, ∀ᶠ N in atTop, ∀ t ∈ Icc (0 : ℝ) T',
                  tvDist (firstMarginal (hk N) (ν N t)) (Measure.pi fun _ : Fin (k N) => hFam I fIn h t) ≤ ε := by
  sorry

/-! ## The forward equation in the range `k = o(N^{1/3})` (note, L189-190, with the argument of L1017-1025) -/

/-- Part (d) of Theorem 1 with `8/25` replaced by `1/3`. -/
def ForwardRangePart (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) : Prop :=
  ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E →
  ∀ μ : ∀ N : ℕ, Measure (Config N), (∀ N : ℕ, IsProbabilityMeasure (μ N)) →
    (∀ N : ℕ, IsSymmetric (μ N)) → HasBoundedEntropy fIn μ →
  ∀ ν : ∀ N : ℕ, ℝ → Measure (Config N), (∀ N : ℕ, IsForwardSol I T (μ N) (ν N)) →
  ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N),
    (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ (1 / 3 : ℝ)) →
    ∀ ε > 0, ∀ᶠ N in atTop, ∀ t ∈ Set.Icc (0 : ℝ) T,
      tvDist (firstMarginal (hk N) (ν N t)) (Measure.pi fun _ : Fin (k N) => f t) ≤ ε

/-- The statement of the forward range part, as `ForwardStatement`. -/
def ForwardRangeStatement (I : Interaction) (α Mα Λ : ℝ) : Prop :=
  ∃ T0 : ℝ≥0, 0 < T0 ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T0 → ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
    ForwardRangePart I T fIn

/-- The proof is that of `forward_part_of` (`Forward/Part.lean`), with `EntropyRangePart` in place of
`EntropyCasePart` (its conclusion is the `Tendsto` itself, without the `.2`): `solution_data`, `forward_dominate`,
`forward_contraction`. Conditional on the path bound, like `entropy_range_part_of`. -/
theorem forward_range_part_of (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α)
    (h : Endgame.EntropyRangeStatement I α Mα Λ) : ForwardRangeStatement I α Mα Λ := by
  sorry

end VPFPChaos.Remark3
