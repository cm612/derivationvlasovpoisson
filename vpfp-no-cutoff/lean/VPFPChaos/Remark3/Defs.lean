module

public import VPFPChaos.Limit.EquationPart
public import VPFPChaos.Limit.Field
public import VPFPChaos.Forward.Part
public import VPFPChaos.Endgame.EntropyRange

/-! # Definitions of Remark 3 of `VPFP-rev1.tex` (L295-323)

The definitions of `harness/blueprint/lean/Remark3.lean`, copied verbatim: the curve of measures `hFam` of a
prescribed smooth solution `h`, its field `Efield`, the class `IsSmoothProbSolution`, the truncations
`phiR`, `qTr`, `jTr`, the quantity `mR` of the Remark and its rate `mRate`, and the forward range statements
`ForwardRangePart` and `ForwardRangeStatement`. -/

@[expose] public section

namespace VPFPChaos.Remark3

open CoulombCutoff MeasureTheory Set Filter Topology Asymptotics
open VPFPChaos
open scoped NNReal ENNReal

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

/-- The forward equation in the range `k = o(N^{1/3})`: Part (d) of Theorem 1 with `8/25` replaced by `1/3`. -/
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

end VPFPChaos.Remark3
