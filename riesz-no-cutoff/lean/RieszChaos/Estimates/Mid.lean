module

public import RieszChaos.Estimates.Micro
public import RieszChaos.Infra.Asymptotics

/-!
# Velocity translation at intermediate scales (`lem:mid`)

This module states Lemma 8 (`lem:mid`, `eq:mid0`–`eq:mid3`) of
`Coulomb-subcritical-rev1.tex`, TeX 983–1028 and the quantities defined at
1042–1044, 1145–1152 and 1221–1225.  `MidScaleData` has one field for every
power-scale and smallness relation, and the loss `H` is an explicit sequence.

The source is the actual separately centred shell kernel `b_{s,r}` built from
`K_r = K(χ(|·|/r)-χ(2|·|/r))`.  The correction is permutation symmetric,
measurable and differentiable along the true particle flow.  All estimates
are uniform in `s ∈ [0,T]`, expressed by eventual inequalities rather than
by a real supremum that could totalize an unbounded value.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos

/-! ## Power scales and their derived quantities -/

/-- A sequence which is a power of `N` up to bounded factors, eventually. -/
def IsPowerScale (A : ℕ → ℝ) : Prop :=
  ∃ (p C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ N : ℕ in atTop,
    C₁ * lengthScale p N ≤ A N ∧ A N ≤ C₂ * lengthScale p N

/-- Every exact `lengthScale` is a power scale, with unit comparison
constants. -/
theorem isPowerScale_lengthScale (p : ℝ) : IsPowerScale (lengthScale p) := by
  refine ⟨p, 1, 1, zero_lt_one, zero_lt_one, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp

/-- The raw sequences in the translation lemma. -/
structure MidScales where
  d : ℝ
  r : ℕ → ℝ
  h : ℕ → ℝ
  c : ℕ → ℝ
  B : ℕ → ℝ
  L : ℕ → ℝ
  e : ℕ → ℝ
  nu : ℕ → ℝ
  H : ℕ → ℝ

/-- `D = h²r^d`. -/
noncomputable def midD (sc : MidScales) (N : ℕ) : ℝ :=
  sc.h N ^ 2 * sc.r N ^ sc.d

/-- `G = h^{3/2}r^{-1+d}`. -/
noncomputable def midG (sc : MidScales) (N : ℕ) : ℝ :=
  sc.h N ^ ((3 : ℝ) / 2) * sc.r N ^ (-1 + sc.d)

/-- `M₁ = (h/r)D`. -/
noncomputable def midM1 (sc : MidScales) (N : ℕ) : ℝ :=
  (sc.h N / sc.r N) * midD sc N

/-- `M₂ = (h/r)G`. -/
noncomputable def midM2 (sc : MidScales) (N : ℕ) : ℝ :=
  (sc.h N / sc.r N) * midG sc N

/-- `C₁ = LB^{1+d}`. -/
noncomputable def midC1 (sc : MidScales) (N : ℕ) : ℝ :=
  sc.L N * sc.B N ^ (1 + sc.d)

/-- `C₂ = √L B^d`. -/
noncomputable def midC2 (sc : MidScales) (N : ℕ) : ℝ :=
  Real.sqrt (sc.L N) * sc.B N ^ sc.d

/-- `X = C₂²h/(Nr)`. -/
noncomputable def midX (sc : MidScales) (N : ℕ) : ℝ :=
  midC2 sc N ^ 2 * sc.h N / ((N : ℝ) * sc.r N)

/-- `κ = e^{-1/2+d}`. -/
noncomputable def midKappa (sc : MidScales) (N : ℕ) : ℝ :=
  sc.e N ^ (-(1 : ℝ) / 2 + sc.d)

/-- The quantity `U` defined at TeX 1145–1152. -/
noncomputable def midU (sc : MidScales) (N : ℕ) : ℝ :=
  midG sc N * midC2 sc N / (Real.sqrt (N : ℝ) * sc.L N) +
    Real.sqrt (sc.h N) * sc.r N ^ sc.d * sc.L N * sc.B N ^ sc.d +
    (midM2 sc N / (N : ℝ) + midM1 sc N / Real.sqrt (N : ℝ)) *
      sc.B N ^ (2 * sc.d)

/-- The two entries of `eq:mid1` (TeX 1042–1044). -/
noncomputable def mid1First (sc : MidScales) (N : ℕ) : ℝ :=
  (N : ℝ) * midD sc N *
    (sc.c N ^ (1 + sc.d) + sc.B N ^ (1 + sc.d) * sc.nu N ^ 3)

noncomputable def mid1Second (sc : MidScales) (N : ℕ) : ℝ :=
  (N : ℝ) ^ (-(1 : ℝ) / 2) * midG sc N * sc.B N ^ (-(1 : ℝ) / 2 + sc.d)

/-- The first entry of `eq:mid2` (TeX 1195–1201). -/
noncomputable def mid2First (sc : MidScales) (N : ℕ) : ℝ :=
  midU sc N + (sc.L N / sc.h N) * midG sc N * sc.B N ^ (1 + sc.d) +
    (N : ℝ) * sc.e N ^ (1 + sc.d) * midM1 sc N *
      (midC2 sc N / Real.sqrt (N : ℝ) + midX sc N)

/-- The second entry of `eq:mid2` (TeX 1195–1201). -/
noncomputable def mid2Second (sc : MidScales) (N : ℕ) : ℝ :=
  (midKappa sc N / (N : ℝ)) *
    (midC2 sc N * midM2 sc N + Real.sqrt (N : ℝ) *
      (sc.L N ^ 2 * sc.B N ^ sc.d * midG sc N + midX sc N * midM2 sc N +
        midC2 sc N * midD sc N) +
      (N : ℝ) * (midX sc N * midM1 sc N + midC1 sc N * midD sc N) +
      (N : ℝ) ^ ((3 : ℝ) / 2) * midX sc N * midD sc N)

/-- The entry of `eq:mid3` (TeX 1221–1225). -/
noncomputable def mid3 (sc : MidScales) (N : ℕ) : ℝ :=
  midC1 sc N * sc.h N * sc.r N ^ (-1 + sc.d) +
    (N : ℝ) ^ (-(3 : ℝ) / 2) * midM2 sc N * midC2 sc N *
      sc.B N ^ (-2 + sc.d) +
    (N : ℝ) ^ ((2 - sc.d) / 3) * midD sc N * sc.L N ^ 2 * sc.B N ^ sc.d +
    midD sc N * (sc.nu N)⁻¹ * sc.B N ^ (2 * sc.d)

/-- The first entry of `eq:mid0` (TeX 1005–1010). -/
noncomputable def mid0First (sc : MidScales) (N : ℕ) : ℝ :=
  (sc.c N ^ (-1 + sc.d) + sc.L N ^ 3 * sc.c N ^ (-2 + sc.d)) /
    ((N : ℝ) * sc.nu N)

/-- The second entry of `eq:mid0` (TeX 1005–1010). -/
noncomputable def mid0Second (sc : MidScales) (N : ℕ) : ℝ :=
  sc.L N * min (sc.r N ^ (-(1 : ℝ) / 2 + sc.d))
    ((N : ℝ) ^ (-(1 : ℝ) / 2) * midG sc N * sc.c N ^ (-(1 : ℝ) / 2 + sc.d))

/-- All hypotheses on the scales, with one field per relation of the prose
and of `eq:mid0`–`eq:mid3`. -/
structure MidScaleData extends MidScales where
  d_nonneg : 0 ≤ d
  d_lt_half : d < 1 / 2
  r_power : IsPowerScale r
  h_power : IsPowerScale h
  c_power : IsPowerScale c
  B_power : IsPowerScale B
  L_power : IsPowerScale L
  e_power : IsPowerScale e
  nu_power : IsPowerScale nu
  positive_lengths : ∀ᶠ N : ℕ in atTop,
    0 < r N ∧ 0 < h N ∧ 0 < c N ∧ 0 < B N ∧ 0 < L N ∧ 0 < e N ∧ 0 < nu N
  r_le_h : ∀ᶠ N : ℕ in atTop, r N ≤ h N
  h_little : IsLittlePower h (fun _ => 1)
  c_little_B : IsLittlePower c B
  B_little_L : IsLittlePower B L
  L_little_h : IsLittlePower L h
  B_little_nu : IsLittlePower B nu
  nu_little_one : IsLittlePower nu (fun _ => 1)
  e_little_one : IsLittlePower e (fun _ => 1)
  H_ge_one : ∀ᶠ N : ℕ in atTop, 1 ≤ H N
  inverse_moment_little : IsLittlePower
    (fun N : ℕ => (N : ℝ)⁻¹ * r N ^ (-1 + d)) (fun _ => 1)
  mid0_first : IsLittlePower (mid0First toMidScales) (fun _ => 1)
  mid0_second : IsLittlePower (mid0Second toMidScales) (fun _ => 1)
  mid1_first : IsLittlePower (mid1First toMidScales) H
  mid1_second : IsLittlePower (mid1Second toMidScales) H
  mid2_first : IsLittlePower (mid2First toMidScales) H
  mid2_second : IsLittlePower (mid2Second toMidScales) H
  mid3_little : IsLittlePower (mid3 toMidScales) H

/-- **Non-vacuity node (explicit scale tables).**  The exact rows of
`eq:scales` and `eq:midtable`, and their affine interpolants, provide scale
data satisfying all the smallness relations.  The exponent arithmetic is a
separate Phase-2 obligation. -/
theorem exists_midScaleData : Nonempty MidScaleData := by
  sorry

/-! ## The actual shell source -/

/-- The shell force `K_r = K(χ(|·|/r)-χ(2|·|/r))`, totalized by zero for
`r ≤ 0` (TeX 831–837). -/
noncomputable def shellRieszKernel (α : ℝ) (χ : ℝ → ℝ) (r : ℝ) (x : Pos) : Pos :=
  if 0 < r then (χ (‖x‖ / r) - χ (2 * ‖x‖ / r)) • rieszKernel α x else 0

/-- The centring field obtained by convolving the shell force with the
spatial density (TeX 831–843). -/
noncomputable def shellRieszField (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) (s : ℝ) (x : Pos) : Pos :=
  ∫ y : Pos, spatialDensity f s y • shellRieszKernel α χ r (x - y)

/-- The physical shell linearised kernel `T_{s,r}`. -/
noncomputable def shellLinearisedKernel (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) (s : ℝ) (z z' : Phase) : ℝ :=
  ⟪velocityScore f s z, shellRieszKernel α χ r (position z - position z') -
    shellRieszField α χ r f s (position z)⟫_ℝ

/-- The separately centred symmetric shell kernel `b_{s,r}`. -/
noncomputable def shellSymmetrisedKernel (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) : ℝ → Phase → Phase → ℝ :=
  bKernel (shellLinearisedKernel α χ r f)

/-! ## Uniform-in-time estimates -/

/-- `StarBound` uniformly for a family of real quantities indexed by time. -/
def UniformTimeStarBound (T : ℝ) (A : ℕ → ℝ → ℝ) (B : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T, ‖A N s‖ ≤
      C * (N : ℝ) ^ η * ‖B N‖

/-- The first norm of the transport residual for a shell source `Q`. -/
noncomputable def midResidualL1 {N : ℕ} (T : ℝ) (f : ℝ → Phase → ℝ)
    (S : ℝ → Config N → Config N) (P : ConfigObservable N)
    (Q : ℝ → Phase → Phase → ℝ) (s : ℝ) : ℝ :=
  configL1Norm f s (fun Z => particleTransportDerivative T S P s Z +
    pairKernelAverage (Q s) Z)

/-! ## Lemma 8 -/

/-- Lemma 8 (`lem:mid`) of `Coulomb-subcritical-rev1.tex`, TeX 1001–1028.
The scale data include every smallness relation of `eq:mid0`–`eq:mid3`,
together with the shell exponent condition `sc.d ≤ 2 - α`.
The conclusion constructs a symmetric correction with `‖P_r^*‖∞ ≪ 1`,
the stated first-moment bound, and the transport bound with one fixed
positive margin `σ`. -/
theorem lemma_mid {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hf : StrongProfile α T f)
    (sc : MidScaleData) (hd : sc.d ≤ 2 - α) (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N)) :
    ∃ P : (N : ℕ) → ConfigObservable N,
      (∀ N s (σ : Equiv.Perm (Fin N)) Z, P N s (Z ∘ σ) = P N s Z) ∧
      (∀ N, Measurable (Function.uncurry (P N))) ∧
      (∀ N, TransportDifferentiable T (S N) (P N)) ∧
      (∀ N s, s ∈ Set.Icc (0 : ℝ) T → MicroIntegrable T f (S N) (P N)
        (shellSymmetrisedKernel α χ (sc.r N) f) s) ∧
      (∃ B : ℕ → ℝ,
        (∀ N s, s ∈ Set.Icc (0 : ℝ) T → ∀ Z : Config N, |P N s Z| ≤ B N) ∧
        IsLittlePower B (fun _ => 1)) ∧
      UniformTimeStarBound T (fun N s => configL1Norm f s (P N s))
        (fun N : ℕ => Real.sqrt (sc.h N) * sc.r N ^ sc.d + sc.L N * sc.H N) ∧
      ∃ σ : ℝ, 0 < σ ∧ UniformTimeStarBound T
        (fun N s => midResidualL1 T f (S N) (P N)
          (shellSymmetrisedKernel α χ (sc.r N) f) s)
        (fun N : ℕ => sc.h N ^ (-(1 : ℝ) / 2) * sc.r N ^ sc.d +
          (N : ℝ) ^ (-σ) * sc.H N) := by
  sorry

end RieszChaos
