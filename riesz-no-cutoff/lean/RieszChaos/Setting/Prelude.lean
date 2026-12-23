module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Basic setting for the repulsive Riesz particle system

This module records the pointwise and kinematic definitions of
`Coulomb-subcritical-rev1.tex` used before any flow or measure-theoretic
construction: the physical and phase spaces (TeX 73–83), the standing
exponent range `1 < α < 3` (TeX 75), the Japanese bracket (TeX 83), the
repulsive Riesz kernel and its Coulomb specialisation (TeX 74–76, 2992),
the standing smooth cutoff and regularised kernel (TeX 389–393), and the
collision set of particle configurations (TeX 80–82).

Conventions recorded here:

* `Phase = Pos × Pos` carries its product topology; the phase-space norm
  `phaseNorm` used for `|z|` and `phaseDist` is the Euclidean norm
  `(|x|² + |v|²)^{1/2}` of TeX 83, not the product max norm.
* `rieszKernel α` is total, with the explicit convention `K(0) = 0`.
* `regularisedKernel` is total, with the explicit convention that it
  vanishes for `R ≤ 0` (outside the stated domain `R > 0` of TeX 391–393).
* `SmoothCutoff χ` asks for smoothness and monotonicity on `[0, ∞)`,
  exactly as in TeX 389–390; no condition is imposed on negative
  arguments because the cutoff is only evaluated at `|x| / R ≥ 0`.
* Flow existence, energy conservation and collision prevention are not
  asserted here; only the initial collision set is defined.

Main declarations: `Pos`, `Phase`, `Config`, `position`, `velocity`,
`phaseNorm`, `phaseDist`, `japaneseBracket`, `IsRieszExponent`,
`SmoothCutoff`, `rieszKernel`, `coulombKernel`, `regularisedKernel`,
`collisionSet`, `IsCollisionFree`.
-/

@[expose] public section

namespace RieszChaos

/-- Physical space `ℝ³`, the space of particle positions `x` (TeX 73–76, 82). -/
abbrev Pos : Type := EuclideanSpace ℝ (Fin 3)

/-- Phase space `ℝ³ × ℝ³` with points `z = (x, v)` (TeX 73–76, 82). -/
abbrev Phase : Type := Pos × Pos

/-- Configurations of `N` particles in phase space, `Z = (z_i)_{i=1}^N`
(TeX 82–83). -/
abbrev Config (N : ℕ) : Type := Fin N → Phase

/-- The position projection `z = (x, v) ↦ x` of a phase point (TeX 73–74, 82). -/
def position (z : Phase) : Pos := z.1

/-- The velocity projection `z = (x, v) ↦ v` of a phase point (TeX 73–74, 82). -/
def velocity (z : Phase) : Pos := z.2

/-- The position of particle `i` in a configuration `Z` (TeX 73–74, 82–83). -/
def configPosition {N : ℕ} (Z : Config N) (i : Fin N) : Pos := position (Z i)

/-- The velocity of particle `i` in a configuration `Z` (TeX 73–74, 82–83). -/
def configVelocity {N : ℕ} (Z : Config N) (i : Fin N) : Pos := velocity (Z i)

/-- The squared Euclidean norm `|z|² = |x|² + |v|²` on phase space (TeX 83). -/
noncomputable def phaseNormSq (z : Phase) : ℝ := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

/-- The Euclidean norm `|z| = (|x|² + |v|²)^{1/2}` on phase space (TeX 83). -/
noncomputable def phaseNorm (z : Phase) : ℝ := Real.sqrt (phaseNormSq z)

/-- The Euclidean distance `|z - z'|` on phase space induced by `phaseNorm`
(TeX 83; used for particle separations as in TeX 74). -/
noncomputable def phaseDist (z z' : Phase) : ℝ := phaseNorm (z - z')

/-- The Japanese bracket `⟨z⟩ = (1 + |z|²)^{1/2}` (TeX 83; also used at
TeX 123, 2069, 2487). -/
noncomputable def japaneseBracket (z : Phase) : ℝ := Real.sqrt (1 + phaseNormSq z)

/-- The squared phase-space norm is nonnegative (TeX 83). -/
lemma phaseNormSq_nonneg (z : Phase) : 0 ≤ phaseNormSq z := by
  unfold phaseNormSq
  positivity

/-- The squared phase-space norm is the sum of the squared position and
velocity norms (TeX 83). -/
lemma phaseNormSq_def (z : Phase) : phaseNormSq z = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := rfl

/-- `phaseNorm z` is nonnegative (TeX 83). -/
lemma phaseNorm_nonneg (z : Phase) : 0 ≤ phaseNorm z := Real.sqrt_nonneg _

/-- `phaseNorm z` squared recovers `|z|²` (TeX 83). -/
lemma phaseNorm_sq (z : Phase) : phaseNorm z ^ 2 = phaseNormSq z := by
  unfold phaseNorm
  exact Real.sq_sqrt (phaseNormSq_nonneg z)

/-- The phase-space distance is nonnegative (TeX 83). -/
lemma phaseDist_nonneg (z z' : Phase) : 0 ≤ phaseDist z z' :=
  Real.sqrt_nonneg _

/-- The phase-space distance of a point to itself is zero (TeX 83). -/
lemma phaseDist_self (z : Phase) : phaseDist z z = 0 := by
  unfold phaseDist phaseNorm phaseNormSq
  simp

/-- The Japanese bracket is at least one (TeX 83). -/
lemma one_le_japaneseBracket (z : Phase) : 1 ≤ japaneseBracket z := by
  have h : Real.sqrt 1 ≤ Real.sqrt (1 + phaseNormSq z) :=
    Real.sqrt_le_sqrt (by linarith [phaseNormSq_nonneg z])
  rwa [Real.sqrt_one] at h

/-- The Japanese bracket is positive (TeX 83). -/
lemma japaneseBracket_pos (z : Phase) : 0 < japaneseBracket z :=
  lt_of_lt_of_le zero_lt_one (one_le_japaneseBracket z)

/-- The square of the Japanese bracket is `1 + |z|²` (TeX 83). -/
lemma japaneseBracket_sq (z : Phase) : japaneseBracket z ^ 2 = 1 + phaseNormSq z := by
  unfold japaneseBracket
  exact Real.sq_sqrt (by linarith [phaseNormSq_nonneg z])

/-- The Japanese bracket at the origin is one (TeX 83). -/
lemma japaneseBracket_zero : japaneseBracket (0 : Phase) = 1 := by
  unfold japaneseBracket phaseNormSq
  simp

/-- The Riesz exponent range `1 < α < 3` of `eq:newton` (TeX 75). -/
def IsRieszExponent (α : ℝ) : Prop := 1 < α ∧ α < 3

/-- An admissible Riesz exponent satisfies `1 < α` (TeX 75). -/
lemma IsRieszExponent.one_lt {α : ℝ} (h : IsRieszExponent α) : 1 < α := h.1

/-- An admissible Riesz exponent satisfies `α < 3` (TeX 75). -/
lemma IsRieszExponent.lt_three {α : ℝ} (h : IsRieszExponent α) : α < 3 := h.2

/-- An admissible Riesz exponent is positive (TeX 75). -/
lemma IsRieszExponent.pos {α : ℝ} (h : IsRieszExponent α) : 0 < α := by
  linarith [h.one_lt]

/-- For an admissible Riesz exponent, `1 + α > 0` (TeX 75). -/
lemma IsRieszExponent.one_add_pos {α : ℝ} (h : IsRieszExponent α) : 0 < 1 + α := by
  linarith [h.one_lt]

/-- The exponent `2` is an admissible Riesz exponent (TeX 75), so
`IsRieszExponent` is non-vacuous. -/
theorem exists_rieszExponent : ∃ α : ℝ, IsRieszExponent α :=
  ⟨2, by norm_num [IsRieszExponent]⟩

/-- The repulsive Riesz kernel `K(x) = |x|^{-(1+α)} x = x / |x|^{1+α}` of
`eq:newton` (TeX 74–76). The definition is total: at `x = 0` it is set to the
explicit junk value `0` (the kernel is only evaluated at nonzero separations
in the paper). -/
noncomputable def rieszKernel (α : ℝ) (x : Pos) : Pos :=
  if x = 0 then 0 else (‖x‖ ^ (-(1 + α))) • x

/-- `rieszKernel α 0 = 0`, the total convention at zero (TeX 74–76). -/
lemma rieszKernel_zero (α : ℝ) : rieszKernel α 0 = 0 := by
  simp [rieszKernel]

/-- For `x ≠ 0`, `rieszKernel α x = |x|^{-(1+α)} x` (TeX 74–76). -/
lemma rieszKernel_of_ne_zero (α : ℝ) {x : Pos} (hx : x ≠ 0) :
    rieszKernel α x = (‖x‖ ^ (-(1 + α))) • x := by
  simp [rieszKernel, hx]

/-- For `x ≠ 0`, `rieszKernel α x = (|x|^{1+α})⁻¹ • x`, i.e. the paper's
`K(x) = x / |x|^{1+α}` (TeX 74–76). -/
lemma rieszKernel_eq_inv_smul (α : ℝ) {x : Pos} (hx : x ≠ 0) :
    rieszKernel α x = (‖x‖ ^ (1 + α))⁻¹ • x := by
  rw [rieszKernel_of_ne_zero α hx, Real.rpow_neg (norm_nonneg x)]

/-- The Riesz kernel is odd (TeX 74–76). -/
lemma rieszKernel_neg (α : ℝ) (x : Pos) :
    rieszKernel α (-x) = -rieszKernel α x := by
  by_cases hx : x = 0
  · subst hx
    simp [rieszKernel_zero]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [rieszKernel_of_ne_zero α hnx, rieszKernel_of_ne_zero α hx]
    simp [norm_neg, smul_neg]

/-- For `x ≠ 0`, the Euclidean norm of the Riesz kernel is `|x|^{-α}`
(TeX 74–76). -/
lemma norm_rieszKernel (α : ℝ) {x : Pos} (hx : x ≠ 0) :
    ‖rieszKernel α x‖ = ‖x‖ ^ (-α) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hpos : 0 < ‖x‖ ^ (-(1 + α)) := Real.rpow_pos_of_pos hxpos _
  rw [rieszKernel_of_ne_zero α hx, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
  calc ‖x‖ ^ (-(1 + α)) * ‖x‖
      = ‖x‖ ^ (-(1 + α)) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = ‖x‖ ^ (-(1 + α) + 1) := by rw [← Real.rpow_add hxpos]
    _ = ‖x‖ ^ (-α) := by congr 1; ring

/-- The Coulomb kernel `K(x) = x / |x|³` (TeX 74–76 with `α = 2`, and
TeX 2992), with the total convention `K(0) = 0`. -/
noncomputable def coulombKernel (x : Pos) : Pos := rieszKernel 2 x

/-- The Coulomb kernel is the Riesz kernel at `α = 2` (TeX 74–76, 2992). -/
lemma coulombKernel_apply (x : Pos) :
    coulombKernel x = (‖x‖ ^ (-(3 : ℝ))) • x := by
  by_cases hx : x = 0
  · subst hx
    simp [coulombKernel, rieszKernel_zero]
  · rw [coulombKernel, rieszKernel_of_ne_zero (2 : ℝ) hx]
    have h : -(1 + (2 : ℝ)) = -(3 : ℝ) := by norm_num
    rw [h]

/-- The Coulomb kernel equals `(x / |x|³)` written as `(|x|³)⁻¹ • x`
for `x ≠ 0` (TeX 74–76, 2992). -/
lemma coulombKernel_eq_inv_cube (x : Pos) :
    coulombKernel x = (‖x‖ ^ 3)⁻¹ • x := by
  by_cases hx : x = 0
  · subst hx
    simp [coulombKernel, rieszKernel_zero]
  · rw [coulombKernel_apply x, Real.rpow_neg (norm_nonneg x)]
    simp

/-- `coulombKernel 0 = 0`, the total convention at zero (TeX 74–76, 2992). -/
lemma coulombKernel_zero : coulombKernel 0 = 0 := by
  simp [coulombKernel, rieszKernel_zero]

/-- The standing cutoff class of TeX 389–391: `χ : ℝ → ℝ` is smooth on
`[0, ∞)`, non-increasing on `[0, ∞)`, equal to one on `[0, 1]` and equal to
zero on `[2, ∞)`. -/
structure SmoothCutoff (χ : ℝ → ℝ) : Prop where
  /-- `χ` is smooth on `[0, ∞)` (TeX 389–390). -/
  contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) χ (Set.Ici 0)
  /-- `χ` is non-increasing on `[0, ∞)` (TeX 389–390). -/
  antitoneOn : AntitoneOn χ (Set.Ici 0)
  /-- `χ` equals one on `[0, 1]` (TeX 390). -/
  eq_one : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → χ r = 1
  /-- `χ` equals zero on `[2, ∞)` (TeX 390). -/
  eq_zero : ∀ r : ℝ, 2 ≤ r → χ r = 0

/-- A smooth cutoff equals one on `[0, 1]` (TeX 390). -/
lemma SmoothCutoff.one_of_mem_Icc {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ 1) : χ r = 1 :=
  hχ.eq_one r h0 h1

/-- A smooth cutoff equals zero on `[2, ∞)` (TeX 390). -/
lemma SmoothCutoff.zero_of_mem_Ici {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ}
    (h2 : 2 ≤ r) : χ r = 0 :=
  hχ.eq_zero r h2

/-- A smooth cutoff is non-increasing on `[0, ∞)` (TeX 389–390). -/
lemma SmoothCutoff.mono {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r s : ℝ}
    (hr : 0 ≤ r) (hs : r ≤ s) : χ s ≤ χ r :=
  hχ.antitoneOn (Set.mem_Ici.mpr hr) (Set.mem_Ici.mpr (hr.trans hs)) hs

/-- A smooth cutoff takes values at most one on `[0, ∞)` (TeX 389–390). -/
lemma SmoothCutoff.le_one {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 ≤ r) :
    χ r ≤ 1 := by
  have h := hχ.mono le_rfl hr
  rwa [hχ.one_of_mem_Icc le_rfl (by norm_num)] at h

/-- A smooth cutoff takes values at least zero on `[0, ∞)` (TeX 389–390). -/
lemma SmoothCutoff.nonneg {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ χ r := by
  by_cases h2 : 2 ≤ r
  · rw [hχ.zero_of_mem_Ici h2]
  · have hle : r ≤ 2 := le_of_not_ge h2
    have h := hχ.mono hr hle
    rwa [hχ.zero_of_mem_Ici le_rfl] at h

/-- On `[0, ∞)`, a smooth cutoff takes values in `[0, 1]` (TeX 389–391). -/
lemma SmoothCutoff.mem_Icc {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 ≤ r) :
    χ r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hχ.nonneg hr, hχ.le_one hr⟩

/-- The explicit smooth cutoff `x ↦ smoothTransition (2 - x)` used to
witness non-vacuity of `SmoothCutoff` (TeX 389–390). -/
noncomputable def standardCutoff (x : ℝ) : ℝ := Real.smoothTransition (2 - x)

/-- `standardCutoff` is smooth in the `ℕ∞` sense (TeX 389–390). -/
lemma standardCutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) standardCutoff := by
  unfold standardCutoff
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- `standardCutoff` is a smooth non-increasing cutoff, equal to one on
`[0,1]` and zero on `[2,∞)` (TeX 389–390). -/
lemma standardCutoff_smooth : SmoothCutoff standardCutoff where
  contDiffOn := standardCutoff_contDiff.contDiffOn
  antitoneOn := by
    intro x _ y _ hxy
    exact Real.smoothTransition.monotone (by linarith)
  eq_one := by
    intro r hr0 hr1
    exact Real.smoothTransition.one_of_one_le (by linarith)
  eq_zero := by
    intro r hr
    exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Non-vacuity of `SmoothCutoff`: the explicit `standardCutoff` is an
element (TeX 389–390). -/
theorem exists_smoothCutoff : ∃ χ : ℝ → ℝ, SmoothCutoff χ :=
  ⟨standardCutoff, standardCutoff_smooth⟩

/-- The regularised kernel `K^R(x) = K(x) (1 - χ(|x|/R))` of TeX 391–393
for `R > 0`. The definition is total: outside its stated domain (`R ≤ 0`)
it is set to `0`. -/
noncomputable def regularisedKernel (α : ℝ) (χ : ℝ → ℝ) (R : ℝ) (x : Pos) : Pos :=
  if 0 < R then (1 - χ (‖x‖ / R)) • rieszKernel α x else 0

/-- For `R > 0`, `regularisedKernel α χ R x = (1 - χ(|x|/R)) K(x)`
(TeX 391–393). -/
lemma regularisedKernel_of_pos {α : ℝ} {χ : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (x : Pos) :
    regularisedKernel α χ R x = (1 - χ (‖x‖ / R)) • rieszKernel α x := by
  simp [regularisedKernel, hR]

/-- For `R ≤ 0`, the total convention sets `regularisedKernel` to zero
(TeX 391–393, outside the stated domain `R > 0`). -/
lemma regularisedKernel_of_nonpos {α : ℝ} {χ : ℝ → ℝ} {R : ℝ} (hR : ¬ 0 < R) (x : Pos) :
    regularisedKernel α χ R x = 0 := by
  simp [regularisedKernel, hR]

/-- The regularised kernel vanishes at the origin for every `R` (TeX 391–393). -/
lemma regularisedKernel_zero (α : ℝ) (χ : ℝ → ℝ) (R : ℝ) :
    regularisedKernel α χ R 0 = 0 := by
  by_cases hR : 0 < R
  · rw [regularisedKernel_of_pos hR 0, rieszKernel_zero, smul_zero]
  · rw [regularisedKernel_of_nonpos hR 0]

/-- If `R > 0` and `|x| ≤ R`, then `χ(|x|/R) = 1` and `K^R(x) = 0`
(TeX 389–393). -/
lemma regularisedKernel_eq_zero_of_norm_le {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {x : Pos} (hx : ‖x‖ ≤ R) :
    regularisedKernel α χ R x = 0 := by
  rw [regularisedKernel_of_pos hR x]
  have h0 : 0 ≤ ‖x‖ / R := div_nonneg (norm_nonneg x) hR.le
  have h1 : ‖x‖ / R ≤ 1 := (div_le_one hR).mpr hx
  rw [hχ.one_of_mem_Icc h0 h1, sub_self, zero_smul]

/-- If `R > 0` and `2 R ≤ |x|`, then `χ(|x|/R) = 0` and `K^R(x) = K(x)`
(TeX 389–393). -/
lemma regularisedKernel_eq_rieszKernel_of_two_mul_le {α : ℝ} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {x : Pos} (hx : 2 * R ≤ ‖x‖) :
    regularisedKernel α χ R x = rieszKernel α x := by
  rw [regularisedKernel_of_pos hR x]
  have h2 : 2 ≤ ‖x‖ / R := by
    rw [le_div_iff₀ hR]
    linarith
  rw [hχ.zero_of_mem_Ici h2, sub_zero, one_smul]

/-- The collision set in `Config N`: configurations in which two distinct
particles have the same position (TeX 80–82, "initial collision set"). -/
def collisionSet (N : ℕ) : Set (Config N) :=
  {Z | ∃ i j : Fin N, i ≠ j ∧ position (Z i) = position (Z j)}

/-- A configuration is collision-free when all particle positions are
pairwise distinct (TeX 80–82). -/
def IsCollisionFree {N : ℕ} (Z : Config N) : Prop :=
  ∀ i j : Fin N, i ≠ j → position (Z i) ≠ position (Z j)

/-- There is a collision-free configuration for every `N`
(TeX 80–82): assign to particle `i` the distinct positions `(i : ℝ) • e₀`
on a fixed nonzero axis `e₀`. In particular `IsCollisionFree` is non-vacuous. -/
theorem exists_isCollisionFree (N : ℕ) : ∃ Z : Config N, IsCollisionFree Z := by
  let e : Pos := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  refine ⟨fun i => ((i : ℝ) • e, 0), ?_⟩
  intro i j hij heq
  apply hij
  apply Fin.ext
  change (i : ℝ) • e = (j : ℝ) • e at heq
  have h0 := congrArg (fun p : Pos => p (0 : Fin 3)) heq
  simp [e, EuclideanSpace.single] at h0
  exact_mod_cast h0

/-- A configuration is collision-free if and only if it is not in the
collision set (TeX 80–82). -/
lemma isCollisionFree_iff_not_mem_collisionSet {N : ℕ} (Z : Config N) :
    IsCollisionFree Z ↔ Z ∉ collisionSet N := by
  constructor
  · intro h hmem
    rcases hmem with ⟨i, j, hij, heq⟩
    exact h i j hij heq
  · intro h i j hij heq
    exact h ⟨i, j, hij, heq⟩

/-- For `N ≤ 1` there are no collisions, so the collision set is empty
(TeX 80–82). -/
lemma collisionSet_eq_empty_of_le_one {N : ℕ} (hN : N ≤ 1) : collisionSet N = ∅ := by
  ext Z
  simp only [Set.mem_empty_iff_false]
  constructor
  · intro hZ
    rcases hZ with ⟨i, j, hij, -⟩
    apply hij
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  · intro h
    exact h.elim

end RieszChaos
