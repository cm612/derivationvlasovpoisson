module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Order.WithTop

/-!
# Extended-real and `liminf` bookkeeping for `theo:pathloss` (TeX 2294–2313)

Standalone support module for Theorem 12 (`theo:pathloss`) of
`Coulomb-subcritical-rev1.tex`, TeX lines 2294–2313 (and the surrounding
definitions at TeX 2274–2292 and proof at TeX 2360–2469).  It contains **only**
the extended-parameter and `liminf` bookkeeping, not the reference laws, the
random-path suprema or the analytic lower bounds themselves.

## What is formalised

* `pathlossNormalCDF` is the standard normal distribution function `Φ`, taken
  as Mathlib's `ProbabilityTheory.cdf (gaussianReal 0 1)`; its basic order and
  two-sided limits at `±∞` are proved.
* The two right-hand sides of `theo:pathloss` are defined first as functions of
  `A = a√λ` (`pathlossRHSFirstOfA`, `pathlossRHSSecondOfA`, TeX 2302–2310) and
  then as finite-`λ` functions (`pathlossRHSFirstFinite`,
  `pathlossRHSSecondFinite`).
* The parameter domain is `λ ∈ (0, ∞]`.  It is represented by `WithTop ℝ`, but
  **no arithmetic is ever performed at `⊤`**: `pathlossA a` sends `⊤` to `⊤`,
  and `pathlossRHSFirst`/`pathlossRHSSecond` use `extendAtTop 1`, so their value
  at `⊤` is definitionally `1`, exactly the final sentence of TeX 2312
  (“The right-hand sides are one when `λ = ∞`”).  This avoids `EReal`
  arithmetic junk.
* The predicates `PathlossLambdaDomain`, `PathlossRealizesLambda` and
  `PathlossRealizesLambdaPos` encode the hypothesis `t_N log N → λ ∈ (0, ∞]`
  by splitting finite and infinite cases, with no extended arithmetic.
* `tendsto_pathlossRHSFirstFinite_atTop` and
  `tendsto_pathlossRHSSecondFinite_atTop` prove that both finite-`λ` right-hand
  sides tend to `1` as `λ → +∞` when `a > 0`; their extensions to `WithTop ℝ`
  are topologically continuous at `⊤` (`tendsto_extendAtTop_atTop`) and along
  any real sequence `λ_N → +∞` (`tendsto_pathlossRHSFirst_comp_atTop`,
  `tendsto_pathlossRHSSecond_comp_atTop`).
* Generic real-sequence `liminf` comparison lemmas used to pass from pointwise
  bounds to the two `liminf` assertions are collected at the end.

## Degeneracy checks

* `λ = 0` is **excluded** by the source (`λ ∈ (0, ∞]`); all definitions are
  total in Lean, but the finite formulas involving `u / (2 * a * √λ)` are only
  claimed for `λ > 0`, where `pathloss_two_mul_sqrt_ne_zero` proves the
  denominator nonzero.
* `λ = ∞`: `pathlossRHSFirst a ⊤ = 1` and
  `pathlossRHSSecond a u ⊤ = 1` by `rfl`.
* `u = 0`: `pathlossRHSSecond_zero` proves the extended second right-hand side
  equals the extended first right-hand side for every `λ ∈ (0, ∞]` (for finite
  `λ > 0` this is the identity `Φ(A) − Φ(−A) = 2Φ(A) − 1`, proved via
  `pathlossNormalCDF_neg`).
* `a > 0` is an explicit hypothesis of every asymptotic statement; no constant
  is existentially chosen inside the `λ` or `u` limit.
* `N = 0,1` do not enter this module's statements; the filter is `atTop` on `ℕ`.
  `PathlossRealizesLambdaPos_eventually_pos` records that any realising sequence
  is eventually strictly positive, so any finite number of initial terms cannot
  affect the `√λ` domain.
* No probability measures of the particle system, no `RN` densities, no path
  suprema and no Bochner integrals are defined here; those remain in the main
  `Loss/PathLoss.lean` module.  The only probability measure used is
  `gaussianReal 0 1`, for the definition of `Φ`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace RieszChaos

/-! ## Standard normal CDF and the two right-hand sides -/

/-- The standard normal distribution function `Φ`.  It is Mathlib's cumulative
distribution function of `gaussianReal 0 1`, coerced to a real-valued function.
(TeX 2294–2313, definition of `Φ`.) -/
noncomputable def pathlossNormalCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (gaussianReal 0 1) x

lemma pathlossNormalCDF_nonneg (x : ℝ) : 0 ≤ pathlossNormalCDF x :=
  ProbabilityTheory.cdf_nonneg (gaussianReal 0 1) x

lemma pathlossNormalCDF_le_one (x : ℝ) : pathlossNormalCDF x ≤ 1 :=
  ProbabilityTheory.cdf_le_one (gaussianReal 0 1) x

lemma pathlossNormalCDF_monotone : Monotone pathlossNormalCDF :=
  ProbabilityTheory.monotone_cdf (gaussianReal 0 1)

lemma tendsto_pathlossNormalCDF_atTop :
    Tendsto pathlossNormalCDF atTop (𝓝 1) :=
  ProbabilityTheory.tendsto_cdf_atTop (gaussianReal 0 1)

lemma tendsto_pathlossNormalCDF_atBot :
    Tendsto pathlossNormalCDF atBot (𝓝 0) :=
  ProbabilityTheory.tendsto_cdf_atBot (gaussianReal 0 1)

/-- Symmetry of the standard normal CDF: `Φ(-x) = 1 - Φ(x)`. -/
lemma pathlossNormalCDF_neg (x : ℝ) :
    pathlossNormalCDF (-x) = 1 - pathlossNormalCDF x := by
  let μ : Measure ℝ := gaussianReal 0 1
  have : IsProbabilityMeasure μ := inferInstance
  have hmap : μ.map (fun y : ℝ => -y) = μ := by
    simpa [μ] using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  have hmeas : μ (Iic (-x)) = μ (Ici x) := by
    have h := congrArg (fun ν : Measure ℝ => ν (Iic (-x))) hmap
    rw [Measure.map_apply measurable_neg measurableSet_Iic] at h
    have hpre : (fun y : ℝ => -y) ⁻¹' Iic (-x) = Ici x := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
      constructor <;> intro hy <;> linarith
    rw [hpre] at h
    exact h.symm
  have hno : μ {x} = 0 := by
    have hns : NullSingletonClass μ :=
      ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by norm_num)
    exact @measure_singleton ℝ _ μ hns x
  have hIci : μ (Ici x) = μ (Ioi x) := by
    have hset : Ici x = Ioi x ∪ {x} := by
      ext y
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
      constructor
      · intro hy
        rcases lt_or_eq_of_le hy with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr heq.symm
      · rintro (hlt | heq)
        · linarith
        · linarith
    rw [hset, measure_union]
    · simp [hno]
    · simp
    · exact measurableSet_singleton x
  have hc := measureReal_add_measureReal_compl (μ := μ) (s := Iic x) measurableSet_Iic
  rw [probReal_univ] at hc
  have hset : (Iic x)ᶜ = Ioi x := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_Iic, Set.mem_Ioi, not_le]
  rw [hset] at hc
  have hIoiReal : μ.real (Ici x) = μ.real (Ioi x) := by
    simp only [Measure.real_def, hIci]
  have hnegReal : μ.real (Iic (-x)) = μ.real (Ici x) := by
    simp only [Measure.real_def, hmeas]
  rw [pathlossNormalCDF, pathlossNormalCDF,
    ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
  rw [hnegReal, hIoiReal]
  linarith

lemma pathlossNormalCDF_zero : pathlossNormalCDF 0 = (1 : ℝ) / 2 := by
  have h := pathlossNormalCDF_neg 0
  simp only [neg_zero] at h
  linarith

/-- The first right-hand side of `theo:pathloss` as a function of `A = a√λ`:
`2Φ(A) - 1`. (TeX 2302–2303.) -/
noncomputable def pathlossRHSFirstOfA (A : ℝ) : ℝ :=
  2 * pathlossNormalCDF A - 1

lemma pathlossRHSFirstOfA_zero : pathlossRHSFirstOfA 0 = 0 := by
  simp [pathlossRHSFirstOfA, pathlossNormalCDF_zero]

lemma monotone_pathlossRHSFirstOfA : Monotone pathlossRHSFirstOfA := by
  intro A B hAB
  have h := pathlossNormalCDF_monotone hAB
  simp only [pathlossRHSFirstOfA]
  linarith

/-- The second right-hand side of `theo:pathloss` as a function of `A = a√λ`
and `u ≥ 0`: `Φ(A - u/(2A)) - e^u Φ(-A - u/(2A))`. (TeX 2304–2307.)

The formula is total in Lean; the intended domain is `A > 0`, where the
denominator `2A` is nonzero. -/
noncomputable def pathlossRHSSecondOfA (A u : ℝ) : ℝ :=
  pathlossNormalCDF (A - u / (2 * A)) -
    Real.exp u * pathlossNormalCDF (-A - u / (2 * A))

/-- At `u = 0` the second right-hand side collapses to the first. -/
lemma pathlossRHSSecondOfA_zero (A : ℝ) :
    pathlossRHSSecondOfA A 0 = pathlossRHSFirstOfA A := by
  simp only [pathlossRHSSecondOfA, pathlossRHSFirstOfA, zero_div, sub_zero,
    Real.exp_zero, one_mul]
  rw [pathlossNormalCDF_neg A]
  ring

lemma tendsto_pathlossRHSFirstOfA_atTop :
    Tendsto pathlossRHSFirstOfA atTop (𝓝 1) := by
  have h := tendsto_pathlossNormalCDF_atTop.const_mul (2 : ℝ)
  have h2 : Tendsto (fun A : ℝ => 2 * pathlossNormalCDF A - 1) atTop (𝓝 (2 * 1 - 1)) :=
    h.sub tendsto_const_nhds
  norm_num at h2
  change Tendsto (fun A : ℝ => 2 * pathlossNormalCDF A - 1) atTop (𝓝 1)
  exact h2

lemma tendsto_pathlossRHSSecondOfA_atTop (u : ℝ) :
    Tendsto (fun A : ℝ => pathlossRHSSecondOfA A u) atTop (𝓝 1) := by
  have harg1 : Tendsto (fun A : ℝ => A - u / (2 * A)) atTop atTop := by
    have hA : Tendsto (fun A : ℝ => A) atTop atTop := tendsto_id
    have hfrac : Tendsto (fun A : ℝ => u / (2 * A)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have hfrac' : Tendsto (fun A : ℝ => -(u / (2 * A))) atTop (𝓝 0) := by
      simpa using hfrac.neg
    simpa [sub_eq_add_neg] using hA.atTop_add hfrac'
  have harg2 : Tendsto (fun A : ℝ => -A - u / (2 * A)) atTop atBot := by
    have hneg : Tendsto (fun A : ℝ => -A) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_id
    have hfrac : Tendsto (fun A : ℝ => u / (2 * A)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have hfrac' : Tendsto (fun A : ℝ => -(u / (2 * A))) atTop (𝓝 0) := by
      simpa using hfrac.neg
    simpa [sub_eq_add_neg] using hneg.atBot_add hfrac'
  have h1 : Tendsto (fun A : ℝ => pathlossNormalCDF (A - u / (2 * A))) atTop (𝓝 1) :=
    tendsto_pathlossNormalCDF_atTop.comp harg1
  have h2 : Tendsto (fun A : ℝ => pathlossNormalCDF (-A - u / (2 * A))) atTop (𝓝 0) :=
    tendsto_pathlossNormalCDF_atBot.comp harg2
  have h2' : Tendsto (fun A : ℝ => Real.exp u * pathlossNormalCDF (-A - u / (2 * A)))
      atTop (𝓝 (Real.exp u * 0)) := h2.const_mul (Real.exp u)
  have h : Tendsto (fun A : ℝ => pathlossNormalCDF (A - u / (2 * A)) -
      Real.exp u * pathlossNormalCDF (-A - u / (2 * A))) atTop (𝓝 (1 - Real.exp u * 0)) :=
    h1.sub h2'
  have hzero : (1 : ℝ) - Real.exp u * 0 = 1 := by ring
  rw [hzero] at h
  simpa only [pathlossRHSSecondOfA] using h

/-! ## Extension to `λ = ∞` -/

/-- Extend a function `f : ℝ → ℝ` to `WithTop ℝ`, with value `L` at `⊤`.
No arithmetic is performed at `⊤`. -/
def extendAtTop (L : ℝ) (f : ℝ → ℝ) : WithTop ℝ → ℝ
  | ⊤ => L
  | (r : ℝ) => f r

@[simp] lemma extendAtTop_top (L : ℝ) (f : ℝ → ℝ) : extendAtTop L f ⊤ = L := rfl

@[simp] lemma extendAtTop_coe (L : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    extendAtTop L f (r : WithTop ℝ) = f r := rfl

/-- If `f` tends to `L` at `+∞`, then its extension to `WithTop ℝ` tends to `L`
at `⊤` in the order topology. -/
lemma tendsto_extendAtTop_atTop {L : ℝ} {f : ℝ → ℝ}
    (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (extendAtTop L f) (𝓝 (⊤ : WithTop ℝ)) (𝓝 L) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hf' : ∀ᶠ x in atTop, a < f x := (tendsto_order.1 hf).1 a ha
    obtain ⟨b, hb⟩ := eventually_atTop.1 hf'
    have hmem : Ioi (b : WithTop ℝ) ∈ 𝓝 (⊤ : WithTop ℝ) :=
      isOpen_Ioi.mem_nhds (WithTop.coe_lt_top b)
    refine Filter.mem_of_superset hmem ?_
    · intro y hy
      cases y with
      | top => simpa using ha
      | coe x =>
        simp only [Set.mem_Ioi, WithTop.coe_lt_coe] at hy
        simp only [Set.mem_ofPred_eq, extendAtTop_coe]
        exact hb x (le_of_lt hy)
  · intro a ha
    have hf' : ∀ᶠ x in atTop, f x < a := (tendsto_order.1 hf).2 a ha
    obtain ⟨b, hb⟩ := eventually_atTop.1 hf'
    have hmem : Ioi (b : WithTop ℝ) ∈ 𝓝 (⊤ : WithTop ℝ) :=
      isOpen_Ioi.mem_nhds (WithTop.coe_lt_top b)
    refine Filter.mem_of_superset hmem ?_
    · intro y hy
      cases y with
      | top => simpa using ha
      | coe x =>
        simp only [Set.mem_Ioi, WithTop.coe_lt_coe] at hy
        simp only [Set.mem_ofPred_eq, extendAtTop_coe]
        exact hb x (le_of_lt hy)

/-- `A = a√λ` on `(0, ∞]`, with value `⊤` at `λ = ⊤`.  For finite `λ`, the
real value is `a * Real.sqrt λ`. -/
noncomputable def pathlossA (a : ℝ) : WithTop ℝ → WithTop ℝ
  | ⊤ => ⊤
  | (r : ℝ) => ((a * Real.sqrt r : ℝ) : WithTop ℝ)

@[simp] lemma pathlossA_top (a : ℝ) : pathlossA a ⊤ = ⊤ := rfl

@[simp] lemma pathlossA_coe (a : ℝ) (r : ℝ) :
    pathlossA a (r : WithTop ℝ) = (a * Real.sqrt r : ℝ) := rfl

lemma pathlossA_coe_ne_top (a r : ℝ) : pathlossA a (r : WithTop ℝ) ≠ ⊤ := by
  simpa only [pathlossA_coe] using (WithTop.coe_ne_top (a := a * Real.sqrt r))

lemma pathlossA_pos {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    0 < a * Real.sqrt r :=
  mul_pos ha (Real.sqrt_pos.2 hr)

lemma pathloss_two_mul_ne_zero {A : ℝ} (hA : 0 < A) : 2 * A ≠ 0 := by positivity

lemma pathloss_two_mul_sqrt_ne_zero {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    2 * a * Real.sqrt r ≠ 0 := by positivity

/-- Finite-`λ` first right-hand side `2Φ(a√λ) - 1` for `λ > 0`. -/
noncomputable def pathlossRHSFirstFinite (a lam : ℝ) : ℝ :=
  pathlossRHSFirstOfA (a * Real.sqrt lam)

/-- Finite-`λ` second right-hand side
`Φ(A - u/(2A)) - e^u Φ(-A - u/(2A))` with `A = a√λ`, for `λ > 0`. -/
noncomputable def pathlossRHSSecondFinite (a u lam : ℝ) : ℝ :=
  pathlossRHSSecondOfA (a * Real.sqrt lam) u

/-- First right-hand side on `λ ∈ (0, ∞]`, extended by `1` at `λ = ⊤`. -/
noncomputable def pathlossRHSFirst (a : ℝ) (lam : WithTop ℝ) : ℝ :=
  extendAtTop 1 pathlossRHSFirstOfA (pathlossA a lam)

/-- Second right-hand side on `λ ∈ (0, ∞]`, extended by `1` at `λ = ⊤`. -/
noncomputable def pathlossRHSSecond (a u : ℝ) (lam : WithTop ℝ) : ℝ :=
  extendAtTop 1 (fun A => pathlossRHSSecondOfA A u) (pathlossA a lam)

@[simp] lemma pathlossRHSFirst_top (a : ℝ) : pathlossRHSFirst a ⊤ = 1 := rfl

@[simp] lemma pathlossRHSSecond_top (a u : ℝ) : pathlossRHSSecond a u ⊤ = 1 := rfl

@[simp] lemma pathlossRHSFirst_coe (a lam : ℝ) :
    pathlossRHSFirst a (lam : WithTop ℝ) = pathlossRHSFirstFinite a lam := rfl

@[simp] lemma pathlossRHSSecond_coe (a u lam : ℝ) :
    pathlossRHSSecond a u (lam : WithTop ℝ) = pathlossRHSSecondFinite a u lam := rfl

/-- Degenerate check `u = 0`: the extended second right-hand side equals the
extended first right-hand side, including at `λ = ⊤`. -/
lemma pathlossRHSSecond_zero (a : ℝ) (lam : WithTop ℝ) :
    pathlossRHSSecond a 0 lam = pathlossRHSFirst a lam := by
  cases lam using WithTop.recTopCoe with
  | top => simp
  | coe r => simp [pathlossRHSSecondFinite, pathlossRHSFirstFinite, pathlossRHSSecondOfA_zero]

lemma pathlossRHSSecondFinite_zero (a lam : ℝ) :
    pathlossRHSSecondFinite a 0 lam = pathlossRHSFirstFinite a lam := by
  simp [pathlossRHSSecondFinite, pathlossRHSFirstFinite, pathlossRHSSecondOfA_zero]

lemma pathlossRHSFirstOfA_mem_Icc (A : ℝ) :
    pathlossRHSFirstOfA A ∈ Icc (-1) 1 := by
  have h0 := pathlossNormalCDF_nonneg A
  have h1 := pathlossNormalCDF_le_one A
  simp only [pathlossRHSFirstOfA, Set.mem_Icc]
  constructor <;> linarith

lemma pathlossRHSFirst_mem_Icc (a : ℝ) (lam : WithTop ℝ) :
    pathlossRHSFirst a lam ∈ Icc (-1) 1 := by
  cases lam using WithTop.recTopCoe with
  | top => simp
  | coe r =>
    simpa [pathlossRHSFirstFinite] using pathlossRHSFirstOfA_mem_Icc (a * Real.sqrt r)

lemma tendsto_pathlossRHSFirstFinite_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (pathlossRHSFirstFinite a) atTop (𝓝 1) := by
  have h := tendsto_pathlossRHSFirstOfA_atTop.comp
    (Real.tendsto_sqrt_atTop.const_mul_atTop ha)
  change Tendsto (fun x => pathlossRHSFirstOfA (a * √x)) atTop (𝓝 1) at h
  change Tendsto (pathlossRHSFirstFinite a) atTop (𝓝 1)
  exact h

lemma tendsto_pathlossRHSSecondFinite_atTop {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Tendsto (pathlossRHSSecondFinite a u) atTop (𝓝 1) := by
  have h := (tendsto_pathlossRHSSecondOfA_atTop u).comp
    (Real.tendsto_sqrt_atTop.const_mul_atTop ha)
  change Tendsto (fun x => pathlossRHSSecondOfA (a * √x) u) atTop (𝓝 1) at h
  change Tendsto (pathlossRHSSecondFinite a u) atTop (𝓝 1)
  exact h

/-- Topological continuity of the extension at `λ = ⊤`: along any real sequence
`λ_N → +∞`, the extended right-hand sides tend to `1`. -/
lemma tendsto_pathlossRHSFirst_comp_atTop {a : ℝ} (ha : 0 < a) {l : ℕ → ℝ}
    (hl : Tendsto l atTop atTop) :
    Tendsto (fun N => pathlossRHSFirst a (l N : WithTop ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_pathlossRHSFirstFinite_atTop ha).comp hl
  simpa only [pathlossRHSFirst_coe, Function.comp_def] using h

lemma tendsto_pathlossRHSSecond_comp_atTop {a : ℝ} (ha : 0 < a) {l : ℕ → ℝ}
    (hl : Tendsto l atTop atTop) (u : ℝ) :
    Tendsto (fun N => pathlossRHSSecond a u (l N : WithTop ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_pathlossRHSSecondFinite_atTop ha u).comp hl
  simpa only [pathlossRHSSecond_coe, Function.comp_def] using h

/-- The parameter domain `(0, ∞]` of `theo:pathloss`. -/
def PathlossLambdaDomain (lam : WithTop ℝ) : Prop :=
  lam = ⊤ ∨ ∃ r : ℝ, 0 < r ∧ lam = (r : WithTop ℝ)

lemma pathlossLambdaDomain_top : PathlossLambdaDomain ⊤ := Or.inl rfl

lemma pathlossLambdaDomain_coe {r : ℝ} :
    PathlossLambdaDomain (r : WithTop ℝ) ↔ 0 < r := by
  constructor
  · rintro (h | ⟨s, hs, hsr⟩)
    · exact absurd h (WithTop.coe_ne_top)
    · have : r = s := WithTop.coe_injective hsr
      simpa [this] using hs
  · intro hr
    exact Or.inr ⟨r, hr, rfl⟩

lemma pathlossA_mem_domain {a : ℝ} (ha : 0 < a) {lam : WithTop ℝ}
    (hlam : PathlossLambdaDomain lam) :
    PathlossLambdaDomain (pathlossA a lam) := by
  rcases hlam with rfl | ⟨r, hr, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨a * Real.sqrt r, mul_pos ha (Real.sqrt_pos.2 hr), rfl⟩

/-- `PathlossRealizesLambda l lam` says the real sequence `l` realises the
limiting parameter `lam ∈ (0, ∞]`: it converges to `lam` when `lam` is finite,
and tends to `+∞` when `lam = ⊤`.  This avoids any arithmetic in `EReal`. -/
def PathlossRealizesLambda (l : ℕ → ℝ) : WithTop ℝ → Prop
  | ⊤ => Tendsto l atTop atTop
  | (r : ℝ) => Tendsto l atTop (𝓝 r)

@[simp] lemma pathlossRealizesLambda_top {l : ℕ → ℝ} :
    PathlossRealizesLambda l ⊤ ↔ Tendsto l atTop atTop := Iff.rfl

@[simp] lemma pathlossRealizesLambda_coe {l : ℕ → ℝ} (r : ℝ) :
    PathlossRealizesLambda l (r : WithTop ℝ) ↔ Tendsto l atTop (𝓝 r) := Iff.rfl

/-- The sequence `l` realises a parameter `lam` in the theorem domain `(0, ∞]`. -/
def PathlossRealizesLambdaPos (l : ℕ → ℝ) (lam : WithTop ℝ) : Prop :=
  PathlossLambdaDomain lam ∧ PathlossRealizesLambda l lam

lemma pathlossRealizesLambdaPos_top {l : ℕ → ℝ} :
    PathlossRealizesLambdaPos l ⊤ ↔ Tendsto l atTop atTop := by
  simp [PathlossRealizesLambdaPos, pathlossLambdaDomain_top]

lemma pathlossRealizesLambdaPos_coe {l : ℕ → ℝ} {r : ℝ} :
    PathlossRealizesLambdaPos l (r : WithTop ℝ) ↔ 0 < r ∧ Tendsto l atTop (𝓝 r) := by
  simp [PathlossRealizesLambdaPos, pathlossLambdaDomain_coe]

lemma pathlossRealizesLambdaPos_const {r : ℝ} (hr : 0 < r) :
    PathlossRealizesLambdaPos (fun _ : ℕ => r) (r : WithTop ℝ) := by
  rw [pathlossRealizesLambdaPos_coe]
  exact ⟨hr, tendsto_const_nhds⟩

lemma pathlossRealizesLambda_eventually_pos_of_top {l : ℕ → ℝ}
    (h : PathlossRealizesLambda l ⊤) :
    ∀ᶠ N in atTop, 0 < l N := by
  have h1 : ∀ᶠ N in atTop, (1 : ℝ) ≤ l N := tendsto_atTop.mp h 1
  filter_upwards [h1] with N hN
  linarith


lemma pathlossRealizesLambda_eventually_pos_of_coe {l : ℕ → ℝ} {r : ℝ}
    (h : PathlossRealizesLambda l (r : WithTop ℝ)) (hr : 0 < r) :
    ∀ᶠ N in atTop, 0 < l N :=
  h.eventually (Ioi_mem_nhds hr)

lemma pathlossRealizesLambdaPos_eventually_pos {l : ℕ → ℝ} {lam : WithTop ℝ}
    (h : PathlossRealizesLambdaPos l lam) :
    ∀ᶠ N in atTop, 0 < l N := by
  rcases h with ⟨hdom, hreal⟩
  rcases hdom with rfl | ⟨r, hr, rfl⟩
  · exact pathlossRealizesLambda_eventually_pos_of_top hreal
  · exact pathlossRealizesLambda_eventually_pos_of_coe hreal hr

lemma pathlossRHSFirst_comp_of_realizes_top {a : ℝ} (ha : 0 < a) {l : ℕ → ℝ}
    (hl : PathlossRealizesLambda l ⊤) :
    Tendsto (fun N => pathlossRHSFirst a (l N : WithTop ℝ)) atTop (𝓝 1) :=
  tendsto_pathlossRHSFirst_comp_atTop ha hl

lemma pathlossRHSSecond_comp_of_realizes_top {a : ℝ} (ha : 0 < a) {l : ℕ → ℝ}
    (hl : PathlossRealizesLambda l ⊤) (u : ℝ) :
    Tendsto (fun N => pathlossRHSSecond a u (l N : WithTop ℝ)) atTop (𝓝 1) :=
  tendsto_pathlossRHSSecond_comp_atTop ha hl u

/-- Abstract monotonicity lemma for `liminf` of real sequences: if `v ≤ u`
eventually, `v` is eventually bounded below and `u` is eventually bounded above,
then `liminf v ≤ liminf u`. -/
lemma le_liminf_of_eventually_le {u v : ℕ → ℝ} {l : ℝ}
    (h : ∀ᶠ n in atTop, v n ≤ u n)
    (hv : ∃ c, ∀ᶠ n in atTop, c ≤ v n)
    (hu : ∃ c, ∀ᶠ n in atTop, u n ≤ c)
    (hl : l ≤ Filter.liminf v atTop) :
    l ≤ Filter.liminf u atTop := by
  have hv' : atTop.IsBoundedUnder (fun x1 x2 => x2 ≤ x1) v :=
    isBoundedUnder_of_eventually_ge hv.choose_spec
  have hu' : atTop.IsCoboundedUnder (fun x1 x2 => x2 ≤ x1) u :=
    isCoboundedUnder_ge_of_eventually_le atTop hu.choose_spec
  exact hl.trans (Filter.liminf_le_liminf h hv' hu')

/-- If `v ≤ u` eventually, `v → l`, and `u` is eventually bounded above, then
`l ≤ liminf u`. -/
lemma le_liminf_of_tendsto_le {u v : ℕ → ℝ} {l : ℝ}
    (huv : ∀ᶠ n in atTop, v n ≤ u n)
    (hv : Tendsto v atTop (𝓝 l))
    (hu : ∃ c, ∀ᶠ n in atTop, u n ≤ c) :
    l ≤ Filter.liminf u atTop := by
  have hv_bdd : atTop.IsBoundedUnder (fun x1 x2 => x2 ≤ x1) v := by
    simpa using hv.isBoundedUnder_ge
  have hu' : atTop.IsCoboundedUnder (fun x1 x2 => x2 ≤ x1) u :=
    isCoboundedUnder_ge_of_eventually_le atTop hu.choose_spec
  rw [← hv.liminf_eq]
  exact Filter.liminf_le_liminf huv hv_bdd hu'

/-- Adding an eventually nonnegative bounded term does not lower `liminf`. -/
lemma le_liminf_add_of_nonneg {x y : ℕ → ℝ} {l c Cx Cy : ℝ}
    (hx_bdd : ∀ᶠ n in atTop, c ≤ x n ∧ x n ≤ Cx)
    (hy_bdd : ∀ᶠ n in atTop, 0 ≤ y n ∧ y n ≤ Cy)
    (hx : l ≤ Filter.liminf x atTop) :
    l ≤ Filter.liminf (fun n => x n + y n) atTop := by
  have hxy : ∀ᶠ n in atTop, x n ≤ x n + y n := by
    filter_upwards [hy_bdd] with n hn
    linarith [hn.1]
  have hx_ge : atTop.IsBoundedUnder (fun x1 x2 => x2 ≤ x1) x :=
    isBoundedUnder_of_eventually_ge (a := c)
      (by filter_upwards [hx_bdd] with n hn; exact hn.1)
  have hxy_cobdd : atTop.IsCoboundedUnder (fun x1 x2 => x2 ≤ x1)
      (fun n => x n + y n) := by
    refine isCoboundedUnder_ge_of_eventually_le atTop (x := Cx + Cy) ?_
    filter_upwards [hx_bdd, hy_bdd] with n hx' hy'
    linarith [hx'.2, hy'.2]
  exact hx.trans (Filter.liminf_le_liminf hxy hx_ge hxy_cobdd)


/-- A uniform eventual lower bound yields a `liminf` lower bound once the
sequence is eventually bounded above. -/
lemma le_liminf_of_eventually_ge {u : ℕ → ℝ} {l C : ℝ}
    (h : ∀ᶠ n in atTop, l ≤ u n)
    (hu : ∀ᶠ n in atTop, u n ≤ C) :
    l ≤ Filter.liminf u atTop := by
  have hcob : atTop.IsCoboundedUnder (fun x1 x2 => x2 ≤ x1) u :=
    isCoboundedUnder_ge_of_eventually_le atTop hu
  exact Filter.le_liminf_of_le hcob h

/-- If `x_N ≥ l - e_N` eventually with `e_N → 0` and `x_N` eventually bounded
above, then `l ≤ liminf x_N`. -/
lemma le_liminf_of_eventually_ge_sub_tendsto_zero {x e : ℕ → ℝ} {l C : ℝ}
    (hx : ∀ᶠ n in atTop, l - e n ≤ x n)
    (he : Tendsto e atTop (𝓝 0))
    (hx_bdd : ∀ᶠ n in atTop, x n ≤ C) :
    l ≤ Filter.liminf x atTop := by
  have hcob : atTop.IsCoboundedUnder (fun x1 x2 => x2 ≤ x1) x :=
    isCoboundedUnder_ge_of_eventually_le atTop hx_bdd
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hev : ∀ᶠ n in atTop, l - δ ≤ l - e n := by
    have hlt : ∀ᶠ n in atTop, e n < δ := (tendsto_order.1 he).2 δ hδ
    filter_upwards [hlt] with n hn
    linarith
  have hall : ∀ᶠ n in atTop, l - δ ≤ x n := by
    filter_upwards [hev, hx] with n hn hxn
    linarith
  have hle := Filter.le_liminf_of_le hcob hall
  linarith

end RieszChaos
