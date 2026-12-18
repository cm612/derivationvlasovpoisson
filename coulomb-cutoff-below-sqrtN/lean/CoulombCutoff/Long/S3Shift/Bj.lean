module

public import CoulombCutoff.Long.S3Shift.Defs
public import CoulombCutoff.Long.S3Shift.Two
public import CoulombCutoff.Long.S3Shift.BjGeneric
public import CoulombCutoff.Infra.Probability.Norms

/-!
# Row norms of `b = B + J`: `eq:bj` (rev3 §3.2)

Realises `eq:bj` of rev3 (L983-989, R3.3.5; node B.3.5): with `b_{ik} = B_{ik} + J_{ik}`,
`N ‖b‖_{row,1} ≾ m²`, `N² ‖b‖²_{row,2} ≾ m³/ε²`, `N² ‖B‖²_{row,2} ≾ m`. Route: spatial
integration and `eq:two` ("e.g. integrate `m² (ε + |s - s'|)^{-3}` on `[0, m]²` for `J²`").

Lean form: row norms are taken with respect to `μ = μ_t = g_t dz` of the *pair kernels*
`bPair + jPair`, `bPair` (functions of two phase points). A row norm is "a norm in one variable
uniformly in the other, in both orientations" (L802-803): both `B` and `J` are symmetric in the
two points (they depend on `|R_{-s}|` only), so the orientation does not matter and Stage A's
`rowNorm` (`L²`, `sup_z ‖H(z, ·)‖_{L²(μ)}`) serves for `row,2`; `rowNormOne` is the `L¹`
analogue (`sup_z ∫ |H(z, z')| dμ(z')`, in `ℝ≥0∞`). The bounds are deterministic (no exceptional
set); `≾` is `C_σ L^σ` for each `σ > 0` (D16); `N ≥ N₀(σ)`; `t ∈ [0, T]`; `Cb > 0` arbitrary.

The three bounds are the case `a = 4` of `bjR_row_one`, `bjR_row_two_b`, `bjR_row_two_B`
(`BjGeneric.lean`, support radius `a m`; `bPair = bPairR 4`, `jPair = jPairR 4` by `rfl`); the
parameter lemmas `lScale_one_le`, `gammaExp_le_eExp`, `mLong_le_tauLong`, `cutoffScale_le_mLong`
live there as well.

Main declarations: `rowNormOne`, `bj_row_bounds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-- `‖H‖_{row,1} = sup_z ∫ |H(z, z')| dμ(z')` in `ℝ≥0∞` (rev3 L802-803; B.3.5). -/
noncomputable def rowNormOne {α : Type*} [MeasurableSpace α] (μ : Measure α) (H : α → α → ℝ) :
    ℝ≥0∞ :=
  ⨆ z, ∫⁻ z', ‖H z z'‖ₑ ∂μ

/-- **`eq:bj`, first bound** (rev3 L983-989; B.3.5): `N ‖b‖_{row,1} ≾ m²`. Route: Tonelli in `(s, z')` then the single-time bound `∫ 1_{|R_{-s}| ≤ 4m} k_j(-s) dμ(z') ≲ L^σ m^{3-j}` for `s ∈ [0, m]`, `j = 2, 3` (push `μ_t` forward by `φ_{t-s,t}` (`AvgCtx.map_pathAt_ref`), `path_ball_mass_gen`, dyadic layers `r_i = 2^i ε ≤ 8 m`, so `m ≤ τ` (`mLong_le_tauLong`) and the sum has `≲ log N ≲ L^σ` terms; `j = 3`: each layer `≲ 1`; `j = 2`: geometric sum `≲ m`). Proof: the case `a = 4` of `bjR_row_one` (`BjGeneric.lean`). -/
theorem bj_row_one :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ σ : ℝ, 0 < σ → ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      (let c' := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ
       let μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t
       let B := c'.bPair Cb (cutoffScale β N) N (mLong β κ N) t
       let b := fun z z' => B z z' + c'.jPair Cb (cutoffScale β N) N (mLong β κ N) t z z'
       (N : ℝ≥0∞) * rowNormOne μ b ≤ ENNReal.ofReal (Cσ * lScale N ^ σ * mLong β κ N ^ 2)) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  obtain ⟨Cσ, N₀, h⟩ :=
    bjR_row_one 4 (by norm_num) ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  refine ⟨Cσ, N₀, fun f φ hsol N hN t ht => ?_⟩
  dsimp only
  unfold rowNormOne
  rw [ENNReal.mul_iSup]
  exact iSup_le fun z => h f φ hsol N hN t ht z

/-- **`eq:bj`, second bound** (rev3 L983-989; B.3.5): `N² ‖b‖²_{row,2} ≾ m³/ε²`. Route: `‖b(z, ·)‖_{L²(μ)} ≤ ‖B(z,·)‖ + ‖J(z,·)‖` (Minkowski), expand the square as a double integral over `(s, s') ∈ [0, m]²` and use `two_time_integral_long` (window `|s| ≤ m ≤ τ ≤ 2 τ log² N`) with `(ε + |s - s'|)^{3-j-l}` for `j, l ∈ {2, 3}`; `∬_{[0,m]²} (ε + |s - s'|)^{-3} ≤ 2 m ε^{-2}`, `∬ (ε + |s-s'|)^{-2} ≤ 2 m ε^{-1}`, `∬ (ε + |s-s'|)^{-1} ≲ m log N`, and `ε ≤ m` (`cutoffScale_le_mLong`) so that all terms are `≲ L^σ m³/ε²` (the `J²` term dominates: `m² · m ε^{-2}`). Proof: the case `a = 4` of `bjR_row_two_b` (`BjGeneric.lean`; there the terms `j + l ≤ 5` use the crude bound `∬ (ε + |s - s'|)^{-p} ≤ m² ε^{-p}`). -/
theorem bj_row_two_b :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ σ : ℝ, 0 < σ → ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      (let c' := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ
       let μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t
       let B := c'.bPair Cb (cutoffScale β N) N (mLong β κ N) t
       let b := fun z z' => B z z' + c'.jPair Cb (cutoffScale β N) N (mLong β κ N) t z z'
       (N : ℝ≥0∞) ^ 2 * rowNorm μ b ^ 2 ≤
         ENNReal.ofReal (Cσ * lScale N ^ σ * (mLong β κ N ^ 3 / cutoffScale β N ^ 2))) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  obtain ⟨Cσ, N₀, h⟩ := bjR_row_two_b 4 ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  refine ⟨Cσ, N₀, fun f φ hsol N hN t ht => ?_⟩
  dsimp only
  exact mul_rowNorm_sq_le _ _ fun z => h f φ hsol N hN t ht z

/-- **`eq:bj`, third bound** (rev3 L983-989; B.3.5): `N² ‖B‖²_{row,2} ≾ m`. Route: as `bj_row_two_b` for the `B` kernel only: `∬_{[0,m]²} (ε + |s-s'|)^{-1} ds ds' ≲ m log N`, `j = l = 2` in `two_time_integral_long`. Proof: the case `a = 4` of `bjR_row_two_B` (`BjGeneric.lean`). -/
theorem bj_row_two_B :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ σ : ℝ, 0 < σ → ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      (let c' := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ
       let μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t
       let B := c'.bPair Cb (cutoffScale β N) N (mLong β κ N) t
       let b := fun z z' => B z z' + c'.jPair Cb (cutoffScale β N) N (mLong β κ N) t z z'
       (N : ℝ≥0∞) ^ 2 * rowNorm μ B ^ 2 ≤ ENNReal.ofReal (Cσ * lScale N ^ σ * mLong β κ N)) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  obtain ⟨Cσ, N₀, h⟩ := bjR_row_two_B 4 ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  refine ⟨Cσ, N₀, fun f φ hsol N hN t ht => ?_⟩
  dsimp only
  exact mul_rowNorm_sq_le _ _ fun z => h f φ hsol N hN t ht z

/-- **`eq:bj`** (rev3 L983-989, R3.3.5; B.3.5). -/
theorem bj_row_bounds :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ σ : ℝ, 0 < σ → ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      (let c' := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ
       let μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t
       let B := c'.bPair Cb (cutoffScale β N) N (mLong β κ N) t
       let b := fun z z' => B z z' + c'.jPair Cb (cutoffScale β N) N (mLong β κ N) t z z'
       (N : ℝ≥0∞) * rowNormOne μ b ≤ ENNReal.ofReal (Cσ * lScale N ^ σ * mLong β κ N ^ 2) ∧
       (N : ℝ≥0∞) ^ 2 * rowNorm μ b ^ 2 ≤
         ENNReal.ofReal (Cσ * lScale N ^ σ * (mLong β κ N ^ 3 / cutoffScale β N ^ 2)) ∧
       (N : ℝ≥0∞) ^ 2 * rowNorm μ B ^ 2 ≤ ENNReal.ofReal (Cσ * lScale N ^ σ * mLong β κ N)) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  obtain ⟨C1, N1, h1⟩ := bj_row_one ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  obtain ⟨C2, N2, h2⟩ := bj_row_two_b ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  obtain ⟨C3, N3, h3⟩ := bj_row_two_B ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  refine ⟨max C1 (max C2 C3), max (max N1 (max N2 N3)) 1, ?_⟩
  intro f φ hsol N hN t ht
  have hN1 : N1 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N2 ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hN
  have hN3 : N3 ≤ N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hN
  have hNp : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hNp
  have hl : 0 ≤ lScale N ^ σ := Real.rpow_nonneg (Real.rpow_nonneg hNpos.le _) _
  have hm : 0 ≤ mLong β κ N := Real.rpow_nonneg (Real.rpow_nonneg hNpos.le _) _
  have he : 0 ≤ cutoffScale β N := Real.rpow_nonneg hNpos.le _
  have c1 : C1 ≤ max C1 (max C2 C3) := le_max_left _ _
  have c2 : C2 ≤ max C1 (max C2 C3) := (le_max_left _ _).trans (le_max_right _ _)
  have c3 : C3 ≤ max C1 (max C2 C3) := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨a1, a2, a3⟩ : _ ∧ _ ∧ _ := And.intro (h1 f φ hsol N hN1 t ht)
    (And.intro (h2 f φ hsol N hN2 t ht) (h3 f φ hsol N hN3 t ht))
  refine ⟨a1.trans ?_, a2.trans ?_, a3.trans ?_⟩ <;> refine ENNReal.ofReal_le_ofReal ?_
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c1 hl) (pow_nonneg hm 2)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c2 hl) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c3 hl) hm

end CoulombCutoff
