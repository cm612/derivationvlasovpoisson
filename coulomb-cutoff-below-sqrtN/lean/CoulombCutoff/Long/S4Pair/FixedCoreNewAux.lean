module

public import CoulombCutoff.Long.S4Pair.FixedCoreDefs

/-!
# Helpers for the union bound of `fixedCore_newGood` (node B.2.1 (b))

Elementary facts used by `Long/S4Pair/FixedCoreNew.lean`: non-negativity of the scales, the
monotonicity `C L^{-c₁} ≤ K L^{-c₂}` and `C L^σ y ≤ K L^σ y`, and the measure bookkeeping of a
union of twelve exceptional sets.  This module realises no numbered statement of the paper.

Main declarations: `fixedCoreNew_mono_p`, `fixedCoreNew_mono_sigma`, `fixedCoreNew_union12`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

theorem fixedCoreNew_lScale_nonneg (N : ℕ) : 0 ≤ lScale N := by
  unfold lScale; positivity

theorem fixedCoreNew_tauLong_nonneg (β κ : ℝ) (N : ℕ) : 0 ≤ tauLong β κ N :=
  Real.rpow_nonneg (fixedCoreNew_lScale_nonneg N) _

theorem fixedCoreNew_mLong_nonneg (β κ : ℝ) (N : ℕ) : 0 ≤ mLong β κ N :=
  Real.rpow_nonneg (fixedCoreNew_lScale_nonneg N) _

theorem fixedCoreNew_D0Long_nonneg (κ : ℝ) (N : ℕ) : 0 ≤ D0Long κ N :=
  Real.rpow_nonneg (fixedCoreNew_lScale_nonneg N) _

theorem fixedCoreNew_AStarLong_nonneg (β κ : ℝ) (N : ℕ) : 0 ≤ AStarLong β κ N :=
  Real.rpow_nonneg (fixedCoreNew_lScale_nonneg N) _

theorem fixedCoreNew_M1Long_nonneg (β : ℝ) (N : ℕ) : 0 ≤ M1Long β N :=
  Real.rpow_nonneg (fixedCoreNew_lScale_nonneg N) _

theorem fixedCoreNew_MLong_nonneg (β : ℝ) (N : ℕ) : 0 ≤ MLong β N := by
  unfold MLong; positivity

theorem fixedCoreNew_cutoffScale_nonneg (β : ℝ) (N : ℕ) : 0 ≤ cutoffScale β N := by
  unfold cutoffScale; positivity

theorem fixedCoreNew_pLong_nonneg (β κ : ℝ) (N : ℕ) : 0 ≤ pLong β κ N :=
  Real.rpow_nonneg (fixedCoreNew_lScale_nonneg N) _

/-- `x ≤ C L^{-c₁} p` implies `x ≤ K L^{-c₂} p` for `C ≤ K`, `0 ≤ K`, `c₂ ≤ c₁`, `N ≥ 1`. -/
theorem fixedCoreNew_mono_p {x C K c₁ c₂ p : ℝ} {N : ℕ} (hN : 1 ≤ N) (hK : C ≤ K) (hK0 : 0 ≤ K)
    (hc : c₂ ≤ c₁) (hp : 0 ≤ p) (h : x ≤ C * lScale N ^ (-c₁) * p) :
    x ≤ K * lScale N ^ (-c₂) * p := by
  have hL : 1 ≤ lScale N := fixedCore_one_le_lScale hN
  have h1 : lScale N ^ (-c₁) ≤ lScale N ^ (-c₂) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have h0 : 0 ≤ lScale N ^ (-c₁) := Real.rpow_nonneg (fixedCoreNew_lScale_nonneg N) _
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hp)
  calc C * lScale N ^ (-c₁) ≤ K * lScale N ^ (-c₁) := mul_le_mul_of_nonneg_right hK h0
    _ ≤ K * lScale N ^ (-c₂) := mul_le_mul_of_nonneg_left h1 hK0

/-- `x ≤ C L^σ y` implies `x ≤ K L^σ y` for `C ≤ K`, `y ≥ 0`. -/
theorem fixedCoreNew_mono_sigma {x C K σ y : ℝ} {N : ℕ} (hK : C ≤ K) (hy : 0 ≤ y)
    (h : x ≤ C * lScale N ^ σ * y) : x ≤ K * lScale N ^ σ * y := by
  have h0 : 0 ≤ lScale N ^ σ := Real.rpow_nonneg (fixedCoreNew_lScale_nonneg N) _
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK h0) hy)

/-- The `p`-free version for the absolute rows: `x ≤ C L^σ y`, `y ≤ L^{-c₁}`, `0 ≤ C' `. -/
theorem fixedCoreNew_mono_rows {x C K c₁ c₂ σ y : ℝ} {N : ℕ} (hN : 1 ≤ N) (hK : C ≤ K)
    (hK0 : 0 ≤ K) (hc : c₂ ≤ c₁) (hy0 : 0 ≤ y) (hy : y ≤ lScale N ^ (-c₁))
    (h : x ≤ C * lScale N ^ σ * y) : x ≤ K * lScale N ^ σ * lScale N ^ (-c₂) := by
  have hL : 1 ≤ lScale N := fixedCore_one_le_lScale hN
  have h1 : lScale N ^ (-c₁) ≤ lScale N ^ (-c₂) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have h0 : 0 ≤ lScale N ^ σ := Real.rpow_nonneg (fixedCoreNew_lScale_nonneg N) _
  refine (fixedCoreNew_mono_sigma hK hy0 h).trans ?_
  exact mul_le_mul_of_nonneg_left (hy.trans h1) (mul_nonneg hK0 h0)

/-- A configuration outside the exceptional set `{Occ ∧ ¬ P}` satisfies `P` if `Occ` holds. -/
theorem fixedCoreNew_good_of_notMem {X : Type*} {Occ P : X → Prop} {Z : X} (hocc : Occ Z)
    (h : Z ∉ {Z | Occ Z ∧ ¬ P Z}) : P Z :=
  Classical.byContradiction fun hP => h ⟨hocc, hP⟩

/-- Measure of a union of two sets. -/
theorem fixedCoreNew_union2 {X : Type*} {m : MeasurableSpace X} (μ : Measure X) {a b : Set X}
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : μ a ≤ ENNReal.ofReal x)
    (hb : μ b ≤ ENNReal.ofReal y) : μ (a ∪ b) ≤ ENNReal.ofReal (x + y) := by
  rw [ENNReal.ofReal_add hx hy]
  exact (measure_union_le a b).trans (add_le_add ha hb)

/-- Measure of a union of twelve sets, each of measure `≤ q`. -/
theorem fixedCoreNew_union12 {X : Type*} {m : MeasurableSpace X} (μ : Measure X)
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : Set X} {q : ℝ} (hq : 0 ≤ q)
    (h0 : μ s0 ≤ ENNReal.ofReal q) (h1 : μ s1 ≤ ENNReal.ofReal q)
    (h2 : μ s2 ≤ ENNReal.ofReal q) (h3 : μ s3 ≤ ENNReal.ofReal q)
    (h4 : μ s4 ≤ ENNReal.ofReal q) (h5 : μ s5 ≤ ENNReal.ofReal q)
    (h6 : μ s6 ≤ ENNReal.ofReal q) (h7 : μ s7 ≤ ENNReal.ofReal q)
    (h8 : μ s8 ≤ ENNReal.ofReal q) (h9 : μ s9 ≤ ENNReal.ofReal q)
    (h10 : μ s10 ≤ ENNReal.ofReal q) (h11 : μ s11 ≤ ENNReal.ofReal q) :
    μ (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 ∪ s7 ∪ s8 ∪ s9 ∪ s10 ∪ s11) ≤
      ENNReal.ofReal (12 * q) := by
  have e1 := fixedCoreNew_union2 μ hq hq h0 h1
  have e2 := fixedCoreNew_union2 μ (by positivity) hq e1 h2
  have e3 := fixedCoreNew_union2 μ (by positivity) hq e2 h3
  have e4 := fixedCoreNew_union2 μ (by positivity) hq e3 h4
  have e5 := fixedCoreNew_union2 μ (by positivity) hq e4 h5
  have e6 := fixedCoreNew_union2 μ (by positivity) hq e5 h6
  have e7 := fixedCoreNew_union2 μ (by positivity) hq e6 h7
  have e8 := fixedCoreNew_union2 μ (by positivity) hq e7 h8
  have e9 := fixedCoreNew_union2 μ (by positivity) hq e8 h9
  have e10 := fixedCoreNew_union2 μ (by positivity) hq e9 h10
  have e11 := fixedCoreNew_union2 μ (by positivity) hq e10 h11
  convert e11 using 2
  ring

/-- `L = N^{1/42} → ∞`. -/
theorem fixedCoreNew_tendsto_lScale : Tendsto (fun N : ℕ => lScale N) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 42)).comp tendsto_natCast_atTop_atTop

/-- `p = L^a → ∞` (`β ≥ 1/2`, `κ ≥ 0`). -/
theorem fixedCoreNew_tendsto_pLong {β κ : ℝ} (hβ : 1 / 2 ≤ β) (hκ : 0 ≤ κ) :
    Tendsto (fun N : ℕ => pLong β κ N) atTop atTop := by
  have ha : 0 < aExp β κ := by
    unfold aExp aZero aStar yExp
    have : 0 < (42 + 4 * (42 * β - 21)) / 11 := by
      apply div_pos _ (by norm_num); nlinarith
    have := le_max_left ((42 + 4 * (42 * β - 21)) / 11) ((29 * (42 * β - 21) - 21) / 10)
    linarith
  have h1 : Tendsto (fun N : ℕ => lScale N) atTop atTop := by
    unfold lScale
    exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_atTop ha).comp h1

end CoulombCutoff
