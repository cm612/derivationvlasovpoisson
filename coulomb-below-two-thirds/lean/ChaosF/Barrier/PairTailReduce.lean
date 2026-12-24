module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs

/-! # Section 13, B5 (pair tail): the geometric reduction of `PairStart` to `ClusterStart` with `k = 1`.

For `PairStart i j r R Rh w C₁ Z` with separation `d = ‖x_i - x_j‖`, the midpoint `x₀` and the unit direction `e` of
`x_i - x_j` satisfy `x_i = x₀ + (3ℓ/2) e`, `x_j = x₀ - (3ℓ/2) e` with `ℓ = d/3`, exactly.  The exterior event is
recentred at `x₀` with radius `Rh/2` and constant `4 C₁`.  Helpers prefixed `pt_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Topology

/-- The midpoint, the unit direction and half-length of a pair. -/
noncomputable def ptMid {N : ℕ} (i j : Fin N) (Z : Config N) : Pos :=
  (1 / 2 : ℝ) • ((Z i).1 + (Z j).1)

noncomputable def ptDir {N : ℕ} (i j : Fin N) (Z : Config N) : Pos :=
  ‖(Z i).1 - (Z j).1‖⁻¹ • ((Z i).1 - (Z j).1)

theorem pt_norm_dir {N : ℕ} {i j : Fin N} {Z : Config N} (hd : (Z i).1 ≠ (Z j).1) :
    ‖ptDir i j Z‖ = 1 := by
  unfold ptDir
  have h : ‖(Z i).1 - (Z j).1‖ ≠ 0 := by
    intro h0; exact hd (sub_eq_zero.1 (norm_eq_zero.1 h0))
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

theorem pt_mid_plus {N : ℕ} {i j : Fin N} {Z : Config N} (hd : (Z i).1 ≠ (Z j).1) :
    ptMid i j Z + (3 * (‖(Z i).1 - (Z j).1‖ / 3) / 2) • ptDir i j Z = (Z i).1 := by
  have h : ‖(Z i).1 - (Z j).1‖ ≠ 0 := by
    intro h0; exact hd (sub_eq_zero.1 (norm_eq_zero.1 h0))
  have hk : 3 * (‖(Z i).1 - (Z j).1‖ / 3) / 2 * ‖(Z i).1 - (Z j).1‖⁻¹ = (1 / 2 : ℝ) := by
    field_simp
  unfold ptMid ptDir
  rw [smul_smul, hk]
  module

theorem pt_mid_minus {N : ℕ} {i j : Fin N} {Z : Config N} (hd : (Z i).1 ≠ (Z j).1) :
    ptMid i j Z - (3 * (‖(Z i).1 - (Z j).1‖ / 3) / 2) • ptDir i j Z = (Z j).1 := by
  have h : ‖(Z i).1 - (Z j).1‖ ≠ 0 := by
    intro h0; exact hd (sub_eq_zero.1 (norm_eq_zero.1 h0))
  have hk : 3 * (‖(Z i).1 - (Z j).1‖ / 3) / 2 * ‖(Z i).1 - (Z j).1‖⁻¹ = (1 / 2 : ℝ) := by
    field_simp
  unfold ptMid ptDir
  rw [smul_smul, hk]
  module

theorem pt_sub_mid {N : ℕ} {i j : Fin N} {Z : Config N} :
    (Z i).1 - ptMid i j Z = (1 / 2 : ℝ) • ((Z i).1 - (Z j).1) := by
  unfold ptMid; module

theorem pt_norm_sub_mid {N : ℕ} {i j : Fin N} {Z : Config N} :
    ‖(Z i).1 - ptMid i j Z‖ = ‖(Z i).1 - (Z j).1‖ / 2 := by
  rw [pt_sub_mid, norm_smul]; norm_num; ring

/-- `ClusterStart` for the pair, with exact positions. -/
theorem pt_cluster {N : ℕ} {i j : Fin N} {r R Rh w C₁ δ : ℝ} {Z : Config N} (hr : 0 < r) (hδ : 0 ≤ δ)
    (hP : PairStart i j r R Rh w C₁ Z) :
    ClusterStart {i} {j} (ptMid i j Z) (ptDir i j Z) (‖(Z i).1 - (Z j).1‖ / 3) δ Z := by
  have hd : (Z i).1 ≠ (Z j).1 := by
    intro h0
    have := hP.2.2.2.1
    rw [h0, sub_self, norm_zero] at this
    linarith
  have hℓ : 0 ≤ ‖(Z i).1 - (Z j).1‖ / 3 := by positivity
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rw [Finset.mem_singleton] at hl
    subst hl
    rw [pt_mid_plus hd, sub_self, norm_zero]
    exact ⟨mul_nonneg hδ hℓ, hP.2.1⟩
  · rw [Finset.mem_singleton] at hl
    subst hl
    rw [pt_mid_minus hd, sub_self, norm_zero]
    exact ⟨mul_nonneg hδ hℓ, hP.2.2.1⟩

/-- The exterior event recentred at the midpoint, with radius `Rh/2` and constant `4 C₁`. -/
theorem pt_exterior {N : ℕ} {i j : Fin N} {r R Rh w C₁ : ℝ} {Z : Config N} (hr : 0 < r) (hrR : r < R)
    (hRh : R ≤ Rh) (hC₁ : 0 ≤ C₁) (hP : PairStart i j r R Rh w C₁ Z) :
    ExteriorStart ({i, j} : Finset (Fin N))ᶜ (N : ℝ) (ptMid i j Z) R (Rh / 2) w (4 * C₁) Z := by
  have hd1 : r ≤ ‖(Z i).1 - (Z j).1‖ := hP.2.2.2.1
  have hd2 : ‖(Z i).1 - (Z j).1‖ ≤ 2 * r := hP.2.2.2.2.1
  have hE := hP.2.2.2.2.2
  have hmid : ‖(Z i).1 - ptMid i j Z‖ ≤ r := by
    rw [pt_norm_sub_mid]; linarith
  -- for an exterior label, its distance to the midpoint is comparable to its distance to `Z i`
  have hgap : ∀ l ∈ ({i, j} : Finset (Fin N))ᶜ,
      ‖(Z l).1 - (Z i).1‖ - r ≤ ‖(Z l).1 - ptMid i j Z‖ ∧
      ‖(Z l).1 - ptMid i j Z‖ ≥ ‖(Z l).1 - (Z i).1‖ / 2 := by
    intro l hl
    have hl4 : 4 * Rh ≤ ‖(Z l).1 - (Z i).1‖ := hE.hole l hl
    have key : (Z l).1 - (Z i).1 - ((Z l).1 - ptMid i j Z) = ptMid i j Z - (Z i).1 := by abel
    have h1 := norm_sub_norm_le ((Z l).1 - (Z i).1) ((Z l).1 - ptMid i j Z)
    rw [key] at h1
    have h3 : ‖ptMid i j Z - (Z i).1‖ = ‖(Z i).1 - ptMid i j Z‖ := norm_sub_rev _ _
    rw [h3] at h1
    constructor
    · linarith
    · have hd2' : ‖(Z i).1 - (Z j).1‖ < ‖(Z l).1 - (Z i).1‖ := by nlinarith
      linarith
  refine ⟨fun l hl => hE.speed l hl, fun l hl => ?_, fun l hl m hm hlm => hE.spacing l hl m hm hlm, ?_, ?_⟩
  · have := (hgap l hl).1
    have hl4 : 4 * Rh ≤ ‖(Z l).1 - (Z i).1‖ := hE.hole l hl
    linarith
  · have hterm : ∀ l ∈ ({i, j} : Finset (Fin N))ᶜ,
        (‖(Z l).1 - ptMid i j Z‖ ^ 2)⁻¹ ≤ 4 * (‖(Z l).1 - (Z i).1‖ ^ 2)⁻¹ := by
      intro l hl
      have hA : 0 < ‖(Z l).1 - (Z i).1‖ := by
        have := hE.hole l hl
        have hRh0 : 0 < Rh := lt_of_lt_of_le (lt_trans hr hrR) hRh
        linarith
      have hB : ‖(Z l).1 - (Z i).1‖ / 2 ≤ ‖(Z l).1 - ptMid i j Z‖ := (hgap l hl).2
      have hB2 : (‖(Z l).1 - (Z i).1‖ ^ 2) / 4 ≤ ‖(Z l).1 - ptMid i j Z‖ ^ 2 := by nlinarith
      calc (‖(Z l).1 - ptMid i j Z‖ ^ 2)⁻¹ ≤ ((‖(Z l).1 - (Z i).1‖ ^ 2) / 4)⁻¹ :=
            inv_anti₀ (by positivity) hB2
        _ = 4 * (‖(Z l).1 - (Z i).1‖ ^ 2)⁻¹ := by rw [inv_div]; ring
    calc ∑ l ∈ ({i, j} : Finset (Fin N))ᶜ, (‖(Z l).1 - ptMid i j Z‖ ^ 2)⁻¹
        ≤ ∑ l ∈ ({i, j} : Finset (Fin N))ᶜ, 4 * (‖(Z l).1 - (Z i).1‖ ^ 2)⁻¹ :=
          Finset.sum_le_sum hterm
      _ = 4 * ∑ l ∈ ({i, j} : Finset (Fin N))ᶜ, (‖(Z l).1 - (Z i).1‖ ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ 4 * (C₁ * (N : ℝ)) := mul_le_mul_of_nonneg_left hE.sum_one (by norm_num)
      _ = 4 * C₁ * (N : ℝ) := by ring
  · have h2 := hE.sum_two
    have hN : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
    nlinarith [mul_nonneg hC₁ hN]

end ChaosF.BarrierProofs
