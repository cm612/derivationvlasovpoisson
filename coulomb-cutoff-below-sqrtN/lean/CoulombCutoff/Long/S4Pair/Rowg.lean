module

public import CoulombCutoff.Long.S4Pair.RowgAux

/-!
# rev3 §4.2: row norms of the primitives (`eq:rowg`, node B.4.4)

Realises `eq:rowg` (rev3 L1143-1151): for `l ∈ {τ, m}` (printed `l = τ, m`)
`N ‖|P^l| + l|B^l| + |g^l|‖_{row,1} ≼ l τ`, `N ‖h^l‖_{row,1} ≼ l`,
`N² ‖|P^l| + l|B^l|‖²_{row,2} ≼ l`, obtained by spatial integration of `eq:cap` (with `eq:two`).

Lean form: `PairDet` (deterministic kernel bounds, uniform in `t ∈ [0, T]`), `‖·‖_{row,q}` is
`rowNormQ q μ_t` with `μ_t = g_t dz`, in both orientations (L804-805); bounds are in `ℝ≥0∞`.
Differs from the paper: the explicit `L^σ` for `≼`; the proof (`RowgAux.lean`, `rowg_rows`) goes
through explicit symmetric majorants in the visit times `V_k` of the dyadic shells (visit radius
`3 r_k`) and bounds `‖g^l‖`, `‖h^l‖` through local Lipschitz constants of the shell primitives
instead of differentiating `eq:cap`.

Main declarations: `RowgStatement`, `rowg_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open scoped ENNReal

/-- **`eq:rowg`** (rev3 L1143-1151; B.4.4); see the module docstring. -/
def RowgStatement : Prop :=
  PairDet fun N σ C e t =>
    ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
      ENNReal.ofReal N * rowNormQ 1 (e.mu t) (fun z z' =>
        |e.primP N l t z z'| + l * |e.primB N l t z z'| + ‖e.gP N l t z z'‖) ≤
          ENNReal.ofReal (C * lScale N ^ σ * (l * tauLong e.β e.κ N)) ∧
      ENNReal.ofReal N * rowNormQ 1 (e.mu t) (fun z z' => ‖e.hP N l t z z'‖) ≤
          ENNReal.ofReal (C * lScale N ^ σ * l) ∧
      ENNReal.ofReal (N : ℝ) ^ 2 * rowNormQ 2 (e.mu t) (fun z z' =>
        |e.primP N l t z z'| + l * |e.primB N l t z z'|) ^ 2 ≤
          ENNReal.ofReal (C * lScale N ^ σ * l)

/-- **`eq:rowg`, first estimate** (rev3 L1143-1146):
`N ‖|P^l| + l|B^l| + |g^l|‖_{row,1} ≼ l τ`, `l ∈ {τ, m}`.  Projection of `rowg_rows`; idea: by linearity of the
primitives in the kernel and `K^τ = ∑_k S_k` (`shellKernelLong_sum`) one has pointwise
`|P^l| + l|B^l| ≤ ∑_k (|P^l_{S_k}| + l|B^l_{S_k}| + centring_k)`, and (Lipschitz argument, `K_ε`
has a kink) `‖g^l‖ ≤ ∑_k (L_k + centring grad_k)` with the explicit shell bounds of `cap_bound_long`
(`≼ 1/(N r_k ⟨u⟩)` and `l/(N r_k²)` on the visit set, `≼ l r_k/N` for the centring).  The spatial
integral of the visit-set majorants (Tonelli in `s`; the push-forward of `μ_t` under the path is
`μ_{t+s}`, whose `x`-marginal has density `≲ 1` and whose `v`-marginal decays by `eq:two`) gives
`N ∫ (majorant_k) dμ_t ≼ l r_k` for each shell and each orientation; the centring costs and the
shell radii sum geometrically (`∑ r_k ≤ 8τ`, `≲ log N` shells absorbed in `L^σ`). -/
theorem rowg_PBg_row : PairDet fun N σ C e t =>
    ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
      ENNReal.ofReal N * rowNormQ 1 (e.mu t) (fun z z' =>
        |e.primP N l t z z'| + l * |e.primB N l t z z'| + ‖e.gP N l t z z'‖) ≤
          ENNReal.ofReal (C * lScale N ^ σ * (l * tauLong e.β e.κ N)) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C, N₀, h⟩ := rowg_rows ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  exact ⟨C, N₀, fun f φ N Kε ob hS hN t ht l hl => (h f φ N Kε ob hS hN t ht l hl).1⟩

/-- **`eq:rowg`, second estimate** (rev3 L1146-1147): `N ‖h^l‖_{row,1} ≼ l`.
Projection of `rowg_rows`; idea: as `rowg_PBg_row` with the `h^l` clauses of `cap_bound_long`
(`‖h^l‖ ≼ 1/(N r²)` on the visit set, i.e. `l ‖h^l‖`-shells of size `1/(N r^2) · l r³`). -/
theorem rowg_h_row : PairDet fun N σ C e t =>
    ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
      ENNReal.ofReal N * rowNormQ 1 (e.mu t) (fun z z' => ‖e.hP N l t z z'‖) ≤
          ENNReal.ofReal (C * lScale N ^ σ * l) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C, N₀, h⟩ := rowg_rows ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  exact ⟨C, N₀, fun f φ N Kε ob hS hN t ht l hl => (h f φ N Kε ob hS hN t ht l hl).2.1⟩

/-- **`eq:rowg`, third estimate** (rev3 L1147-1151):
`N² ‖|P^l| + l|B^l|‖²_{row,2} ≼ l`.  Projection of `rowg_rows`; idea: per shell, (sup of the pointwise cap)
× (`L¹` row bound of `rowg_PBg_row`) bounds the squared `L²` norm; Cauchy-Schwarz over the
`≲ log N` shells. -/
theorem rowg_sq_row : PairDet fun N σ C e t =>
    ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
      ENNReal.ofReal (N : ℝ) ^ 2 * rowNormQ 2 (e.mu t) (fun z z' =>
        |e.primP N l t z z'| + l * |e.primB N l t z z'|) ^ 2 ≤
          ENNReal.ofReal (C * lScale N ^ σ * l) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C, N₀, h⟩ := rowg_rows ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  exact ⟨C, N₀, fun f φ N Kε ob hS hN t ht l hl => (h f φ N Kε ob hS hN t ht l hl).2.2⟩

/-- rev3 `eq:rowg` (L1143-1151; B.4.4). Route: integrate `eq:cap` over dyadic shells; the three
estimates `rowg_PBg_row`, `rowg_h_row`, `rowg_sq_row` (projections of `rowg_rows`); this is their
conjunction with the maximum constant. -/
theorem rowg_bound : RowgStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₁, N₁, h₁⟩ := rowg_PBg_row ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₂, N₂, h₂⟩ := rowg_h_row ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₃, N₃, h₃⟩ := rowg_sq_row ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  refine ⟨max C₁ (max C₂ C₃), max N₁ (max N₂ N₃), fun f φ N Kε ob hS hN t ht l hl => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hN₁, hN₂, hN₃⟩ := hN
  have hL : 0 ≤ lScale N ^ σ := Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) _
  have hτ : 0 ≤ tauLong β κ N :=
    Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) _
  have hl0 : 0 ≤ l := by
    rcases hl with rfl | rfl
    · exact Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) _
    · exact hτ
  refine ⟨(h₁ f φ N Kε ob hS hN₁ t ht l hl).trans (ENNReal.ofReal_le_ofReal ?_),
    (h₂ f φ N Kε ob hS hN₂ t ht l hl).trans (ENNReal.ofReal_le_ofReal ?_),
    (h₃ f φ N Kε ob hS hN₃ t ht l hl).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hL)
      (mul_nonneg hl0 hτ)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hL) hl0
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hL) hl0

end CoulombCutoff
