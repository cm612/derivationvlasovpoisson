module

public import CoulombCutoff.Long.S4Pair.Visit

/-!
# rev3 §4.3: pairs with `Z^* ≥ 1` (node B.4.7)

Realises the count of L1195-1207: a pair with `Z^* ≥ 1` visits a dyadic radius
`ε ≤ r ≼ (N A_*)^{-1/2}` with `|u| ≼ U_r := (N m r A_*)^{-1}`; a mesh of step `r/U_r` and the
phase density bound give conditional probability `≼ U_r³ r² (r + m U_r)` given either particle;
`N²` times the sum over `r` is `≼ (N² m³ ε² A_*⁴)⁻¹ = L^{a_0 + 8κ} ≪ p`; Lemma `forest`
(B.2.5) bounds the number of such labels by `O(p)`.

Lean form: four claims.  `bad_pair_visits`: deterministic, `Z^*(z,z') ≥ 1` implies the dyadic
visit (`r = 2^k ε`, visit within `2r`, in `|s| ≤ m log²N`); `bad_pair_prob`: for each `z`, the
`μ_t`-measure of such `z'` is `≤ C L^σ U³ r² (r + m U)`, `U = U_r`; `bad_pair_exponent`:
`(N² m³ ε² A_*⁴)⁻¹ = L^{a_0 + 8κ}` and it is `< p`'s exponent; `bad_pairs_count`: with parameter
`A` on `eq:occ`, `#{i : ∃ k ≠ i, Z^*_{ik} ≥ 1} ≤ C_A L^σ p`.
Differs from the paper: "visit to radius `r`" is `|R_s| ≤ 2r` (support of a dyadic shell), "`≼`"
is `≤ C L^σ`; the probability bound is stated for the visit event (not the conditional law).

Main declarations: `bad_pair_visits`, `bad_pair_prob`, `bad_pair_exponent`, `bad_pairs_count`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `U_r = (N m r A_*)⁻¹` (L1198). -/
noncomputable def UrLong (β κ : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  ((N : ℝ) * mLong β κ N * r * AStarLong β κ N)⁻¹

/-- A pair with `Z^* ≥ 1` visits a dyadic radius with `|u| ≼ U_r` (rev3 L1195-1199; B.4.7). -/
def BadPairVisitsStatement : Prop :=
  PairDet fun N σ C e t =>
    ∀ z z' : Phase, 1 ≤ e.Zstar N t z z' →
      ∃ k : ℕ, shellScaleLong e.β N k ≤
          C * lScale N ^ σ * ((N : ℝ) * AStarLong e.β e.κ N) ^ (-(1 / 2 : ℝ)) ∧
        (∃ s ∈ Set.Icc (-(mLong e.β e.κ N * Real.log N ^ 2)) (mLong e.β e.κ N * Real.log N ^ 2),
          ‖e.ctx.relPos t s z z'‖ ≤ 2 * shellScaleLong e.β N k) ∧
        ‖z.2 - z'.2‖ ≤ C * lScale N ^ σ * UrLong e.β e.κ N (shellScaleLong e.β N k)

/-- rev3 L1195-1199 (B.4.7). Route: `eq:projection`. -/
theorem bad_pair_visits : BadPairVisitsStatement := by
  sorry

/-- Conditional probability of such a visit, given one particle (rev3 L1199-1203; B.4.7). -/
def BadPairProbStatement : Prop :=
  PairDet fun N σ C e t =>
    ∀ z : Phase, ∀ k : ℕ,
      e.mu t {z' | (∃ s ∈ Set.Icc (-(mLong e.β e.κ N * Real.log N ^ 2))
            (mLong e.β e.κ N * Real.log N ^ 2),
          ‖e.ctx.relPos t s z z'‖ ≤ 2 * shellScaleLong e.β N k) ∧
        ‖z.2 - z'.2‖ ≤ C * lScale N ^ σ * UrLong e.β e.κ N (shellScaleLong e.β N k)} ≤
      ENNReal.ofReal (C * lScale N ^ σ *
        (UrLong e.β e.κ N (shellScaleLong e.β N k) ^ 3 * shellScaleLong e.β N k ^ 2 *
          (shellScaleLong e.β N k +
            mLong e.β e.κ N * UrLong e.β e.κ N (shellScaleLong e.β N k))))

/-- rev3 L1199-1203 (B.4.7). Route: mesh of step `r/U_r`, phase density bound. -/
theorem bad_pair_prob : BadPairProbStatement := by
  sorry

/-- `(N² m³ ε² A_*⁴)⁻¹ = L^{a_0 + 8κ} ≪ p` (rev3 L1203-1205; B.4.7), for `β ∈ [1/2, 14/25]`. -/
theorem bad_pair_exponent {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 2 ≤ N) :
    ((N : ℝ) ^ 2 * mLong β κ N ^ 3 * cutoffScale β N ^ 2 * AStarLong β κ N ^ 4)⁻¹ =
        lScale N ^ (aZero β + 8 * κ) ∧ aZero β + 8 * κ < aExp β κ := by
  sorry

/-- **Number of labels with `Z^* ≥ 1`** (rev3 L1205-1207; B.4.7): with parameter `A` on `eq:occ`,
`#{i : ∃ k ≠ i, Z^*_{ik} ≥ 1} ≤ C_A L^σ p`. -/
def BadPairsCountStatement : Prop :=
  PairFixedTime fun N σ _ _ _ CA e t Z =>
    (((Finset.univ : Finset (Fin N)).filter
      (fun i => ∃ k, k ≠ i ∧ 1 ≤ e.Zstar N t (Z i) (Z k))).card : ℝ) ≤
        CA * lScale N ^ σ * pLong e.β e.κ N

/-- rev3 L1205-1207 (B.4.7). Route: Lemma `forest` (B.2.5) and the two claims above. -/
theorem bad_pairs_count : BadPairsCountStatement := by
  sorry

end CoulombCutoff
