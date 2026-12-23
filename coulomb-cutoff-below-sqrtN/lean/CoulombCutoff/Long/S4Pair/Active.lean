module

public import CoulombCutoff.Long.S4Pair.ActiveAux

/-!
# rev3 §4.3: weights, the omitted set `𝒢` and `eq:active` (node B.4.8)

Realises L1209-1229: by Lemma `delete` (B.2.7) for `V/2` with threshold `D_0/4` there is a set `𝒢`
omitting `O(p)` labels (also both ends of pairs with `Z^* ≥ 1`) with `w_i = 1` on `𝒢` and
`∑_{i∈𝒢} V_{ik} ≤ D_0` at each sampled centre `k`; for `w_i > 0`, `eq:active`:
`∑_{j≠i}(|g^τ_{ij}| + |g^τ_{ji}|) ≼ D_0 τ M`, `∑_{k≠i}|C_{ik}| + q_i ≼ D_0 A_*`,
`J_i ≼ D_0 A_* m²/ε`; "for `h^τ` the first bound without `τ`"; "the same bounds hold for the pair
kernels summed over `i ∈ 𝒢` towards any sampled centre `k`".  (= rev4 A.S4.10, A.S4.12.)

Lean form: `PairFixedTimeShift` (rev4 `active_bound`, `goodSet_exists` shape), with the §3 objects
`C_{ik} = Y_{ik} + A_{ik}` (`aPair`), `q_i = 1 + B_i/m`, `J_i = jRow` (constant `Cb`).  The set `𝒢` is any
maximal row-good set (`IsMaximalRowGood`, defined by the row conditions of L1209-1215,
L1263-1266, L1420-1424); the conclusions hold for every such `𝒢` (so no choice function in the
statement).  `≼` carries `L^σ` and `D_0 = L^{κ/4}` is explicit.
Differs from the paper: "`D_0 A_*` for `∑|C_{ik}| + q_i`" is stated with `M` replaced exactly as
printed; the third clause of `IsRowGoodLong` (the `H_D` condition) is imposed here already
(L1420-1424), `σ` being the subpower of that condition.

Proof: `active_core` (deterministic) from the sub-leaves `rowGood_exists_long`, `Y_rows_long`,
`active_pair_long` of `ActiveAux`.

Main declarations: `ActiveStatement`, `active_and_omission_long`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:active` and the omitted set** (rev3 L1209-1229; B.4.8). -/
def ActiveStatement : Prop :=
  PairFixedTimeShift fun N σ _ Cb _ _ CA e t Zn =>
    ∀ 𝒢 : Finset (Fin N), IsMaximalRowGood e N t Zn σ 𝒢 →
      ((𝒢ᶜ.card : ℕ) : ℝ) ≤ CA * lScale N ^ σ * pLong e.β e.κ N ∧
      (∀ i ∈ 𝒢, e.weight N t Zn i = 1) ∧
      (∀ i, 0 < e.weight N t Zn i →
        ∑ j ∈ Finset.univ.erase i, (‖e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖ +
            ‖e.gP N (tauLong e.β e.κ N) t (Zn j) (Zn i)‖) ≤
          CA * lScale N ^ σ * (D0Long e.κ N * tauLong e.β e.κ N * MLong e.β N) ∧
        ∑ j ∈ Finset.univ.erase i, (‖e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖ +
            ‖e.hP N (tauLong e.β e.κ N) t (Zn j) (Zn i)‖) ≤
          CA * lScale N ^ σ * (D0Long e.κ N * MLong e.β N) ∧
        ∑ k ∈ Finset.univ.erase i, ‖e.Cik N t Zn i k‖ + e.qLab Cb N t Zn i ≤
          CA * lScale N ^ σ * (D0Long e.κ N * AStarLong e.β e.κ N) ∧
        e.Ji Cb N t Zn i ≤ CA * lScale N ^ σ *
          (D0Long e.κ N * AStarLong e.β e.κ N * mLong e.β e.κ N ^ 2 / cutoffScale e.β N)) ∧
      (∀ k, ∑ i ∈ 𝒢.erase k, (‖e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn k)‖ +
            ‖e.gP N (tauLong e.β e.κ N) t (Zn k) (Zn i)‖) ≤
          CA * lScale N ^ σ * (D0Long e.κ N * tauLong e.β e.κ N * MLong e.β N) ∧
        ∑ i ∈ 𝒢.erase k, (‖e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn k)‖ +
            ‖e.hP N (tauLong e.β e.κ N) t (Zn k) (Zn i)‖) ≤
          CA * lScale N ^ σ * (D0Long e.κ N * MLong e.β N) ∧
        ∑ i ∈ 𝒢.erase k, ‖e.Cik N t Zn i k‖ ≤
          CA * lScale N ^ σ * (D0Long e.κ N * AStarLong e.β e.κ N))

/-- rev3 `eq:active` (L1209-1229; B.4.8). Route: Lemma `delete` (B.2.7), `eq:cap`, `eq:visit`:
the events `rowGood_exists_long`, `Y_rows_long` (combined by `pairFixedTimeShift_and`), the
pairwise bounds `active_pair_long`, and the deterministic `active_core` (`ActiveAux`). -/
theorem active_and_omission_long : ActiveStatement := by
  have hEv := pairFixedTimeShift_and
    (P := fun N σ _ CA e t Zn => ∃ 𝒢₀ : Finset (Fin N), IsRowGoodLong e N t Zn σ 𝒢₀ ∧
      ((𝒢₀ᶜ.card : ℕ) : ℝ) ≤ CA * lScale N ^ σ * pLong e.β e.κ N)
    (Q := fun N _ _ CA e t Zn => (∀ i, ∑ k ∈ Finset.univ.erase i, ‖e.Yik N t Zn i k‖ ≤ CA) ∧
      (∀ k, ∑ i ∈ Finset.univ.erase k, ‖e.Yik N t Zn i k‖ ≤ CA))
    (fun N σ _ CA CA' e t Z h ⟨𝒢₀, h1, h2⟩ => ⟨𝒢₀, h1, h2.trans (by
      have hL : 0 ≤ lScale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hL _))
        (Real.rpow_nonneg hL _))⟩)
    (fun _ _ _ _ _ _ _ _ h ⟨h1, h2⟩ => ⟨fun i => (h1 i).trans h, fun k => (h2 k).trans h⟩)
    rowGood_exists_long Y_rows_long
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c₁, hc₁, HE⟩ := hEv ω T β c C₀ κ χ W n fin ϕ Cg hD
  refine ⟨c₁, hc₁, fun Cb hCb σ hσ => ?_⟩
  obtain ⟨_Cev, HE₁⟩ := HE Cb hCb σ hσ
  obtain ⟨Cp, hCp, Np, HP⟩ := active_pair_long ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  refine ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CAe, Ne, HE₂⟩ := HE₁ A hA C₁ C₂ hC₁
  refine ⟨|CAe| + |CAe| + 1 + 4 * (Cp + 1) ^ 2, max (max Ne Np) 1,
    fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNe, hNp⟩, hN1⟩ := hN
  refine le_trans (measure_mono ?_) (HE₂ f φ N Kε ob hS hNe t ht)
  intro Zn ⟨hO, hZ⟩
  refine ⟨hO, fun hev => hZ ?_⟩
  obtain ⟨⟨𝒢₀, h𝒢₀, hcard⟩, hYr, hYc⟩ := hev
  intro 𝒢 h𝒢
  have hβ := hD.β_mem
  have hκ := hD.κ_mem
  have hL1 : 1 ≤ lScale N := lScale_one_le hN1
  have hL : 0 < lScale N := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hM : 1 ≤ MLong β N := by
    unfold MLong
    have hε2 : cutoffScale β N ^ 2 ≤ (N : ℝ)⁻¹ := by
      unfold cutoffScale
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by push_cast; linarith [hβ.1])
    have hpos : 0 < (N : ℝ) * cutoffScale β N ^ 2 := by unfold cutoffScale; positivity
    rw [one_le_inv₀ hpos]
    calc (N : ℝ) * cutoffScale β N ^ 2 ≤ N * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hε2 hNpos.le
      _ = 1 := mul_inv_cancel₀ hNpos.ne'
  have hpair : ∀ i k, _ := fun i k => HP f φ N Kε ob hS hNp t ht (Zn i) (Zn k)
  exact active_core _ hD.profile t Zn σ Cb Cp CAe CAe hCp
    (Real.rpow_pos_of_pos hL _)
    (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by
      have := (aZero_bounds hβ).1; unfold gammaExp; linarith [hκ.1]))
    hM (Real.one_le_rpow hL1 (by linarith [hκ.1]))
    (Real.one_le_rpow hL1 (add_nonneg (le_max_left _ _) (by linarith [hκ.1])))
    (Real.one_le_rpow hL1 hσ.le) (Real.rpow_pos_of_pos hL _)
    (Real.rpow_pos_of_pos hNpos _) (Real.rpow_nonneg hL.le _)
    (fun i k => (hpair i k).1) (fun i k => (hpair i k).2.1) (fun i k => (hpair i k).2.2.1)
    (fun i k => (hpair i k).2.2.2.1) (fun i k => (hpair i k).2.2.2.2.1)
    (fun i k => (hpair i k).2.2.2.2.2.1) (fun i k => (hpair i k).2.2.2.2.2.2)
    hYr hYc 𝒢₀ h𝒢₀ hcard 𝒢 h𝒢

end CoulombCutoff
