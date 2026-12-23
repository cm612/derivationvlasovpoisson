module

public import CoulombCutoff.Long.S4Pair.ShortAverageFinalDefs
public import CoulombCutoff.Long.S4Pair.ShortAverageMixedCap

/-!
# rev3 §4.7, `∫ R ≪ p`: the pointwise bound at a good time (node B.4.14)

Proves `ShortAvgPointwiseStatement` (rev3 L1460-1476, L1488-1492) by gluing
`shortAvg_mixed_pair_cap`, `shortAvg_classify_pair`, `shortAvgOriginalAndSlowRow_sum` and
`shortAvg_actual_good_shell_charge` (ShortAverageMixedCap.lean).

Differences from the paper's argument, all in the proof and none in the statement: the visit radius
is `3r` on the shifted marks (near and medium pairs) and `4r` on the original marks (far row); the
hypothesis `1 ≤ Kb` is used only for medium pairs; `B_i ≥ 0` is reproved here.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter
open scoped Topology

/-- `B_i ≥ 0` for the row sum of the block-independent `B` (as in ShortAverageFinal.lean). -/
theorem shortAvg_Bi_nonneg' (e : PairEnv) {N : ℕ} {Cb t : ℝ} (hCb : 0 ≤ Cb) (hN1 : 1 ≤ N)
    (Zn : Config N) (i : Fin N) : 0 ≤ e.Bi Cb N t Zn i := by
  unfold PairEnv.Bi AvgCtx.bRow
  exact Finset.sum_nonneg fun k _ =>
    AvgCtx.bPair_nonneg _ hCb (capAux_cutoffScale_pos e.β hN1).le N
      (capAux_mLong_pos e.β e.κ hN1).le t _ _

/-- The level of the clipped far/fast row is nonnegative (rev3 L1469-1471). -/
theorem shortAvg_farLevel_nonneg (β κ : ℝ) {N : ℕ} {Λ M Cm q : ℝ} (k : ℕ) (hN : 0 < (N : ℝ))
    (hm : 0 < mLong β κ N) (hL : 0 < lScale N) (hε : 0 < cutoffScale β N)
    (hr : 0 < shellScaleLong β N k) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hCm : 0 ≤ Cm) (hq : 0 ≤ q) :
    0 ≤ shortAvgFarLevel β κ N Λ M Cm q k := by
  unfold shortAvgFarLevel shortAvgFarCap
  positivity

/-- Ordered pairs `(i, j)`, `i ≠ j`, with at least one end outside `G`: a constant `A ≥ 0` summed
over them is at most `2 N A |Gᶜ|` (rev3 L1469-1471, the pairs of the row budget). -/
theorem shortAvg_pairs_outside_le {N : ℕ} (G : Finset (Fin N)) {A : ℝ} (hA : 0 ≤ A) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, if i ∈ G ∧ j ∈ G then (0 : ℝ) else A) ≤
      2 * (N : ℝ) * A * ((Gᶜ).card : ℝ) := by
  classical
  have h1 : ∀ i j : Fin N, (if i ∈ G ∧ j ∈ G then (0 : ℝ) else A) ≤
      (if i ∈ G then (0 : ℝ) else A) + (if j ∈ G then (0 : ℝ) else A) := by
    intro i j
    by_cases hi : i ∈ G <;> by_cases hj : j ∈ G <;> simp [hi, hj, hA]
  have h2 : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, if i ∈ G ∧ j ∈ G then (0 : ℝ) else A) ≤
      ∑ i : Fin N, ∑ j : Fin N,
        ((if i ∈ G then (0 : ℝ) else A) + (if j ∈ G then (0 : ℝ) else A)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _)
      fun j _ _ => ?_).trans (Finset.sum_le_sum fun j _ => h1 i j)
    split_ifs <;> linarith
  have hcompl : (Finset.univ.filter fun y : Fin N => y ∉ G) = Gᶜ := by
    ext y
    simp
  have hc : (∑ i : Fin N, (if i ∈ G then (0 : ℝ) else A)) = ((Gᶜ).card : ℝ) * A := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
      hcompl]
  have h3 : (∑ i : Fin N, ∑ j : Fin N,
      ((if i ∈ G then (0 : ℝ) else A) + (if j ∈ G then (0 : ℝ) else A))) =
      2 * (N : ℝ) * A * ((Gᶜ).card : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hc]
    ring
  exact h2.trans h3.le

/-- Second-block slopes of one actual pair (rev3 L1469-1480). On `r ≤ |u|` the visit-weighted
block bounds of `ShortAvgCapsAt`, otherwise the first-block slopes; in both cases the medium bounds
used by `shortAvg_pair_core` hold. -/
theorem shortAvg_slope_choice {P : Phase → ℝ} {z : Phase} {N m r Λ V Bu uu X₀ Y₀ : ℝ}
    (hN : 0 < N) (hm : 0 < m) (hr : 0 < r) (hΛ : 0 ≤ Λ) (hV0 : 0 ≤ V) (hu0 : 0 ≤ uu)
    (hX₀ : 0 ≤ X₀) (hY₀ : 0 ≤ Y₀) (hBuV : Bu ≤ Λ * V / (N * m * r ^ 2))
    (hx₀ : ∀ x : Pos, ‖x - z.1‖ < r / 2 →
      |P (x, z.2) - P z| ≤ (X₀ + m * (Λ * r / N)) * ‖x - z.1‖)
    (hy₀ : ∀ v : Pos, ‖v - z.2‖ < r / 2 →
      |P (z.1, v) - P z| ≤ (Y₀ + m * (Λ * r / N)) * ‖v - z.2‖)
    (hmed : r ≤ uu → Bu ≤ Λ * (uu / (N * m * r ^ 2)) * V ∧
      (∀ x : Pos, ‖x - z.1‖ < r / 2 →
        |P (x, z.2) - P z| ≤ (Λ * ((1 / r ^ 2 + uu / r ^ 3) / N) * V + Λ * (m * r / N)) *
          ‖x - z.1‖) ∧
      (∀ v : Pos, ‖v - z.2‖ < r / 2 →
        |P (z.1, v) - P z| ≤ (Λ * ((1 / r ^ 2 + m * uu / r ^ 3) / N) * V + Λ * (m * r / N)) *
          ‖v - z.2‖)) :
    ∃ B₁ X₁ Y₁ : ℝ, Bu ≤ B₁ ∧ B₁ ≤ Λ * V / (N * m * r ^ 2) ∧ 0 ≤ X₁ ∧ 0 ≤ Y₁ ∧
      (r ≤ uu → B₁ ≤ Λ * (uu / (N * m * r ^ 2)) * V ∧
        X₁ ≤ Λ * ((1 / r ^ 2 + uu / r ^ 3) / N) * V ∧
        Y₁ ≤ Λ * ((1 / r ^ 2 + m * uu / r ^ 3) / N) * V) ∧
      (∀ x : Pos, ‖x - z.1‖ < r / 2 →
        |P (x, z.2) - P z| ≤ (X₁ + m * (Λ * r / N)) * ‖x - z.1‖) ∧
      (∀ v : Pos, ‖v - z.2‖ < r / 2 →
        |P (z.1, v) - P z| ≤ (Y₁ + m * (Λ * r / N)) * ‖v - z.2‖) := by
  by_cases hru : r ≤ uu
  · obtain ⟨hB, hx, hy⟩ := hmed hru
    refine ⟨min (Λ * (uu / (N * m * r ^ 2)) * V) (Λ * V / (N * m * r ^ 2)),
      Λ * ((1 / r ^ 2 + uu / r ^ 3) / N) * V, Λ * ((1 / r ^ 2 + m * uu / r ^ 3) / N) * V,
      le_min hB hBuV, min_le_right _ _, ?_, ?_, ?_, ?_, ?_⟩
    · positivity
    · positivity
    · exact fun _ => ⟨min_le_left _ _, le_rfl, le_rfl⟩
    · exact fun x hxr => (hx x hxr).trans (le_of_eq (by ring))
    · exact fun v hvr => (hy v hvr).trans (le_of_eq (by ring))
  · exact ⟨Λ * V / (N * m * r ^ 2), X₀, Y₀, hBuV, le_rfl, hX₀, hY₀,
      fun h => absurd h hru, hx₀, hy₀⟩

/-- Core real inequality for one actual pair at one shell (rev3 L1460-1476). It combines the
mixed caps `shortAvg_mixed_pair_cap` with the partition `shortAvg_classify_pair`. The medium
term is written out with its two conditions, which are those of `ShortAvgIsMedium`. -/
theorem shortAvg_pair_core {N m r M Λ V V' R U S ε B Bu X₀ Y₀ X₁ Y₁ B₁ b v : ℝ} {u : Pos}
    (hN : 0 < N) (hm : 0 < m) (hm1 : m ≤ 1) (hr : 0 < r) (hR : 0 < R) (hε : 0 < ε) (hU : 0 < U)
    (hRS : R ≤ S) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hV0 : 0 ≤ V) (hV' : 0 ≤ V') (hV : V ≤ V')
    (hRm : R ≤ m) (hεr : ε ≤ r) (hsc : m ^ 2 * M ≤ r) (hmM : m * M ≤ 1)
    (hb0 : 0 ≤ b) (hb : b ≤ m * M) (hv0 : 0 ≤ v) (hv : v ≤ M)
    (hBu0 : 0 ≤ Bu) (hB : B ≤ Bu + Λ * r / N) (hBu : Bu ≤ Λ / (N * m * r * angleBr u))
    (_hBuV : Bu ≤ Λ * V / (N * m * r ^ 2)) (hB₁ : Bu ≤ B₁)
    (hB₁V : B₁ ≤ Λ * V / (N * m * r ^ 2))
    (hX₀ : 0 ≤ X₀) (hY₀ : 0 ≤ Y₀) (hX₁ : 0 ≤ X₁) (hY₁ : 0 ≤ Y₁)
    (hgrad : X₀ + m⁻¹ * Y₀ ≤ Λ / (N * r ^ 2))
    (hgradFast : r ≤ 2 * m → X₀ + m⁻¹ * Y₀ ≤ Λ / (N * r ^ 2 * angleBr u))
    (hXv : X₀ ≤ Λ * V / (N * r ^ 3)) (hYv : Y₀ ≤ Λ * (r + m) * V / (N * r ^ 3))
    (hmed : r ≤ ‖u‖ → B₁ ≤ Λ * (‖u‖ / (N * m * r ^ 2)) * V ∧
      X₁ ≤ Λ * ((1 / r ^ 2 + ‖u‖ / r ^ 3) / N) * V ∧
      Y₁ ≤ Λ * ((1 / r ^ 2 + m * ‖u‖ / r ^ 3) / N) * V) :
    (min (Λ / (N * m * r * angleBr u)) B₁ + Λ * r / N) +
        (min X₀ X₁ + m * (Λ * r / N)) * b + (min Y₀ Y₁ + m * (Λ * r / N)) * v ≤
      3 * (Λ * r / N) +
        (min (shortAvgClipCoeff N m r M Λ * V') (2 * Λ / (N * m * R) + 2 * Λ / (N * m * ε * U)) +
          (if r < R ∧ ‖u‖ ≤ S ∧ 0 < V then 2 * Λ / (N * m * r) else 0)) +
        (if r < R ∧ ‖u‖ < U ∧ S < ‖u‖ ∧ 0 < V then
          min (2 * Λ / (N * m * r))
            (Λ * (‖u‖ / (N * m * r ^ 2)) * V + Λ * ((1 / r ^ 2 + ‖u‖ / r ^ 3) / N) * V * b +
              Λ * ((1 / r ^ 2 + m * ‖u‖ / r ^ 3) / N) * V * v)
        else 0) := by
  have hW1 : 1 ≤ angleBr u := one_le_angleBr u
  have hgraphB : m * (Λ / (N * m * r * angleBr u)) ≤ Λ / (N * r) := by
    have h1 : m * (Λ / (N * m * r * angleBr u)) = Λ / (N * r * angleBr u) := by
      field_simp
    rw [h1]
    exact div_le_div_of_nonneg_left hΛ (by positivity)
      (le_mul_of_one_le_right (by positivity) hW1)
  have hmix := shortAvg_mixed_pair_cap hN hm hm1 hr hM hΛ hmM hsc hb0 hv0 hb hv hBu0 hB hBu hB₁
    hX₀ hX₁ hY₀ hY₁ hgraphB hgrad
  dsimp only at hmix
  obtain ⟨-, hF0, hmix', hF1, hF2⟩ := hmix
  have hgrad' : min X₀ X₁ + m⁻¹ * min Y₀ Y₁ ≤ Λ / (N * r ^ 2) :=
    (add_le_add (min_le_left _ _)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_nonneg.2 hm.le))).trans hgrad
  have hcl := shortAvg_classify_pair (u := u) (W := angleBr u) (V := V) (V' := V') (R := R)
    (U := U) (S := S) (ε := ε) (M := M) (Λ := Λ) (N := N) (m := m) (r := r)
    (B := min (Λ / (N * m * r * angleBr u)) B₁) (X := min X₀ X₁) (Y := min Y₀ Y₁) (b := b)
    (e := v)
    (f := min (Λ / (N * m * r * angleBr u)) B₁ + min X₀ X₁ * b + min Y₀ Y₁ * v)
    (g := min (2 * Λ / (N * m * r))
            (Λ * (‖u‖ / (N * m * r ^ 2)) * V + Λ * ((1 / r ^ 2 + ‖u‖ / r ^ 3) / N) * V * b +
              Λ * ((1 / r ^ 2 + m * ‖u‖ / r ^ 3) / N) * V * v))
    rfl hN hm hr hR hε hU hM hΛ hV' hV hRm hεr hsc (le_min hX₀ hX₁) (le_min hY₀ hY₁) hb hv
    (min_le_left _ _) hgrad'
    (fun h => (add_le_add (min_le_left _ _)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_nonneg.2 hm.le))).trans (hgradFast h))
    ((min_le_right _ _).trans hB₁V) ((min_le_left _ _).trans hXv) ((min_le_left _ _).trans hYv)
    le_rfl
    (by
      intro hr' _ hs' _
      have hru : r ≤ ‖u‖ := ((hr'.trans_le hRS).trans hs').le
      obtain ⟨h1, h2, h3⟩ := hmed hru
      refine le_min hF1 ?_
      exact hF2.trans (add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_right h2 hb0))
        (mul_le_mul_of_nonneg_right h3 hv0)))
    (le_min (by positivity) (by positivity))
  linarith [hmix', hcl]

/-- The certificate of one actual pair at one shell, at the shifted marks `Zs` with the far row of
the original marks `Z` (the body of `hcert` of `shortAvg_actual_good_shell_charge`). -/
def ShortAvgPairCertAt (e : PairEnv) (N : ℕ) (Cb t Λ M : ℝ) (Z Zs : Config N)
    (ev : Fin N → Pos) (k : ℕ) (i j : Fin N) (BB BX BV : ℝ) : Prop :=
  0 ≤ BX ∧ 0 ≤ BV ∧
    |e.ctx.primBQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t (Zs i) (Zs j)| ≤ BB ∧
    (∀ᶠ x in 𝓝 (Zs i).1,
      ‖e.ctx.primPQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t (x, (Zs i).2) (Zs j) -
        e.ctx.primPQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t (Zs i) (Zs j)‖ ≤
        BX * ‖x - (Zs i).1‖) ∧
    (∀ᶠ v in 𝓝 (Zs i).2,
      ‖e.ctx.primPQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t ((Zs i).1, v) (Zs j) -
        e.ctx.primPQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t (Zs i) (Zs j)‖ ≤
        BV * ‖v - (Zs i).2‖) ∧
    BB + BX * e.Bi Cb N t Zs i + BV * ‖ev i‖ ≤
      3 * (Λ * shellScaleLong e.β N k / N) +
        shortAvgOriginalAndSlowRow e.ctx Z Zs t (mLong e.β e.κ N) (shellScaleLong e.β N k)
          (lScale N ^ (-20 : ℝ)) (lScale N ^ (11 / 10 : ℝ)) (lScale N ^ (-5 : ℝ))
          (cutoffScale e.β N) M Λ i j +
        shortAvgMediumCost e.ctx N Λ (mLong e.β e.κ N) (shellScaleLong e.β N k) t
          (e.Bi Cb N t Zs i) ‖ev i‖ (Zs i) (Zs j)

/-- One actual pair: the certificate `ShortAvgPairCertAt` at one shell, from `ShortAvgCapsAt` at
the shifted marks and the visit bound of `ShortAvgGoodTime` (rev3 L1460-1476). -/
theorem shortAvg_pair_cert (e : PairEnv) {N : ℕ} {Cb t Λ M : ℝ} (hCb : 0 ≤ Cb) (hΛ : 0 ≤ Λ)
    (hS : ShortAvgScales e.β e.κ N M) (k : ℕ) (Z Zs : Config N) (ev : Fin N → Pos)
    (i j : Fin N) (hBi : e.Bi Cb N t Zs i ≤ mLong e.β e.κ N * M) (hev : ‖ev i‖ ≤ M)
    (hV : visitTimeR e.ctx (3 * shellScaleLong e.β N k) (mLong e.β e.κ N) t (Zs i) (Zs j) ≤
      visitTimeR e.ctx (4 * shellScaleLong e.β N k) (mLong e.β e.κ N) t (Z i) (Z j))
    (hcap : ShortAvgCapsAt N Λ e t (mLong e.β e.κ N) k (Zs i) (Zs j)) :
    ∃ BB BX BV : ℝ, ShortAvgPairCertAt e N Cb t Λ M Z Zs ev k i j BB BX BV := by
  have hN1 : 1 ≤ N := hS.one_le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hm : 0 < mLong e.β e.κ N := capAux_mLong_pos e.β e.κ hN1
  have hεpos : 0 < cutoffScale e.β N := capAux_cutoffScale_pos e.β hN1
  have hr : 0 < shellScaleLong e.β N k := shellScaleLong_pos e.β hN1 k
  have hLge : 1 ≤ lScale N := lScale_one_le hN1
  have hLpos : 0 < lScale N := zero_lt_one.trans_le hLge
  have hεr : cutoffScale e.β N ≤ shellScaleLong e.β N k := by
    unfold shellScaleLong
    exact le_mul_of_one_le_left hεpos.le (one_le_pow₀ (by norm_num))
  have hRU : lScale N ^ (-20 : ℝ) ≤ lScale N ^ (-5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hLge (by norm_num)
  have hS1 : lScale N ^ (-5 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hLge (by norm_num)
  have hRpos : 0 < lScale N ^ (-20 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hUpos : 0 < lScale N ^ (11 / 10 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hmM : mLong e.β e.κ N * M ≤ 1 := hS.mM_le.trans hS1
  have hsc : mLong e.β e.κ N ^ 2 * M ≤ shellScaleLong e.β N k := hS.m2M_le.trans hεr
  have hM : 0 ≤ M := hS.M_nonneg
  have hm1 : mLong e.β e.κ N ≤ 1 := hS.m_le_one
  have hRm : lScale N ^ (-20 : ℝ) ≤ mLong e.β e.κ N := hS.near_le_m
  have hV0 : 0 ≤ visitTimeR e.ctx (3 * shellScaleLong e.β N k) (mLong e.β e.κ N) t (Zs i) (Zs j) :=
    ENNReal.toReal_nonneg
  have hV'0 : 0 ≤ visitTimeR e.ctx (4 * shellScaleLong e.β N k) (mLong e.β e.κ N) t (Z i) (Z j) :=
    ENNReal.toReal_nonneg
  have hb0 : 0 ≤ e.Bi Cb N t Zs i := shortAvg_Bi_nonneg' e hCb hN1 Zs i
  unfold ShortAvgCapsAt at hcap
  dsimp only at hcap
  obtain ⟨-, hBB, hB0, hBuV, ⟨X₀, Y₀, hX₀, hY₀, hxn, hyn, hgr, hgf, hXv, hYv⟩, hmedb⟩ := hcap
  have hx₀ : ∀ x : Pos, ‖x - (Zs i).1‖ < shellScaleLong e.β N k / 2 →
      |e.ctx.primPQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t (x, (Zs i).2) (Zs j) -
        e.ctx.primPQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t (Zs i) (Zs j)| ≤
      (X₀ + mLong e.β e.κ N * (Λ * shellScaleLong e.β N k / N)) * ‖x - (Zs i).1‖ :=
    fun x hx => (hxn x hx).trans (le_of_eq (by ring))
  have hy₀ : ∀ v : Pos, ‖v - (Zs i).2‖ < shellScaleLong e.β N k / 2 →
      |e.ctx.primPQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t ((Zs i).1, v) (Zs j) -
        e.ctx.primPQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t (Zs i) (Zs j)| ≤
      (Y₀ + mLong e.β e.κ N * (Λ * shellScaleLong e.β N k / N)) * ‖v - (Zs i).2‖ :=
    fun v hv => (hyn v hv).trans (le_of_eq (by ring))
  obtain ⟨B₁, X₁, Y₁, hB₁, hB₁V, hX₁0, hY₁0, hmedX, hx₁, hy₁⟩ :=
    shortAvg_slope_choice (P := fun a : Phase =>
        e.ctx.primPQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t a (Zs j))
      (z := Zs i) hNpos hm hr hΛ hV0 (norm_nonneg _) hX₀ hY₀ hBuV hx₀ hy₀
      (fun h => by
        obtain ⟨h1, h2, h3⟩ := hmedb h
        exact ⟨h1, fun x hx => (h2 x hx).trans (le_of_eq (by ring)),
          fun v hv => (h3 v hv).trans (le_of_eq (by ring))⟩)
  have hcore := shortAvg_pair_core (u := (Zs i).2 - (Zs j).2) (N := (N : ℝ))
    (m := mLong e.β e.κ N) (r := shellScaleLong e.β N k) (M := M) (Λ := Λ)
    (V := visitTimeR e.ctx (3 * shellScaleLong e.β N k) (mLong e.β e.κ N) t (Zs i) (Zs j))
    (V' := visitTimeR e.ctx (4 * shellScaleLong e.β N k) (mLong e.β e.κ N) t (Z i) (Z j))
    (R := lScale N ^ (-20 : ℝ)) (U := lScale N ^ (11 / 10 : ℝ)) (S := lScale N ^ (-5 : ℝ))
    (ε := cutoffScale e.β N)
    (B := |e.ctx.primBQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t (Zs i) (Zs j)|)
    (Bu := |e.ctx.primBUncQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t (Zs i) (Zs j)|)
    (X₀ := X₀) (Y₀ := Y₀) (X₁ := X₁) (Y₁ := Y₁) (B₁ := B₁)
    (b := e.Bi Cb N t Zs i) (v := ‖ev i‖)
    hNpos hm hm1 hr hRpos hεpos hUpos hRU hM hΛ hV0 hV'0 hV hRm hεr hsc hmM hb0 hBi
    (norm_nonneg _) hev (abs_nonneg _) hBB hB0 hBuV hB₁ hB₁V hX₀ hY₀ hX₁0 hY₁0 hgr hgf hXv hYv
    hmedX
  refine ⟨min (Λ / ((N : ℝ) * mLong e.β e.κ N * shellScaleLong e.β N k *
      angleBr ((Zs i).2 - (Zs j).2))) B₁ + Λ * shellScaleLong e.β N k / N,
    min X₀ X₁ + mLong e.β e.κ N * (Λ * shellScaleLong e.β N k / N),
    min Y₀ Y₁ + mLong e.β e.κ N * (Λ * shellScaleLong e.β N k / N), ?_⟩
  unfold ShortAvgPairCertAt
  refine ⟨add_nonneg (le_min hX₀ hX₁0) (mul_nonneg hm.le (div_nonneg
      (mul_nonneg hΛ hr.le) hNpos.le)),
    add_nonneg (le_min hY₀ hY₁0) (mul_nonneg hm.le (div_nonneg
      (mul_nonneg hΛ hr.le) hNpos.le)),
    hBB.trans (add_le_add (le_min hB0 hB₁) le_rfl), ?_, ?_, ?_⟩
  · exact (shortAvg_mixed_neighbourhood (P := fun a : Phase =>
        e.ctx.primPQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t a (Zs j)) (z := Zs i)
      hr hx₀ hx₁ hy₀ hy₁).1
  · exact (shortAvg_mixed_neighbourhood (P := fun a : Phase =>
        e.ctx.primPQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t a (Zs j)) (z := Zs i)
      hr hx₀ hx₁ hy₀ hy₁).2
  · unfold shortAvgOriginalAndSlowRow shortAvgMediumCost ShortAvgIsMedium
    split_ifs at hcore ⊢ <;> linarith

/-- **Pointwise bound at a good time** (rev3 L1460-1476, L1488-1492): `ShortAvgPointwiseStatement`,
glued from the mixed caps, the partition of the two-body cost and the charge theorem. -/
theorem shortAvg_pointwise : ShortAvgPointwiseStatement := by
  classical
  intro e N Cb t Λ M Cm q As Q Z Zs ev S G Kb hCb hΛ hCm hq hAs hQ hS hG hlin hcaps hKb0 hKbs
    hKbS hKbS' hKb1
  have hN1 : 1 ≤ N := hS.one_le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hm : 0 < mLong e.β e.κ N := capAux_mLong_pos e.β e.κ hN1
  have hLpos : 0 < lScale N := zero_lt_one.trans_le (lScale_one_le hN1)
  have hεpos : 0 < cutoffScale e.β N := capAux_cutoffScale_pos e.β hN1
  have hM : 0 ≤ M := hS.M_nonneg
  have hdc : ∀ k : ℕ, 0 ≤ shortAvgFarLevel e.β e.κ N Λ M Cm q k +
      As * (2 * Λ / (N * mLong e.β e.κ N * shellScaleLong e.β N k)) +
      lScale N ^ (1 / 10 : ℝ) * (2 * Λ / (N * mLong e.β e.κ N * shellScaleLong e.β N k)) := by
    intro k
    have hr : 0 < shellScaleLong e.β N k := shellScaleLong_pos e.β hN1 k
    have hX : 0 ≤ 2 * Λ / (N * mLong e.β e.κ N * shellScaleLong e.β N k) := by positivity
    exact add_nonneg (add_nonneg (shortAvg_farLevel_nonneg e.β e.κ k hNpos hm hLpos hεpos hr hΛ
      hM hCm hq) (mul_nonneg hAs hX)) (mul_nonneg (by positivity) hX)
  have hpair : ∀ k : ℕ, ∀ i j : Fin N, ∃ BB BX BV : ℝ, k ≤ shellCountLong e.β e.κ N →
      ShortAvgPairCertAt e N Cb t Λ M Z Zs ev k i j BB BX BV := by
    intro k i j
    by_cases hk : k ≤ shellCountLong e.β e.κ N
    · obtain ⟨BB, BX, BV, h⟩ := shortAvg_pair_cert e hCb hΛ hS k Z Zs ev i j
        (hG.Bi_le i) (hG.ev_le i) (hG.visit_le k hk i j) (hcaps k hk i j)
      exact ⟨BB, BX, BV, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hk⟩
  choose BB BX BV hBB using hpair
  refine (shortAvg_actual_good_shell_charge e hCb Zs ev S G hlin BX BV BB
    (fun k _ _ => 3 * (Λ * shellScaleLong e.β N k / N))
    (fun k i j => shortAvgOriginalAndSlowRow e.ctx Z Zs t (mLong e.β e.κ N)
      (shellScaleLong e.β N k) (lScale N ^ (-20 : ℝ)) (lScale N ^ (11 / 10 : ℝ))
      (lScale N ^ (-5 : ℝ)) (cutoffScale e.β N) M Λ i j)
    (fun k i j => Kb i j * (2 * Λ / (N * mLong e.β e.κ N * shellScaleLong e.β N k)))
    (fun k i j => shortAvgMediumCost e.ctx N Λ (mLong e.β e.κ N) (shellScaleLong e.β N k) t
      (e.Bi Cb N t Zs i) ‖ev i‖ (Zs i) (Zs j))
    (fun k => 6 * Λ * shellScaleLong e.β N k * Q)
    (fun k => shortAvgFarLevel e.β e.κ N Λ M Cm q k +
      As * (2 * Λ / (N * mLong e.β e.κ N * shellScaleLong e.β N k)))
    (fun k => lScale N ^ (1 / 10 : ℝ) * (2 * Λ / (N * mLong e.β e.κ N * shellScaleLong e.β N k)))
    ?_ ?_).trans ?_
  · intro k hk i j _
    exact hBB k i j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  · intro k hk
    have hks : k ≤ shellCountLong e.β e.κ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hr : 0 < shellScaleLong e.β N k := shellScaleLong_pos e.β hN1 k
    have hX : 0 ≤ 2 * Λ / (N * mLong e.β e.κ N * shellScaleLong e.β N k) := by positivity
    have hd : 0 ≤ shortAvgFarLevel e.β e.κ N Λ M Cm q k +
        As * (2 * Λ / (N * mLong e.β e.κ N * shellScaleLong e.β N k)) :=
      add_nonneg (shortAvg_farLevel_nonneg e.β e.κ k hNpos hm hLpos hεpos hr hΛ hM hCm hq)
        (mul_nonneg hAs hX)
    have hc : 0 ≤ lScale N ^ (1 / 10 : ℝ) *
        (2 * Λ / (N * mLong e.β e.κ N * shellScaleLong e.β N k)) :=
      mul_nonneg (by positivity) hX
    refine ⟨?_, hd, hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hA : 0 ≤ 3 * (Λ * shellScaleLong e.β N k / N) := by positivity
      refine (shortAvg_pairs_outside_le G hA).trans ?_
      have h2 : 2 * (N : ℝ) * (3 * (Λ * shellScaleLong e.β N k / N)) * ((Gᶜ).card : ℝ) =
          6 * Λ * shellScaleLong e.β N k * ((Gᶜ).card : ℝ) := by
        field_simp
        ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left hG.card_le (by positivity)
    · intro i j
      unfold shortAvgOriginalAndSlowRow
      refine add_nonneg (le_min (mul_nonneg (shortAvg_clip_coeff_nonneg hNpos hm hr hM hΛ)
        ENNReal.toReal_nonneg) (by positivity)) ?_
      split_ifs <;> positivity
    · intro i j
      exact shortAvgOriginalAndSlowRow_symm e.ctx Z Zs _ _ _ _ _ _ _ _ _ i j
    · intro i
      have hfar := hG.far_row k hks i
      unfold shortAvgFarCap at hfar
      have hcnt : shellScaleLong e.β N k < lScale N ^ (-20 : ℝ) → (((Finset.univ.erase i).filter
          fun j => ‖(Zs i).2 - (Zs j).2‖ ≤ lScale N ^ (-5 : ℝ) ∧
            0 < visitTimeR e.ctx (3 * shellScaleLong e.β N k) (mLong e.β e.κ N) t (Zs i)
              (Zs j)).card : ℝ) ≤ As :=
        fun h => hG.slow_card k hks h i
      exact shortAvgOriginalAndSlowRow_sum e.ctx Z Zs t (mLong e.β e.κ N)
        (shellScaleLong e.β N k) (lScale N ^ (-20 : ℝ)) (lScale N ^ (11 / 10 : ℝ))
        (lScale N ^ (-5 : ℝ)) (cutoffScale e.β N) M Λ _ As i (by omega) hm hr hΛ hAs hfar hcnt
    · intro i j
      exact mul_nonneg (hKb0 i j) hX
    · intro i j
      rw [hKbs i j]
    · intro i
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hKbS i) (by positivity)
    · intro i hi
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hKbS' i hi) (by positivity)
    · intro i j
      exact shortAvgMediumCost_nonneg e.ctx hΛ hm.le hr.le (shortAvg_Bi_nonneg' e hCb hN1 Zs i)
        (norm_nonneg _) (Zs i) (Zs j)
    · intro i j hij
      unfold shortAvgMediumCost
      split_ifs with hmd
      · exact (min_le_left _ _).trans (le_mul_of_one_le_left hX (hKb1 k hks i j hij hmd))
      · exact mul_nonneg (hKb0 i j) hX
  · unfold shortAvgPointCost
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hcardQ : ((Gᶜ).card : ℝ) ≤ Q := hG.card_le
    have hle := mul_le_mul_of_nonneg_left hcardQ
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hdc k))
    exact add_le_add (add_le_add le_rfl hle) le_rfl

end CoulombCutoff
