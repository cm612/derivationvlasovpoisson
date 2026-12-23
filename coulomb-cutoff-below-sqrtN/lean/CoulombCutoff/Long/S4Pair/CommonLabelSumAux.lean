module

public import CoulombCutoff.Long.S4Pair.Taylor
public import CoulombCutoff.Long.S4Pair.CommonLabelRepAux

/-!
# rev3 §4.5: the reduction of the long position and velocity sums to `𝒢` (node B.4.12)

Auxiliary to `position_common_label` and `common_label_long` (`CommonLabel.lean`; rev3
L1319-1362); no numbered statement is realised here.

* `cl_generic`: the deterministic reduction.  For weights `0 ≤ w ≤ 1` equal to one on `𝒢`, pair
  vectors `F_{ij}` (`h^τ` or `g^τ`) and `D_{ik}` (`d_{ik}` or `C_{ik}`),
  `∑_{i≠j} w_i w_j F_{ij}·∑_{k≠i} D_{ik} - ∑_{i,j,k∈𝒢 distinct} F_{ij}·D_{ik}` splits into the
  pairs with an end outside `𝒢` (cost `≤ 2|𝒢ᶜ| R Q`, `R` the row bound of `|F|` in both
  orientations and `Q` that of `|D|` at labels with `w_i > 0`), the terms with `i, j ∈ 𝒢` and
  `k ∉ 𝒢` (cost `≤ |𝒢ᶜ| R Q'`, `Q'` the column bound of `|D|` over `𝒢`) and the repeated
  partner `k = j` (bounded by the weighted absolute sum `∑_{i≠j} w_i w_j |F_{ij}| |D_{ij}|`).
  This is rev3 L1321-1324 ("restrict first in `i, j`, then in `k`, to `𝒢` ... the cost per
  omitted label is `≼ D_0 M m M_1`") and L1336-1342.
* The weighted absolute sums with a repeated partner, each `≪ p` with parameter `A`
  (rev3 L1334-1362): `cl_pos_repeated` (`∑ w_i w_j |h^τ_{ij}| |d_{ij}|`), `cl_vel_repeated`
  (`∑ w_i w_j |g^τ_{ij}| |C_{ij}|`) and `cl_vel_residual`
  (`∑ w_i w_j |g^τ_{ij}| ∑_{k≠i} J_{ik}(q_i + q_k)`, which bounds the `R^*` part of `e_i` by
  `eq:each`).  The first two are Lemma `disjoint` (`r = 2`) through `clr_repeated_of_parts`
  (`CommonLabelRepAux.lean`); the third is the restriction to a maximal row-good `𝒢`
  (`clr_res_generic`) with the column bound of `J` over `𝒢` (`active_pair_B`, `active_pair_J`,
  `IsRowGoodLong`), `eq:active`, `eq:rowsB` and the pair and triple sums `clr_res_pair`,
  `cl_res_triple`.  The exponent arithmetic (`cl_pos_numerics`, `cl_vel_numerics`,
  `cl_res_numerics`) and the remaining sorried leaves (the expectations) are in
  `CommonLabelRepAux.lean`.

Differs from the paper: the leaves are stated for the unrestricted sums weighted by `w_i w_j`
(the paper restricts to `𝒢` first; `w = 1` on `𝒢`, `w ≥ 0`, so the weighted sums dominate the
restricted ones), as in the Short paper (`common_label_bound`, A.S4.17).

Main declarations: `cl_generic`, `CLPosRepStatement`,
`CLVelRepStatement`, `CLVelResStatement`, `cl_pos_repeated`, `cl_vel_repeated`,
`cl_vel_residual`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-! ### Sums over ordered pairs of distinct labels -/

/-- Exchange of the two labels in a sum over ordered pairs of distinct labels. -/
theorem cl_sum_offdiag_comm {N : ℕ} (f : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, f i j = ∑ j, ∑ i ∈ Finset.univ.erase j, f i j :=
  Finset.sum_comm' fun i j => by simp [Finset.mem_erase, ne_comm]

/-- The pairs `(i, j)` of distinct labels of `𝒢` are among all pairs of distinct labels. -/
theorem cl_sum_G_le {N : ℕ} (𝒢 : Finset (Fin N)) (f : Fin N → Fin N → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) :
    ∑ i ∈ 𝒢, ∑ j ∈ 𝒢.erase i, f i j ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, f i j := by
  classical
  calc ∑ i ∈ 𝒢, ∑ j ∈ 𝒢.erase i, f i j ≤ ∑ i ∈ 𝒢, ∑ j ∈ Finset.univ.erase i, f i j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset_erase _ (Finset.subset_univ _)) fun j _ _ => hf i j
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        Finset.sum_nonneg fun j _ => hf i j

/-! ### The deterministic reduction -/

/-- **The deterministic reduction to `𝒢`** (rev3 L1321-1324, L1336-1342; B.4.12).  For weights
`0 ≤ w ≤ 1` with `w = 1` on `𝒢`, pair vectors `F, D`, row bounds `R` of `|F|` (both orientations)
and `Q` of `|D|` at labels with `w_i > 0`, a column bound `Q'` of `|D|` over `𝒢` towards omitted
labels, and a bound `U` of the weighted absolute sum with a repeated partner:
`|∑_{i≠j} w_i w_j F_{ij}·∑_{k≠i} D_{ik} - ∑_{i,j,k∈𝒢 distinct} F_{ij}·D_{ik}|
  ≤ |𝒢ᶜ| (2 R Q + R Q') + U`. -/
theorem cl_generic {N : ℕ} (𝒢 : Finset (Fin N)) (w : Fin N → ℝ) (F D : Fin N → Fin N → Pos)
    {R Q Q' U : ℝ} (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hwG : ∀ i ∈ 𝒢, w i = 1)
    (hrow : ∀ i, 0 < w i → ∑ j ∈ Finset.univ.erase i, (‖F i j‖ + ‖F j i‖) ≤ R)
    (hDrow : ∀ i, 0 < w i → ∑ k ∈ Finset.univ.erase i, ‖D i k‖ ≤ Q)
    (hDcol : ∀ k, k ∉ 𝒢 → ∑ i ∈ 𝒢, ‖D i k‖ ≤ Q')
    (hU : ∑ i, ∑ j ∈ Finset.univ.erase i, w i * w j * (‖F i j‖ * ‖D i j‖) ≤ U) :
    |∑ i, ∑ j ∈ Finset.univ.erase i,
        w i * w j * inner ℝ (F i j) (∑ k ∈ Finset.univ.erase i, D i k) -
      tripleSum 𝒢 (fun i j k => inner ℝ (F i j) (D i k))| ≤
      (𝒢ᶜ.card : ℝ) * (2 * R * Q + R * Q') + U := by
  classical
  set T : Fin N → Fin N → ℝ := fun i j =>
    w i * w j * inner ℝ (F i j) (∑ k ∈ Finset.univ.erase i, D i k) with hT
  set Bad : ℝ := ∑ i, ∑ j ∈ Finset.univ.erase i, (if i ∈ 𝒢 ∧ j ∈ 𝒢 then 0 else T i j) with hBad
  set Rep : ℝ := ∑ i ∈ 𝒢, ∑ j ∈ 𝒢.erase i, inner ℝ (F i j) (D i j) with hRep
  set Out : ℝ := ∑ i ∈ 𝒢, ∑ j ∈ 𝒢.erase i, ∑ k ∈ 𝒢ᶜ, inner ℝ (F i j) (D i k) with hOut
  -- the row bounds
  have hFrow : ∀ i, 0 < w i → ∑ j ∈ Finset.univ.erase i, ‖F i j‖ ≤ R := fun i hi =>
    le_trans (Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (norm_nonneg _)) (hrow i hi)
  have hFcol : ∀ j, 0 < w j → ∑ i ∈ Finset.univ.erase j, ‖F i j‖ ≤ R := fun j hj =>
    le_trans (Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (norm_nonneg _)) (hrow j hj)
  have hDsum : ∀ i, 0 < w i → ‖∑ k ∈ Finset.univ.erase i, D i k‖ ≤ Q := fun i hi =>
    (norm_sum_le _ _).trans (hDrow i hi)
  have hww : ∀ i j, w i * w j ≤ 1 := fun i j =>
    (mul_le_mul (hw1 i) (hw1 j) (hw0 j) zero_le_one).trans (one_mul 1).le
  have hww0 : ∀ i j, 0 ≤ w i * w j := fun i j => mul_nonneg (hw0 i) (hw0 j)
  -- `|T i j| ≤ |F_{ij}| · Q` when both weights are positive, and `T i j = 0` otherwise
  have hTle : ∀ i j, |T i j| ≤ (if 0 < w i ∧ 0 < w j then ‖F i j‖ * Q else 0) := by
    intro i j
    by_cases h : 0 < w i ∧ 0 < w j
    · rw [ite_eq_left h]
      calc |T i j| = w i * w j * |inner ℝ (F i j) (∑ k ∈ Finset.univ.erase i, D i k)| := by
            rw [hT, abs_mul, abs_of_nonneg (hww0 i j)]
        _ ≤ 1 * (‖F i j‖ * Q) := by
            refine mul_le_mul (hww i j) ((abs_real_inner_le_norm _ _).trans ?_)
              (abs_nonneg _) zero_le_one
            exact mul_le_mul_of_nonneg_left (hDsum i h.1) (norm_nonneg _)
        _ = ‖F i j‖ * Q := one_mul _
    · rw [ite_eq_right h]
      have h0 : w i * w j = 0 := by
        rcases not_and_or.1 h with h' | h'
        · rw [le_antisymm (not_lt.1 h') (hw0 i), zero_mul]
        · rw [le_antisymm (not_lt.1 h') (hw0 j), mul_zero]
      simp [hT, h0]
  have hTle' : ∀ i j, |T i j| ≤ ‖F i j‖ * Q := fun i j =>
    (hTle i j).trans (by split_ifs; exacts [le_rfl, by positivity])
  -- decomposition of the full sum
  have hsplitT : ∑ i, ∑ j ∈ Finset.univ.erase i, T i j =
      ∑ i ∈ 𝒢, ∑ j ∈ 𝒢.erase i, inner ℝ (F i j) (∑ k ∈ Finset.univ.erase i, D i k) + Bad := by
    have h1 : ∀ i j, T i j = (if i ∈ 𝒢 ∧ j ∈ 𝒢 then T i j else 0) +
        (if i ∈ 𝒢 ∧ j ∈ 𝒢 then 0 else T i j) := fun i j => by split_ifs <;> simp
    rw [hBad]
    simp_rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j]
    simp only [Finset.sum_add_distrib]
    congr 1
    have h2 : ∀ i, ∑ j ∈ Finset.univ.erase i, (if i ∈ 𝒢 ∧ j ∈ 𝒢 then T i j else 0) =
        if i ∈ 𝒢 then ∑ j ∈ 𝒢.erase i, T i j else 0 := by
      intro i
      by_cases hi : i ∈ 𝒢
      · simp only [hi, true_and, ite_true]
        rw [Finset.sum_ite_mem]
        congr 1
        ext j; simp
      · simp [hi]
    simp_rw [h2]
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [hT]
    simp only [hwG i hi, hwG j (Finset.mem_of_mem_erase hj), one_mul]
  have hsplitG : ∑ i ∈ 𝒢, ∑ j ∈ 𝒢.erase i, inner ℝ (F i j) (∑ k ∈ Finset.univ.erase i, D i k) =
      tripleSum 𝒢 (fun i j k => inner ℝ (F i j) (D i k)) + Rep + Out := by
    rw [hRep, hOut, tripleSum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hU' : Finset.univ.erase i = 𝒢.erase i ∪ 𝒢ᶜ := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_compl]
      constructor
      · intro hk
        by_cases hkG : k ∈ 𝒢
        · exact Or.inl ⟨hk, hkG⟩
        · exact Or.inr hkG
      · rintro (⟨hk, -⟩ | hk)
        · exact hk
        · rintro rfl; exact hk hi
    have hdisj : Disjoint (𝒢.erase i) 𝒢ᶜ :=
      Finset.disjoint_left.2 fun k hk hk' =>
        (Finset.mem_compl.1 hk') (Finset.mem_of_mem_erase hk)
    rw [hU', Finset.sum_union hdisj, ← Finset.add_sum_erase _ _ hj, inner_add_right,
      inner_add_right, inner_sum, inner_sum]
    ring
  -- the bad pairs
  have hBadle : |Bad| ≤ (𝒢ᶜ.card : ℝ) * (2 * R * Q) := by
    have hind : ∀ i j, |if i ∈ 𝒢 ∧ j ∈ 𝒢 then 0 else T i j| ≤
        (if i ∈ 𝒢 then 0 else |T i j|) + (if j ∈ 𝒢 then 0 else |T i j|) := by
      intro i j
      by_cases hi : i ∈ 𝒢 <;> by_cases hj : j ∈ 𝒢 <;> simp [hi, hj, abs_nonneg]
    have hA : ∑ i, ∑ j ∈ Finset.univ.erase i, (if i ∈ 𝒢 then 0 else |T i j|) ≤
        (𝒢ᶜ.card : ℝ) * (R * Q) := by
      have : ∀ i, ∑ j ∈ Finset.univ.erase i, (if i ∈ 𝒢 then 0 else |T i j|) =
          if i ∈ 𝒢ᶜ then ∑ j ∈ Finset.univ.erase i, |T i j| else 0 := fun i => by
        by_cases hi : i ∈ 𝒢 <;> simp [hi]
      simp_rw [this]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      calc ∑ i ∈ 𝒢ᶜ, ∑ j ∈ Finset.univ.erase i, |T i j| ≤ ∑ i ∈ 𝒢ᶜ, R * Q := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hwi : 0 < w i
            · calc ∑ j ∈ Finset.univ.erase i, |T i j| ≤
                  ∑ j ∈ Finset.univ.erase i, ‖F i j‖ * Q :=
                    Finset.sum_le_sum fun j _ => hTle' i j
                _ = (∑ j ∈ Finset.univ.erase i, ‖F i j‖) * Q := (Finset.sum_mul _ _ _).symm
                _ ≤ R * Q := mul_le_mul_of_nonneg_right (hFrow i hwi) hQ
            · refine le_trans (le_of_eq (Finset.sum_eq_zero fun j _ => ?_)) (mul_nonneg hR hQ)
              have := hTle i j
              rw [ite_eq_right (fun h => hwi h.1)] at this
              exact le_antisymm this (abs_nonneg _)
        _ = (𝒢ᶜ.card : ℝ) * (R * Q) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hB : ∑ i, ∑ j ∈ Finset.univ.erase i, (if j ∈ 𝒢 then 0 else |T i j|) ≤
        (𝒢ᶜ.card : ℝ) * (R * Q) := by
      rw [cl_sum_offdiag_comm (fun i j => if j ∈ 𝒢 then 0 else |T i j|)]
      have : ∀ j, ∑ i ∈ Finset.univ.erase j, (if j ∈ 𝒢 then 0 else |T i j|) =
          if j ∈ 𝒢ᶜ then ∑ i ∈ Finset.univ.erase j, |T i j| else 0 := fun j => by
        by_cases hj : j ∈ 𝒢 <;> simp [hj]
      simp_rw [this]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      calc ∑ j ∈ 𝒢ᶜ, ∑ i ∈ Finset.univ.erase j, |T i j| ≤ ∑ j ∈ 𝒢ᶜ, R * Q := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hwj : 0 < w j
            · calc ∑ i ∈ Finset.univ.erase j, |T i j| ≤
                  ∑ i ∈ Finset.univ.erase j, ‖F i j‖ * Q :=
                    Finset.sum_le_sum fun i _ => hTle' i j
                _ = (∑ i ∈ Finset.univ.erase j, ‖F i j‖) * Q := (Finset.sum_mul _ _ _).symm
                _ ≤ R * Q := mul_le_mul_of_nonneg_right (hFcol j hwj) hQ
            · refine le_trans (le_of_eq (Finset.sum_eq_zero fun i _ => ?_)) (mul_nonneg hR hQ)
              have := hTle i j
              rw [ite_eq_right (fun h => hwj h.2)] at this
              exact le_antisymm this (abs_nonneg _)
        _ = (𝒢ᶜ.card : ℝ) * (R * Q) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc |Bad| ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, |if i ∈ 𝒢 ∧ j ∈ 𝒢 then 0 else T i j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
            Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i,
          ((if i ∈ 𝒢 then 0 else |T i j|) + (if j ∈ 𝒢 then 0 else |T i j|)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hind i j
      _ = ∑ i, ∑ j ∈ Finset.univ.erase i, (if i ∈ 𝒢 then 0 else |T i j|) +
          ∑ i, ∑ j ∈ Finset.univ.erase i, (if j ∈ 𝒢 then 0 else |T i j|) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
      _ ≤ (𝒢ᶜ.card : ℝ) * (R * Q) + (𝒢ᶜ.card : ℝ) * (R * Q) := add_le_add hA hB
      _ = (𝒢ᶜ.card : ℝ) * (2 * R * Q) := by ring
  -- the repeated partner
  have hReple : |Rep| ≤ U := by
    calc |Rep| ≤ ∑ i ∈ 𝒢, ∑ j ∈ 𝒢.erase i, ‖F i j‖ * ‖D i j‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
              abs_real_inner_le_norm _ _))
      _ = ∑ i ∈ 𝒢, ∑ j ∈ 𝒢.erase i, w i * w j * (‖F i j‖ * ‖D i j‖) :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
            rw [hwG i hi, hwG j (Finset.mem_of_mem_erase hj), one_mul, one_mul]
      _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, w i * w j * (‖F i j‖ * ‖D i j‖) :=
          cl_sum_G_le 𝒢 _ fun i j => mul_nonneg (hww0 i j) (by positivity)
      _ ≤ U := hU
  -- the omitted third label
  have hOutle : |Out| ≤ (𝒢ᶜ.card : ℝ) * (R * Q') := by
    calc |Out| ≤ ∑ i ∈ 𝒢, ∑ j ∈ 𝒢.erase i, ∑ k ∈ 𝒢ᶜ, ‖F i j‖ * ‖D i k‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
                abs_real_inner_le_norm _ _)))
      _ = ∑ i ∈ 𝒢, (∑ j ∈ 𝒢.erase i, ‖F i j‖) * ∑ k ∈ 𝒢ᶜ, ‖D i k‖ :=
          Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i ∈ 𝒢, R * ∑ k ∈ 𝒢ᶜ, ‖D i k‖ := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_
            (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset_erase _ (Finset.subset_univ _)) fun _ _ _ => norm_nonneg _) ?_
          exact hFrow i (by rw [hwG i hi]; exact one_pos)
      _ = R * ∑ k ∈ 𝒢ᶜ, ∑ i ∈ 𝒢, ‖D i k‖ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ R * ∑ k ∈ 𝒢ᶜ, Q' :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
            hDcol k (Finset.mem_compl.1 hk)) hR
      _ = (𝒢ᶜ.card : ℝ) * (R * Q') := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- assembly
  have hfull : ∑ i, ∑ j ∈ Finset.univ.erase i,
      w i * w j * inner ℝ (F i j) (∑ k ∈ Finset.univ.erase i, D i k) -
      tripleSum 𝒢 (fun i j k => inner ℝ (F i j) (D i k)) = Bad + Rep + Out := by
    have := hsplitT
    simp only [hT] at this
    rw [this, hsplitG]
    ring
  rw [hfull]
  calc |Bad + Rep + Out| ≤ |Bad| + |Rep| + |Out| := abs_add_three _ _ _
    _ ≤ (𝒢ᶜ.card : ℝ) * (2 * R * Q) + U + (𝒢ᶜ.card : ℝ) * (R * Q') :=
        add_le_add (add_le_add hBadle hReple) hOutle
    _ = (𝒢ᶜ.card : ℝ) * (2 * R * Q + R * Q') + U := by ring

/-! ### Weighted absolute sums with a repeated partner -/

/-- Position terms, repeated partner `k = j` (rev3 L1355-1358):
`∑_{i≠j} w_i w_j |h^τ_{ij}| |d_{ij}| ≪ p` with parameter `A` on `eq:occ`. -/
def CLPosRepStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ _ _ _ CA e t Zn =>
    ∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Zn i * e.weight N t Zn j *
        (‖e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖ * ‖e.dik N t (Zn i) (Zn j)‖) ≤
      CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 L1355-1360; B.4.12.  Proof: Lemma `disjoint` (`disjoint_corollary`,
`r = 2`) for the kernel `K(z, z') = |h^τ(z, z')| |d(z, z')|` with the weights `w_i w_j`
(measurable, in `[0, 1]`).  Expectation: `|d| ≤ B = (C/N) ∫_0^m 1 k_2(-s) ds`
(`shift_domination`) and `|h^τ| ≲ N⁻¹ ∫_0^τ (k_2(t) + t k_3(t)) dt` up to the one-body terms;
`eq:two` (`two_time_integral_long`) gives `∫ k_2(-s) k_j(t) dμ ≼ (ε + s + t)^{1-j}`, and
`∫_0^m ∫_0^τ ((ε+s+t)^{-1} + (ε+s+t)^{-2}) dt ds ≼ 1` (rev3 L1355-1357: "the same integral
without `t` in the numerator ..., integrated also over `[0, m]`"), so `B ≼ N² · N⁻² ≪ p`; the
one-body terms by spatial integration.  Incident bound: for `w_i > 0`,
`∑_{j≠i} (|h^τ_{ij}| + |h^τ_{ji}|) ≼ D_0 M` (`eq:active`) and `|d_{ij}| ≤ B_i ≼ m M_1`
(`eq:rowsB`), so `J ≼ D_0 M m M_1 ≪ 1` (`cl_pos_numerics`).  Assembled by
`clr_repeated_of_parts`; the expectation is the leaf `cl_pos_expectation`. -/
theorem cl_pos_repeated : CLPosRepStatement :=
  clr_repeated_of_parts
    (fun _ e N t z z' => ‖e.hP N (tauLong e.β e.κ N) t z z'‖ * ‖e.dik N t z z'‖)
    (fun _ _ _ _ _ _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    clr_pos_meas cl_pos_expectation clr_pos_incident

/-- Velocity terms, repeated partner `k = j` (rev3 L1352-1354):
`∑_{i≠j} w_i w_j |g^τ_{ij}| |C_{ij}| ≪ p` with parameter `A` on `eq:occ`. -/
def CLVelRepStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ _ _ _ CA e t Zn =>
    ∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Zn i * e.weight N t Zn j *
        (‖e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖ * ‖e.Cik N t Zn i j‖) ≤
      CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 L1352-1354, L1358-1360; B.4.12.  Proof: as `cl_pos_repeated`, for
the kernel `|g^τ(z, z')| |C(z, z')|`, `C = Y + A`.  Expectation `≼ 1`: for a force at time `-s`,
`∫_0^τ ((ε+s+t)^{-1} + t (ε+s+t)^{-2}) dt ≼ 1` (`eq:two`), at `s = 0` for `Y` and averaged over
`[0, m]` for `A`; the one-body term `E_t(x_i)/(N-1)` by `N ‖g^τ‖_{row,1} ≼ τ²` (`eq:rowg`).
Incident bound: for `w_i > 0`, `|C_{ij}| ≤ ∑_k |C_{ik}| ≼ D_0 A_*` and
`∑_j (|g^τ_{ij}| + |g^τ_{ji}|) ≼ D_0 τ M` (`eq:active`), so `J ≼ D_0² τ M A_* ≪ 1`
(`cl_vel_numerics`).  (Short paper analogue: `common_label_bound`, A.S4.17.)  Assembled by
`clr_repeated_of_parts` with `C_{ij} = cPairLong (Z i) (Z j)`; the expectation is the leaf
`cl_vel_expectation`. -/
theorem cl_vel_repeated : CLVelRepStatement :=
  clr_repeated_of_parts
    (fun _ e N t z z' => ‖e.gP N (tauLong e.β e.κ N) t z z'‖ * ‖e.cPairLong N t z z'‖)
    (fun _ _ _ _ _ _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    clr_vel_meas cl_vel_expectation clr_vel_incident

/-- Velocity terms, the residual `R^*` of `eq:res` (rev3 L1334-1351): by `eq:each`
`|R^*_i| ≲_A ∑_{k≠i} J_{ik}(q_i + q_k)`, and
`∑_{i≠j} w_i w_j |g^τ_{ij}| ∑_{k≠i} J_{ik}(q_i + q_k) ≪ p` with parameter `A` on `eq:occ`. -/
def CLVelResStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ Cb _ _ CA e t Zn =>
    ∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Zn i * e.weight N t Zn j *
        (‖e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖ *
          ∑ k ∈ Finset.univ.erase i,
            e.Jik Cb N t (Zn i) (Zn k) * (e.qLab Cb N t Zn i + e.qLab Cb N t Zn k)) ≤
      CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 L1334-1351; B.4.12.  Proof (the paper's): restrict first `i, j`,
then `k`, to a maximal row-good `𝒢` (`w = 1` there).  Per omitted index the cost is
`≼ D_0³ τ M A_* (m² M_1/ε) ≪ 1` (`eq:active` for the rows at `w_i > 0`; for an omitted `k`, sum
first in `j`, then over `i ∈ 𝒢` towards `k`: `J_{ik} ≲ (m/ε) B_{ik}`, `B_{ik} ≲ m A_* Z^*_{ik}` and
the column condition `∑_{i∈𝒢} V_{ik} ≤ D_0` of `IsRowGoodLong`, with `q_k ≼ M_1` by `eq:rowsB`),
times `|𝒢ᶜ| ≼ p` (`eq:active`).  On `𝒢`, `q_i + q_k ≼ D_0 A_*`; for distinct `i, j, k` the
expectation of `∑ |g^τ_{ij}| J_{ik}` is `≤ N³ ‖g^τ‖_{row,1} ‖J‖_{row,1} ≼ N τ² m²`
(`eq:rowg`, `eq:bj`), so `D_0 A_* N τ² m² ≪ p` (`largecost_inequalities`); for `j = k`,
`eq:two` gives `D_0 A_* m ∫_0^m ∫_0^τ ((ε+s+t)^{-2} + t (ε+s+t)^{-3}) dt ds ≼ D_0 A_* m`;
Lemma `disjoint` (`r = 3` and `r = 2`, incident bounds from `eq:active`, `eq:rowsB`) concludes.
Here: the restriction is `clr_res_generic`, the column bound `∑_{i∈𝒢} J_{ik} ≲ (m/ε) m A_* D_0`
comes from `active_pair_J`, `active_pair_B`, the column and `Z^*` clauses of `IsRowGoodLong`; the
pair term is `clr_res_pair` (expectation leaf `cl_res_pair_expectation`) and the triple term is
the leaf `cl_res_triple`, both carrying the factor `D_0 A_*`. -/
theorem cl_vel_residual : CLVelResStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  have hβ := hD.β_mem
  have hκ := hD.κ_mem.1
  obtain ⟨cP, hcP, HP⟩ := clr_res_pair ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨cT, hcT, HT⟩ := cl_res_triple ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨cA, -, HA⟩ := active_and_omission_long ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hcPT : 0 < min cP cT := lt_min hcP hcT
  set σ₀ : ℝ := min (κ / 16) (min cP cT / 2) with hσ₀d
  have hσ₀ : 0 < σ₀ := lt_min (by positivity) (by linarith)
  have hσ₀κ : σ₀ ≤ κ / 16 := min_le_left _ _
  have hσ₀P : σ₀ ≤ cP / 2 :=
    (min_le_right _ _).trans (by have := min_le_left cP cT; linarith)
  have hσ₀T : σ₀ ≤ cT / 2 :=
    (min_le_right _ _).trans (by have := min_le_right cP cT; linarith)
  set c₁ : ℝ := min (κ / 8) (min cP cT / 2) with hc₁d
  have hc₁κ : c₁ ≤ κ / 8 := min_le_left _ _
  have hc₁P : c₁ ≤ cP / 2 := (min_le_right _ _).trans (by have := min_le_left cP cT; linarith)
  have hc₁T : c₁ ≤ cT / 2 := (min_le_right _ _).trans (by have := min_le_right cP cT; linarith)
  refine ⟨c₁, lt_min (by positivity) (by linarith), fun Cb hCb σ hσ => ?_⟩
  obtain ⟨_, HA⟩ := HA Cb hCb σ₀ hσ₀
  obtain ⟨_, HP⟩ := HP Cb hCb σ hσ
  obtain ⟨_, HT⟩ := HT Cb hCb σ hσ
  obtain ⟨CB, NB, HB⟩ := active_pair_B ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ₀ hσ₀
  obtain ⟨CJ, NJ, HJ⟩ := active_pair_J ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ₀ hσ₀
  refine ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CAa, Na, HA⟩ := HA (A + 1 + 1) (by linarith) C₁ C₂ hC₁
  obtain ⟨CAp, Np, HP⟩ := HP (A + 1 + 1) (by linarith) C₁ C₂ hC₁
  obtain ⟨CAt, Nt, HT⟩ := HT (A + 1 + 1) (by linarith) C₁ C₂ hC₁
  obtain ⟨c₀, -, HR⟩ := rowsB_bound ω T β c κ W n fin ϕ Cg hLD χ hD.profile Cb hCb C₁ C₂ hC₁
  obtain ⟨Cσ, NR, HR⟩ := HR σ₀ hσ₀ (A + 1 + 1) (by linarith)
  set K₁ : ℝ := |CAa| + 1 + |Cσ| with hK₁
  set CA : ℝ := |CAa| * (2 * (|CAa| * (|CAa| * K₁)) + |CAa| * (K₁ * (|CJ| * |CB|))) +
    2 * |CAa| * (|CAp| + |CAt|) with hCAd
  refine ⟨CA, max (max (max Na Np) (max Nt NR)) (max (max NB NJ) 3),
    fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNa, hNp⟩, hNt, hNR⟩, ⟨hNB, hNJ⟩, hN3⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have hRB := HR f φ hLS N hNR t ht
  unfold ParamExceptionalAt at hRB
  refine each_paramExc_union hβ hκ hN1 ?_
    (each_paramExc_union hβ hκ hN1 subset_rfl (HA f φ N Kε ob hS hNa t ht)
      (HP f φ N Kε ob hS hNp t ht))
    (each_paramExc_union hβ hκ hN1 subset_rfl hRB (HT f φ N Kε ob hS hNt t ht))
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  rintro Z ⟨hO, hZ⟩
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hcon
  obtain ⟨⟨hA', hP'⟩, hR', hT'⟩ := hcon
  have hAct := not_not.1 fun h => hA' ⟨hO, h⟩
  have hRep := not_not.1 fun h => hP' ⟨hO, h⟩
  have hRB' := not_not.1 fun h => hR' ⟨hO, h⟩
  have hTri := not_not.1 fun h => hT' ⟨hO, h⟩
  refine hZ ?_
  obtain ⟨𝒢, h𝒢⟩ := clr_exists_maximalRowGood e hN1 t Z σ₀
  obtain ⟨hcard, hwG, hrowA, -⟩ := hAct 𝒢 h𝒢
  -- scales
  set L := lScale N with hLd
  set p := pLong β κ N with hpd
  set m := mLong β κ N with hmd
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL0 : 0 < L := by linarith
  have hp0 : 0 ≤ p := (Real.rpow_pos_of_pos hL0 _).le
  have hm : 0 < m := mLong_pos' β κ hN1
  have hε : 0 < cutoffScale β N := cutoffScale_pos' β hN1
  have hℓ : 0 ≤ L ^ σ₀ := Real.rpow_nonneg hL0.le _
  have hℓ1 : 1 ≤ L ^ σ₀ := Real.one_le_rpow hL1 hσ₀.le
  have hD0 : 0 ≤ D0Long κ N := Real.rpow_nonneg hL0.le _
  have hM : 0 ≤ MLong β N := by unfold MLong cutoffScale; positivity
  have hτ : 0 ≤ tauLong β κ N := Real.rpow_nonneg hL0.le _
  have hAs : 0 ≤ AStarLong β κ N := Real.rpow_nonneg hL0.le _
  have hM1 : 0 ≤ M1Long β N := Real.rpow_nonneg hL0.le _
  obtain ⟨hAM, hM11, hD01, -⟩ := cl_res_scales hβ hD.κ_mem hN1
  have hJ0 : ∀ z z', 0 ≤ e.Jik Cb N t z z' := fun z z' =>
    AvgCtx.jPair_nonneg _ hCb.le hε.le N hm.le t z z'
  have hBik0 : ∀ z z', 0 ≤ e.Bik Cb N t z z' := fun z z' =>
    PairEnv.Bik_nonneg e hCb.le (N := N) hm.le t z z'
  have hq0 : ∀ a, 0 ≤ e.qLab Cb N t Z a := by
    intro a
    have hB : 0 ≤ e.Bi Cb N t Z a := by
      show 0 ≤ ∑ k ∈ Finset.univ.erase a, e.Bik Cb N t (Z a) (Z k)
      exact Finset.sum_nonneg fun k _ => hBik0 _ _
    show 0 ≤ 1 + e.Bi Cb N t Z a / m
    positivity
  have hw : ∀ i, 0 ≤ e.weight N t Z i ∧ e.weight N t Z i ≤ 1 := fun i =>
    hD.profile.mem_Icc_fixedCore _
  -- the bounds of the reduction
  set R : ℝ := |CAa| * L ^ σ₀ * (D0Long κ N * tauLong β κ N * MLong β N) with hRd
  set Jb : ℝ := |CAa| * L ^ σ₀ *
    (D0Long κ N * AStarLong β κ N * m ^ 2 / cutoffScale β N) with hJbd
  set qb : ℝ := |CAa| * L ^ σ₀ * (D0Long κ N * AStarLong β κ N) with hqbd
  set Qm : ℝ := 1 + |Cσ| * L ^ σ₀ * M1Long β N with hQmd
  set Jc : ℝ := |CJ| * (m / cutoffScale β N) * (m * (|CB| * (AStarLong β κ N * D0Long κ N)))
    with hJcd
  have hrow : ∀ i, 0 < e.weight N t Z i →
      ∑ j ∈ Finset.univ.erase i, (‖e.gP N (tauLong β κ N) t (Z i) (Z j)‖ +
        ‖e.gP N (tauLong β κ N) t (Z j) (Z i)‖) ≤ R := fun i hi =>
    ((hrowA i hi).1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hℓ) (by positivity))
  have hJrow : ∀ i, 0 < e.weight N t Z i →
      ∑ k ∈ Finset.univ.erase i, e.Jik Cb N t (Z i) (Z k) ≤ Jb := fun i hi => by
    have h2 : e.Ji Cb N t Z i ≤ _ := (hrowA i hi).2.2.2
    exact h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hℓ) (by positivity))
  have hqw : ∀ i, 0 < e.weight N t Z i → e.qLab Cb N t Z i ≤ qb := fun i hi => by
    have h2 := (hrowA i hi).2.2.1
    have h3 : 0 ≤ ∑ k ∈ Finset.univ.erase i, ‖e.Cik N t Z i k‖ :=
      Finset.sum_nonneg fun k _ => norm_nonneg _
    have h4 : CAa * L ^ σ₀ * (D0Long κ N * AStarLong β κ N) ≤ qb :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hℓ)
        (by positivity)
    linarith
  have hqall : ∀ k, e.qLab Cb N t Z k ≤ Qm := fun k => by
    have h1 : e.Bi Cb N t Z k ≤ Cσ * L ^ σ₀ * (m * M1Long β N) := hRB'.1 k
    show 1 + e.Bi Cb N t Z k / m ≤ Qm
    have h2 : e.Bi Cb N t Z k / m ≤ |Cσ| * L ^ σ₀ * M1Long β N := by
      rw [div_le_iff₀ hm]
      calc e.Bi Cb N t Z k ≤ Cσ * L ^ σ₀ * (m * M1Long β N) := h1
        _ ≤ |Cσ| * L ^ σ₀ * (m * M1Long β N) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) hℓ) (by positivity)
        _ = |Cσ| * L ^ σ₀ * M1Long β N * m := by ring
    rw [hQmd]
    linarith
  -- the column bound of `J` over `𝒢`
  have hZcol : ∀ k, k ∉ 𝒢 → ∑ i ∈ 𝒢, e.Zstar N t (Z i) (Z k) ≤ D0Long κ N := by
    intro k hk
    have h1 := h𝒢.1.2.1 k
    rw [Finset.erase_eq_of_notMem hk] at h1
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) h1
    have hik : i ≠ k := fun h => hk (h ▸ hi)
    have hZ1 : e.Zstar N t (Z i) (Z k) < 1 := by
      by_contra hc
      exact (h𝒢.1.2.2.1 i k hik (not_lt.1 hc)).1 hi
    show e.Zstar N t (Z i) (Z k) ≤ e.Hvis N t (Z i) (Z k) + min 1 (e.Zstar N t (Z i) (Z k))
    rw [min_eq_right hZ1.le]
    linarith [PairEnv.Hvis_nonneg e hN1 t (Z i) (Z k)]
  have hJcol : ∀ k, k ∉ 𝒢 → ∑ i ∈ 𝒢, e.Jik Cb N t (Z i) (Z k) ≤ Jc := by
    intro k hk
    have hJi : ∀ i, e.Jik Cb N t (Z i) (Z k) ≤
        |CJ| * (m / cutoffScale β N) * (m * (|CB| * AStarLong β κ N)) *
          e.Zstar N t (Z i) (Z k) := by
      intro i
      have h1 : e.Jik Cb N t (Z i) (Z k) ≤
          |CJ| * (m / cutoffScale β N) * e.Bik Cb N t (Z i) (Z k) :=
        HJ f φ N Kε ob hS hNJ t ht (Z i) (Z k) |CJ| (le_abs_self _)
      have h2 : e.Bik Cb N t (Z i) (Z k) / m ≤
          |CB| * (AStarLong β κ N * e.Zstar N t (Z i) (Z k)) :=
        HB f φ N Kε ob hS hNB t ht (Z i) (Z k) |CB| (le_abs_self _)
      have h2' : e.Bik Cb N t (Z i) (Z k) ≤
          m * (|CB| * AStarLong β κ N) * e.Zstar N t (Z i) (Z k) := by
        rw [div_le_iff₀ hm] at h2
        linarith
      calc e.Jik Cb N t (Z i) (Z k) ≤ |CJ| * (m / cutoffScale β N) * e.Bik Cb N t (Z i) (Z k) :=
            h1
        _ ≤ |CJ| * (m / cutoffScale β N) *
            (m * (|CB| * AStarLong β κ N) * e.Zstar N t (Z i) (Z k)) :=
            mul_le_mul_of_nonneg_left h2' (by positivity)
        _ = _ := by ring
    calc ∑ i ∈ 𝒢, e.Jik Cb N t (Z i) (Z k) ≤ ∑ i ∈ 𝒢,
          |CJ| * (m / cutoffScale β N) * (m * (|CB| * AStarLong β κ N)) *
            e.Zstar N t (Z i) (Z k) := Finset.sum_le_sum fun i _ => hJi i
      _ = |CJ| * (m / cutoffScale β N) * (m * (|CB| * AStarLong β κ N)) *
            ∑ i ∈ 𝒢, e.Zstar N t (Z i) (Z k) := (Finset.mul_sum _ _ _).symm
      _ ≤ |CJ| * (m / cutoffScale β N) * (m * (|CB| * AStarLong β κ N)) * D0Long κ N :=
          mul_le_mul_of_nonneg_left (hZcol k hk) (by positivity)
      _ = Jc := by rw [hJcd]; ring
  -- the reduction
  have hgen := clr_res_generic 𝒢 (fun a => e.weight N t Z a)
    (fun a b => ‖e.gP N (tauLong β κ N) t (Z a) (Z b)‖) (fun a b => e.Jik Cb N t (Z a) (Z b))
    (fun a => e.qLab Cb N t Z a) (fun a => (hw a).1) (fun a => (hw a).2) hwG
    (fun _ _ => norm_nonneg _) (fun _ _ => hJ0 _ _) hq0 (by positivity) (by positivity)
    (by positivity) (by positivity) hrow hJrow hqw hqall hJcol
  refine (le_of_eq_of_le ?_ hgen).trans ?_
  · rfl
  -- the repeated partner and the triple sum
  set P : ℝ := ∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Z i * e.weight N t Z j *
    (‖e.gP N (tauLong β κ N) t (Z i) (Z j)‖ * e.Jik Cb N t (Z i) (Z j)) with hPd
  set Tr : ℝ := ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
    e.weight N t Z i * e.weight N t Z j * e.weight N t Z k *
      (‖e.gP N (tauLong β κ N) t (Z i) (Z j)‖ * e.Jik Cb N t (Z i) (Z k)) with hTd
  have hPeq : D0Long κ N * AStarLong β κ N * P =
      ∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Z i * e.weight N t Z j *
        (‖e.gP N (tauLong β κ N) t (Z i) (Z j)‖ *
          (D0Long κ N * AStarLong β κ N * e.Jik Cb N t (Z i) (Z j))) := by
    rw [hPd]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hTeq : D0Long κ N * AStarLong β κ N * Tr =
      ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        e.weight N t Z i * e.weight N t Z j * e.weight N t Z k *
          (‖e.gP N (tauLong β κ N) t (Z i) (Z j)‖ *
            (D0Long κ N * AStarLong β κ N * e.Jik Cb N t (Z i) (Z k))) := by
    rw [hTd]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hP' : D0Long κ N * AStarLong β κ N * P ≤ CAp * L ^ (-cP) * p := hPeq ▸ hRep
  have hT' : D0Long κ N * AStarLong β κ N * Tr ≤ CAt * L ^ (-cT) * p := hTeq ▸ hTri
  -- numerics
  have hLc : ∀ {a b : ℝ}, a ≤ b → L ^ (-b) ≤ L ^ (-a) := fun h =>
    Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg h)
  have hσP : L ^ σ₀ * L ^ (-cP) ≤ L ^ (-c₁) := by
    rw [← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hσT : L ^ σ₀ * L ^ (-cT) ≤ L ^ (-c₁) := by
    rw [← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hB2 : 2 * qb * (P + Tr) ≤ 2 * |CAa| * (|CAp| + |CAt|) * L ^ (-c₁) * p := by
    have e1 : 2 * qb * (P + Tr) = 2 * |CAa| * L ^ σ₀ *
        (D0Long κ N * AStarLong β κ N * P + D0Long κ N * AStarLong β κ N * Tr) := by
      rw [hqbd]; ring
    rw [e1]
    have h1 : D0Long κ N * AStarLong β κ N * P + D0Long κ N * AStarLong β κ N * Tr ≤
        |CAp| * L ^ (-cP) * p + |CAt| * L ^ (-cT) * p := by
      have := Real.rpow_nonneg hL0.le (-cP)
      have := Real.rpow_nonneg hL0.le (-cT)
      refine add_le_add (hP'.trans ?_) (hT'.trans ?_)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
          (by positivity)) hp0
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
          (by positivity)) hp0
    calc 2 * |CAa| * L ^ σ₀ * (D0Long κ N * AStarLong β κ N * P +
          D0Long κ N * AStarLong β κ N * Tr) ≤
        2 * |CAa| * L ^ σ₀ * (|CAp| * L ^ (-cP) * p + |CAt| * L ^ (-cT) * p) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * |CAa| * p * (|CAp| * (L ^ σ₀ * L ^ (-cP)) + |CAt| * (L ^ σ₀ * L ^ (-cT))) := by
          ring
      _ ≤ 2 * |CAa| * p * (|CAp| * L ^ (-c₁) + |CAt| * L ^ (-c₁)) := by
          gcongr
      _ = 2 * |CAa| * (|CAp| + |CAt|) * L ^ (-c₁) * p := by ring
  -- the omitted labels
  set X1 : ℝ := D0Long κ N * tauLong β κ N * MLong β N with hX1
  set X2 : ℝ := D0Long κ N * AStarLong β κ N * m ^ 2 / cutoffScale β N with hX2
  set X3 : ℝ := D0Long κ N * M1Long β N with hX3
  have hX10 : 0 ≤ X1 := by positivity
  have hX20 : 0 ≤ X2 := by positivity
  have hX30 : 0 ≤ X3 := by positivity
  have hS : qb + Qm ≤ K₁ * L ^ σ₀ * X3 := by
    have h1 : qb ≤ |CAa| * L ^ σ₀ * X3 :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAM hD0) (by positivity)
    have h2 : (1 : ℝ) ≤ L ^ σ₀ * X3 :=
      one_le_mul_of_one_le_of_one_le hℓ1 (one_le_mul_of_one_le_of_one_le hD01 hM11)
    have h3 : |Cσ| * L ^ σ₀ * M1Long β N ≤ |Cσ| * L ^ σ₀ * X3 :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hM1 hD01) (by positivity)
    have e1 : K₁ * L ^ σ₀ * X3 =
        |CAa| * L ^ σ₀ * X3 + L ^ σ₀ * X3 + |Cσ| * L ^ σ₀ * X3 := by
      rw [hK₁]; ring
    rw [e1]
    linarith only [h1, h2, h3, hQmd]
  have hJc : Jc ≤ |CJ| * |CB| * L ^ σ₀ * X2 := by
    have : Jc = |CJ| * |CB| * X2 := by rw [hJcd, hX2]; ring
    rw [this]
    calc |CJ| * |CB| * X2 = |CJ| * |CB| * X2 * 1 := by ring
      _ ≤ |CJ| * |CB| * X2 * L ^ σ₀ := mul_le_mul_of_nonneg_left hℓ1 (by positivity)
      _ = |CJ| * |CB| * L ^ σ₀ * X2 := by ring
  have hS0 : 0 ≤ qb + Qm := by positivity
  have hcost : 2 * (R * (Jb * (qb + Qm))) + R * ((qb + Qm) * Jc) ≤
      (2 * (|CAa| * (|CAa| * K₁)) + |CAa| * (K₁ * (|CJ| * |CB|))) *
        (L ^ σ₀ * L ^ σ₀ * L ^ σ₀ * (X1 * X2 * X3)) := by
    have hR' : R = |CAa| * L ^ σ₀ * X1 := by rw [hRd]
    have hJb' : Jb = |CAa| * L ^ σ₀ * X2 := by rw [hJbd]
    rw [hR', hJb']
    have hK0 : 0 ≤ K₁ := by positivity
    have h1 : 2 * (|CAa| * L ^ σ₀ * X1 * (|CAa| * L ^ σ₀ * X2 * (qb + Qm))) ≤
        2 * (|CAa| * L ^ σ₀ * X1 * (|CAa| * L ^ σ₀ * X2 * (K₁ * L ^ σ₀ * X3))) := by
      gcongr
    have h2 : |CAa| * L ^ σ₀ * X1 * ((qb + Qm) * Jc) ≤
        |CAa| * L ^ σ₀ * X1 * ((K₁ * L ^ σ₀ * X3) * (|CJ| * |CB| * L ^ σ₀ * X2)) := by
      gcongr
    calc _ ≤ 2 * (|CAa| * L ^ σ₀ * X1 * (|CAa| * L ^ σ₀ * X2 * (K₁ * L ^ σ₀ * X3))) +
          |CAa| * L ^ σ₀ * X1 * ((K₁ * L ^ σ₀ * X3) * (|CJ| * |CB| * L ^ σ₀ * X2)) :=
          add_le_add h1 h2
      _ = _ := by ring
  have hnum := cl_res_numerics hβ hκ hN1 (σ := σ₀) (by linarith)
  have hcard' : ((𝒢ᶜ.card : ℕ) : ℝ) ≤ |CAa| * L ^ σ₀ * p :=
    hcard.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hℓ) hp0)
  have hκc : L ^ (-(κ / 8)) ≤ L ^ (-c₁) := hLc hc₁κ
  have hB1 : ((𝒢ᶜ.card : ℕ) : ℝ) * (2 * (R * (Jb * (qb + Qm))) + R * ((qb + Qm) * Jc)) ≤
      |CAa| * (2 * (|CAa| * (|CAa| * K₁)) + |CAa| * (K₁ * (|CJ| * |CB|))) * L ^ (-c₁) * p := by
    have hK : 0 ≤ 2 * (|CAa| * (|CAa| * K₁)) + |CAa| * (K₁ * (|CJ| * |CB|)) := by positivity
    calc ((𝒢ᶜ.card : ℕ) : ℝ) * (2 * (R * (Jb * (qb + Qm))) + R * ((qb + Qm) * Jc)) ≤
        (|CAa| * L ^ σ₀ * p) * ((2 * (|CAa| * (|CAa| * K₁)) + |CAa| * (K₁ * (|CJ| * |CB|))) *
          (L ^ σ₀ * L ^ σ₀ * L ^ σ₀ * (X1 * X2 * X3))) :=
          mul_le_mul hcard' hcost (by positivity) (by positivity)
      _ = |CAa| * (2 * (|CAa| * (|CAa| * K₁)) + |CAa| * (K₁ * (|CJ| * |CB|))) * p *
          (L ^ σ₀ * L ^ σ₀ * L ^ σ₀ * L ^ σ₀ * (X1 * X2 * X3)) := by ring
      _ ≤ |CAa| * (2 * (|CAa| * (|CAa| * K₁)) + |CAa| * (K₁ * (|CJ| * |CB|))) * p *
          L ^ (-c₁) := mul_le_mul_of_nonneg_left (hnum.trans hκc) (by positivity)
      _ = _ := by ring
  calc ((𝒢ᶜ.card : ℕ) : ℝ) * (2 * (R * (Jb * (qb + Qm))) + R * ((qb + Qm) * Jc)) +
        2 * qb * (P + Tr) ≤
      |CAa| * (2 * (|CAa| * (|CAa| * K₁)) + |CAa| * (K₁ * (|CJ| * |CB|))) * L ^ (-c₁) * p +
        2 * |CAa| * (|CAp| + |CAt|) * L ^ (-c₁) * p := add_le_add hB1 hB2
    _ = CA * L ^ (-c₁) * p := by rw [hCAd]; ring

end CoulombCutoff
