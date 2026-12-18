module

public import CoulombCutoff.Long.S4Pair.Taylor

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
* The exponent arithmetic `L^{3σ} D_0 M m M_1 ≤ L^{-κ/8}` and `L^{3σ} D_0² τ M A_* ≤ L^{-κ/8}`
  for `σ ≤ κ/8` (`cl_pos_numerics`, `cl_vel_numerics`; rev3 L1324, L1339-1341).
* Three sorried leaves, the weighted absolute sums with a repeated partner, each `≪ p` with
  parameter `A` (rev3 L1344-1362; Lemma `disjoint` with the expectations of `eq:two`, `eq:bj`,
  `eq:rowg` and the incident bounds of `eq:active`, `eq:rowsB`):
  `cl_pos_repeated` (`∑ w_i w_j |h^τ_{ij}| |d_{ij}|`), `cl_vel_repeated`
  (`∑ w_i w_j |g^τ_{ij}| |C_{ij}|`) and `cl_vel_residual`
  (`∑ w_i w_j |g^τ_{ij}| ∑_{k≠i} J_{ik}(q_i + q_k)`, which bounds the `R^*` part of `e_i` by
  `eq:each`).

Differs from the paper: the leaves are stated for the unrestricted sums weighted by `w_i w_j`
(the paper restricts to `𝒢` first; `w = 1` on `𝒢`, `w ≥ 0`, so the weighted sums dominate the
restricted ones), as in the Short paper (`common_label_bound`, A.S4.17).

Main declarations: `cl_generic`, `cl_pos_numerics`, `cl_vel_numerics`, `CLPosRepStatement`,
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

/-! ### Exponent arithmetic -/

/-- `2y - e + max(a_*, 2y) ≤ -12κ` (rev3 L1324: `D_0 M m M_1 ≪ 1`). -/
theorem cl_exp_pos {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) :
    2 * yExp β - eExp β κ + max (aStar β) (2 * yExp β) ≤ -(12 * κ) := by
  obtain ⟨h1, h2⟩ := hβ
  have he : eExp β κ = max (21 - 3 * aStar β / 2) ((21 + 3 * yExp β) / 2) + 12 * κ := rfl
  have ha : aStar β = (42 + 4 * yExp β) / 11 := rfl
  have hy : yExp β = 42 * β - 21 := rfl
  have h3 := le_max_right (21 - 3 * aStar β / 2) ((21 + 3 * yExp β) / 2)
  rcases max_choice (aStar β) (2 * yExp β) with h | h <;> rw [h] <;> linarith

/-- `-γ + 2y + max(0, 9y/10 - 21/10) + 7κ ≤ -2κ`, i.e. `τ M A_* ≤ L^{-2κ}` (rev3 L1341). -/
theorem cl_exp_vel {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) :
    -gammaExp β κ + 2 * yExp β + (max 0 (9 * yExp β / 10 - 21 / 10) + 7 * κ) ≤ -(2 * κ) := by
  obtain ⟨h1, h2⟩ := hβ
  have hg : gammaExp β κ = max (aStar β) ((29 * yExp β - 21) / 10) + 9 * κ := rfl
  have ha : aStar β = (42 + 4 * yExp β) / 11 := rfl
  have hy : yExp β = 42 * β - 21 := rfl
  have h3 := le_max_left (aStar β) ((29 * yExp β - 21) / 10)
  have h4 := le_max_right (aStar β) ((29 * yExp β - 21) / 10)
  rcases max_choice 0 (9 * yExp β / 10 - 21 / 10) with h | h <;> rw [h] at * <;>
  · have h5 := le_max_left 0 (9 * yExp β / 10 - 21 / 10)
    have h6 := le_max_right 0 (9 * yExp β / 10 - 21 / 10)
    rw [h] at h5 h6
    rw [hg]; linarith

/-- **Cost of the omitted labels, position terms** (rev3 L1324): for `σ ≤ κ/8`,
`L^{3σ} D_0 M m M_1 ≤ L^{-κ/8}`. -/
theorem cl_pos_numerics {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ)
    {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : σ ≤ κ / 8) :
    lScale N ^ σ * lScale N ^ σ * lScale N ^ σ *
      (D0Long κ N * MLong β N * (mLong β κ N * M1Long β N)) ≤ lScale N ^ (-(κ / 8)) := by
  obtain ⟨hx, hx1, -, -, -, hlM, -, -, hlm, hlM1, -⟩ := largecost_logs β κ hN
  set ℓ := Real.log (lScale N) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hx1
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hMp : 0 < MLong β N := by unfold MLong cutoffScale; positivity
  have hmp : 0 < mLong β κ N := Real.rpow_pos_of_pos hx _
  have hM1p : 0 < M1Long β N := Real.rpow_pos_of_pos hx _
  have hDp : 0 < D0Long κ N := Real.rpow_pos_of_pos hx _
  have hσp : 0 < lScale N ^ σ := Real.rpow_pos_of_pos hx _
  have hlD : Real.log (D0Long κ N) = κ / 4 * ℓ := by unfold D0Long; rw [Real.log_rpow hx]
  have hlσ : Real.log (lScale N ^ σ) = σ * ℓ := Real.log_rpow hx _
  have hlc : Real.log (lScale N ^ (-(κ / 8))) = -(κ / 8) * ℓ := Real.log_rpow hx _
  refine (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hx _)).1 ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    hlσ, hlD, hlM, hlm, hlM1, hlc]
  have h1 := mul_le_mul_of_nonneg_right (cl_exp_pos (κ := κ) hβ) hℓ0
  have h2 := mul_le_mul_of_nonneg_right hσ hℓ0
  nlinarith

/-- **Cost of the omitted labels, velocity terms** (rev3 L1336-1341): for `σ ≤ κ/8`,
`L^{3σ} (D_0 τ M)(D_0 A_*) ≤ L^{-κ/8}`. -/
theorem cl_vel_numerics {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ)
    {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : σ ≤ κ / 8) :
    lScale N ^ σ * lScale N ^ σ * lScale N ^ σ *
      ((D0Long κ N * tauLong β κ N * MLong β N) * (D0Long κ N * AStarLong β κ N)) ≤
        lScale N ^ (-(κ / 8)) := by
  obtain ⟨hx, hx1, -, -, -, hlM, -, hlτ, -, -, hlA⟩ := largecost_logs β κ hN
  set ℓ := Real.log (lScale N) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hx1
  have hMp : 0 < MLong β N := by unfold MLong cutoffScale; positivity
  have hτp : 0 < tauLong β κ N := Real.rpow_pos_of_pos hx _
  have hAp : 0 < AStarLong β κ N := Real.rpow_pos_of_pos hx _
  have hDp : 0 < D0Long κ N := Real.rpow_pos_of_pos hx _
  have hσp : 0 < lScale N ^ σ := Real.rpow_pos_of_pos hx _
  have hlD : Real.log (D0Long κ N) = κ / 4 * ℓ := by unfold D0Long; rw [Real.log_rpow hx]
  have hlσ : Real.log (lScale N ^ σ) = σ * ℓ := Real.log_rpow hx _
  have hlc : Real.log (lScale N ^ (-(κ / 8))) = -(κ / 8) * ℓ := Real.log_rpow hx _
  refine (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hx _)).1 ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), hlσ, hlD, hlM, hlτ, hlA, hlc]
  have h1 := mul_le_mul_of_nonneg_right (cl_exp_vel (κ := κ) hβ) hℓ0
  have h2 := mul_le_mul_of_nonneg_right hσ hℓ0
  nlinarith

/-! ### The leaves: weighted absolute sums with a repeated partner -/

/-- Position terms, repeated partner `k = j` (rev3 L1355-1358):
`∑_{i≠j} w_i w_j |h^τ_{ij}| |d_{ij}| ≪ p` with parameter `A` on `eq:occ`. -/
def CLPosRepStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ _ _ _ CA e t Zn =>
    ∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Zn i * e.weight N t Zn j *
        (‖e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖ * ‖e.dik N t (Zn i) (Zn j)‖) ≤
      CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- **Leaf** (rev3 L1355-1360; B.4.12).  Informal proof: Lemma `disjoint` (`disjoint_corollary`,
`r = 2`) for the kernel `K(z, z') = |h^τ(z, z')| |d(z, z')|` with the weights `w_i w_j`
(measurable, in `[0, 1]`).  Expectation: `|d| ≤ B = (C/N) ∫_0^m 1 k_2(-s) ds`
(`shift_domination`) and `|h^τ| ≲ N⁻¹ ∫_0^τ (k_2(t) + t k_3(t)) dt` up to the one-body terms;
`eq:two` (`two_time_integral_long`) gives `∫ k_2(-s) k_j(t) dμ ≼ (ε + s + t)^{1-j}`, and
`∫_0^m ∫_0^τ ((ε+s+t)^{-1} + (ε+s+t)^{-2}) dt ds ≼ 1` (rev3 L1355-1357: "the same integral
without `t` in the numerator ..., integrated also over `[0, m]`"), so `B ≼ N² · N⁻² ≪ p`; the
one-body terms by spatial integration.  Incident bound: for `w_i > 0`,
`∑_{j≠i} (|h^τ_{ij}| + |h^τ_{ji}|) ≼ D_0 M` (`eq:active`) and `|d_{ij}| ≤ B_i ≼ m M_1`
(`eq:rowsB`), so `J ≼ D_0 M m M_1 ≪ 1` (`cl_pos_numerics`).
Risk: M (the pointwise bound of `|h^τ|` and the measurability of `w_i` and of the kernel). -/
theorem cl_pos_repeated : CLPosRepStatement := by
  sorry

/-- Velocity terms, repeated partner `k = j` (rev3 L1352-1354):
`∑_{i≠j} w_i w_j |g^τ_{ij}| |C_{ij}| ≪ p` with parameter `A` on `eq:occ`. -/
def CLVelRepStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ _ _ _ CA e t Zn =>
    ∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Zn i * e.weight N t Zn j *
        (‖e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖ * ‖e.Cik N t Zn i j‖) ≤
      CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- **Leaf** (rev3 L1352-1354, L1358-1360; B.4.12).  Informal proof: as `cl_pos_repeated`, for
the kernel `|g^τ(z, z')| |C(z, z')|`, `C = Y + A`.  Expectation `≼ 1`: for a force at time `-s`,
`∫_0^τ ((ε+s+t)^{-1} + t (ε+s+t)^{-2}) dt ≼ 1` (`eq:two`), at `s = 0` for `Y` and averaged over
`[0, m]` for `A`; the one-body term `E_t(x_i)/(N-1)` by `N ‖g^τ‖_{row,1} ≼ τ` (`eq:rowg`).
Incident bound: for `w_i > 0`, `|C_{ij}| ≤ ∑_k |C_{ik}| ≼ D_0 A_*` and
`∑_j (|g^τ_{ij}| + |g^τ_{ji}|) ≼ D_0 τ M` (`eq:active`), so `J ≼ D_0² τ M A_* ≪ 1`
(`cl_vel_numerics`).  (Short paper analogue: `common_label_bound`, A.S4.17.)
Risk: M (the pointwise bound of `|g^τ|`, measurability). -/
theorem cl_vel_repeated : CLVelRepStatement := by
  sorry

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

/-- **Leaf** (rev3 L1334-1351; B.4.12).  Informal proof (the paper's): restrict first `i, j`,
then `k`, to a maximal row-good `𝒢` (`w = 1` there).  Per omitted index the cost is
`≼ D_0³ τ M A_* (m² M_1/ε) ≪ 1` (`eq:active` for the rows at `w_i > 0`; for an omitted `k`, sum
first in `j`, then over `i ∈ 𝒢` towards `k`: `J_{ik} ≲ (m/ε) B_{ik}`, `B_{ik} ≲ m A_* Z^*_{ik}` and
the column condition `∑_{i∈𝒢} V_{ik} ≤ D_0` of `IsRowGoodLong`, with `q_k ≼ M_1` by `eq:rowsB`),
times `|𝒢ᶜ| ≼ p` (`eq:active`).  On `𝒢`, `q_i + q_k ≼ D_0 A_*`; for distinct `i, j, k` the
expectation of `∑ |g^τ_{ij}| J_{ik}` is `≤ N³ ‖g^τ‖_{row,1} ‖J‖_{row,1} ≼ N τ² m²`
(`eq:rowg`, `eq:bj`), so `D_0 A_* N τ² m² ≪ p` (`largecost_inequalities`); for `j = k`,
`eq:two` gives `D_0 A_* m ∫_0^m ∫_0^τ ((ε+s+t)^{-2} + t (ε+s+t)^{-3}) dt ds ≼ D_0 A_* m`;
Lemma `disjoint` (`r = 3` and `r = 2`, incident bounds from `eq:active`, `eq:rowsB`) concludes.
Risk: H (three-index tuples, the column bound of `J` over `𝒢`, measurability). -/
theorem cl_vel_residual : CLVelResStatement := by
  sorry

end CoulombCutoff
