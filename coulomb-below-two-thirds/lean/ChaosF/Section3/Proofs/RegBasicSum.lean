module

public import ChaosF.Section3.Proofs.RegBasic

/-! # Part F, Section 3: the mixed impulses summed over the labels (FILE 1, part c of the regular bounds)

`∑_j A_j(t) = Y(t)`, `A`, `𝒜` nonnegative and nondecreasing, and `∑_{j∉O} 𝒜_j(t) ≤ m₀ Y(t)`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology
open scoped ENNReal

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

section Sums

lemma rg_charge_nonneg (N : ℕ) : 0 ≤ charge N := by
  unfold charge
  positivity

lemma rg_F_nonneg (D : Block N) (u : ℝ) (i j : Fin N) : 0 ≤ D.F u i j := by
  unfold Block.F Sparse.pairF
  exact mul_nonneg (rg_charge_nonneg N) (norm_nonneg _)

lemma rg_A_nonneg (D : Block N) (H : Entries N) (htf : 0 ≤ D.tf)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) {v : ℝ} (hv : 0 ≤ v) (j : Fin N) : 0 ≤ H.A D v j := by
  unfold Entries.A
  apply intervalIntegral.integral_nonneg (le_min hv (entry_nonneg D htf H hrange j))
  intro u _
  exact Finset.sum_nonneg fun i _ => rg_F_nonneg D u i j

lemma rg_Amax_nonneg (D : Block N) (H : Entries N) (htf : 0 ≤ D.tf)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) {v : ℝ} (hv : 0 ≤ v) (j : Fin N) : 0 ≤ H.Amax D v j := by
  unfold Entries.Amax
  exact (le_sSup_finset_iff (D.grp j) ⟨j, grp_self D j⟩ (fun i => H.A D v i) 0).2
    ⟨j, grp_self D j, rg_A_nonneg D H htf hrange hv j⟩

lemma rg_A_mono (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) {v v' : ℝ} (hv : 0 ≤ v) (hvv : v ≤ v') (hv' : v' ≤ D.tf)
    (j : Fin N) : H.A D v j ≤ H.A D v' j := by
  unfold Entries.A
  have h0 : 0 ≤ min v (H.entry D j) := le_min hv (entry_nonneg D hD.range.1 H hrange j)
  have hd : 0 ≤ min v' (H.entry D j) := h0.trans (min_le_min hvv le_rfl)
  apply intervalIntegral.integral_mono_interval le_rfl h0 (min_le_min hvv le_rfl)
  · exact Filter.Eventually.of_forall fun u => Finset.sum_nonneg fun i _ => rg_F_nonneg D u i j
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hd]
    exact (A_integrable D hD hN H j).mono_set (Icc_subset_Icc le_rfl ((min_le_left _ _).trans hv'))

lemma rg_Amax_mono (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) {v v' : ℝ} (hv : 0 ≤ v) (hvv : v ≤ v') (hv' : v' ≤ D.tf)
    (j : Fin N) : H.Amax D v j ≤ H.Amax D v' j := by
  unfold Entries.Amax
  refine (sSup_finset_le_iff (D.grp j) ⟨j, grp_self D j⟩ (fun i => H.A D v i) _).2 fun k hk => ?_
  exact (le_sSup_finset_iff (D.grp j) ⟨j, grp_self D j⟩ (fun i => H.A D v' i) _).2
    ⟨k, hk, rg_A_mono D hD hN H hrange hv hvv hv' k⟩

lemma rg_A_le_Amax (D : Block N) (H : Entries N) (v : ℝ) (j : Fin N) : H.A D v j ≤ H.Amax D v j :=
  (le_sSup_finset_iff (D.grp j) ⟨j, grp_self D j⟩ (fun i => H.A D v i) _).2 ⟨j, grp_self D j, le_rfl⟩

lemma rg_A_omit (D : Block N) (H : Entries N) {t : ℝ} (ht : 0 ≤ t) {k : Fin N} (hk : k ∈ D.O) :
    H.A D t k = 0 := by
  have he : H.entry D k = 0 := by
    unfold Entries.entry
    rw [if_pos hk]
  unfold Entries.A
  rw [he, min_eq_right ht]
  simp

lemma rg_A_indicator (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) {t : ℝ} (ht : t ∈ Icc 0 D.tf) (j : Fin N) :
    H.A D t j = ∫ u in (0 : ℝ)..t, (Iio (H.entry D j)).indicator
      (fun u => ∑ i ∈ (H.cur D u).filter (fun i => i ≠ j ∧ D.r u i j ≤ D.bj j), D.F u i j) u := by
  have h0 : 0 ≤ min t (H.entry D j) := le_min ht.1 (entry_nonneg D hD.range.1 H hrange j)
  unfold Entries.A
  rw [intervalIntegral.integral_of_le h0, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, setIntegral_indicator measurableSet_Iio,
    Set.Ioo_inter_Iio]

lemma rg_indicator_pointwise (D : Block N) (H : Entries N) {u : ℝ} (hu : u ∈ Icc 0 D.tf) (hO : ∀ j, u < H.entry D j → j ∉ D.O)
    (j : Fin N) :
    (Iio (H.entry D j)).indicator (fun u => ∑ i ∈ (H.cur D u).filter (fun i => i ≠ j ∧ D.r u i j ≤ D.bj j), D.F u i j) u =
      if j ∉ H.cur D u then ∑ i ∈ (H.cur D u).filter (fun i => i ≠ j ∧ D.r u i j ≤ D.bj j), D.F u i j else 0 := by
  have hiff : u < H.entry D j ↔ j ∉ H.cur D u := by
    rw [rg_notmem_cur_iff D H j hu.2]
    exact ⟨fun h => ⟨hO j h, h⟩, fun h => h.2⟩
  by_cases hc : j ∉ H.cur D u
  · rw [if_pos hc, Set.indicator_of_mem (Set.mem_Iio.2 (hiff.2 hc))]
  · rw [if_neg hc, Set.indicator_of_notMem (fun h => hc (hiff.1 (Set.mem_Iio.1 h)))]

lemma rg_sum_A_eq_Y (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) {t : ℝ} (ht : t ∈ Icc 0 D.tf) :
    ∑ j, H.A D t j = H.Y D t := by
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable (fun u => (Iio (H.entry D j)).indicator
      (fun u => ∑ i ∈ (H.cur D u).filter (fun i => i ≠ j ∧ D.r u i j ≤ D.bj j), D.F u i j) u) volume 0 t := by
    intro j _
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact ((A_integrable D hD hN H j).mono_set (Icc_subset_Icc le_rfl ht.2)).indicator measurableSet_Iio
  rw [Finset.sum_congr rfl fun j _ => rg_A_indicator D hD hN H hrange ht j]
  have hsum : ∑ j, ∫ u in (0 : ℝ)..t, (Iio (H.entry D j)).indicator
      (fun u => ∑ i ∈ (H.cur D u).filter (fun i => i ≠ j ∧ D.r u i j ≤ D.bj j), D.F u i j) u =
      ∫ u in (0 : ℝ)..t, ∑ j, (Iio (H.entry D j)).indicator
        (fun u => ∑ i ∈ (H.cur D u).filter (fun i => i ≠ j ∧ D.r u i j ≤ D.bj j), D.F u i j) u := by
    simp only [intervalIntegral.integral_of_le ht.1]
    exact (integral_finsetSum _ fun j hj => (hint j hj).1).symm
  rw [hsum]
  unfold Entries.Y
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le ht.1] at hu
  have hu' : u ∈ Icc 0 D.tf := ⟨hu.1, hu.2.trans ht.2⟩
  have hO : ∀ j, u < H.entry D j → j ∉ D.O := fun j hlt hO => by
    unfold Entries.entry at hlt
    rw [if_pos hO] at hlt
    linarith [hu'.1]
  simp only
  rw [Finset.sum_congr rfl fun j _ => rg_indicator_pointwise D H hu' hO j]
  have eq1 : ∀ j, (if j ∉ H.cur D u then ∑ i ∈ (H.cur D u).filter (fun i => i ≠ j ∧ D.r u i j ≤ D.bj j), D.F u i j else 0) =
      ∑ i ∈ H.cur D u, (if j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j then D.F u i j else 0) := by
    intro j
    rw [Finset.sum_filter]
    by_cases hc : j ∉ H.cur D u
    · rw [if_pos hc]
      apply Finset.sum_congr rfl
      intro i hi
      have hij : i ≠ j := fun h => hc (h ▸ hi)
      by_cases hr : D.r u i j ≤ D.bj j
      · simp [hij, hr, hc]
      · simp [hr]
    · rw [if_neg hc]
      symm
      apply Finset.sum_eq_zero
      intro i _
      simp [hc]
  rw [Finset.sum_congr rfl fun j _ => eq1 j, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_filter]

lemma rg_sum_Amax_le (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) {m₀ : ℕ} {K CR : ℝ}
    (R : RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O) {t : ℝ} (ht : t ∈ Icc 0 D.tf) :
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ D.O), H.Amax D t j ≤ m₀ * H.Y D t := by
  have hnn : ∀ k, 0 ≤ H.A D t k := fun k => rg_A_nonneg D H hD.range.1 hrange ht.1 k
  have hg_nn : ∀ j, 0 ≤ ∑ i ∈ D.grp j, H.A D t i := fun j => Finset.sum_nonneg fun i _ => hnn i
  have h1 : ∀ j, H.Amax D t j ≤ ∑ i ∈ D.grp j, H.A D t i := by
    intro j
    unfold Entries.Amax
    exact (sSup_finset_le_iff (D.grp j) ⟨j, grp_self D j⟩ (fun i => H.A D t i) _).2 fun k hk =>
      Finset.single_le_sum (fun i _ => hnn i) hk
  have h2 : ∑ j ∈ Finset.univ.filter (fun j => j ∉ D.O), H.Amax D t j ≤ ∑ j, ∑ i ∈ D.grp j, H.A D t i :=
    (Finset.sum_le_sum fun j _ => h1 j).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hg_nn j)
  have h3 : ∑ j, ∑ i ∈ D.grp j, H.A D t i = ∑ i, ((D.grp i).card : ℝ) * H.A D t i := by
    have hswap : ∑ j, ∑ i ∈ D.grp j, H.A D t i = ∑ i, ∑ j ∈ D.grp i, H.A D t i :=
      Finset.sum_comm' fun x y => by
        simp only [Finset.mem_univ, true_and, and_true]
        exact ⟨mem_grp_symm D, mem_grp_symm D⟩
    rw [hswap]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_const, nsmul_eq_mul]
  have h4 : ∑ i, ((D.grp i).card : ℝ) * H.A D t i ≤ m₀ * ∑ i, H.A D t i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k ∈ D.O
    · rw [rg_A_omit D H ht.1 hk]
      simp
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (R.size k hk)) (hnn k)
  rw [rg_sum_A_eq_Y D hD hN H hrange ht] at h4
  exact h2.trans (h3 ▸ h4)

end Sums

end ChaosF.Proofs
