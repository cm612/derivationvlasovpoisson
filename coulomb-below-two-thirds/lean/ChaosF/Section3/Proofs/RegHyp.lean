module

public import ChaosF.Section3.Proofs.RegBasic
public import ChaosF.Section3.Proofs.RegBasicSum
public import ChaosF.Section3.Proofs.RegBasicRef
public import ChaosF.Section3.Proofs.RegSeparation

/-! # Part F, Section 3: elementary consequences of the bootstrap hypothesis (FILE 5 part, prefix `rh_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- The bootstrap hypothesis up to time `t`: velocities of the nonsecondary labels stay within `3 (δ₀ + 𝒜)`. -/
def rb_Hyp (D : Block N) (H : Entries N) (t : ℝ) : Prop :=
  ∀ u ∈ Icc 0 t, ∀ j, u ≤ H.entry D j → D.kind j ≠ Cls.secondary →
    ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ 3 * (D.δ₀ j + H.Amax D u j)

lemma rh_A_mono (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N) (hH : H.IsHistory D)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ D.tf) (j : Fin N) : H.A D u j ≤ H.A D v j :=
  rg_A_mono D hD hN H hH.range hu huv hv j

lemma rh_Amax_mono (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N) (hH : H.IsHistory D)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ D.tf) (j : Fin N) : H.Amax D u j ≤ H.Amax D v j :=
  rg_Amax_mono D hD hN H hH.range hu huv hv j

lemma rh_A_nonneg (D : Block N) (hD : D.Physical T pad f) (H : Entries N) (hH : H.IsHistory D)
    {v : ℝ} (hv : 0 ≤ v) (j : Fin N) : 0 ≤ H.A D v j :=
  rg_A_nonneg D H hD.range.1 hH.range hv j

lemma rh_Amax_nonneg (D : Block N) (hD : D.Physical T pad f) (H : Entries N) (hH : H.IsHistory D)
    {v : ℝ} (hv : 0 ≤ v) (j : Fin N) : 0 ≤ H.Amax D v j :=
  rg_Amax_nonneg D H hD.range.1 hH.range hv j

lemma rh_A_le_Amax (D : Block N) (H : Entries N) (v : ℝ) (j : Fin N) : H.A D v j ≤ H.Amax D v j :=
  rg_A_le_Amax D H v j

/-- Labels of one group have the same group. -/
lemma rh_grp_eq (D : Block N) {i j : Fin N} (h : i ∈ D.grp j) : D.grp i = D.grp j := by
  have h' : i ∈ S3.group D.φ D.t₀ (D.γ 0) j := h
  have hr : (S3.linkGraph D.φ D.t₀ (D.γ 0)).Reachable j i := (Finset.mem_filter.1 h').2
  unfold Block.grp S3.group
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hk => hr.trans hk, fun hk => hr.symm.trans hk⟩

/-- Labels of one group have the same class. -/
lemma rh_kind_eq (D : Block N) {i j : Fin N} (h : D.grp i = D.grp j) : D.kind i = D.kind j := by
  have hG : S3.group D.φ D.t₀ (D.γ 0) i = S3.group D.φ D.t₀ (D.γ 0) j := h
  have hsec : S3.Secondary D.φ D.t₀ (D.γ 0) i ↔ S3.Secondary D.φ D.t₀ (D.γ 0) j := by
    simp only [S3.Secondary, S3.LevelMeet, hG]
  have hdir : S3.DirectMedium D.φ D.t₀ (D.γ 0) i ↔ S3.DirectMedium D.φ D.t₀ (D.γ 0) j := by
    simp only [S3.DirectMedium, S3.Secondary, S3.LevelMeet, hG]
  have hadd : S3.AddMedium D.φ D.t₀ (D.γ 0) D.m₀ D.O i ↔
      S3.AddMedium D.φ D.t₀ (D.γ 0) D.m₀ D.O j := by
    simp only [S3.AddMedium, S3.DirectMedium, S3.Secondary, S3.LevelMeet, hG]
  unfold Block.kind S3.cls
  simp only [hsec, hdir, hadd]

/-- The reference data of a group: the same group, class, `𝒜` and entry time. -/
lemma rh_grp (D : Block N) (hD : D.Physical T pad f) (H : Entries N) {i j : Fin N} (h : i ∈ D.grp j) :
    D.kind i = D.kind j ∧ D.grp i = D.grp j ∧ (∀ u, H.Amax D u i = H.Amax D u j) ∧
      H.entry D i = H.entry D j := by
  have hg := rh_grp_eq D h
  refine ⟨rh_kind_eq D hg, hg, fun u => ?_, rg_entry_eq_of_mem D H hD.omitted h⟩
  unfold Entries.Amax
  rw [hg]

lemma rh_delta_nonneg (D : Block N) (hN : 1 ≤ N) (j : Fin N) : 0 ≤ D.δ₀ j := by
  unfold Block.δ₀
  split_ifs <;> exact (rs_sc_pos _ N hN).le

/-- Position clause for the nonsecondary labels: integrate the bootstrap velocity bound. -/
lemma rh_shift (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (hN : 2 ≤ N) (H : Entries N)
    (hH : H.IsHistory D) {t : ℝ} (hyp : rb_Hyp D H t) (ht : t ≤ D.tf) {u : ℝ} (hu : u ∈ Icc 0 t)
    {j : Fin N} (hj : u ≤ H.entry D j) (hk : D.kind j ≠ Cls.secondary) :
    ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 6 * sc eH N * (D.δ₀ j + H.Amax D u j) := by
  have huD : u ∈ Icc 0 D.tf := ⟨hu.1, hu.2.trans ht⟩
  have hder : ∀ x ∈ Icc 0 u, HasDerivWithinAt (fun y => (D.γ y j).1 - (D.bar y j).1)
      ((D.γ x j).2 - (D.bar x j).2) (Icc 0 u) x := by
    intro x hx
    have hxT : x ∈ Icc 0 D.tf := ⟨hx.1, hx.2.trans huD.2⟩
    have hA := (hD.system.position j (Finset.mem_univ _) x hxT).mono (Icc_subset_Icc_right huD.2)
    have hB := (rg_bar_hasDeriv D hD hpad j hxT).hasDerivWithinAt (s := Icc 0 u)
    exact hA.sub hB
  have hB0 : 0 ≤ 3 * (D.δ₀ j + H.Amax D u j) :=
    mul_nonneg (by norm_num) (add_nonneg (rh_delta_nonneg D (by omega) j)
      (rh_Amax_nonneg D hD H hH hu.1 j))
  have hbound : ∀ x ∈ Icc 0 u, ‖(D.γ x j).2 - (D.bar x j).2‖ ≤ 3 * (D.δ₀ j + H.Amax D u j) := by
    intro x hx
    have hxt : x ∈ Icc 0 t := ⟨hx.1, hx.2.trans hu.2⟩
    have h1 := hyp x hxt j (hx.2.trans hj) hk
    have h2 := rh_Amax_mono D hD hN H hH hx.1 hx.2 (hu.2.trans ht) j
    linarith
  have h0 : (0 : ℝ) ∈ Icc 0 u := ⟨le_rfl, hu.1⟩
  have hu' : u ∈ Icc 0 u := ⟨hu.1, le_rfl⟩
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound (convex_Icc 0 u) h0 hu'
  rw [rg_bar_zero D hD hpad j, sub_self, sub_zero, sub_zero, Real.norm_of_nonneg hu.1] at key
  calc ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 3 * (D.δ₀ j + H.Amax D u j) * u := key
    _ ≤ 3 * (D.δ₀ j + H.Amax D u j) * (2 * sc eH N) :=
        mul_le_mul_of_nonneg_left ((hu.2.trans ht).trans hD.range.2) hB0
    _ = 6 * sc eH N * (D.δ₀ j + H.Amax D u j) := by ring

/-- Secondary labels, before their entry: the velocity and position clauses with `sc eds`. -/
lemma rh_sec (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (hN : 1 ≤ N) (H : Entries N)
    (hH : H.IsHistory D)
    {u : ℝ} (hu : u ∈ Icc 0 D.tf) {j : Fin N} (hj : u ≤ H.entry D j) (hk : D.kind j = Cls.secondary) :
    ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ sc eds N ∧
      ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 2 * sc eH N * sc eds N := by
  have hg : S3.guard N (D.kind j) = sc eds N := by rw [hk]; rfl
  refine ⟨?_, ?_⟩
  · have := rg_vel_le D H hH hD hpad hu hj
    rwa [hg] at this
  · have := rg_pos_le D H hH hD hpad hu hj
    rw [hg] at this
    have hs : 0 ≤ sc eds N := (rs_sc_pos _ N hN).le
    exact this.trans (mul_le_mul_of_nonneg_right (hu.2.trans hD.range.2) hs)


lemma rh_delta_pos (D : Block N) (hN : 1 ≤ N) (j : Fin N) : 0 < D.δ₀ j := by
  unfold Block.δ₀
  split_ifs <;> exact rs_sc_pos _ N hN

lemma rh_eHat_pos (D : Block N) (hD : D.Physical T pad f) (H : Entries N) (hH : H.IsHistory D)
    (hN : 1 ≤ N) {t : ℝ} (hv : 0 ≤ t) (i : Fin N) : 0 < H.eHat D t i := by
  unfold Entries.eHat
  split_ifs
  · exact rs_sc_pos _ N hN
  · have h1 := rh_delta_pos D hN i
    have h2 := rh_Amax_nonneg D hD H hH hv i
    linarith

/-- Item 6, velocity clause: the velocity error of `i` is within `ê_i(t)`. -/
lemma rh_target_vel (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (hN : 2 ≤ N)
    (H : Entries N) (hH : H.IsHistory D) {t : ℝ} (hyp : rb_Hyp D H t) (ht : t ≤ D.tf)
    {u : ℝ} (hu : u ∈ Icc 0 t) {i : Fin N} (hi : u ≤ H.entry D i) :
    ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ H.eHat D t i := by
  unfold Entries.eHat
  by_cases hk : D.kind i = Cls.secondary
  · rw [if_pos hk]
    exact (rh_sec D hD hpad (by omega) H hH ⟨hu.1, hu.2.trans ht⟩ hi hk).1
  · rw [if_neg hk]
    have h1 := hyp u hu i hi hk
    have h2 := rh_Amax_mono D hD hN H hH hu.1 hu.2 ht i
    linarith

/-- Item 6, position clause: the position error of `i` is within `2 sc eH ê_i(t)`. -/
lemma rh_target_pos (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (hN : 2 ≤ N)
    (H : Entries N) (hH : H.IsHistory D) {t : ℝ} (hyp : rb_Hyp D H t) (ht : t ≤ D.tf)
    {u : ℝ} (hu : u ∈ Icc 0 t) {i : Fin N} (hi : u ≤ H.entry D i) :
    ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ 2 * sc eH N * H.eHat D t i := by
  unfold Entries.eHat
  by_cases hk : D.kind i = Cls.secondary
  · rw [if_pos hk]
    exact (rh_sec D hD hpad (by omega) H hH ⟨hu.1, hu.2.trans ht⟩ hi hk).2
  · rw [if_neg hk]
    have hs := rh_shift D hD hpad hN H hH hyp ht hu hi hk
    have hm := rh_Amax_mono D hD hN H hH hu.1 hu.2 ht i
    have hsc : 0 ≤ sc eH N := (rs_sc_pos _ N (by omega)).le
    calc ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ 6 * sc eH N * (D.δ₀ i + H.Amax D u i) := hs
      _ ≤ 6 * sc eH N * (D.δ₀ i + H.Amax D t i) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) hsc)
      _ = 2 * sc eH N * (3 * (D.δ₀ i + H.Amax D t i)) := by ring

/-- Item 7: the partners of `i` are entered after `u`, and the displacement of a nonsecondary partner is small. -/
lemma rh_source (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (hN : 2 ≤ N)
    (H : Entries N) (hH : H.IsHistory D) {t : ℝ} (hyp : rb_Hyp D H t) (ht : t ≤ D.tf)
    {u : ℝ} (hu : u ∈ Icc 0 t) {i j : Fin N} (hj : j ∈ H.partners D u i) :
    u ≤ H.entry D j ∧ (D.kind j ≠ Cls.secondary →
      ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ 6 * D.δ₀ j ∧
        ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 12 * sc eH N * D.δ₀ j) := by
  unfold Entries.partners at hj
  obtain ⟨-, hcur, -, hnd, -⟩ := Finset.mem_filter.1 hj
  have hent : u < H.entry D j := ((rg_notmem_cur_iff D H j (hu.2.trans ht)).1 hcur).2
  refine ⟨hent.le, fun hk => ?_⟩
  have hA : H.Amax D u j < D.δ₀ j := lt_of_not_ge (fun h => hnd ⟨hk, hcur, h⟩)
  have hv := hyp u hu j hent.le hk
  have hsc : 0 ≤ sc eH N := (rs_sc_pos _ N (by omega)).le
  refine ⟨by linarith, ?_⟩
  have hs := rh_shift D hD hpad hN H hH hyp ht hu hent.le hk
  calc ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 6 * sc eH N * (D.δ₀ j + H.Amax D u j) := hs
    _ ≤ 6 * sc eH N * (2 * D.δ₀ j) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) hsc)
    _ = 12 * sc eH N * D.δ₀ j := by ring

end ChaosF.Proofs
