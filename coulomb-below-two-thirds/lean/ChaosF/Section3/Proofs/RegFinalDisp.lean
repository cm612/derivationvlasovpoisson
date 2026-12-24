module

public import ChaosF.Section3.Proofs.RegBoot

/-! # Part F, Section 3: the displaced clause of `RegularBounds` (FILE RegFinalDisp, prefix `rfd_`, `rf_`)

For each label `i` (not omitted), the impulse `∫ 1(Displaced u i) ∑_j F u i j` over the regular partners and
the displaced labels is bounded by `crossI + Cimp` at `min t (entry i)`, hence by `4 𝒜_i(t)`; and
`∑_{i ∉ O} 𝒜_i(t) ≤ m₀ Y(t)`, since each group of a label `i ∉ O` has at most `m₀` elements. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- The norm of the core force is even. -/
lemma rfd_normForce_neg (ζ : ℝ → ℝ) (ε : ℝ) (x : Pos) :
    ‖coreForce ζ ε (-x)‖ = ‖coreForce ζ ε x‖ := by
  unfold coreForce
  by_cases hx : x = 0
  · simp [hx]
  · rw [if_neg hx, if_neg (neg_ne_zero.2 hx)]
    simp only [norm_smul, norm_neg]

lemma rfd_F_symm (D : Block N) (u : ℝ) (i j : Fin N) : D.F u i j = D.F u j i := by
  unfold Block.F Sparse.pairF
  rw [← neg_sub ((D.γ u j).1) ((D.γ u i).1), rfd_normForce_neg]

lemma rfd_r_symm (D : Block N) (u : ℝ) (i j : Fin N) : D.r u i j = D.r u j i := by
  unfold Block.r
  exact norm_sub_rev _ _

/-- A displaced label is outside the current set, hence before its entry. -/
lemma rfd_disp_lt (D : Block N) (H : Entries N) {u : ℝ} (hu : u ≤ D.tf) {i : Fin N}
    (h : H.Displaced D u i) : u < H.entry D i :=
  ((rg_notmem_cur_iff D H i hu).1 h.2.1).2

/-- Measurability of the set where `i` is displaced and `j` is a regular partner within `c`. -/
lemma rfd_meas (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (i j : Fin N) (c : ℝ) :
    MeasurableSet (Icc 0 D.tf ∩ {u | H.Displaced D u i ∧ (j ∉ H.cur D u ∧ j ∉ D.grp i ∧ D.r u i j ≤ c)}) := by
  by_cases hg : j ∈ D.grp i
  · have e : Icc 0 D.tf ∩ {u | H.Displaced D u i ∧ (j ∉ H.cur D u ∧ j ∉ D.grp i ∧ D.r u i j ≤ c)} = ∅ := by
      ext u; simp [hg]
    rw [e]; exact MeasurableSet.empty
  · have hcur : MeasurableSet (Icc 0 D.tf ∩ {u | j ∉ H.cur D u}) :=
      measurableSet_Icc.inter (mem_cur_meas D H j).compl
    have e : Icc 0 D.tf ∩ {u | H.Displaced D u i ∧ (j ∉ H.cur D u ∧ j ∉ D.grp i ∧ D.r u i j ≤ c)} =
        ((Icc 0 D.tf ∩ {u | H.Displaced D u i}) ∩ (Icc 0 D.tf ∩ {u | j ∉ H.cur D u})) ∩
          (Icc 0 D.tf ∩ {u | D.r u i j ≤ c}) := by
      ext u; simp only [mem_inter_iff, mem_setOf_eq]; tauto
    rw [e]
    exact ((rbc_disp_meas D hD hN H hrange i).inter hcur).inter (closed_r D hD hN i j c).measurableSet

/-- The impulse of the displaced pairs of the label `i` (with the regular partner `j` of the displaced target). -/
noncomputable def rfd_phi (D : Block N) (H : Entries N) (i : Fin N) (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => H.Displaced D v i ∧ (j ∉ H.cur D v ∧ j ∉ D.grp i ∧ D.r v i j ≤ sc eb N)),
    D.F v i j

/-- The impulse of all the labels `j` outside the current set, not in the group of `i`, within `b`. -/
noncomputable def rfd_g (D : Block N) (H : Entries N) (i : Fin N) (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D v ∧ j ∉ D.grp i ∧ D.r v i j ≤ sc eb N), D.F v i j

lemma rfd_phi_int (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (i : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf) :
    IntervalIntegrable (rfd_phi D H i) volume 0 u := by
  have := rbs_int_gen D hD hN hu (fun v j => H.Displaced D v i ∧ (j ∉ H.cur D v ∧ j ∉ D.grp i ∧ D.r v i j ≤ sc eb N))
    (fun j => rfd_meas D hD hN H hrange i j (sc eb N)) (fun v j => D.F v i j) (fun j => phys_F D hD hN i j)
  unfold rfd_phi
  convert this using 1
  funext v
  congr 1
  ext j
  simp

/-- The split of `rfd_g` into the regular partners and the displaced labels outside the group. -/
lemma rfd_split (D : Block N) (H : Entries N) (i : Fin N) (v : ℝ) :
    rfd_g D H i v = ∑ j ∈ H.partners D v i, D.F v i j +
      ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D v k ∧ k ∉ D.grp i ∧ D.r v k i ≤ sc eb N), D.F v k i := by
  unfold rfd_g Entries.partners
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hr' : D.r v j i = D.r v i j := rfd_r_symm D v j i
  have hF' : D.F v j i = D.F v i j := rfd_F_symm D v j i
  by_cases hd : H.Displaced D v j
  · have hnc : j ∉ H.cur D v := hd.2.1
    simp [hd, hnc, hF', hr']
  · simp [hd, hF', hr']

/-- Integrability of the regular partner impulse of `i`. -/
lemma rfd_partner_int (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hH : H.IsHistory D) (i : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf) :
    IntervalIntegrable (fun v => ∑ j ∈ H.partners D v i, D.F v i j) volume 0 u := by
  have := rbs_int_gen D hD hN hu (fun v j => j ∉ H.cur D v ∧ j ∉ D.grp i ∧ ¬ H.Displaced D v j ∧ D.r v i j ≤ sc eb N)
    (fun j => rbs_partner_meas D hD hN H hH.range i j (sc eb N)) (fun v j => D.F v i j) (fun j => phys_F D hD hN i j)
  convert this using 1
  funext v
  unfold Entries.partners
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Integrability of the displaced impulse on the labels outside the group of `i`. -/
lemma rfd_disp_int (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hH : H.IsHistory D) (i : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf) :
    IntervalIntegrable (fun v => ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D v k ∧ k ∉ D.grp i ∧
      D.r v k i ≤ sc eb N), D.F v k i) volume 0 u := by
  have := rbs_int_gen D hD hN hu (fun v k => H.Displaced D v k ∧ k ∉ D.grp i ∧ D.r v k i ≤ sc eb N)
    (fun k => rbs_meas_pred D hD hN (Q := fun v => H.Displaced D v k) (rbc_disp_meas D hD hN H hH.range k)
      (k ∉ D.grp i) k i (sc eb N)) (fun v k => D.F v k i) (fun k => phys_F D hD hN k i)
  convert this using 1
  funext v
  congr 1
  ext j
  simp

/-- Integrability of `rfd_g`, from the split. -/
lemma rfd_g_int (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hH : H.IsHistory D) (i : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf) :
    IntervalIntegrable (rfd_g D H i) volume 0 u := by
  have e : rfd_g D H i = fun v => (∑ j ∈ H.partners D v i, D.F v i j) +
      ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D v k ∧ k ∉ D.grp i ∧ D.r v k i ≤ sc eb N), D.F v k i := by
    funext v; exact rfd_split D H i v
  rw [e]
  exact (rfd_partner_int D hD hN H hH i hu).add (rfd_disp_int D hD hN H hH i hu)

/-- A label which is omitted is never displaced: its displaced impulse vanishes. -/
lemma rfd_phi_zero (D : Block N) (H : Entries N) {i : Fin N} (hi : i ∈ D.O) (v : ℝ) :
    rfd_phi D H i v = 0 := by
  unfold rfd_phi
  refine Finset.sum_eq_zero fun j hj => ?_
  have hd := (Finset.mem_filter.1 hj).2.1
  exact absurd (Finset.mem_union_left _ hi) hd.2.1

/-- The displaced impulse of one label, up to its entry, is at most `4 𝒜_i(t)`. -/
lemma rfd_term (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N) (hH : H.IsHistory D)
    {t : ℝ} (ht : t ∈ Icc 0 D.tf) (i : Fin N)
    (hW : ∀ u ∈ Icc 0 t, u ≤ H.entry D i → D.kind i ≠ Cls.secondary →
      H.crossI D 0 u i ≤ D.δ₀ i + H.Amax D u i) :
    ∫ v in (0 : ℝ)..t, rfd_phi D H i v ≤ 4 * H.Amax D t i := by
  have hA0 : 0 ≤ H.Amax D t i := rh_Amax_nonneg D hD H hH ht.1 i
  by_cases hex : ∃ v ∈ Icc 0 t, H.Displaced D v i
  · obtain ⟨v0, hv0, hd0⟩ := hex
    have hent0 : 0 ≤ H.entry D i := entry_nonneg D hD.range.1 H hH.range i
    have hu0 : 0 ≤ min t (H.entry D i) := le_min ht.1 hent0
    have hut : min t (H.entry D i) ≤ t := min_le_left _ _
    have hue : min t (H.entry D i) ≤ H.entry D i := min_le_right _ _
    have huI : min t (H.entry D i) ∈ Icc 0 D.tf := ⟨hu0, hut.trans ht.2⟩
    have hnon : D.kind i ≠ Cls.secondary := hd0.1
    -- the integrand vanishes after `u`
    have hvan : ∀ v ∈ Ioc (min t (H.entry D i)) t, rfd_phi D H i v = 0 := by
      intro v hv
      have hgt : H.entry D i < v := by
        by_contra hc
        push_neg at hc
        exact absurd (le_min hv.2 hc) (not_le.2 hv.1)
      unfold rfd_phi
      refine Finset.sum_eq_zero fun j hj => ?_
      have hd := (Finset.mem_filter.1 hj).2.1
      exact absurd (rfd_disp_lt D H (hv.2.trans ht.2) hd) (not_lt.2 hgt.le)
    have hI1 := rfd_phi_int D hD hN H hH.range i ht
    have hI0 := rfd_phi_int D hD hN H hH.range i huI
    have hI2 : IntervalIntegrable (rfd_phi D H i) volume (min t (H.entry D i)) t :=
      hI1.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hu0, hut⟩))
        (Set.mem_uIcc.2 (Or.inl ⟨ht.1, le_rfl⟩)))
    have hz : ∫ v in (min t (H.entry D i))..t, rfd_phi D H i v = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
        (Filter.Eventually.of_forall fun v hv => ?_), intervalIntegral.integral_zero]
      rw [Set.uIoc_of_le hut] at hv
      exact hvan v hv
    have hsplit : ∫ v in (0 : ℝ)..t, rfd_phi D H i v = ∫ v in (0 : ℝ)..(min t (H.entry D i)), rfd_phi D H i v := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hI0 hI2, hz, add_zero]
    -- pointwise comparison with the full sum over the non-displaced and displaced labels
    have hpt : ∀ v, rfd_phi D H i v ≤ rfd_g D H i v := by
      intro v
      unfold rfd_phi rfd_g
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, hj.2.2⟩
      · intro j _ _
        exact rg_F_nonneg D v i j
    have hmono : ∫ v in (0 : ℝ)..(min t (H.entry D i)), rfd_phi D H i v ≤
        ∫ v in (0 : ℝ)..(min t (H.entry D i)), rfd_g D H i v :=
      intervalIntegral.integral_mono_on hu0 hI0 (rfd_g_int D hD hN H hH i huI) (fun v _ => hpt v)
    have hgsplit : ∫ v in (0 : ℝ)..(min t (H.entry D i)), rfd_g D H i v =
        H.crossI D 0 (min t (H.entry D i)) i + H.Cimp D (min t (H.entry D i)) i := by
      have e : rfd_g D H i = fun v => (∑ j ∈ H.partners D v i, D.F v i j) +
          ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D v k ∧ k ∉ D.grp i ∧ D.r v k i ≤ sc eb N),
            D.F v k i := by
        funext v; exact rfd_split D H i v
      rw [e, intervalIntegral.integral_add (rfd_partner_int D hD hN H hH i huI) (rfd_disp_int D hD hN H hH i huI)]
      unfold Entries.crossI Entries.Cimp
      rw [min_eq_left hue]
    have hcross := hW (min t (H.entry D i)) ⟨hu0, hut⟩ hue hnon
    have hcimp := (rh_cap D hD hN H hH huI hue hnon).2
    have hv0u : v0 ≤ min t (H.entry D i) :=
      le_min hv0.2 (le_of_lt (rfd_disp_lt D H (hv0.2.trans ht.2) hd0))
    have hδ : D.δ₀ i ≤ H.Amax D (min t (H.entry D i)) i :=
      hd0.2.2.trans (rh_Amax_mono D hD hN H hH hv0.1 hv0u huI.2 i)
    have hmt : H.Amax D (min t (H.entry D i)) i ≤ H.Amax D t i :=
      rh_Amax_mono D hD hN H hH hu0 hut ht.2 i
    have hcomb : ∫ v in (0 : ℝ)..t, rfd_phi D H i v ≤
        H.crossI D 0 (min t (H.entry D i)) i + H.Cimp D (min t (H.entry D i)) i := by
      rw [hsplit]; exact hmono.trans_eq hgsplit
    linarith
  · push_neg at hex
    have hcongr : EqOn (rfd_phi D H i) (fun _ => (0 : ℝ)) (uIcc 0 t) := by
      intro v hv
      rw [uIcc_of_le ht.1] at hv
      unfold rfd_phi
      refine Finset.sum_eq_zero fun j hj => ?_
      exact absurd (Finset.mem_filter.1 hj).2.1 (hex v hv)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    linarith

/-- The sum of the maxima `𝒜_i(t)` over the labels not omitted is at most `m₀ Y(t)`. -/
lemma rfd_sum_amax (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N) (hH : H.IsHistory D)
    {t : ℝ} (ht : t ∈ Icc 0 D.tf) (m₀ : ℕ) (hsize : ∀ i, i ∉ D.O → (D.grp i).card ≤ m₀) :
    ∑ i ∈ Finset.univ.filter (fun i => i ∉ D.O), H.Amax D t i ≤ m₀ * H.Y D t := by
  have hA : ∀ k, 0 ≤ H.A D t k := fun k => rh_A_nonneg D hD H hH ht.1 k
  have hAm : ∀ i, H.Amax D t i ≤ ∑ k ∈ D.grp i, H.A D t k := by
    intro i
    have hne : (D.grp i).Nonempty := ⟨i, grp_self D i⟩
    have key : H.Amax D t i = (D.grp i).sup' hne (fun k => H.A D t k) := by
      unfold Entries.Amax
      rw [Finset.sup'_eq_csSup_image]
    rw [key]
    exact Finset.sup'_le _ _ fun k hk => Finset.single_le_sum (fun l _ => hA l) hk
  have hcard : ∀ k, ((Finset.univ.filter (fun i => i ∉ D.O)).filter (fun i => k ∈ D.grp i)).card ≤ m₀ := by
    intro k
    by_cases hne : ((Finset.univ.filter (fun i => i ∉ D.O)).filter (fun i => k ∈ D.grp i)).Nonempty
    · obtain ⟨i0, hi0⟩ := hne
      rw [Finset.mem_filter, Finset.mem_filter] at hi0
      have hgk : D.grp k = D.grp i0 := rh_grp_eq D hi0.2
      have hsub : ((Finset.univ.filter (fun i => i ∉ D.O)).filter (fun i => k ∈ D.grp i)) ⊆ D.grp k := by
        intro i hi
        rw [Finset.mem_filter] at hi
        exact mem_grp_symm D hi.2
      calc _ ≤ (D.grp k).card := Finset.card_le_card hsub
        _ = (D.grp i0).card := by rw [hgk]
        _ ≤ m₀ := hsize i0 hi0.1.2
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]; simp
  calc ∑ i ∈ Finset.univ.filter (fun i => i ∉ D.O), H.Amax D t i
      ≤ ∑ i ∈ Finset.univ.filter (fun i => i ∉ D.O), ∑ k, (if k ∈ D.grp i then H.A D t k else 0) :=
        Finset.sum_le_sum fun i _ => by
          rw [← Finset.sum_filter]
          refine (hAm i).trans (le_of_eq ?_)
          congr 1
          ext k
          simp
    _ = ∑ k, ∑ i ∈ Finset.univ.filter (fun i => i ∉ D.O), (if k ∈ D.grp i then H.A D t k else 0) :=
        Finset.sum_comm
    _ = ∑ k, (((Finset.univ.filter (fun i => i ∉ D.O)).filter (fun i => k ∈ D.grp i)).card : ℝ) * H.A D t k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ k, (m₀ : ℝ) * H.A D t k := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard k) (hA k)
    _ = m₀ * H.Y D t := by
        rw [← Finset.mul_sum, rg_sum_A_eq_Y D hD hN H hH.range ht]

/-- The displaced impulse of the whole block, under the bootstrap hypotheses. -/
lemma rfd_core (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N) (hH : H.IsHistory D)
    {t : ℝ} (ht : t ∈ Icc 0 D.tf) (m₀ : ℕ) (hsize : ∀ i, i ∉ D.O → (D.grp i).card ≤ m₀)
    (hW : ∀ i, ∀ u ∈ Icc 0 t, u ≤ H.entry D i → D.kind i ≠ Cls.secondary →
      H.crossI D 0 u i ≤ D.δ₀ i + H.Amax D u i) :
    H.displacedImpulse D t ≤ 4 * m₀ * H.Y D t := by
  have hsplit : ∀ v, ∑ i ∈ Finset.univ.filter (fun i => H.Displaced D v i),
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D v ∧ j ∉ D.grp i ∧ D.r v i j ≤ sc eb N), D.F v i j =
      ∑ i, rfd_phi D H i v := by
    intro v
    unfold rfd_phi
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hd : H.Displaced D v i
    · simp only [hd, if_true, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∉ H.cur D v ∧ j ∉ D.grp i ∧ D.r v i j ≤ sc eb N <;> simp [hj]
    · simp [hd]
  unfold Entries.displacedImpulse
  simp only [hsplit]
  rw [intervalIntegral.integral_finsetSum fun i _ => rfd_phi_int D hD hN H hH.range i ht]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ D.O)]
  have hO : ∑ i ∈ Finset.univ.filter (fun i => i ∈ D.O), ∫ v in (0 : ℝ)..t, rfd_phi D H i v = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hz : rfd_phi D H i = fun _ => 0 := funext (rfd_phi_zero D H (Finset.mem_filter.1 hi).2)
      rw [hz]; simp
  rw [hO, zero_add]
  calc ∑ i ∈ Finset.univ.filter (fun i => ¬ i ∈ D.O), ∫ v in (0 : ℝ)..t, rfd_phi D H i v
      ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ i ∈ D.O), 4 * H.Amax D t i :=
        Finset.sum_le_sum fun i _ => rfd_term D hD hN H hH ht i (fun u hu hue hnon => hW i u hu hue hnon)
    _ = 4 * ∑ i ∈ Finset.univ.filter (fun i => i ∉ D.O), H.Amax D t i := by
        rw [Finset.mul_sum]
    _ ≤ 4 * (m₀ * H.Y D t) := mul_le_mul_of_nonneg_left (rfd_sum_amax D hD hN H hH ht m₀ hsize) (by norm_num)
    _ = 4 * m₀ * H.Y D t := by ring

/-- **The displaced clause** (`displaced` of `RegularBounds`), with the constant `4 m₀`, for `N` large. -/
theorem rf_disp (T pad Cf cf : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ m₀ : ℕ, ∀ CR : ℝ, 0 < CR → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → ∀ D : Block N, D.Physical T pad f →
      D.tf < pad → D.m₀ = m₀ → RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O →
      ∀ H : Entries N, H.IsHistory D → rb_Hyp D H D.tf →
        ∀ t ∈ Icc 0 D.tf, H.displacedImpulse D t ≤ 4 * m₀ * H.Y D t := by
  obtain ⟨K, hK, hX⟩ := rx_whole T pad Cf cf
  refine ⟨K, hK, fun m₀ CR hCR => ?_⟩
  obtain ⟨c, hc, N₀, hX'⟩ := hX m₀ CR hCR
  refine ⟨max N₀ 2, fun f hC N hN D hD hpad hm hR H hH hyp t ht => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := by omega
  have hsc : sc (-c) N ≤ 1 := by
    unfold sc
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) (by linarith)
  have hW : ∀ i, ∀ u ∈ Icc 0 t, u ≤ H.entry D i → D.kind i ≠ Cls.secondary →
      H.crossI D 0 u i ≤ D.δ₀ i + H.Amax D u i := by
    intro i u hu hue hnon
    have hty : rb_Hyp D H t := rb_Hyp_mono hyp ht.2
    have hX2 := (hX' f hC N hN0 D hD hpad hm hR H hH t hty ht.2 i u hu hue).1 hnon
    have hnn : 0 ≤ D.δ₀ i + H.Amax D u i :=
      add_nonneg (rb_delta_pos D hN2 i).le (rh_Amax_nonneg D hD H hH hu.1 i)
    calc H.crossI D 0 u i ≤ sc (-c) N * (D.δ₀ i + H.Amax D u i) := hX2
      _ ≤ 1 * (D.δ₀ i + H.Amax D u i) := mul_le_mul_of_nonneg_right hsc hnn
      _ = D.δ₀ i + H.Amax D u i := one_mul _
  exact rfd_core D hD hN2 H hH ht m₀ (fun i hi => hR.size i hi) hW

end ChaosF.Proofs
