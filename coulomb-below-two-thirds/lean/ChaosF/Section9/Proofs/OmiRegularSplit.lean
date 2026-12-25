module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section9.Proofs.OmiMixedInt
public import ChaosF.Section3.Proofs.RegCrossInt
public import ChaosF.Setting.Sanity

/-! # Partitioning close omitted regular pairs by contact component -/

@[expose] public section

namespace ChaosF.Proofs

open S9 Set Classical

lemma omi_regular_comp_subset {N : ℕ} (I : Step N) (Z : ℝ → Config N)
    (S : Finset (Fin N)) {Λ : ℝ} {m₁ : ℕ} (hS : I.IsList Z Λ m₁ S)
    {i : Fin N} (hi : i ∈ Sᶜ \ I.J) : I.regComp Z i ⊆ Sᶜ \ I.J := by
  have hgraph : I.regGraph Z ≤ I.graph Z := by
    intro x y h
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h | h
    · exact h.2.2
    · exact h.2.2.symm
  have hi' := Finset.mem_sdiff.mp hi
  intro j hj
  have hr : (I.regGraph Z).Reachable i j := by simpa [Step.regComp] using hj
  have hJ : j ∉ I.J := by
    intro hjJ
    have hne : i ≠ j := fun h => hi'.2 (h.symm ▸ hjJ)
    have hempty : (I.regGraph Z).neighborSet j = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro k hk
      change (I.regGraph Z).Adj j k at hk
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp hk).2 with h | h
      · exact h.1 hjJ
      · exact h.2.1 hjJ
    exact SimpleGraph.not_reachable_of_neighborSet_right_eq_empty hne hempty hr
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr ?_, hJ⟩
  intro hjS
  have hc : i ∈ I.comp Z j := by simpa [Step.comp] using (hr.mono hgraph).symm
  exact (Finset.mem_compl.mp hi'.1) (hS.closed j hjS hc)

lemma omi_regular_comp_disjoint {N : ℕ} (I : Step N) (Z : ℝ → Config N)
    (A : Finset (Fin N)) :
    (↑(A.image (I.regComp Z)) : Set (Finset (Fin N))).PairwiseDisjoint id := by
  intro B hB C hC hne
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hC
  refine Finset.disjoint_left.mpr (fun l hl1 hl2 => hne ?_)
  have hi : (I.regGraph Z).Reachable i l := by simpa [Step.regComp] using hl1
  have hj : (I.regGraph Z).Reachable j l := by simpa [Step.regComp] using hl2
  have hij := hi.trans hj.symm
  ext l
  simp only [Step.regComp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hij.symm.trans, hij.trans⟩

private lemma omi_regular_comp_union {N : ℕ} (I : Step N) (Z : ℝ → Config N)
    (S : Finset (Fin N)) {Λ : ℝ} {m₁ : ℕ} (hS : I.IsList Z Λ m₁ S) :
    ((Sᶜ \ I.J).image (I.regComp Z)).biUnion id = Sᶜ \ I.J := by
  ext i
  constructor
  · intro hi
    obtain ⟨B, hB, hiB⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
    exact omi_regular_comp_subset I Z S hS hj hiB
  · intro hi
    exact Finset.mem_biUnion.mpr
      ⟨I.regComp Z i, Finset.mem_image_of_mem _ hi, by simp [Step.regComp]⟩

lemma omi_regular_comp_card {N : ℕ} (I : Step N) (Z : ℝ → Config N)
    (S : Finset (Fin N)) {Λ : ℝ} {m₁ : ℕ} (hS : I.IsList Z Λ m₁ S) :
    (∑ B ∈ (Sᶜ \ I.J).image (I.regComp Z), (B.card : ℝ)) ≤ Λ * I.P := by
  have hc := Finset.card_biUnion (t := id) (omi_regular_comp_disjoint I Z (Sᶜ \ I.J))
  rw [omi_regular_comp_union I Z S hS] at hc
  have hle : (∑ B ∈ (Sᶜ \ I.J).image (I.regComp Z), B.card) ≤ Sᶜ.card :=
    hc.symm.trans_le (Finset.card_le_card Finset.sdiff_subset)
  exact (by exact_mod_cast hle : _ ≤ (Sᶜ.card : ℝ)).trans hS.missing

theorem omi_regular_split {N : ℕ} (I : Step N) (Z : ℝ → Config N)
    (S : Finset (Fin N)) {Λ : ℝ} {m₁ : ℕ} (hS : I.IsList Z Λ m₁ S)
    (u : ℝ) (hu : u ∈ Icc I.a I.b) (hd : dm N ≤ I.d)
    (f : Fin N → Fin N → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    (∑ i ∈ Sᶜ \ I.J, ∑ j ∈ (Sᶜ \ I.J).filter
        (fun j => i < j ∧ ‖(Z u i).1 - (Z u j).1‖ < dm N), f i j) ≤
      ∑ B ∈ (Sᶜ \ I.J).image (I.regComp Z), ∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j), f i j := by
  let A := Sᶜ \ I.J
  let F := A.image (I.regComp Z)
  let row (i : Fin N) := ∑ j ∈ A.filter (fun j => i < j ∧ ‖(Z u i).1 - (Z u j).1‖ < dm N), f i j
  change (∑ i ∈ A, row i) ≤ _
  calc
    _ = ∑ i ∈ F.biUnion id, row i := Finset.sum_congr (omi_regular_comp_union I Z S hS).symm (by simp)
    _ = ∑ B ∈ F, ∑ i ∈ B, row i := Finset.sum_biUnion (omi_regular_comp_disjoint I Z A)
    _ ≤ _ := by
      refine Finset.sum_le_sum fun B hB => Finset.sum_le_sum fun i hi => ?_
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hB
      have hiA := omi_regular_comp_subset I Z S hS hk hi
      have hki : (I.regGraph Z).Reachable k i := by simpa [Step.regComp] using hi
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hf i j)
      intro j hj
      obtain ⟨hjA, hij, hjd⟩ := Finset.mem_filter.mp hj
      have hadj : (I.graph Z).Adj i j :=
        ⟨hij.ne, Or.inl ⟨u, hu, hjd.le.trans hd⟩⟩
      have hreg : (I.regGraph Z).Adj i j :=
        ⟨hij.ne, Or.inl ⟨(Finset.mem_sdiff.mp hiA).2, (Finset.mem_sdiff.mp hjA).2, hadj⟩⟩
      exact Finset.mem_filter.mpr ⟨by simpa [Step.regComp] using hki.trans hreg.reachable, hij⟩

open S3 MeasureTheory

private noncomputable def omi_regular_partner_value (p : Prop) (v : ℝ) : ℝ :=
  @ite ℝ p (Classical.propDecidable p) v 0

private lemma omi_regular_partner_expand {N : ℕ} (S : Finset (Fin N))
    (P : Fin N → Fin N → Prop) [∀ i j, Decidable (P i j)] (F : Fin N → Fin N → ℝ) :
    (∑ i ∈ S, ∑ j ∈ Finset.univ.filter (P i), F i j) =
      ∑ i : Fin N, ∑ j : Fin N, omi_regular_partner_value (i ∈ S ∧ P i j) (F i j) := by
  conv_lhs => rw [← Finset.filter_univ_mem S]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : P i j <;> simp [omi_regular_partner_value, hi, hj]
  · simp [omi_regular_partner_value, hi]

private lemma omi_regular_partner_cur_subset {N : ℕ} (D : Block N) (H : Entries N) (u : ℝ) :
    H.cur D u ⊆ H.before D H.len := by
  intro i hi
  simp only [Entries.cur, Entries.before, min_self, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_range] at hi ⊢
  rcases hi with hi | ⟨k, hk, hi⟩
  · exact Or.inl hi
  · exact Or.inr ⟨k, hk.1, hi⟩

theorem omi_regular_split_partners {N : ℕ} (D : Block N) (H : Entries N)
    (S : Finset (Fin N)) (hS : S ⊆ (H.before D H.len)ᶜ) (u : ℝ)
    (w : Fin N → Fin N → ℝ) (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1) :
    let U := H.before D H.len
    (∑ i ∈ S, ∑ j ∈ Finset.univ.filter
      (fun j => j ∉ U ∧ j ∉ D.grp i ∧ D.r u i j < dm N), D.F u i j * w i j) ≤
      (∑ i ∈ S, ∑ j ∈ H.partners D u i, D.F u i j * w i j) +
      ∑ j ∈ Finset.univ.filter (fun j => H.Displaced D u j), ∑ i ∈ Finset.univ.filter
        (fun i => i ∉ H.cur D u ∧ i ∉ D.grp j ∧ D.r u j i ≤ sc eb N), D.F u j i := by
  dsimp only
  let U := H.before D H.len
  let B := H.cur D u
  let P := fun i j => i ∈ S ∧ j ∉ U ∧ j ∉ D.grp i ∧ D.r u i j < dm N
  let Q := fun i j => H.Displaced D u j ∧ i ∉ B ∧ i ∉ D.grp j ∧ D.r u j i ≤ sc eb N
  let R := fun i j => i ∈ S ∧ j ∈ H.partners D u i
  let W := fun (p : Fin N → Fin N → Prop) (F : Fin N → Fin N → ℝ) => ∑ i : Fin N, ∑ j : Fin N,
    omi_regular_partner_value (p i j) (F i j)
  have hB : B ⊆ U := omi_regular_partner_cur_subset D H u
  have hQ : (∑ j ∈ Finset.univ.filter (fun j => H.Displaced D u j), ∑ i ∈ Finset.univ.filter
      (fun i => i ∉ B ∧ i ∉ D.grp j ∧ D.r u j i ≤ sc eb N), D.F u j i) = W Q (D.F u) := by
    rw [omi_regular_partner_expand]
    unfold W Q
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have he : D.F u j i = D.F u i j := by
      unfold Block.F Sparse.pairF
      rw [← neg_sub (D.γ u i).1 (D.γ u j).1, coreForce_neg, norm_neg]
    simp only [he, Finset.mem_filter, Finset.mem_univ, true_and]
  have hR : (∑ i ∈ S, ∑ j ∈ H.partners D u i, D.F u i j * w i j) = W R (fun i j => D.F u i j * w i j) := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ Finset.univ.filter (fun j => j ∈ H.partners D u i), D.F u i j * w i j := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr (Finset.filter_univ_mem _).symm (fun _ _ => rfl)
      _ = _ := omi_regular_partner_expand S (fun i j => j ∈ H.partners D u i) (fun i j => D.F u i j * w i j)
  have hP' : (∑ i ∈ S, ∑ j ∈ Finset.univ.filter
      (fun j => j ∉ H.before D H.len ∧ j ∉ D.grp i ∧ D.r u i j < dm N), D.F u i j * w i j) =
        W P (fun i j => D.F u i j * w i j) :=
    omi_regular_partner_expand S (fun i j => j ∉ U ∧ j ∉ D.grp i ∧ D.r u i j < dm N)
      (fun i j => D.F u i j * w i j)
  rw [hQ, hR, hP']
  unfold W
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hF := rg_F_nonneg D u i j
  have hW₀ := mul_nonneg hF (hw i j).1
  have hW₁ := mul_le_of_le_one_right hF (hw i j).2
  unfold omi_regular_partner_value
  by_cases hP : P i j
  · rw [ite_eq_left hP]
    obtain ⟨hi, hj, hg, hr⟩ := hP
    have hr₀ : D.r u i j ≤ sc eb N := hr.le.trans (min_le_right _ _)
    by_cases hd : H.Displaced D u j
    · have hiB : i ∉ B := fun hiB => Finset.mem_compl.mp (hS hi) (hB hiB)
      have hg' : i ∉ D.grp j := fun h => hg (mem_grp_symm D h)
      have hr' : D.r u j i ≤ sc eb N := by simpa only [Block.r, norm_sub_rev (D.γ u j).1] using hr₀
      have hq : Q i j := ⟨hd, hiB, hg', hr'⟩
      rw [ite_eq_left hq]
      split_ifs <;> linarith
    · have hr' : R i j := ⟨hi, Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, fun hjB => hj (hB hjB), hg, hd, hr₀⟩⟩
      rw [ite_eq_left hr']
      split_ifs <;> linarith
  · rw [ite_eq_right hP]
    split_ifs <;> linarith

lemma omi_regular_disp_sub {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : D.Physical T pad f) (H : Entries N) (hh : H.IsHistory D)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.tf) :
    H.displacedImpulse D b - H.displacedImpulse D a =
      ∫ u in a..b, ∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N),
          D.F u i j := by
  have h := omi_disp_int D hD hN H hh
  have h₁ := h.mono_set (show uIcc (0 : ℝ) a ⊆ uIcc 0 D.tf by
    rw [uIcc_of_le ha, uIcc_of_le hD.range.1]
    exact Icc_subset_Icc_right (hab.trans hb))
  have h₂ := h.mono_set (show uIcc a b ⊆ uIcc 0 D.tf by
    rw [uIcc_of_le hab, uIcc_of_le hD.range.1]
    exact Icc_subset_Icc ha hb)
  unfold Entries.displacedImpulse
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, add_sub_cancel_left]

lemma omi_regular_disp_nonneg {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : D.Physical T pad f) (H : Entries N) (hh : H.IsHistory D)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.tf) :
    0 ≤ H.displacedImpulse D b - H.displacedImpulse D a := by
  rw [omi_regular_disp_sub hN D hD H hh ha hab hb]
  exact intervalIntegral.integral_nonneg_of_forall hab fun u =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => rg_F_nonneg D u i j

theorem omi_regular_split_partners_int {N : ℕ} (hN : 2 ≤ N)
    {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f)
    (H : Entries N) (hh : H.IsHistory D) (Y : Finset (Fin N)) (hy : Y ⊆ (H.before D H.len)ᶜ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.tf)
    (w : ℝ → Fin N → Fin N → ℝ) (hw : ∀ u i j, 0 ≤ w u i j ∧ w u i j ≤ 1)
    (hc : ∀ i j, ContinuousOn (fun u => w u i j) (Icc 0 D.tf)) :
    (∫ u in a..b, ∑ i ∈ Y, ∑ j ∈ Finset.univ.filter
      (fun j => j ∉ H.before D H.len ∧ j ∉ D.grp i ∧ D.r u i j < dm N), D.F u i j * w u i j) ≤
      (∑ i ∈ Y, ∫ u in a..b, ∑ j ∈ H.partners D u i, D.F u i j * w u i j) +
      (H.displacedImpulse D b - H.displacedImpulse D a) := by
  let U := H.before D H.len
  let A (u : ℝ) := ∑ i ∈ Y, ∑ j ∈ Finset.univ.filter
    (fun j => j ∉ U ∧ j ∉ D.grp i ∧ D.r u i j < dm N), D.F u i j * w u i j
  let P (i : Fin N) (u : ℝ) := ∑ j ∈ H.partners D u i, D.F u i j * w u i j
  let B (u : ℝ) := ∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i),
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N),
      D.F u i j
  have hsub : Icc a b ⊆ Icc 0 D.tf := Icc_subset_Icc ha hb
  have hA : IntervalIntegrable A volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    apply IntegrableOn.mono_set _ hsub
    refine integrable_finsetSum _ fun i _ => omi_filter_cont
      (fun u j => D.F u i j * w u i j)
      (fun u j => j ∉ U ∧ j ∉ D.grp i ∧ D.r u i j < dm N)
      (fun j => (phys_F D hD hN i j).mul (hc i j)) ?_
    intro j
    have hr : ContinuousOn (fun u => D.r u i j) (Icc 0 D.tf) :=
      ((phys_gamma D hD i).sub (phys_gamma D hD j)).norm
    have hm : MeasurableSet (Icc 0 D.tf ∩ {u | dm N ≤ D.r u i j}) :=
      (hr.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).measurableSet
    have hlt : MeasurableSet (Icc 0 D.tf ∩ {u | D.r u i j < dm N}) := by
      convert measurableSet_Icc.diff hm using 1
      ext u
      simp only [mem_inter_iff, mem_diff, mem_setOf_eq, ← not_le]
      tauto
    by_cases hj : j ∈ U <;> by_cases hg : j ∈ D.grp i <;> simp [hj, hg, hlt]
  have hP (i : Fin N) : IntervalIntegrable (P i) volume a b := by
    have hsum := IntervalIntegrable.sum (Finset.univ : Finset (Fin N))
      (fun j _ => (rx_g_int D hD hN H hh ha hab hb i j).mul_continuousOn
        (by rw [uIcc_of_le hab]; exact (hc i j).mono hsub))
    convert hsum using 1
    ext u
    simp only [Finset.sum_apply, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hsum : IntervalIntegrable (fun u => ∑ i ∈ Y, P i u) volume a b := by
    have he : (∑ i ∈ Y, P i) = fun u => ∑ i ∈ Y, P i u := funext fun u => Finset.sum_apply u Y _
    rw [← he]
    exact IntervalIntegrable.sum Y fun i _ => hP i
  have hBd : IntervalIntegrable B volume 0 D.tf := omi_disp_int D hD hN H hh
  have hB := hBd.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hD.range.1]; exact hsub)
  have hle := intervalIntegral.integral_mono_on hab hA (hsum.add hB)
    (fun u _ => omi_regular_split_partners D H Y hy u (w u) (hw u))
  rw [intervalIntegral.integral_add hsum hB, intervalIntegral.integral_finsetSum (fun i _ => hP i)] at hle
  rw [omi_regular_disp_sub hN D hD H hh ha hab hb]
  exact hle

end ChaosF.Proofs
