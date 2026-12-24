module

public import ChaosF.Section3.Proofs.RegBootVel

/-! # Part F, Section 3: the classes of the near impulse for the bootstrap step (prefix `rbc_`)

For a nonsecondary target `j`, the labels `i ≠ j` within the force cut `sc eb N` split into four classes: the group of `j`
(`rb_own`), the current labels (`A_j`), the displaced labels outside the group (`C_j`), and the partners (`rx_whole`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

lemma rbc_eb_le_bj (D : Block N) (hN1 : 1 ≤ N) (j : Fin N) (hk : D.kind j ≠ Cls.secondary) :
    sc eb N ≤ D.bj j := by
  unfold Block.bj
  cases hc : D.kind j with
  | primary => simp only [ebCls]; exact le_rfl
  | medium =>
    simp only [ebCls]
    apply rg_sc_le _ N hN1
    unfold eB
    have : (0 : ℝ) ≤ aStar * eP := mul_nonneg (by norm_num [aStar]) rb_eP_nonneg
    linarith
  | secondary => exact absurd hc hk

/-- The displaced set is measurable (as in `meas_disp`). -/
lemma rbc_disp_meas (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (k : Fin N) :
    MeasurableSet (Icc 0 D.tf ∩ {u | H.Displaced D u k}) := by
  have e : Icc 0 D.tf ∩ {u | H.Displaced D u k} =
      ((Icc 0 D.tf ∩ {u | k ∈ H.cur D u}ᶜ) ∩ (Icc 0 D.tf ∩ {u | D.δ₀ k ≤ H.Amax D u k})) ∩
        {_u | D.kind k ≠ .secondary} := by
    ext u
    simp only [mem_inter_iff, mem_setOf_eq, mem_compl_iff, Entries.Displaced, mem_Icc]
    tauto
  rw [e]
  exact ((measurableSet_Icc.inter (mem_cur_meas D H k).compl).inter
    (closed_amax D hD hN H hrange k (D.δ₀ k)).measurableSet).inter (MeasurableSet.const _)

/-- A set of the form `{u | p ∧ u ∈ S ∧ r u i j ≤ c}` is measurable (relative to `[0, tf]`). -/
lemma rbc_meas_and (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) {S : Set ℝ}
    (hS : MeasurableSet (Icc 0 D.tf ∩ S)) (i j : Fin N) (c : ℝ) :
    MeasurableSet (Icc 0 D.tf ∩ (S ∩ {u | D.r u i j ≤ c})) := by
  have e : Icc 0 D.tf ∩ (S ∩ {u | D.r u i j ≤ c}) =
      (Icc 0 D.tf ∩ S) ∩ (Icc 0 D.tf ∩ {u | D.r u i j ≤ c}) := by
    ext u; simp only [mem_inter_iff, mem_setOf_eq]; tauto
  rw [e]
  exact hS.inter (closed_r D hD hN i j c).measurableSet

/-- The continuity of the force term of the label `i` on `j`'s velocity equation (the term for `i = j` vanishes). -/
lemma rbc_term_cont {D : Block N} (hD : D.Physical T pad f) (hN : 2 ≤ N) (j i : Fin N) :
    ContinuousOn (fun s => charge N • coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1)) (Icc 0 D.tf) := by
  by_cases hij : i = j
  · subst hij
    have : (fun s => charge N • coreForce D.ζ D.ε ((D.γ s i).1 - (D.γ s i).1)) = fun _ => (0 : Pos) := by
      funext s; simp [coreForce]
    rw [this]; exact continuousOn_const
  · have hdiff : ContinuousOn (fun v => (D.γ v j).1 - (D.γ v i).1) (Icc 0 D.tf) :=
      (phys_gamma D hD j).sub (phys_gamma D hD i)
    have hcf : ContinuousOn (fun s => coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1)) (Icc 0 D.tf) := by
      intro u hu
      have hx : (D.γ u j).1 - (D.γ u i).1 ≠ 0 := sub_ne_zero.2 (phys_dist D hD u hu j i (Ne.symm hij))
      have hc := coreForce_contAt hD.cut.smooth.continuousOn (block_eps_pos D hN) hx
      exact ContinuousAt.comp_continuousWithinAt (f := fun v => (D.γ v j).1 - (D.γ v i).1) hc (hdiff u hu)
    exact ContinuousOn.smul (f := fun _ : ℝ => charge N) continuousOn_const hcf

/-- The vector sum over a measurable family of labels is integrable on `[0, u]`. -/
lemma rbc_vec_int (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (j : Fin N)
    (P : ℝ → Fin N → Prop) (hP : ∀ i, MeasurableSet (Icc 0 D.tf ∩ {u | P u i})) {u : ℝ} (hu : u ∈ Icc 0 D.tf) :
    IntervalIntegrable (fun s => ∑ i ∈ Finset.univ.filter (fun i => P s i),
      charge N • coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1)) volume 0 u := by
  have hsub : Icc 0 u ⊆ Icc 0 D.tf := Icc_subset_Icc_right hu.2
  have hfun : (fun s => ∑ i ∈ Finset.univ.filter (fun i => P s i),
      charge N • coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1)) =
      fun s => ∑ i ∈ (Finset.univ : Finset (Fin N)),
        (Set.indicator {s | P s i} (fun s => charge N • coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1)) s) := by
    funext s
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Set.indicator_apply]
  rw [hfun, intervalIntegrable_iff_integrableOn_Icc_of_le hu.1]
  refine integrable_finsetSum _ (fun i _ => ?_)
  have hIc : IntegrableOn (fun s => charge N • coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1)) (Icc 0 u) :=
    ContinuousOn.integrableOn_Icc (μ := volume) ((rbc_term_cont hD hN j i).mono hsub)
  have hI2 : IntegrableOn (Set.indicator (Icc 0 D.tf ∩ {s | P s i})
      (fun s => charge N • coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1))) (Icc 0 u) :=
    hIc.indicator (hP i)
  refine hI2.congr_fun (fun s hs => ?_) measurableSet_Icc
  have hs' := hsub hs
  simp [Set.indicator_apply, hs']

/-- The norm of the force sum on a set `Q` is at most the sum of the pair forces `F v j i`. -/
lemma rbc_norm (D : Block N) (v : ℝ) (j : Fin N) (Q : Finset (Fin N)) :
    ‖charge N • ∑ i ∈ Q, coreForce D.ζ D.ε ((D.γ v j).1 - (D.γ v i).1)‖ ≤ ∑ i ∈ Q, D.F v j i := by
  have hc : 0 ≤ charge N := rg_charge_nonneg N
  calc ‖charge N • ∑ i ∈ Q, coreForce D.ζ D.ε ((D.γ v j).1 - (D.γ v i).1)‖
      = charge N * ‖∑ i ∈ Q, coreForce D.ζ D.ε ((D.γ v j).1 - (D.γ v i).1)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hc]
    _ ≤ charge N * ∑ i ∈ Q, ‖coreForce D.ζ D.ε ((D.γ v j).1 - (D.γ v i).1)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc
    _ = ∑ i ∈ Q, charge N * ‖coreForce D.ζ D.ε ((D.γ v j).1 - (D.γ v i).1)‖ := Finset.mul_sum _ _ _
    _ = ∑ i ∈ Q, D.F v j i := rfl

/-- **The class decomposition.** The near pair forces of the target `j` at time `v`: each `i ≠ j` within `sc eb N`
lies in the group of `j`, or is current, or is displaced, or is a partner. -/
lemma rbc_pointwise (D : Block N) (H : Entries N) (j : Fin N) (hN1 : 1 ≤ N) (hk : D.kind j ≠ Cls.secondary) (v : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r v i j)), D.F v j i ≤
      (∑ i ∈ Finset.univ.filter (fun i => i ∈ D.grp j ∧ i ≠ j ∧ D.r v i j ≤ sc eb N), D.F v i j) +
      (∑ i ∈ Finset.univ.filter (fun i => i ∈ H.cur D v ∧ i ≠ j ∧ D.r v i j ≤ D.bj j), D.F v i j) +
      (∑ i ∈ Finset.univ.filter (fun i => H.Displaced D v i ∧ i ∉ D.grp j ∧ D.r v i j ≤ sc eb N), D.F v i j) +
      (∑ k ∈ H.partners D v j, D.F v j k) := by
  have hbj : sc eb N ≤ D.bj j := rbc_eb_le_bj D hN1 j hk
  have hL : ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r v i j)), D.F v j i =
      ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r v i j)), D.F v i j :=
    Finset.sum_congr rfl (fun i _ => rbv_F_symm D v j i)
  rw [hL]
  have h1 : ∑ i ∈ (Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r v i j))).filter (fun i => i ∈ D.grp j),
        D.F v i j +
      ∑ i ∈ (Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r v i j))).filter (fun i => i ∉ D.grp j),
        D.F v i j =
      ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r v i j)), D.F v i j :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have h2 : ∑ i ∈ ((Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r v i j))).filter
          (fun i => i ∉ D.grp j)).filter (fun i => i ∈ H.cur D v), D.F v i j +
      ∑ i ∈ ((Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r v i j))).filter
          (fun i => i ∉ D.grp j)).filter (fun i => i ∉ H.cur D v), D.F v i j =
      ∑ i ∈ (Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r v i j))).filter
          (fun i => i ∉ D.grp j), D.F v i j :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have h3 : ∑ i ∈ (((Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r v i j))).filter
          (fun i => i ∉ D.grp j)).filter (fun i => i ∉ H.cur D v)).filter (fun i => H.Displaced D v i),
        D.F v i j +
      ∑ i ∈ (((Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r v i j))).filter
          (fun i => i ∉ D.grp j)).filter (fun i => i ∉ H.cur D v)).filter (fun i => ¬ H.Displaced D v i),
        D.F v i j =
      ∑ i ∈ ((Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r v i j))).filter
          (fun i => i ∉ D.grp j)).filter (fun i => i ∉ H.cur D v), D.F v i j :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hb1 : ∑ i ∈ (Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r v i j))).filter
        (fun i => i ∈ D.grp j), D.F v i j ≤
      ∑ i ∈ Finset.univ.filter (fun i => i ∈ D.grp j ∧ i ≠ j ∧ D.r v i j ≤ sc eb N), D.F v i j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => rg_F_nonneg D v i j)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.2, hi.1.1, not_lt.1 hi.1.2⟩
  have hb2 : ∑ i ∈ ((Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r v i j))).filter
        (fun i => i ∉ D.grp j)).filter (fun i => i ∈ H.cur D v), D.F v i j ≤
      ∑ i ∈ Finset.univ.filter (fun i => i ∈ H.cur D v ∧ i ≠ j ∧ D.r v i j ≤ D.bj j), D.F v i j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => rg_F_nonneg D v i j)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.2, hi.1.1.1, (not_lt.1 hi.1.1.2).trans hbj⟩
  have hb3 : ∑ i ∈ (((Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r v i j))).filter
        (fun i => i ∉ D.grp j)).filter (fun i => i ∉ H.cur D v)).filter (fun i => H.Displaced D v i),
        D.F v i j ≤
      ∑ i ∈ Finset.univ.filter (fun i => H.Displaced D v i ∧ i ∉ D.grp j ∧ D.r v i j ≤ sc eb N), D.F v i j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => rg_F_nonneg D v i j)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.2, hi.1.1.2, not_lt.1 hi.1.1.1.2⟩
  have hb4 : ∑ i ∈ (((Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r v i j))).filter
        (fun i => i ∉ D.grp j)).filter (fun i => i ∉ H.cur D v)).filter (fun i => ¬ H.Displaced D v i),
        D.F v i j ≤ ∑ k ∈ H.partners D v j, D.F v j k := by
    calc _ = ∑ i ∈ (((Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r v i j))).filter
            (fun i => i ∉ D.grp j)).filter (fun i => i ∉ H.cur D v)).filter (fun i => ¬ H.Displaced D v i),
            D.F v j i := Finset.sum_congr rfl (fun i _ => (rbv_F_symm D v i j).trans (rfl))
      _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => rg_F_nonneg D v j i)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Entries.partners] at hi ⊢
        rw [rbv_r_symm D v j i]
        exact ⟨hi.1.2, hi.1.1.2, hi.2, not_lt.1 hi.1.1.1.2⟩
  linarith [h1, h2, h3, hb1, hb2, hb3, hb4]

end ChaosF.Proofs
