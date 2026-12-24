module

public import ChaosF.Section3.Proofs.RegBootClass

/-! # Part F, Section 3: the velocity bound of the bootstrap step, `rb_step` (prefix `rbs_`, `rb_`)

For a nonsecondary label `j` before its entry, `‖V_j - V̄_j‖ ≤ 𝒜_j + C_j + N^(-c)(δ₀ j + 𝒜_j)` and
`‖V_j - V̄_j‖ ≤ 5/2 (δ₀ j + 𝒜_j)`. The difference is the time integral of the force minus the mean field; the force
on `j` splits into the far part (`ForceTests`), the field difference (Lipschitz), and the near pairs, whose classes are
bounded by `rb_own`, `A_j`, `C_j` and `rx_whole`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

lemma rbs_const_meas (D : Block N) (p : Prop) : MeasurableSet (Icc 0 D.tf ∩ {_u : ℝ | p}) := by
  by_cases hp : p
  · simp only [hp, setOf_true, inter_univ]; exact measurableSet_Icc
  · simp only [hp, setOf_false, inter_empty]; exact MeasurableSet.empty

lemma rbs_meas_pred (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) {Q : ℝ → Prop}
    (hQ : MeasurableSet (Icc 0 D.tf ∩ {u | Q u})) (p : Prop) (i j : Fin N) (c : ℝ) :
    MeasurableSet (Icc 0 D.tf ∩ {u | Q u ∧ p ∧ D.r u i j ≤ c}) := by
  by_cases hp : p
  · have e : Icc 0 D.tf ∩ {u | Q u ∧ p ∧ D.r u i j ≤ c} =
        (Icc 0 D.tf ∩ {u | Q u}) ∩ (Icc 0 D.tf ∩ {u | D.r u i j ≤ c}) := by
      ext u; simp only [mem_inter_iff, mem_setOf_eq]; tauto
    rw [e]; exact hQ.inter (closed_r D hD hN i j c).measurableSet
  · have e : Icc 0 D.tf ∩ {u | Q u ∧ p ∧ D.r u i j ≤ c} = ∅ := by
      ext u; simp [hp]
    rw [e]; exact MeasurableSet.empty

/-- The partner set of `j` at time `u`: the labels outside the current set, the group of `j`, and the displaced
labels, within `c`. -/
lemma rbs_partner_meas (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (j k : Fin N) (c : ℝ) :
    MeasurableSet (Icc 0 D.tf ∩ {u | k ∉ H.cur D u ∧ k ∉ D.grp j ∧ ¬ H.Displaced D u k ∧ D.r u j k ≤ c}) := by
  have hDisp := rbc_disp_meas D hD hN H hrange k
  have hnD : MeasurableSet (Icc 0 D.tf ∩ {u | ¬ H.Displaced D u k}) := by
    have e : Icc 0 D.tf ∩ {u | ¬ H.Displaced D u k} = Icc 0 D.tf \ (Icc 0 D.tf ∩ {u | H.Displaced D u k}) := by
      ext u; simp only [mem_inter_iff, mem_setOf_eq, mem_diff]; tauto
    rw [e]; exact measurableSet_Icc.diff hDisp
  have hcur : MeasurableSet (Icc 0 D.tf ∩ {u | k ∉ H.cur D u}) :=
    measurableSet_Icc.inter (mem_cur_meas D H k).compl
  by_cases hg : k ∈ D.grp j
  · have e : Icc 0 D.tf ∩ {u | k ∉ H.cur D u ∧ k ∉ D.grp j ∧ ¬ H.Displaced D u k ∧ D.r u j k ≤ c} = ∅ := by
      ext u; simp [hg]
    rw [e]; exact MeasurableSet.empty
  · have e : Icc 0 D.tf ∩ {u | k ∉ H.cur D u ∧ k ∉ D.grp j ∧ ¬ H.Displaced D u k ∧ D.r u j k ≤ c} =
        ((Icc 0 D.tf ∩ {u | k ∉ H.cur D u}) ∩ (Icc 0 D.tf ∩ {u | ¬ H.Displaced D u k})) ∩
          (Icc 0 D.tf ∩ {u | D.r u j k ≤ c}) := by
      ext u; simp only [mem_inter_iff, mem_setOf_eq]; tauto
    rw [e]; exact (hcur.inter hnD).inter (closed_r D hD hN j k c).measurableSet

/-- The bound `sc ed0 ≤ δ₀ j` for a nonsecondary label. -/
lemma rbs_delta_ge (D : Block N) (hN1 : 1 ≤ N) (j : Fin N) : sc ed0 N ≤ D.δ₀ j := by
  unfold Block.δ₀
  by_cases hp : D.kind j = Cls.primary
  · rw [if_pos hp]
  · rw [if_neg hp]
    apply rg_sc_le _ N hN1
    unfold eD
    have : (0 : ℝ) ≤ lStar * eP := mul_nonneg (by norm_num [lStar]) rb_eP_nonneg
    linarith

lemma rbs_sc_zero (n : ℕ) : sc 0 n = 1 := by unfold sc; simp

/-- The force of the labels `i ≠ j` (for the velocity equation of `j`) splits into the far and the near labels. -/
lemma rbs_split_pt (D : Block N) (f : ℝ → Phase → ℝ) (j : Fin N) (s : ℝ) :
    (charge N • ∑ i ∈ Finset.univ.erase j, coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1) -
        E f (D.t₀ + s) (D.bar s j).1) =
      ((charge N • ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ sc eb N < D.r s i j),
          coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1)) - E f (D.t₀ + s) (D.γ s j).1) +
      (E f (D.t₀ + s) (D.γ s j).1 - E f (D.t₀ + s) (D.bar s j).1) +
      ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r s i j)),
        charge N • coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1) := by
  have hPe : (Finset.univ.erase j).filter (fun i => sc eb N < D.r s i j) =
      Finset.univ.filter (fun i => i ≠ j ∧ sc eb N < D.r s i j) := by
    ext i; simp [Finset.mem_erase]
  have hQe : (Finset.univ.erase j).filter (fun i => ¬ sc eb N < D.r s i j) =
      Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r s i j)) := by
    ext i; simp [Finset.mem_erase]
  have hs := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j)
    (fun i => sc eb N < D.r s i j) (fun i => coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1))
  rw [hPe, hQe] at hs
  rw [← hs, smul_add, ← Finset.smul_sum]
  abel

/-- The integrability of a filtered sum of real pair forces on `[0, u]`. -/
lemma rbs_int_gen (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) {u : ℝ} (hu : u ∈ Icc 0 D.tf)
    (P : ℝ → Fin N → Prop) (hP : ∀ i, MeasurableSet (Icc 0 D.tf ∩ {v | P v i}))
    (F : ℝ → Fin N → ℝ) (hF : ∀ i, ContinuousOn (fun v => F v i) (Icc 0 D.tf)) :
    IntervalIntegrable (fun v => ∑ i ∈ Finset.univ.filter (fun i => P v i), F v i) volume 0 u := by
  have hsub : Icc 0 u ⊆ Icc 0 D.tf := Icc_subset_Icc_right hu.2
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).2
    ((integrableOn_filter_sum F P hF hP).mono_set hsub)

lemma rbs_meas_pc (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (p : Prop) (i j : Fin N) (c : ℝ) :
    MeasurableSet (Icc 0 D.tf ∩ {u | p ∧ D.r u i j ≤ c}) := by
  by_cases h : p
  · have e : {u | p ∧ D.r u i j ≤ c} = {u | D.r u i j ≤ c} := by
      ext u; simp only [mem_setOf_eq]; exact ⟨fun hu => hu.2, fun hu => ⟨h, hu⟩⟩
    rw [e]; exact (closed_r D hD hN i j c).measurableSet
  · have e : {u | p ∧ D.r u i j ≤ c} = ∅ := by
      ext u; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]; exact fun hu => h hu.1
    rw [e, inter_empty]; exact MeasurableSet.empty

lemma rbs_meas_pqc (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (p q : Prop) (i j : Fin N) (c : ℝ) :
    MeasurableSet (Icc 0 D.tf ∩ {u | p ∧ q ∧ D.r u i j ≤ c}) := by
  by_cases h : p ∧ q
  · have e : {u | p ∧ q ∧ D.r u i j ≤ c} = {u | D.r u i j ≤ c} := by
      ext u; simp only [mem_setOf_eq]; exact ⟨fun hu => hu.2.2, fun hu => ⟨h.1, h.2, hu⟩⟩
    rw [e]; exact (closed_r D hD hN i j c).measurableSet
  · have e : {u | p ∧ q ∧ D.r u i j ≤ c} = ∅ := by
      ext u; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]; exact fun hu => h ⟨hu.1, hu.2.1⟩
    rw [e, inter_empty]; exact MeasurableSet.empty

lemma rbs_meas_gt (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (p : Prop) (i j : Fin N) (c : ℝ) :
    MeasurableSet (Icc 0 D.tf ∩ {u | p ∧ c < D.r u i j}) := by
  by_cases h : p
  · have e : Icc 0 D.tf ∩ {u | p ∧ c < D.r u i j} = Icc 0 D.tf \ (Icc 0 D.tf ∩ {u | D.r u i j ≤ c}) := by
      ext u; simp only [mem_inter_iff, mem_setOf_eq, mem_diff, h, true_and, not_and, not_le]; tauto
    rw [e]; exact measurableSet_Icc.diff (closed_r D hD hN i j c).measurableSet
  · have e : Icc 0 D.tf ∩ {u | p ∧ c < D.r u i j} = ∅ := by
      ext u; constructor
      · rintro ⟨_, hp, _⟩; exact absurd hp h
      · intro hu; simp at hu
    rw [e]; exact MeasurableSet.empty

/-- **Item 3 (`rb_step`)**: the velocity bound of a nonsecondary label before its entry. -/
theorem rb_step (T pad Cf cf : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ m₀ m₁ : ℕ, ∀ CR : ℝ, 0 < CR → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → ∀ D : Block N, D.Physical T pad f → D.tf < pad →
      D.m₀ = m₀ → RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O → D.ForceTests f (CR * logScale N ^ m₁) CR →
      ∀ H : Entries N, H.IsHistory D → ∀ t : ℝ, rb_Hyp D H t → t ≤ D.tf → ∀ j : Fin N, D.kind j ≠ Cls.secondary →
        ∀ u : ℝ, u ∈ Icc 0 t → u ≤ H.entry D j →
        ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ H.A D u j + H.Cimp D u j + sc (-c) N * (D.δ₀ j + H.Amax D u j) ∧
        ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ 5 / 2 * (D.δ₀ j + H.Amax D u j) := by
  obtain ⟨Kx, hKx, hX⟩ := rx_whole T pad Cf cf
  obtain ⟨-, -, hOwn⟩ := rb_own T pad Cf cf
  refine ⟨Kx, hKx, fun m₀ m₁ CR hCR => ?_⟩
  obtain ⟨cx, hcx, Nx, hX'⟩ := hX m₀ CR hCR
  obtain ⟨Nw, hW'⟩ := hOwn m₀ CR Kx hCR
  obtain ⟨Nf, hfar⟩ := rbv_far CR hCR m₁
  have hη := rbv_eta_pos
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = min (5 * eta) cx / 2 := ⟨_, rfl⟩
  have hm5 := min_le_left (5 * eta) cx
  have hmx := min_le_right (5 * eta) cx
  have hmpos : 0 < min (5 * eta) cx := lt_min (by linarith) hcx
  have hc₀pos : 0 < c₀ := by rw [hc₀]; linarith
  have hc₀5 : c₀ < 5 * eta := by rw [hc₀]; linarith
  have hc₀x : c₀ < cx := by rw [hc₀]; linarith
  have hc₀100 : c₀ < 100 * eta := by linarith
  have hc₀e : c₀ < -(2 * eH) := by unfold eH; linarith
  obtain ⟨N1, h1⟩ := rg_pow_small (-(5 * eta)) (-c₀) 1 (1 / 4) (by linarith) zero_le_one (by norm_num)
  obtain ⟨N2, h2⟩ := rg_pow_small (-cx) (-c₀) 1 (1 / 4) (by linarith) zero_le_one (by norm_num)
  obtain ⟨N3, h3⟩ := rg_pow_small (-(100 * eta)) (-c₀) 12 1 (by linarith) (by norm_num) one_pos
  obtain ⟨N4, h4⟩ := rg_pow_small (2 * eH) (-c₀) (12 * max Cf 0) (1 / 4) (by linarith)
    (mul_nonneg (by norm_num) (le_max_right _ _)) (by norm_num)
  obtain ⟨N5, h5⟩ := rg_pow_small (-c₀) 0 1 (1 / 2) (by linarith) zero_le_one (by norm_num)
  refine ⟨c₀, hc₀pos, Nx + Nw + Nf + N1 + N2 + N3 + N4 + N5 + 2,
    fun f hC N hN D hD hpad hm hR hF H hH t hyp ht j hk u hu huj => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hXc := (hX' f hC N (by omega) D hD hpad hm hR H hH t hyp ht j u hu huj).1 hk
  have hWc := hW' f hC N (by omega) D hD hpad hm hR H hH t hyp ht j hk u hu huj
  have hu0 : 0 ≤ u := hu.1
  have huT : u ≤ D.tf := hu.2.trans ht
  have huD : u ∈ Icc 0 D.tf := ⟨hu0, huT⟩
  have hS0 : 0 ≤ D.δ₀ j + H.Amax D u j :=
    add_nonneg (rh_delta_nonneg D hN1 j) (rg_Amax_nonneg D H hD.range.1 hH.range hu0 j)
  have hsδ : sc ed0 N ≤ D.δ₀ j := rbs_delta_ge D hN1 j
  have hsc0 : 0 < sc (-c₀) N := rs_sc_pos _ N hN1
  -- the velocity identity and the decomposition of the integrand
  have hW := rbv_W_eq hD hpad hN2 hC j huD
  have hsub : uIcc 0 u ⊆ Icc 0 D.tf := by rw [uIcc_of_le hu0]; exact Icc_subset_Icc_right huT
  have hEg : ContinuousOn (fun s => E f (D.t₀ + s) (D.γ s j).1) (Icc 0 D.tf) :=
    rbv_E_cont hC hD.start hD.range.1 hpad (fun s => (D.γ s j).1) (phys_gamma D hD j)
  have hEb : ContinuousOn (fun s => E f (D.t₀ + s) (D.bar s j).1) (Icc 0 D.tf) :=
    rbv_E_cont hC hD.start hD.range.1 hpad (fun s => (D.bar s j).1) (bar_contOn D hD hpad j).fst
  have iEg : IntervalIntegrable (fun s => E f (D.t₀ + s) (D.γ s j).1) volume 0 u :=
    ContinuousOn.intervalIntegrable (hEg.mono hsub)
  have iEb : IntervalIntegrable (fun s => E f (D.t₀ + s) (D.bar s j).1) volume 0 u :=
    ContinuousOn.intervalIntegrable (hEb.mono hsub)
  have iNear : IntervalIntegrable (fun s => ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r s i j)),
      charge N • coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1)) volume 0 u := by
    convert rbc_vec_int D hD hN2 j (fun s i => i ≠ j ∧ ¬ (sc eb N < D.r s i j))
      (fun i => by simp only [not_lt]; exact rbs_meas_pc D hD hN2 (i ≠ j) i j (sc eb N)) huD
  have iFar : IntervalIntegrable (fun s => charge N • ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ sc eb N < D.r s i j),
      coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1)) volume 0 u := by
    convert rbc_vec_int D hD hN2 j (fun s i => i ≠ j ∧ sc eb N < D.r s i j)
      (fun i => rbs_meas_gt D hD hN2 (i ≠ j) i j (sc eb N)) huD using 1
    funext s
    rw [Finset.smul_sum]
    try congr
  have iG1 := iFar.sub iEg
  have iG2 := iEg.sub iEb
  have iG3 := iNear
  have hsplit : ∫ s in (0 : ℝ)..u, (charge N • ∑ i ∈ Finset.univ.erase j,
      coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1) - E f (D.t₀ + s) (D.bar s j).1) =
      (∫ s in (0 : ℝ)..u, (charge N • ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ sc eb N < D.r s i j),
        coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1) - E f (D.t₀ + s) (D.γ s j).1)) +
      (∫ s in (0 : ℝ)..u, (E f (D.t₀ + s) (D.γ s j).1 - E f (D.t₀ + s) (D.bar s j).1)) +
      ∫ s in (0 : ℝ)..u, ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r s i j)),
        charge N • coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1) := by
    have hfun : (fun s => charge N • ∑ i ∈ Finset.univ.erase j,
        coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1) - E f (D.t₀ + s) (D.bar s j).1) =
        fun s => ((charge N • ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ sc eb N < D.r s i j),
          coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1)) - E f (D.t₀ + s) (D.γ s j).1) +
          (E f (D.t₀ + s) (D.γ s j).1 - E f (D.t₀ + s) (D.bar s j).1) +
          ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r s i j)),
            charge N • coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1) :=
      funext fun s => rbs_split_pt D f j s
    rw [hfun]
    refine (intervalIntegral.integral_add (iG1.add iG2) iG3).trans ?_
    congr 1
    exact intervalIntegral.integral_add iG1 iG2
  have hAm0 : 0 ≤ H.Amax D u j := rg_Amax_nonneg D H hD.range.1 hH.range hu0 j
  have hδ0 : 0 ≤ D.δ₀ j := rh_delta_nonneg D hN1 j
  -- the far part
  have hb1 : ‖∫ s in (0 : ℝ)..u, (charge N • ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ sc eb N < D.r s i j),
      coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1) - E f (D.t₀ + s) (D.γ s j).1)‖ ≤
      1 / 4 * (sc (-c₀) N * (D.δ₀ j + H.Amax D u j)) := by
    have hFt := hF.signed j 0 ⟨le_rfl, hD.range.1⟩ u ⟨hu0, huT⟩
    rw [sub_zero] at hFt
    have hfa := hfar N (by omega) u hu0 (le_trans huT hD.range.2)
    have hq : sc (-(100 * eta)) N * sc ed0 N = sc (ed0 - 100 * eta) N := by
      rw [rw_sc_split (-(100 * eta)) ed0 hN1]; congr 1; ring
    have hp0 : 0 < sc (-(100 * eta)) N := rs_sc_pos _ N hN1
    have h3' := h3 N (by omega)
    have hqS : sc ed0 N ≤ D.δ₀ j + H.Amax D u j := by linarith
    have a1 := mul_le_mul_of_nonneg_left hqS (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hp0.le)
    have a2 := mul_le_mul_of_nonneg_right (by linarith : 12 * sc (-(100 * eta)) N ≤ sc (-c₀) N) hS0
    have hn := (intervalIntegral.norm_integral_le_integral_norm hu0).trans (hFt.trans hfa)
    rw [← hq] at hn
    nlinarith [hn, a1, a2]
  -- the field difference
  have hb2 : ‖∫ s in (0 : ℝ)..u, (E f (D.t₀ + s) (D.γ s j).1 - E f (D.t₀ + s) (D.bar s j).1)‖ ≤
      1 / 4 * (sc (-c₀) N * (D.δ₀ j + H.Amax D u j)) := by
    have hpt2 : ∀ x ∈ Set.uIoc 0 u, ‖E f (D.t₀ + x) (D.γ x j).1 - E f (D.t₀ + x) (D.bar x j).1‖ ≤
        max Cf 0 * (6 * sc eH N * (D.δ₀ j + H.Amax D u j)) := by
      intro x hx
      rw [Set.uIoc_of_le hu0] at hx
      have hx0 : 0 ≤ x := hx.1.le
      have hxu : x ≤ u := hx.2
      have hxD : x ∈ Icc 0 D.tf := ⟨hx0, hxu.trans huT⟩
      have hxH : x ∈ Icc 0 t := ⟨hx0, hxu.trans hu.2⟩
      have hxe : x ≤ H.entry D j := hxu.trans huj
      have hL := sp_E_lip T pad Cf cf f hC (D.t₀ + x) (rg_shift_mem D hD hpad hxD)
        (D.γ x j).1 (D.bar x j).1
      have hsh := rh_shift D hD hpad hN2 H hH hyp ht hxH hxe hk
      have hmono := rh_Amax_mono D hD hN2 H hH hx0 hxu huT j
      have hs6 : 0 ≤ 6 * sc eH N := mul_nonneg (by norm_num) (rs_sc_pos eH N hN1).le
      have h6 : 6 * sc eH N * (D.δ₀ j + H.Amax D x j) ≤ 6 * sc eH N * (D.δ₀ j + H.Amax D u j) :=
        mul_le_mul_of_nonneg_left (by linarith) hs6
      have hCf : Cf ≤ max Cf 0 := le_max_left _ _
      have hnn : 0 ≤ ‖(D.γ x j).1 - (D.bar x j).1‖ := norm_nonneg _
      calc ‖E f (D.t₀ + x) (D.γ x j).1 - E f (D.t₀ + x) (D.bar x j).1‖
          ≤ Cf * ‖(D.γ x j).1 - (D.bar x j).1‖ := hL
        _ ≤ max Cf 0 * ‖(D.γ x j).1 - (D.bar x j).1‖ := mul_le_mul_of_nonneg_right hCf hnn
        _ ≤ max Cf 0 * (6 * sc eH N * (D.δ₀ j + H.Amax D u j)) :=
          mul_le_mul_of_nonneg_left (hsh.trans h6) (le_max_right _ _)
    have hI2 := intervalIntegral.norm_integral_le_of_norm_le_const hpt2
    rw [sub_zero, abs_of_nonneg hu0] at hI2
    have hsq : sc eH N * sc eH N = sc (2 * eH) N := by
      rw [rw_sc_split eH eH hN1]; congr 1; ring
    have hC0 : 0 ≤ max Cf 0 * (6 * sc eH N * (D.δ₀ j + H.Amax D u j)) :=
      mul_nonneg (le_max_right _ _) (mul_nonneg (mul_nonneg (by norm_num) (rs_sc_pos eH N hN1).le) hS0)
    have hu2 : u ≤ 2 * sc eH N := le_trans huT hD.range.2
    have hCu := mul_le_mul_of_nonneg_left hu2 hC0
    have hCeq : max Cf 0 * (6 * sc eH N * (D.δ₀ j + H.Amax D u j)) * (2 * sc eH N) =
        (12 * max Cf 0) * sc (2 * eH) N * (D.δ₀ j + H.Amax D u j) := by
      rw [← hsq]; ring
    have h4' : (12 * max Cf 0) * sc (2 * eH) N * (D.δ₀ j + H.Amax D u j) ≤
        1 / 4 * sc (-c₀) N * (D.δ₀ j + H.Amax D u j) :=
      mul_le_mul_of_nonneg_right (h4 N (by omega)) hS0
    nlinarith [hI2, hCu, hCeq, h4']
  -- the near part: pointwise classes
  have eg1 : ∀ v : ℝ, (∑ i ∈ Finset.univ.filter (fun i => i ∈ D.grp j ∧ i ≠ j ∧ D.r v i j ≤ sc eb N), D.F v i j) =
      ∑ i ∈ (D.grp j).filter (fun i => i ≠ j ∧ D.r v i j ≤ sc eb N), D.F v i j := fun v => by
    congr 1; ext i; simp [and_assoc]
  have eg2 : ∀ v : ℝ, (∑ i ∈ Finset.univ.filter (fun i => i ∈ H.cur D v ∧ i ≠ j ∧ D.r v i j ≤ D.bj j), D.F v i j) =
      ∑ i ∈ (H.cur D v).filter (fun i => i ≠ j ∧ D.r v i j ≤ D.bj j), D.F v i j := fun v => by
    congr 1; ext i; simp [and_assoc]
  have iC1 : IntervalIntegrable (fun v => ∑ i ∈ Finset.univ.filter (fun i => i ∈ D.grp j ∧ i ≠ j ∧ D.r v i j ≤ sc eb N),
      D.F v i j) volume 0 u := by
    convert rbs_int_gen D hD hN2 huD (fun v i => i ∈ D.grp j ∧ i ≠ j ∧ D.r v i j ≤ sc eb N)
      (fun i => rbs_meas_pqc D hD hN2 (i ∈ D.grp j) (i ≠ j) i j (sc eb N)) (fun v i => D.F v i j)
      (fun i => phys_F D hD hN2 i j)
  have iC2 : IntervalIntegrable (fun v => ∑ i ∈ Finset.univ.filter (fun i => i ∈ H.cur D v ∧ i ≠ j ∧ D.r v i j ≤ D.bj j),
      D.F v i j) volume 0 u := by
    convert rbs_int_gen D hD hN2 huD (fun v i => i ∈ H.cur D v ∧ i ≠ j ∧ D.r v i j ≤ D.bj j)
      (fun i => rbs_meas_pred D hD hN2 (Q := fun v => i ∈ H.cur D v) (measurableSet_Icc.inter (mem_cur_meas D H i))
        (i ≠ j) i j (D.bj j)) (fun v i => D.F v i j) (fun i => phys_F D hD hN2 i j)
  have iC3 : IntervalIntegrable (fun v => ∑ i ∈ Finset.univ.filter (fun i => H.Displaced D v i ∧ i ∉ D.grp j ∧ D.r v i j ≤ sc eb N),
      D.F v i j) volume 0 u := by
    convert rbs_int_gen D hD hN2 huD (fun v i => H.Displaced D v i ∧ i ∉ D.grp j ∧ D.r v i j ≤ sc eb N)
      (fun i => rbs_meas_pred D hD hN2 (Q := fun v => H.Displaced D v i) (rbc_disp_meas D hD hN2 H hH.range i)
        (i ∉ D.grp j) i j (sc eb N)) (fun v i => D.F v i j) (fun i => phys_F D hD hN2 i j)
  have iC4 : IntervalIntegrable (fun v => ∑ k ∈ Finset.univ.filter (fun k => k ∉ H.cur D v ∧ k ∉ D.grp j ∧
      ¬ H.Displaced D v k ∧ D.r v j k ≤ sc eb N), D.F v j k) volume 0 u := by
    convert rbs_int_gen D hD hN2 huD (fun v k => k ∉ H.cur D v ∧ k ∉ D.grp j ∧ ¬ H.Displaced D v k ∧ D.r v j k ≤ sc eb N)
      (fun k => rbs_partner_meas D hD hN2 H hH.range j k (sc eb N)) (fun v k => D.F v j k)
      (fun k => phys_F D hD hN2 j k)
  have hI1 : ∫ v in (0 : ℝ)..u, (∑ i ∈ Finset.univ.filter (fun i => i ∈ D.grp j ∧ i ≠ j ∧ D.r v i j ≤ sc eb N),
      D.F v i j) ≤ sc (-(5 * eta)) N * (D.δ₀ j + H.Amax D u j) := by
    simp only [eg1]; exact hWc
  have hI2 : ∫ v in (0 : ℝ)..u, (∑ i ∈ Finset.univ.filter (fun i => i ∈ H.cur D v ∧ i ≠ j ∧ D.r v i j ≤ D.bj j),
      D.F v i j) = H.A D u j := by
    simp only [eg2]; unfold Entries.A; rw [min_eq_left huj]
  have hI3 : ∫ v in (0 : ℝ)..u, (∑ i ∈ Finset.univ.filter (fun i => H.Displaced D v i ∧ i ∉ D.grp j ∧ D.r v i j ≤ sc eb N),
      D.F v i j) = H.Cimp D u j := by
    unfold Entries.Cimp; rw [min_eq_left huj]
  have hI4 : ∫ v in (0 : ℝ)..u, (∑ k ∈ Finset.univ.filter (fun k => k ∉ H.cur D v ∧ k ∉ D.grp j ∧
      ¬ H.Displaced D v k ∧ D.r v j k ≤ sc eb N), D.F v j k) = H.crossI D 0 u j := by
    unfold Entries.crossI Entries.partners; rfl
  have hpt3 : ∀ x ∈ Icc 0 u, ‖∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r x i j)),
      charge N • coreForce D.ζ D.ε ((D.γ x j).1 - (D.γ x i).1)‖ ≤
      (∑ i ∈ Finset.univ.filter (fun i => i ∈ D.grp j ∧ i ≠ j ∧ D.r x i j ≤ sc eb N), D.F x i j) +
      (∑ i ∈ Finset.univ.filter (fun i => i ∈ H.cur D x ∧ i ≠ j ∧ D.r x i j ≤ D.bj j), D.F x i j) +
      (∑ i ∈ Finset.univ.filter (fun i => H.Displaced D x i ∧ i ∉ D.grp j ∧ D.r x i j ≤ sc eb N), D.F x i j) +
      (∑ k ∈ Finset.univ.filter (fun k => k ∉ H.cur D x ∧ k ∉ D.grp j ∧
        ¬ H.Displaced D x k ∧ D.r x j k ≤ sc eb N), D.F x j k) := by
    intro x _
    have hp := rbc_pointwise D H j hN1 hk x
    have e3 : (∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r x i j)),
        charge N • coreForce D.ζ D.ε ((D.γ x j).1 - (D.γ x i).1)) =
        charge N • ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r x i j)),
          coreForce D.ζ D.ε ((D.γ x j).1 - (D.γ x i).1) := Finset.smul_sum.symm
    rw [e3]
    exact (rbc_norm D x j _).trans hp
  have hsumI : ∫ v in (0 : ℝ)..u, ((∑ i ∈ Finset.univ.filter (fun i => i ∈ D.grp j ∧ i ≠ j ∧ D.r v i j ≤ sc eb N),
      D.F v i j) + (∑ i ∈ Finset.univ.filter (fun i => i ∈ H.cur D v ∧ i ≠ j ∧ D.r v i j ≤ D.bj j), D.F v i j) +
      (∑ i ∈ Finset.univ.filter (fun i => H.Displaced D v i ∧ i ∉ D.grp j ∧ D.r v i j ≤ sc eb N), D.F v i j) +
      (∑ k ∈ Finset.univ.filter (fun k => k ∉ H.cur D v ∧ k ∉ D.grp j ∧
        ¬ H.Displaced D v k ∧ D.r v j k ≤ sc eb N), D.F v j k)) =
      (∫ v in (0 : ℝ)..u, (∑ i ∈ Finset.univ.filter (fun i => i ∈ D.grp j ∧ i ≠ j ∧ D.r v i j ≤ sc eb N), D.F v i j)) +
      (∫ v in (0 : ℝ)..u, (∑ i ∈ Finset.univ.filter (fun i => i ∈ H.cur D v ∧ i ≠ j ∧ D.r v i j ≤ D.bj j), D.F v i j)) +
      (∫ v in (0 : ℝ)..u, (∑ i ∈ Finset.univ.filter (fun i => H.Displaced D v i ∧ i ∉ D.grp j ∧ D.r v i j ≤ sc eb N), D.F v i j)) +
      (∫ v in (0 : ℝ)..u, (∑ k ∈ Finset.univ.filter (fun k => k ∉ H.cur D v ∧ k ∉ D.grp j ∧
        ¬ H.Displaced D v k ∧ D.r v j k ≤ sc eb N), D.F v j k)) := by
    refine (intervalIntegral.integral_add (((iC1.add iC2).add iC3)) iC4).trans ?_
    congr 1
    refine (intervalIntegral.integral_add ((iC1.add iC2)) iC3).trans ?_
    congr 1
    exact intervalIntegral.integral_add iC1 iC2
  have hg3 := (intervalIntegral.norm_integral_le_integral_norm hu0).trans
    ((intervalIntegral.integral_mono_on hu0 iNear.norm (((iC1.add iC2).add iC3).add iC4) hpt3).trans_eq hsumI)
  have hC1 : ∫ v in (0 : ℝ)..u, (∑ i ∈ Finset.univ.filter (fun i => i ∈ D.grp j ∧ i ≠ j ∧ D.r v i j ≤ sc eb N),
      D.F v i j) ≤ 1 / 4 * (sc (-c₀) N * (D.δ₀ j + H.Amax D u j)) := by
    have := mul_le_mul_of_nonneg_right (h1 N (by omega)) hS0
    linarith [hI1]
  have hcross : H.crossI D 0 u j ≤ 1 / 4 * (sc (-c₀) N * (D.δ₀ j + H.Amax D u j)) := by
    have := mul_le_mul_of_nonneg_right (h2 N (by omega)) hS0
    linarith [hXc]
  have hWn : ‖(D.γ u j).2 - (D.bar u j).2‖ ≤
      ‖∫ s in (0 : ℝ)..u, (charge N • ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ sc eb N < D.r s i j),
        coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1) - E f (D.t₀ + s) (D.γ s j).1)‖ +
      ‖∫ s in (0 : ℝ)..u, (E f (D.t₀ + s) (D.γ s j).1 - E f (D.t₀ + s) (D.bar s j).1)‖ +
      ‖∫ s in (0 : ℝ)..u, ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ ¬ (sc eb N < D.r s i j)),
        charge N • coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1)‖ := by
    rw [hW, hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hcon1 : ‖(D.γ u j).2 - (D.bar u j).2‖ ≤
      H.A D u j + H.Cimp D u j + sc (-c₀) N * (D.δ₀ j + H.Amax D u j) := by
    linarith [hWn, hb1, hb2, hg3, hC1, hI2, hI3, hI4, hcross]
  refine ⟨hcon1, ?_⟩
  have hA_le := rh_A_le_Amax D H u j
  have hcap := (rh_cap D hD hN2 H hH huD huj hk).2
  have hs12 : sc (-c₀) N ≤ 1 / 2 := by
    have := h5 N (by omega); rw [rbs_sc_zero N] at this; linarith
  have hsS : sc (-c₀) N * (D.δ₀ j + H.Amax D u j) ≤ 1 / 2 * (D.δ₀ j + H.Amax D u j) :=
    mul_le_mul_of_nonneg_right hs12 hS0
  linarith [hcon1, hA_le, hcap, hsS, hδ0]

end ChaosF.Proofs
