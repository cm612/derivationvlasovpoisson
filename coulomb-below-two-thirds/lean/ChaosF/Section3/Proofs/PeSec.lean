module

public import ChaosF.Section3.Proofs.PeCount
public import ChaosF.Section3.Proofs.RbInit
public import ChaosF.Section3.Proofs.RegHyp
public import ChaosF.Section3.Proofs.RegBasicSum
public import ChaosF.Section3.Proofs.HistoryCont
public import ChaosF.Section3.Proofs.RbCross

/-! # Part F, Section 3: the secondary labels which enter by the velocity rule (prefix `pe_`)

* `pe_count_sec`: the secondary labels whose velocity deviates by at least `d_s/2` before their entry are at most
  `C L^m k N^{-δ/2}`.  The bound on `Ysec` (`RegularBounds.secondary`) gives, for each such label, a member of its
  group with `A + C_imp ≥ d_s / (C (m₀+1))`; the groups are disjoint (`rch_count`); the sum of `A` over the secondary
  labels is bounded by `rch_mixed_cls`, and the sum of `C_imp` by `displacedImpulse` (`pe_cimp_sum`).
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- Membership in a group is symmetric. -/
lemma pe_grp_symm (D : Block N) {i j : Fin N} : i ∈ D.grp j ↔ j ∈ D.grp i := by
  constructor
  · intro h; rw [rh_grp_eq D h]; exact grp_self D j
  · intro h; rw [rh_grp_eq D h]; exact grp_self D i

/-- Measurability of the displaced labels with a fixed test on the pair. -/
lemma pe_meas_disp (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (k j : Fin N) (P : Prop) :
    MeasurableSet (Icc 0 D.tf ∩ {u | H.Displaced D u k ∧ P ∧ D.r u k j ≤ sc eb N}) := by
  have e : Icc 0 D.tf ∩ {u | H.Displaced D u k ∧ P ∧ D.r u k j ≤ sc eb N} =
      ((Icc 0 D.tf ∩ {u | k ∈ H.cur D u}ᶜ) ∩ (Icc 0 D.tf ∩ {u | D.δ₀ k ≤ H.Amax D u k}) ∩
        (Icc 0 D.tf ∩ {u | D.r u k j ≤ sc eb N})) ∩ {_u | D.kind k ≠ .secondary ∧ P} := by
    ext u
    simp only [mem_inter_iff, Set.mem_setOf_eq, mem_compl_iff, Entries.Displaced, Set.mem_Icc]
    tauto
  rw [e]
  exact ((((measurableSet_Icc.inter (mem_cur_meas D H k).compl).inter
    (closed_amax D hD hN H hrange k (D.δ₀ k)).measurableSet).inter
    (closed_r D hD hN k j (sc eb N)).measurableSet)).inter (MeasurableSet.const _)

/-- Measurability of the displaced labels with the additional test `j ∉ cur u`. -/
lemma pe_meas_disp' (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (k j : Fin N) (P : Prop) :
    MeasurableSet (Icc 0 D.tf ∩ {u | H.Displaced D u k ∧ j ∉ H.cur D u ∧ P ∧ D.r u k j ≤ sc eb N}) := by
  have e : Icc 0 D.tf ∩ {u | H.Displaced D u k ∧ j ∉ H.cur D u ∧ P ∧ D.r u k j ≤ sc eb N} =
      (Icc 0 D.tf ∩ {u | H.Displaced D u k ∧ P ∧ D.r u k j ≤ sc eb N}) ∩
        (Icc 0 D.tf ∩ {u | j ∉ H.cur D u}) := by
    ext u
    simp only [mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc]
    tauto
  rw [e]
  exact (pe_meas_disp D hD hN H hrange k j P).inter
    (measurableSet_Icc.inter (mem_cur_meas D H j).compl)

/-- The impulse `C_imp` integrand of label `j` (`Entries.Cimp`) is integrable. -/
lemma pe_int_cimp (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (j : Fin N) :
    IntegrableOn (fun u => ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k ∧ k ∉ D.grp j ∧ D.r u k j ≤ sc eb N),
      D.F u k j) (Icc 0 D.tf) := by
  have hF : ∀ k : Fin N, ContinuousOn (fun u => D.F u k j) (Icc 0 D.tf) := fun k => phys_F D hD hN k j
  have hP : ∀ k : Fin N, MeasurableSet (Icc 0 D.tf ∩ {u | H.Displaced D u k ∧ k ∉ D.grp j ∧
      D.r u k j ≤ sc eb N}) := fun k => pe_meas_disp D hD hN H hrange k j (k ∉ D.grp j)
  convert integrableOn_filter_sum (fun u k => D.F u k j)
    (fun u k => H.Displaced D u k ∧ k ∉ D.grp j ∧ D.r u k j ≤ sc eb N) hF hP

/-- The integrand `h_j` of the lemma `pe_cimp_sum`: the displaced labels seen from `j` while `j` is not current. -/
lemma pe_int_hj (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (j : Fin N) :
    IntegrableOn (fun u => ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k ∧ j ∉ H.cur D u ∧
      k ∉ D.grp j ∧ D.r u k j ≤ sc eb N), D.F u k j) (Icc 0 D.tf) := by
  have hF : ∀ k : Fin N, ContinuousOn (fun u => D.F u k j) (Icc 0 D.tf) := fun k => phys_F D hD hN k j
  have hP : ∀ k : Fin N, MeasurableSet (Icc 0 D.tf ∩ {u | H.Displaced D u k ∧ j ∉ H.cur D u ∧
      k ∉ D.grp j ∧ D.r u k j ≤ sc eb N}) := fun k => pe_meas_disp' D hD hN H hrange k j (k ∉ D.grp j)
  convert integrableOn_filter_sum (fun u k => D.F u k j)
    (fun u k => H.Displaced D u k ∧ j ∉ H.cur D u ∧ k ∉ D.grp j ∧ D.r u k j ≤ sc eb N) hF hP

/-- The integrand of `displacedImpulse`, row by row: integrable. -/
lemma pe_int_row (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (k : Fin N) :
    IntegrableOn (fun u => ∑ j ∈ Finset.univ.filter (fun j => H.Displaced D u k ∧ j ∉ H.cur D u ∧
      j ∉ D.grp k ∧ D.r u k j ≤ sc eb N), D.F u k j) (Icc 0 D.tf) := by
  have hF : ∀ j : Fin N, ContinuousOn (fun u => D.F u k j) (Icc 0 D.tf) := fun j => phys_F D hD hN k j
  have hP : ∀ j : Fin N, MeasurableSet (Icc 0 D.tf ∩ {u | H.Displaced D u k ∧ j ∉ H.cur D u ∧
      j ∉ D.grp k ∧ D.r u k j ≤ sc eb N}) := fun j => pe_meas_disp' D hD hN H hrange k j (j ∉ D.grp k)
  convert integrableOn_filter_sum (fun u j => D.F u k j)
    (fun u j => H.Displaced D u k ∧ j ∉ H.cur D u ∧ j ∉ D.grp k ∧ D.r u k j ≤ sc eb N) hF hP

/-- The `C_imp` integrand is nonnegative. -/
lemma pe_F_nonneg_sum (D : Block N) (u : ℝ) (P : Fin N → Prop) [DecidablePred P] (j : Fin N) :
    0 ≤ ∑ k ∈ Finset.univ.filter P, D.F u k j :=
  Finset.sum_nonneg fun k _ => rg_F_nonneg D u k j

/-- `Cimp` is nonnegative. -/
lemma pe_Cimp_nonneg (D : Block N) (hD : D.Physical T pad f) (H : Entries N) (hH : H.IsHistory D)
    {v : ℝ} (hv : 0 ≤ v) (j : Fin N) : 0 ≤ H.Cimp D v j := by
  unfold Entries.Cimp
  exact intervalIntegral.integral_nonneg (le_min hv (entry_nonneg D hD.range.1 H hH.range j))
    fun u _ => pe_F_nonneg_sum D u _ j

/-- `Cimp` is nondecreasing in the time. -/
lemma pe_Cimp_mono (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N) (hH : H.IsHistory D)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ D.tf) (j : Fin N) : H.Cimp D u j ≤ H.Cimp D v j := by
  unfold Entries.Cimp
  have h0 : 0 ≤ min u (H.entry D j) := le_min hu (entry_nonneg D hD.range.1 H hH.range j)
  have hd : 0 ≤ min v (H.entry D j) := h0.trans (min_le_min huv le_rfl)
  apply intervalIntegral.integral_mono_interval le_rfl h0 (min_le_min huv le_rfl)
  · exact Filter.Eventually.of_forall fun x => pe_F_nonneg_sum D x _ j
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hd]
    exact (pe_int_cimp D hD hN H hH.range j).mono_set (Icc_subset_Icc le_rfl ((min_le_left _ _).trans hv))

/-- `Ysec` vanishes at time zero. -/
lemma pe_Ysec_zero (D : Block N) (hD : D.Physical T pad f) (H : Entries N) (hH : H.IsHistory D) (j : Fin N) :
    H.Ysec D 0 j = 0 := by
  unfold Entries.Ysec
  apply Finset.sum_eq_zero
  intro i _
  have he := entry_nonneg D hD.range.1 H hH.range i
  have hm : min (0 : ℝ) (H.entry D i) = 0 := min_eq_left he
  unfold Entries.A Entries.Cimp
  simp [hm]

/-- `1 ≤ L` for `2 ≤ N`. -/
lemma pe_one_le_L {N : ℕ} (hN : 2 ≤ N) : 1 ≤ logScale N := by
  rw [fo_logScale, Real.le_log_iff_exp_le (by positivity)]
  have h2 : (4 : ℝ) ≤ 2 * (N : ℝ) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have := Real.exp_one_lt_d9
  linarith

/-- A group with a large total has a member with a large value. -/
lemma pe_exists_ge (s : Finset (Fin N)) (hs : s.Nonempty) (m₀ : ℕ) (hcard : s.card ≤ m₀)
    (x : Fin N → ℝ) (X : ℝ) (hX : 0 ≤ X) (hsum : X ≤ ∑ i ∈ s, x i) :
    ∃ i ∈ s, X / ((m₀ : ℝ) + 1) ≤ x i := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have h1 : ∑ i ∈ s, x i < ∑ i ∈ s, X / ((m₀ : ℝ) + 1) := Finset.sum_lt_sum_of_nonempty hs hcon
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have hc : (s.card : ℝ) ≤ (m₀ : ℝ) + 1 := by
    have : (s.card : ℝ) ≤ m₀ := by exact_mod_cast hcard
    linarith
  have hpos : (0 : ℝ) < (m₀ : ℝ) + 1 := by positivity
  have h2 : (s.card : ℝ) * (X / ((m₀ : ℝ) + 1)) ≤ X := by
    calc (s.card : ℝ) * (X / ((m₀ : ℝ) + 1)) ≤ ((m₀ : ℝ) + 1) * (X / ((m₀ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = X := by field_simp
  linarith

/-- The integrand of `displacedImpulse`, written row by row: integrable on `[0, tf]`. -/
lemma pe_disp_int (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) :
    IntegrableOn (fun u => ∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i),
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N), D.F u i j)
      (Icc 0 D.tf) := by
  have hfun : (fun u => ∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i),
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N), D.F u i j) =
      fun u => ∑ k : Fin N, ∑ j ∈ Finset.univ.filter (fun j => H.Displaced D u k ∧ j ∉ H.cur D u ∧
        j ∉ D.grp k ∧ D.r u k j ≤ sc eb N), D.F u k j := by
    funext u
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : H.Displaced D u k
    · simp [hk]
    · simp [hk]
  rw [hfun]
  exact integrable_finsetSum _ fun k _ => pe_int_row D hD hN H hrange k

/-- The pointwise comparison: the `h_j` of the secondary labels are dominated by the integrand of `displacedImpulse`. -/
lemma pe_pointwise (D : Block N) (H : Entries N) (u : ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .secondary),
      ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k ∧ j ∉ H.cur D u ∧ k ∉ D.grp j ∧ D.r u k j ≤ sc eb N),
        D.F u k j ≤
    ∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i),
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N), D.F u i j := by
  have stepA : ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .secondary),
      ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k ∧ j ∉ H.cur D u ∧ k ∉ D.grp j ∧ D.r u k j ≤ sc eb N),
        D.F u k j = ∑ j : Fin N, ∑ k : Fin N, (if (D.kind j = .secondary ∧ H.Displaced D u k ∧ j ∉ H.cur D u ∧
          k ∉ D.grp j ∧ D.r u k j ≤ sc eb N) then D.F u k j else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hs : D.kind j = .secondary
    · simp only [hs, true_and, if_true, Finset.sum_filter]
    · simp [hs]
  have stepB : ∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i),
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N), D.F u i j =
      ∑ i : Fin N, ∑ j : Fin N, (if (H.Displaced D u i ∧ (j ∉ H.cur D u ∧ j ∉ D.grp i ∧
          D.r u i j ≤ sc eb N)) then D.F u i j else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hk : H.Displaced D u i
    · simp only [hk, true_and, if_true, Finset.sum_filter]
    · simp [hk]
  rw [stepA, stepB, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k _
  apply Finset.sum_le_sum
  intro j _
  by_cases h1 : (D.kind j = .secondary ∧ H.Displaced D u k ∧ j ∉ H.cur D u ∧ k ∉ D.grp j ∧
      D.r u k j ≤ sc eb N)
  · have h2 : H.Displaced D u k ∧ (j ∉ H.cur D u ∧ j ∉ D.grp k ∧ D.r u k j ≤ sc eb N) :=
      ⟨h1.2.1, h1.2.2.1, fun h => h1.2.2.2.1 ((pe_grp_symm D).1 h), h1.2.2.2.2⟩
    rw [if_pos h1, if_pos h2]
  · rw [if_neg h1]
    split_ifs <;> first | exact rg_F_nonneg D u k j | exact le_rfl

/-- One `C_imp` integral is at most the integral of the row-sum `h_j` over `[0, t]`. -/
lemma pe_cimp_le_hj (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N) (hH : H.IsHistory D)
    {t : ℝ} (ht : 0 ≤ t) (htf : t ≤ D.tf) (j : Fin N) :
    H.Cimp D t j ≤ ∫ u in (0 : ℝ)..t, ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k ∧ j ∉ H.cur D u ∧
      k ∉ D.grp j ∧ D.r u k j ≤ sc eb N), D.F u k j := by
  have hm0 : 0 ≤ min t (H.entry D j) := le_min ht (entry_nonneg D hD.range.1 H hH.range j)
  have hmt : min t (H.entry D j) ≤ t := min_le_left _ _
  have hint : IntervalIntegrable (fun u => ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k ∧ j ∉ H.cur D u ∧
      k ∉ D.grp j ∧ D.r u k j ≤ sc eb N), D.F u k j) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2
      ((pe_int_hj D hD hN H hH.range j).mono_set (Icc_subset_Icc le_rfl htf))
  unfold Entries.Cimp
  calc (∫ u in (0 : ℝ)..min t (H.entry D j), ∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i ∧
          i ∉ D.grp j ∧ D.r u i j ≤ sc eb N), D.F u i j)
      = ∫ u in (0 : ℝ)..min t (H.entry D j), ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k ∧
          j ∉ H.cur D u ∧ k ∉ D.grp j ∧ D.r u k j ≤ sc eb N), D.F u k j := by
        apply intervalIntegral.integral_congr_ae
        have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ H.entry D j := by
          rw [ae_iff]; simp
        filter_upwards [hae] with x hxne hx
        rw [Set.uIoc_of_le hm0] at hx
        have hxe : x < H.entry D j := lt_of_le_of_ne (hx.2.trans (min_le_right _ _)) hxne
        have hxt : x ≤ D.tf := (hx.2.trans hmt).trans htf
        have hjO : j ∉ D.O := by
          intro hO
          have h0 : H.entry D j = 0 := by unfold Entries.entry; rw [if_pos hO]
          have := hx.1
          linarith
        have hcur : j ∉ H.cur D x := (rg_notmem_cur_iff D H j hxt).2 ⟨hjO, hxe⟩
        rw [Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        simp [hcur]
    _ ≤ ∫ u in (0 : ℝ)..t, ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k ∧ j ∉ H.cur D u ∧
          k ∉ D.grp j ∧ D.r u k j ≤ sc eb N), D.F u k j :=
        intervalIntegral.integral_mono_interval le_rfl hm0 hmt
          (Filter.Eventually.of_forall fun u => pe_F_nonneg_sum D u _ j) hint

/-- **The displaced impulse of the secondary labels** (`pe_cimp_sum`): their `C_imp` total is at most `displacedImpulse`. -/
lemma pe_cimp_sum (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N) (hH : H.IsHistory D)
    {t : ℝ} (ht : 0 ≤ t) (htf : t ≤ D.tf) :
    ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .secondary), H.Cimp D t j ≤ H.displacedImpulse D t := by
  set S := Finset.univ.filter (fun j => D.kind j = .secondary) with hS
  have hhint : ∀ j ∈ S, IntervalIntegrable (fun u => ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k ∧
      j ∉ H.cur D u ∧ k ∉ D.grp j ∧ D.r u k j ≤ sc eb N), D.F u k j) volume 0 t := fun j _ =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2
      ((pe_int_hj D hD hN H hH.range j).mono_set (Icc_subset_Icc le_rfl htf))
  have hsum : IntervalIntegrable (fun u => ∑ j ∈ S, ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k ∧
      j ∉ H.cur D u ∧ k ∉ D.grp j ∧ D.r u k j ≤ sc eb N), D.F u k j) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2 (integrable_finsetSum _ fun j _ =>
      (pe_int_hj D hD hN H hH.range j).mono_set (Icc_subset_Icc le_rfl htf))
  have hG : IntervalIntegrable (fun u => ∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i),
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N), D.F u i j)
      volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2
      ((pe_disp_int D hD hN H hH.range).mono_set (Icc_subset_Icc le_rfl htf))
  unfold Entries.displacedImpulse
  calc ∑ j ∈ S, H.Cimp D t j
      ≤ ∑ j ∈ S, ∫ u in (0 : ℝ)..t, ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k ∧
          j ∉ H.cur D u ∧ k ∉ D.grp j ∧ D.r u k j ≤ sc eb N), D.F u k j :=
        Finset.sum_le_sum fun j _ => pe_cimp_le_hj D hD hN H hH ht htf j
    _ = ∫ u in (0 : ℝ)..t, ∑ j ∈ S, ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k ∧
          j ∉ H.cur D u ∧ k ∉ D.grp j ∧ D.r u k j ≤ sc eb N), D.F u k j :=
        (intervalIntegral.integral_finsetSum hhint).symm
    _ ≤ ∫ u in (0 : ℝ)..t, ∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i),
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N), D.F u i j :=
        intervalIntegral.integral_mono_on ht hsum hG (fun u _ => pe_pointwise D H u)

/-- The final arithmetic of `pe_count_sec`. -/
lemma pe_final_alg (s a e P Lm Lx k Cm Cr M0 Sc Sw : ℝ) (hs : 0 < s) (hCm : 0 < Cm) (hCr : 0 < Cr)
    (hM0 : 0 ≤ M0) (hk : 0 ≤ k) (hP : 0 ≤ P) (hLm : 0 ≤ Lm) (hLmx : Lm ≤ Lx) (hL1 : 1 ≤ Lx)
    (ha : a ≤ s * P) (he : e ≤ s * P) (hsw : Sw ≤ Cm * Lm * k * a + Cr * (k * e))
    (hcount : Sc * (s / Cr / (M0 + 1)) ≤ M0 * Sw) :
    Sc ≤ (M0 + 1) * (M0 + 1) * Cr * (Cm + Cr) * Lx * k * P := by
  have t1 : Cm * Lm * k * a ≤ Cm * Lx * k * (s * P) := by
    have h1 : Cm * Lm ≤ Cm * Lx := mul_le_mul_of_nonneg_left hLmx hCm.le
    have h2 : Cm * Lm * k ≤ Cm * Lx * k := mul_le_mul_of_nonneg_right h1 hk
    have h4 : 0 ≤ Cm * Lm * k := mul_nonneg (mul_nonneg hCm.le hLm) hk
    calc Cm * Lm * k * a ≤ Cm * Lm * k * (s * P) := mul_le_mul_of_nonneg_left ha h4
      _ ≤ Cm * Lx * k * (s * P) := mul_le_mul_of_nonneg_right h2 (mul_nonneg hs.le hP)
  have t2 : Cr * (k * e) ≤ s * (Cr * Lx * k * P) := by
    have hx : 0 ≤ Cr * k * P := mul_nonneg (mul_nonneg hCr.le hk) hP
    calc Cr * (k * e) ≤ Cr * (k * (s * P)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hk) hCr.le
      _ = s * (Cr * k * P) := by ring
      _ ≤ s * (Cr * Lx * k * P) := by
        apply mul_le_mul_of_nonneg_left _ hs.le
        calc Cr * k * P = Cr * k * P * 1 := by ring
          _ ≤ Cr * k * P * Lx := mul_le_mul_of_nonneg_left hL1 hx
          _ = Cr * Lx * k * P := by ring
  have hSw : Sw ≤ s * ((Cm + Cr) * Lx * k * P) := by
    have e1 : s * ((Cm + Cr) * Lx * k * P) = s * (Cm * Lx * k * P) + s * (Cr * Lx * k * P) := by ring
    have e2 : Cm * Lx * k * (s * P) = s * (Cm * Lx * k * P) := by ring
    linarith
  have hM0' : (0 : ℝ) ≤ M0 + 1 := by linarith
  have e3 : Sc * s = (Cr * (M0 + 1)) * (Sc * (s / Cr / (M0 + 1))) := by
    field_simp
  have hB : 0 ≤ (Cm + Cr) * Lx * k * P := mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hk) hP
  have key : Sc * s ≤ ((M0 + 1) * (M0 + 1) * Cr * (Cm + Cr) * Lx * k * P) * s := by
    rw [e3]
    calc (Cr * (M0 + 1)) * (Sc * (s / Cr / (M0 + 1))) ≤ (Cr * (M0 + 1)) * (M0 * Sw) :=
          mul_le_mul_of_nonneg_left hcount (mul_nonneg hCr.le hM0')
      _ ≤ (Cr * (M0 + 1)) * (M0 * (s * ((Cm + Cr) * Lx * k * P))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSw hM0) (mul_nonneg hCr.le hM0')
      _ = (s * ((Cm + Cr) * Lx * k * P) * Cr * (M0 + 1)) * M0 := by ring
      _ ≤ (s * ((Cm + Cr) * Lx * k * P) * Cr * (M0 + 1)) * (M0 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg (mul_nonneg hs.le hB) hCr.le) hM0')
      _ = ((M0 + 1) * (M0 + 1) * Cr * (Cm + Cr) * Lx * k * P) * s := by ring
  exact le_of_mul_le_mul_right key hs

/-- **The secondary labels with a large velocity deviation** (`pe_count_sec`): before their entry, their number is at most
`C L^m k N^{-δ/2}`. -/
theorem pe_count_sec (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ)
    (hM : rch_MixedStmt ζ hζ T pad Cf cf m₀ m₁) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        ((Finset.univ.filter (fun j => D.kind j = .secondary ∧ ∃ u ∈ Icc 0 t, u ≤ H.entry D j ∧
            sc eds N / 2 ≤ ‖(D.γ u j).2 - (D.bar u j).2‖)).card : ℝ) ≤
          C * logScale N ^ m * D.k * sc (-(rch_delta / 2)) N := by
  obtain ⟨Cm, hCm, mm, Nm, hMC⟩ := rch_mixed_cls ζ hζ T pad Cf cf m₀ m₁ hM K CR hK hCR
  obtain ⟨Cr, cr, hCr, hcr, mr, Nr, hRB⟩ := hK m₀ m₁ CR (by linarith)
  have h1 : (0 : ℝ) < (m₀ : ℝ) + 1 := by positivity
  refine ⟨((m₀ : ℝ) + 1) * ((m₀ : ℝ) + 1) * Cr * (Cm + Cr),
    mul_pos (mul_pos (mul_pos h1 h1) hCr) (add_pos hCm hCr), max mm mr, max Nm Nr,
    fun f N hN hN2 D hζD hR H hH n t hP => ?_⟩
  have hNm : Nm ≤ N := le_trans (le_max_left _ _) hN
  have hNr : Nr ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨-, hsec⟩ := hMC f N hNm hN2 D hζD hR H hH n t hP
  have hRBD := hRB f hR.data N hNr hN2 D hR.physical hR.m₀_eq hR.k_low hR.k_up hR.ref hR.force H hH
  have hD := hR.physical
  have hN1 : 1 ≤ N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hds : 0 < sc eds N := rch_sc_pos N hN2 _
  have hLm1 : 1 ≤ logScale N := pe_one_le_L hN2
  have ht0 : 0 ≤ t := hP.1.2.1
  have htf : t ≤ D.tf := hP.1.2.2.1
  have hkpos : 0 ≤ D.k := le_trans (by unfold likelihoodScale; exact Real.rpow_nonneg (Nat.cast_nonneg _) _)
    hR.k_low
  have hA : sc (ed0 + 2 * cStar * eP) N ≤ sc eds N * sc (-(rch_delta / 2)) N := by
    rw [rch_sc_mul N hN2]
    apply rch_sc_mono N hN1
    unfold ed0 eds eP eta cStar rch_delta
    norm_num
  have hE : sc eH N ≤ sc eds N * sc (-(rch_delta / 2)) N := by
    rw [rch_sc_mul N hN2]
    apply rch_sc_mono N hN1
    unfold eH eds eta rch_delta
    norm_num
  -- the groups of the labels in question
  set S := Finset.univ.filter (fun j => D.kind j = .secondary ∧ ∃ u ∈ Icc 0 t, u ≤ H.entry D j ∧
      sc eds N / 2 ≤ ‖(D.γ u j).2 - (D.bar u j).2‖) with hSdef
  have hgood : ∀ j ∈ S, sc eds N ≤ Cr * H.Ysec D t j ∧ j ∉ D.O := by
    intro j hj
    obtain ⟨hk, u, hu, hue, hdev⟩ := (Finset.mem_filter.1 hj).2
    have hsec' := hRBD.secondary u ⟨hu.1, hu.2.trans htf⟩ j hue hk hdev
    have hmono : H.Ysec D u j ≤ H.Ysec D t j := Finset.sum_le_sum fun i _ =>
      add_le_add (rh_A_mono D hD hN2 H hH hu.1 hu.2 htf i) (pe_Cimp_mono D hD hN2 H hH hu.1 hu.2 htf i)
    refine ⟨le_trans hsec' (mul_le_mul_of_nonneg_left hmono hCr.le), ?_⟩
    intro hjO
    have h0 : H.entry D j = 0 := by unfold Entries.entry; rw [if_pos hjO]
    have hu0 : u = 0 := le_antisymm (by rw [← h0]; exact hue) hu.1
    rw [hu0, pe_Ysec_zero D hD H hH j, mul_zero] at hsec'
    linarith
  have hkind : ∀ j ∈ S, D.kind j = .secondary := fun j hj => (Finset.mem_filter.1 hj).2.1
  have hYw : ∀ j ∈ S, H.Ysec D t j = ∑ i ∈ D.grp j,
      (if D.kind i = .secondary then H.A D t i + H.Cimp D t i else 0) := by
    intro j hj
    unfold Entries.Ysec
    apply Finset.sum_congr rfl
    intro i hi
    have hki : D.kind i = .secondary := (rh_grp D hD H hi).1.trans (hkind j hj)
    rw [if_pos hki]
  have hw0 : ∀ i, 0 ≤ (if D.kind i = .secondary then H.A D t i + H.Cimp D t i else 0) := by
    intro i
    split_ifs
    · exact add_nonneg (rh_A_nonneg D hD H hH ht0 i) (pe_Cimp_nonneg D hD H hH ht0 i)
    · exact le_rfl
  have hdisj : ((S.image D.grp : Finset (Finset (Fin N))) : Set (Finset (Fin N))).PairwiseDisjoint id := by
    intro g1 hg1 g2 hg2 hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg1)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg2)
    simp only [Function.onFun, id]
    refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
    exact hne ((rh_grp_eq D hx1).symm.trans (rh_grp_eq D hx2))
  have hcard : ∀ g ∈ S.image D.grp, g.card ≤ m₀ := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
    exact hR.ref.size a (hgood a ha).2
  have hSc : ∀ j ∈ S, ∃ g ∈ S.image D.grp, j ∈ g := fun j hj =>
    ⟨D.grp j, Finset.mem_image_of_mem _ hj, grp_self D j⟩
  have hX : (0 : ℝ) ≤ sc eds N / Cr := div_nonneg hds.le hCr.le
  have hw : ∀ g ∈ S.image D.grp, ∃ j ∈ g,
      sc eds N / Cr / ((m₀ : ℝ) + 1) ≤
        (if D.kind j = .secondary then H.A D t j + H.Cimp D t j else 0) := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
    have hsumA : sc eds N / Cr ≤ ∑ i ∈ D.grp a,
        (if D.kind i = .secondary then H.A D t i + H.Cimp D t i else 0) := by
      rw [← hYw a ha, div_le_iff₀ hCr, mul_comm]
      exact (hgood a ha).1
    obtain ⟨i, hi, hiw⟩ := pe_exists_ge (D.grp a) ⟨a, grp_self D a⟩ m₀
      (hcard _ (Finset.mem_image_of_mem _ ha)) _ _ hX hsumA
    exact ⟨i, hi, hiw⟩
  have hcount := rch_count (S.image D.grp) m₀ hdisj hcard S hSc
    (fun i => if D.kind i = .secondary then H.A D t i + H.Cimp D t i else 0) hw0
    (sc eds N / Cr / ((m₀ : ℝ) + 1)) (div_nonneg hX (by positivity)) hw
  have hsumw : ∑ i, (if D.kind i = .secondary then H.A D t i + H.Cimp D t i else 0) ≤
      Cm * logScale N ^ mm * D.k * sc (ed0 + 2 * cStar * eP) N + Cr * (D.k * sc eH N) := by
    have e1 : ∑ i, (if D.kind i = .secondary then H.A D t i + H.Cimp D t i else 0) =
        ∑ i ∈ Finset.univ.filter (fun j => D.kind j = .secondary), (H.A D t i + H.Cimp D t i) := by
      rw [Finset.sum_filter]
    rw [e1, Finset.sum_add_distrib]
    have hC' := pe_cimp_sum D hD hN2 H hH ht0 htf
    have hdisp := hRBD.displaced t ⟨ht0, htf⟩
    have hY := hP.2.2
    have hCY : Cr * H.Y D t ≤ Cr * (D.k * sc eH N) := mul_le_mul_of_nonneg_left hY hCr.le
    linarith
  have hLm : logScale N ^ mm ≤ logScale N ^ (max mm mr) := pow_le_pow_right₀ hLm1 (le_max_left _ _)
  have hL1 : 1 ≤ logScale N ^ (max mm mr) := one_le_pow₀ hLm1
  have hPpos : 0 ≤ sc (-(rch_delta / 2)) N := Real.rpow_nonneg hNR.le _
  have hfin := pe_final_alg (sc eds N) (sc (ed0 + 2 * cStar * eP) N) (sc eH N) (sc (-(rch_delta / 2)) N)
    (logScale N ^ mm) (logScale N ^ (max mm mr)) D.k Cm Cr (m₀ : ℝ) (S.card : ℝ)
    (∑ i, (if D.kind i = .secondary then H.A D t i + H.Cimp D t i else 0)) hds hCm hCr
    (Nat.cast_nonneg _) hkpos hPpos (pow_nonneg (by linarith) _) hLm hL1 hA hE hsumw hcount
  exact hfin

end ChaosF.Proofs
