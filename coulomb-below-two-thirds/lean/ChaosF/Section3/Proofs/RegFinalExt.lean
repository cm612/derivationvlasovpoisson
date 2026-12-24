module

public import ChaosF.Section3.Proofs.RegFinalDisp

/-! # Part F, Section 3: the exterior clause of `RegularBounds` (FILE RegFinalExt, prefix `rfe_`, `rf_ext`)

The exterior impulse `E_𝓑(t) + E_𝓤(n,t)` is split pair by pair. A pair with a current first label is in the mixed
impulse `Y` (distance at most `b_j`) or at distance `> b` (`ForceTests.absolute`). A pair with a label not yet current
is far, or displaced (`displacedImpulse`), or a regular partner of the label (`crossI`, up to the entry of the label). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- The sum of the pair forces over the pairs satisfying `R`, as a function of the time. -/
noncomputable def rfeI (D : Block N) (R : ℝ → Fin N → Fin N → Prop) [∀ v i j, Decidable (R v i j)] (u : ℝ) : ℝ :=
  ∑ i, ∑ j, if R u i j then D.F u i j else 0

lemma rfeI_nonneg (D : Block N) (R : ℝ → Fin N → Fin N → Prop) [∀ v i j, Decidable (R v i j)] (u : ℝ) :
    0 ≤ rfeI D R u := by
  unfold rfeI
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact rg_F_nonneg D u i j
  · exact le_rfl

/-- The bound `b = sc eb N` lies below the distance `b_j` of every label. -/
lemma rfe_eb_le_bj (D : Block N) (hN1 : 1 ≤ N) (j : Fin N) : sc eb N ≤ D.bj j := by
  by_cases hs : D.kind j = Cls.secondary
  · unfold Block.bj
    rw [hs]
    simp only [ebCls]
    apply rg_sc_le _ N hN1
    norm_num [eb, ebs, eta]
  · exact rbc_eb_le_bj D hN1 j hs

/-! ## Measurability of the pair conditions -/

lemma rfe_and_meas {A B : ℝ → Prop} (s : Set ℝ) (hA : MeasurableSet (s ∩ {v | A v}))
    (hB : MeasurableSet (s ∩ {v | B v})) : MeasurableSet (s ∩ {v | A v ∧ B v}) := by
  have e : s ∩ {v | A v ∧ B v} = (s ∩ {v | A v}) ∩ (s ∩ {v | B v}) := by
    ext v; simp only [mem_inter_iff, mem_setOf_eq]; tauto
  rw [e]; exact hA.inter hB

lemma rfe_const_meas (D : Block N) (p : Prop) : MeasurableSet (Icc 0 D.tf ∩ {_v : ℝ | p}) :=
  measurableSet_Icc.inter (MeasurableSet.const p)

lemma rfe_le_meas (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (c : ℝ) (i j : Fin N) :
    MeasurableSet (Icc 0 D.tf ∩ {v | D.r v i j ≤ c}) :=
  (closed_r D hD hN i j c).measurableSet

lemma rfe_gt_meas (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (c : ℝ) (i j : Fin N) :
    MeasurableSet (Icc 0 D.tf ∩ {v | c < D.r v i j}) := by
  have e : Icc 0 D.tf ∩ {v | c < D.r v i j} = Icc 0 D.tf \ (Icc 0 D.tf ∩ {v | D.r v i j ≤ c}) := by
    ext v
    simp only [mem_inter_iff, mem_setOf_eq, mem_diff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => absurd h.2 (not_le.2 h2)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, not_le.1 fun h => h2 ⟨h1, h⟩⟩
  rw [e]
  exact measurableSet_Icc.diff (rfe_le_meas D hD hN c i j)

lemma rfe_le_entry_meas (D : Block N) (H : Entries N) (i : Fin N) :
    MeasurableSet (Icc 0 D.tf ∩ {v | v ≤ H.entry D i}) :=
  measurableSet_Icc.inter measurableSet_Iic

lemma rfe_cur_meas (D : Block N) (H : Entries N) (i : Fin N) :
    MeasurableSet (Icc 0 D.tf ∩ {v | i ∈ H.cur D v}) :=
  measurableSet_Icc.inter (mem_cur_meas D H i)

lemma rfe_ncur_meas (D : Block N) (H : Entries N) (i : Fin N) :
    MeasurableSet (Icc 0 D.tf ∩ {v | i ∉ H.cur D v}) :=
  measurableSet_Icc.inter (mem_cur_meas D H i).compl

lemma rfe_partner_meas (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (i j : Fin N) :
    MeasurableSet (Icc 0 D.tf ∩ {v | j ∈ H.partners D v i}) := by
  have e : {v | j ∈ H.partners D v i} =
      {v | j ∉ H.cur D v ∧ j ∉ D.grp i ∧ ¬ H.Displaced D v j ∧ D.r v i j ≤ sc eb N} := by
    ext v; simp only [mem_setOf_eq, Entries.partners, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [e]
  exact rbs_partner_meas D hD hN H hrange i j (sc eb N)

/-! ## Integrability -/

lemma rfe_row_int (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) {u : ℝ} (hu : u ∈ Icc 0 D.tf)
    (i : Fin N) (R : ℝ → Fin N → Prop) [∀ v j, Decidable (R v j)] (hR : ∀ j, MeasurableSet (Icc 0 D.tf ∩ {v | R v j})) :
    IntervalIntegrable (fun v => ∑ j, if R v j then D.F v i j else 0) volume 0 u := by
  have hsub : Icc 0 u ⊆ Icc 0 D.tf := Icc_subset_Icc_right hu.2
  have hterm : ∀ j, IntegrableOn (fun v => if R v j then D.F v i j else 0) (Icc 0 u) := by
    intro j
    have hFi : IntegrableOn (fun v => D.F v i j) (Icc 0 D.tf) :=
      (phys_F D hD hN i j).integrableOn_Icc
    have hI := (hFi.indicator (hR j)).mono_set hsub
    refine hI.congr_fun ?_ measurableSet_Icc
    intro v hv
    have hvT : v ∈ Icc 0 D.tf := hsub hv
    by_cases h : R v j
    · simp [indicator_apply, h, hvT]
    · simp [indicator_apply, h]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hu.1]
  exact integrable_finsetSum _ fun j _ => hterm j

lemma rfeI_int (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) {u : ℝ} (hu : u ∈ Icc 0 D.tf)
    (R : ℝ → Fin N → Fin N → Prop) [∀ v i j, Decidable (R v i j)]
    (hR : ∀ i j, MeasurableSet (Icc 0 D.tf ∩ {v | R v i j})) :
    IntervalIntegrable (rfeI D R) volume 0 u := by
  have key : ∀ i, IntegrableOn (fun v => ∑ j, if R v i j then D.F v i j else 0) (Icc 0 u) := fun i =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).1
      (rfe_row_int D hD hN hu i (fun v j => R v i j) (fun j => hR i j))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hu.1]
  unfold rfeI
  exact integrable_finsetSum _ fun i _ => key i

/-! ## Algebra of the sums -/

lemma rfe_filter_mem (s : Finset (Fin N)) (g : Fin N → ℝ) :
    ∑ i ∈ s, g i = ∑ i ∈ Finset.univ.filter (fun i => i ∈ s), g i := by
  congr 1; ext i; simp

lemma rfe_conv (D : Block N) (P : ℝ → Fin N → Prop) [∀ v i, Decidable (P v i)]
    (Q : ℝ → Fin N → Fin N → Prop) [∀ v i j, Decidable (Q v i j)] (u : ℝ) :
    ∑ i ∈ Finset.univ.filter (P u), ∑ j ∈ Finset.univ.filter (Q u i), D.F u i j =
      rfeI D (fun v i j => P v i ∧ Q v i j) u := by
  unfold rfeI
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : P u i
  · simp [h, Finset.sum_filter]
  · simp [h]

lemma rfe_sum_ite (s : Finset (Fin N)) (c : ℝ) :
    ∑ i : Fin N, (if i ∈ s then c else 0) = (s.card : ℝ) * c := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

lemma rfe_row_ind (D : Block N) (H : Entries N) {n : ℕ} (u : ℝ) {i : Fin N} (hi : i ∈ H.before D n) :
    ∑ j, (if i ∈ H.before D n ∧ (u ≤ H.entry D i ∧ j ∈ H.partners D u i) then D.F u i j else 0) =
      if u ≤ H.entry D i then ∑ j ∈ H.partners D u i, D.F u i j else 0 := by
  by_cases hu : u ≤ H.entry D i
  · rw [if_pos hu]
    simp only [hi, hu, true_and, and_true]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  · rw [if_neg hu]
    simp [hu]

lemma rfe_abs_eq (D : Block N) (hN1 : 1 ≤ N) (u : ℝ) (i : Fin N) :
    ∑ j, (if sc eb N < D.r u i j then D.F u i j else 0) =
      ∑ x ∈ Finset.univ.filter (fun x => x ≠ i ∧ sc eb N < D.r u x i), D.F u x i := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = i
  · subst hx
    simp [Block.r, not_lt.2 (rs_sc_pos eb N hN1).le]
  · rw [rfd_r_symm D u x i, rfd_F_symm D u x i]
    simp [hx]

/-! ## Pair-level splitting -/

lemma rfe_ite2 {A P1 P2 : Prop} [Decidable A] [Decidable P1] [Decidable P2] {x : ℝ} (hx : 0 ≤ x)
    (h : A → P1 ∨ P2) : (if A then x else 0) ≤ (if P1 then x else 0) + (if P2 then x else 0) := by
  by_cases hA : A
  · rcases h hA with h1 | h1
    · rw [if_pos hA, if_pos h1]; split_ifs <;> linarith
    · rw [if_pos hA, if_pos h1]; split_ifs <;> linarith
  · rw [if_neg hA]; split_ifs <;> linarith

lemma rfe_ite5 {A P1 P2 P3 P4 P5 : Prop} [Decidable A] [Decidable P1] [Decidable P2] [Decidable P3]
    [Decidable P4] [Decidable P5] {x : ℝ} (hx : 0 ≤ x) (h : A → P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5) :
    (if A then x else 0) ≤ (if P1 then x else 0) + (if P2 then x else 0) + (if P3 then x else 0) +
      (if P4 then x else 0) + (if P5 then x else 0) := by
  by_cases hA : A
  · rw [if_pos hA]
    rcases h hA with h1 | h1 | h1 | h1 | h1 <;> split_ifs <;> first | linarith | (exfalso; tauto)
  · rw [if_neg hA]; split_ifs <;> linarith

/-- The pairs of the exterior sum before the time `u`, with `u < t`, split into the classes. -/
lemma rfe_cur_sub (D : Block N) (H : Entries N) (hH : H.IsHistory D) {n : ℕ} {t u : ℝ}
    (hcur : H.Current D n t) (hu : u < t) : H.cur D u ⊆ H.before D n := by
  unfold Entries.Current at hcur
  obtain ⟨-, -, -, -, hpost⟩ := hcur
  intro x hx
  unfold Entries.cur at hx
  unfold Entries.before
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range] at hx ⊢
  rcases hx with hO | ⟨k, ⟨hk, hkt⟩, hxk⟩
  · exact Or.inl hO
  · right
    by_cases hkn : k < n
    · exact ⟨k, lt_min hkn hk, hxk⟩
    · exfalso
      push_neg at hkn
      have hnl : n < H.len := lt_of_le_of_lt hkn hk
      have h1 := hpost hnl
      have h2 := hH.mono n k hkn hk
      linarith

lemma rfe_grp (D : Block N) (H : Entries N) {n : ℕ} {i j : Fin N} (hi : i ∈ H.before D n)
    (hio : i ∉ D.O) (hj : j ∈ D.grp i) : j ∈ H.before D n := by
  unfold Entries.before at hi ⊢
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at hi ⊢
  rcases hi with hO | ⟨k, hk, hik⟩
  · exact absurd hO hio
  · exact Or.inr ⟨k, hk, mem_grp_trans D hik hj⟩

lemma rfe_pair_B (D : Block N) (H : Entries N) {n : ℕ} {u : ℝ} (hN1 : 1 ≤ N)
    (hcur : H.cur D u ⊆ H.before D n) (i j : Fin N) :
    (if i ∈ H.cur D u ∧ j ∉ H.cur D u then D.F u i j else 0) ≤
      (if i ∈ H.cur D u ∧ (j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j) then D.F u i j else 0) +
      (if i ∈ H.before D n ∧ sc eb N < D.r u i j then D.F u i j else 0) := by
  refine rfe_ite2 (rg_F_nonneg D u i j) fun hA => ?_
  obtain ⟨hi, hj⟩ := hA
  by_cases hr : D.r u i j ≤ D.bj j
  · exact Or.inl ⟨hi, hj, hr⟩
  · exact Or.inr ⟨hcur hi, lt_of_le_of_lt (rfe_eb_le_bj D hN1 j) (not_le.1 hr)⟩

lemma rfe_pair_U (D : Block N) (H : Entries N) {n : ℕ} {u : ℝ} (hu : u ∈ Icc 0 D.tf) (hN1 : 1 ≤ N)
    (hcur : H.cur D u ⊆ H.before D n) (i j : Fin N) :
    (if i ∈ H.before D n ∧ j ∉ H.before D n then D.F u i j else 0) ≤
      (if i ∈ H.cur D u ∧ (j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j) then D.F u i j else 0) +
      (if i ∈ H.before D n ∧ sc eb N < D.r u i j then D.F u i j else 0) +
      (if H.Displaced D u i ∧ (j ∉ H.cur D u ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N) then D.F u i j else 0) +
      (if H.Displaced D u j ∧ (i ∉ H.cur D u ∧ i ∉ D.grp j ∧ D.r u i j ≤ sc eb N) then D.F u i j else 0) +
      (if i ∈ H.before D n ∧ (u ≤ H.entry D i ∧ j ∈ H.partners D u i) then D.F u i j else 0) := by
  refine rfe_ite5 (rg_F_nonneg D u i j) fun hA => ?_
  obtain ⟨hi, hj⟩ := hA
  have hjc : j ∈ H.cur D u → False := fun h => hj (hcur h)
  by_cases hr : sc eb N < D.r u i j
  · exact Or.inr (Or.inl ⟨hi, hr⟩)
  push_neg at hr
  by_cases hic : i ∈ H.cur D u
  · exact Or.inl ⟨hic, fun h => hjc (by exact h) |>.elim, hr.trans (rfe_eb_le_bj D hN1 j)⟩
  have hnO : i ∉ D.O := fun h => hic (by unfold Entries.cur; exact Finset.mem_union_left _ h)
  have hjc' : j ∉ H.cur D u := fun h => hj (hcur h)
  by_cases hdi : H.Displaced D u i
  · exact Or.inr (Or.inr (Or.inl ⟨hdi, hjc', fun hg => hj (rfe_grp D H hi hnO hg), hr⟩))
  by_cases hdj : H.Displaced D u j
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hdj, hic, fun hg => hj (rfe_grp D H hi hnO (mem_grp_symm D hg)), hr⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hi, ?_, ?_⟩)))
    · exact ((rg_notmem_cur_iff D H i hu.2).1 hic).2.le
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hjc', fun hg => hj (rfe_grp D H hi hnO hg), hdj, hr⟩

/-! ## The indicator of the time before an entry -/

lemma rfe_ind (g : ℝ → ℝ) {t e : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e) :
    ∫ u in (0:ℝ)..t, (if u ≤ e then g u else 0) = ∫ u in (0:ℝ)..(min t e), g u := by
  have h1 : (fun u => if u ≤ e then g u else 0) = (Iic e).indicator g := by
    funext u
    by_cases hu : u ≤ e
    · simp [indicator_apply, hu]
    · simp [indicator_apply, hu]
  rw [h1, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le (le_min ht he),
    MeasureTheory.setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic]

/-! ## The exterior clause -/

/-- **The exterior clause (`groups:ext`)**: the exterior impulse `E_𝓑(t) + E_𝓤(n,t)` is at most `C (k sc eH + Y)`, for
every history, uniformly in the datum. -/
theorem rf_ext (T pad Cf cf : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ m₀ m₁ : ℕ, ∀ CR : ℝ, 0 < CR → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → ∀ D : Block N, D.Physical T pad f →
      D.tf < pad → D.m₀ = m₀ → RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O →
      D.ForceTests f (CR * logScale N ^ m₁) CR → ∀ H : Entries N, H.IsHistory D → rb_Hyp D H D.tf →
        ∀ (n : ℕ) (t : ℝ), H.Current D n t → ((H.before D n).card : ℝ) ≤ D.k →
          H.extB D t + H.extU D n t ≤ C * (D.k * sc eH N + H.Y D t) := by
  obtain ⟨K, hK, hX⟩ := rx_whole T pad Cf cf
  refine ⟨K, hK, fun m₀ m₁ CR hCR => ?_⟩
  obtain ⟨c, hc, N₀, hX'⟩ := hX m₀ CR hCR
  have hm0 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  refine ⟨6 * CR + 9 * m₀ + 3, by linarith, max N₀ 2, fun f hC N hN D hD hpad hm hR hF H hH hrb n t hcur hcard => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := by omega
  have hsc : sc (-c) N ≤ 1 := by
    unfold sc
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) (by linarith)
  have hscH : 0 ≤ sc eH N := (rs_sc_pos _ N hN1).le
  have hk0 : (0:ℝ) ≤ D.k := le_trans (Nat.cast_nonneg _) hcard
  have hkC : 0 ≤ D.k * sc eH N := mul_nonneg hk0 hscH
  have hcurc := hcur
  unfold Entries.Current at hcurc
  obtain ⟨-, ht0, htf, -, -⟩ := hcurc
  have ht : t ∈ Icc 0 D.tf := ⟨ht0, htf⟩
  have hty : rb_Hyp D H t := rb_Hyp_mono hrb htf
  have hsmall : (N:ℝ) ^ (-10:ℝ) ≤ sc eH N := by
    have heH : (-10:ℝ) ≤ eH := by unfold eH eta; norm_num
    unfold sc
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) heH
  have hpow0 : (0:ℝ) ≤ (N:ℝ) ^ (-10:ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have htfH : D.tf ≤ 2 * sc eH N := hD.range.2
  have hX3 : t - 0 + (N:ℝ) ^ (-10:ℝ) ≤ 3 * sc eH N := by linarith
  have hX0 : 0 ≤ CR * (t - 0 + (N:ℝ) ^ (-10:ℝ)) := mul_nonneg hCR.le (by linarith)
  have hkX : D.k * (CR * (t - 0 + (N:ℝ) ^ (-10:ℝ))) ≤ 3 * CR * (D.k * sc eH N) := by
    have h := mul_le_mul_of_nonneg_left hX3 (mul_nonneg hk0 hCR.le)
    calc D.k * (CR * (t - 0 + (N:ℝ) ^ (-10:ℝ))) = D.k * CR * (t - 0 + (N:ℝ) ^ (-10:ℝ)) := by ring
      _ ≤ D.k * CR * (3 * sc eH N) := h
      _ = 3 * CR * (D.k * sc eH N) := by ring
  -- the displaced clause, from `rfd_core`
  have hW : ∀ i, ∀ u ∈ Icc 0 t, u ≤ H.entry D i → D.kind i ≠ Cls.secondary →
      H.crossI D 0 u i ≤ D.δ₀ i + H.Amax D u i := by
    intro i u hu hue hnon
    have hX2 := (hX' f hC N hN0 D hD hpad hm hR H hH t hty htf i u hu hue).1 hnon
    have hnn : 0 ≤ D.δ₀ i + H.Amax D u i :=
      add_nonneg (rb_delta_pos D hN2 i).le (rh_Amax_nonneg D hD H hH hu.1 i)
    calc H.crossI D 0 u i ≤ sc (-c) N * (D.δ₀ i + H.Amax D u i) := hX2
      _ ≤ 1 * (D.δ₀ i + H.Amax D u i) := mul_le_mul_of_nonneg_right hsc hnn
      _ = D.δ₀ i + H.Amax D u i := one_mul _
  have hDimp : H.displacedImpulse D t ≤ 4 * m₀ * H.Y D t :=
    rfd_core D hD hN2 H hH ht m₀ (fun i hi => hR.size i hi) hW
  -- the exterior integrands as sums of pair forces over the classes
  have eEB : H.extB D t = ∫ u in (0:ℝ)..t,
      rfeI D (fun v i j => i ∈ H.cur D v ∧ j ∉ H.cur D v) u := by
    unfold Entries.extB
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [rfe_filter_mem (H.cur D u)]
    exact rfe_conv D (fun v i => i ∈ H.cur D v) (fun v i j => j ∉ H.cur D v) u
  have eEU : H.extU D n t = ∫ u in (0:ℝ)..t,
      rfeI D (fun v i j => i ∈ H.before D n ∧ j ∉ H.before D n) u := by
    unfold Entries.extU
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [rfe_filter_mem (H.before D n)]
    exact rfe_conv D (fun v i => i ∈ H.before D n) (fun v i j => j ∉ H.before D n) u
  have eY : H.Y D t = ∫ u in (0:ℝ)..t,
      rfeI D (fun v i j => i ∈ H.cur D v ∧ (j ∉ H.cur D v ∧ D.r v i j ≤ D.bj j)) u := by
    unfold Entries.Y
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [rfe_filter_mem (H.cur D u)]
    exact rfe_conv D (fun v i => i ∈ H.cur D v) (fun v i j => j ∉ H.cur D v ∧ D.r v i j ≤ D.bj j) u
  have eD : H.displacedImpulse D t = ∫ u in (0:ℝ)..t,
      rfeI D (fun v i j => H.Displaced D v i ∧ (j ∉ H.cur D v ∧ j ∉ D.grp i ∧ D.r v i j ≤ sc eb N)) u := by
    unfold Entries.displacedImpulse
    refine intervalIntegral.integral_congr fun u _ => ?_
    exact rfe_conv D (fun v i => H.Displaced D v i)
      (fun v i j => j ∉ H.cur D v ∧ j ∉ D.grp i ∧ D.r v i j ≤ sc eb N) u
  have eD4 : ∀ u, rfeI D (fun v i j => H.Displaced D v j ∧ (i ∉ H.cur D v ∧ i ∉ D.grp j ∧ D.r v i j ≤ sc eb N)) u =
      rfeI D (fun v i j => H.Displaced D v i ∧ (j ∉ H.cur D v ∧ j ∉ D.grp i ∧ D.r v i j ≤ sc eb N)) u := by
    intro u
    unfold rfeI
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    have hr : D.r u b a = D.r u a b := rfd_r_symm D u b a
    have hF' : D.F u b a = D.F u a b := rfd_F_symm D u b a
    simp only [hr, hF']
  -- integrability of the classes
  have iB := rfeI_int D hD hN2 ht (fun v i j => i ∈ H.cur D v ∧ j ∉ H.cur D v)
    (fun i j => rfe_and_meas _ (rfe_cur_meas D H i) (rfe_ncur_meas D H j))
  have iY := rfeI_int D hD hN2 ht (fun v i j => i ∈ H.cur D v ∧ (j ∉ H.cur D v ∧ D.r v i j ≤ D.bj j))
    (fun i j => rfe_and_meas _ (rfe_cur_meas D H i)
      (rfe_and_meas _ (rfe_ncur_meas D H j) (rfe_le_meas D hD hN2 (D.bj j) i j)))
  have iA := rfeI_int D hD hN2 ht (fun v i j => i ∈ H.before D n ∧ sc eb N < D.r v i j)
    (fun i j => rfe_and_meas _ (rfe_const_meas D _) (rfe_gt_meas D hD hN2 _ i j))
  have iD3 := rfeI_int D hD hN2 ht
    (fun v i j => H.Displaced D v i ∧ (j ∉ H.cur D v ∧ j ∉ D.grp i ∧ D.r v i j ≤ sc eb N))
    (fun i j => rfe_and_meas _ (rbc_disp_meas D hD hN2 H hH.range i)
      (rfe_and_meas _ (rfe_ncur_meas D H j) (rfe_and_meas _ (rfe_const_meas D _) (rfe_le_meas D hD hN2 _ i j))))
  have iD4 := rfeI_int D hD hN2 ht
    (fun v i j => H.Displaced D v j ∧ (i ∉ H.cur D v ∧ i ∉ D.grp j ∧ D.r v i j ≤ sc eb N))
    (fun i j => rfe_and_meas _ (rbc_disp_meas D hD hN2 H hH.range j)
      (rfe_and_meas _ (rfe_ncur_meas D H i) (rfe_and_meas _ (rfe_const_meas D _) (rfe_le_meas D hD hN2 _ i j))))
  have iP := rfeI_int D hD hN2 ht (fun v i j => i ∈ H.before D n ∧ (v ≤ H.entry D i ∧ j ∈ H.partners D v i))
    (fun i j => rfe_and_meas _ (rfe_const_meas D _)
      (rfe_and_meas _ (rfe_le_entry_meas D H i) (rfe_partner_meas D hD hN2 H hH.range i j)))
  have iU := rfeI_int D hD hN2 ht (fun v i j => i ∈ H.before D n ∧ j ∉ H.before D n)
    (fun i j => rfe_and_meas _ (rfe_const_meas D _) (rfe_const_meas D _))
  have ht0' : (0:ℝ) ≤ t := ht0
  -- pointwise splits on the open interval `(0, t)`
  have hpB : ∀ u ∈ Ioo 0 t, rfeI D (fun v i j => i ∈ H.cur D v ∧ j ∉ H.cur D v) u ≤
      rfeI D (fun v i j => i ∈ H.cur D v ∧ (j ∉ H.cur D v ∧ D.r v i j ≤ D.bj j)) u +
        rfeI D (fun v i j => i ∈ H.before D n ∧ sc eb N < D.r v i j) u := by
    intro u hu
    unfold rfeI
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => rfe_pair_B D H hN1 (rfe_cur_sub D H hH hcur hu.2) i j
  have hpU : ∀ u ∈ Ioo 0 t, rfeI D (fun v i j => i ∈ H.before D n ∧ j ∉ H.before D n) u ≤
      rfeI D (fun v i j => i ∈ H.cur D v ∧ (j ∉ H.cur D v ∧ D.r v i j ≤ D.bj j)) u +
        rfeI D (fun v i j => i ∈ H.before D n ∧ sc eb N < D.r v i j) u +
        rfeI D (fun v i j => H.Displaced D v i ∧ (j ∉ H.cur D v ∧ j ∉ D.grp i ∧ D.r v i j ≤ sc eb N)) u +
        rfeI D (fun v i j => H.Displaced D v j ∧ (i ∉ H.cur D v ∧ i ∉ D.grp j ∧ D.r v i j ≤ sc eb N)) u +
        rfeI D (fun v i j => i ∈ H.before D n ∧ (v ≤ H.entry D i ∧ j ∈ H.partners D v i)) u := by
    intro u hu
    have hu' : u ∈ Icc 0 D.tf := ⟨hu.1.le, hu.2.le.trans htf⟩
    unfold rfeI
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => rfe_pair_U D H hu' hN1 (rfe_cur_sub D H hH hcur hu.2) i j
  have hIB := intervalIntegral.integral_mono_on_of_le_Ioo ht0' iB (iY.add iA) hpB
  have hIU := intervalIntegral.integral_mono_on_of_le_Ioo ht0' iU
    ((((iY.add iA).add iD3).add iD4).add iP) hpU
  rw [intervalIntegral.integral_add iY iA] at hIB
  rw [intervalIntegral.integral_add ((((iY.add iA).add iD3).add iD4)) iP,
    intervalIntegral.integral_add (((iY.add iA).add iD3)) iD4,
    intervalIntegral.integral_add (iY.add iA) iD3, intervalIntegral.integral_add iY iA] at hIU
  have hD4 : ∫ u in (0:ℝ)..t, rfeI D (fun v i j => H.Displaced D v j ∧ (i ∉ H.cur D v ∧ i ∉ D.grp j ∧
      D.r v i j ≤ sc eb N)) u = ∫ u in (0:ℝ)..t, rfeI D (fun v i j => H.Displaced D v i ∧
      (j ∉ H.cur D v ∧ j ∉ D.grp i ∧ D.r v i j ≤ sc eb N)) u :=
    intervalIntegral.integral_congr fun u _ => eD4 u
  rw [hD4] at hIU
  -- the far pairs: the absolute force tests
  have hsplitA : ∫ u in (0:ℝ)..t, rfeI D (fun v i j => i ∈ H.before D n ∧ sc eb N < D.r v i j) u =
      ∑ i, ∫ u in (0:ℝ)..t, ∑ j, (if i ∈ H.before D n ∧ sc eb N < D.r u i j then D.F u i j else 0) := by
    unfold rfeI
    exact intervalIntegral.integral_finsetSum fun i _ => rfe_row_int D hD hN2 ht i
      (fun v j => i ∈ H.before D n ∧ sc eb N < D.r v i j)
      (fun j => rfe_and_meas _ (rfe_const_meas D _) (rfe_gt_meas D hD hN2 _ i j))
  have hrowA : ∀ i, ∫ u in (0:ℝ)..t, ∑ j, (if i ∈ H.before D n ∧ sc eb N < D.r u i j then D.F u i j else 0) ≤
      (if i ∈ H.before D n then CR * (t - 0 + (N:ℝ) ^ (-10:ℝ)) else 0) := by
    intro i
    by_cases hi : i ∈ H.before D n
    · rw [if_pos hi]
      have e : ∀ u : ℝ, ∑ j, (if i ∈ H.before D n ∧ sc eb N < D.r u i j then D.F u i j else 0) =
          ∑ x ∈ Finset.univ.filter (fun x => x ≠ i ∧ sc eb N < D.r u x i), D.F u x i := by
        intro u; simp only [hi, true_and]; exact rfe_abs_eq D hN1 u i
      calc ∫ u in (0:ℝ)..t, ∑ j, (if i ∈ H.before D n ∧ sc eb N < D.r u i j then D.F u i j else 0)
          = ∫ u in (0:ℝ)..t, ∑ x ∈ Finset.univ.filter (fun x => x ≠ i ∧ sc eb N < D.r u x i), D.F u x i :=
            intervalIntegral.integral_congr fun u _ => e u
        _ ≤ CR * (t - 0 + (N:ℝ) ^ (-10:ℝ)) := hF.absolute i 0 ⟨le_rfl, hD.range.1⟩ t ht
    · rw [if_neg hi]
      have e0 : ∀ u : ℝ, ∑ j, (if i ∈ H.before D n ∧ sc eb N < D.r u i j then D.F u i j else 0) = 0 :=
        fun u => by simp [hi]
      simp [e0]
  have hIA : ∫ u in (0:ℝ)..t, rfeI D (fun v i j => i ∈ H.before D n ∧ sc eb N < D.r v i j) u ≤
      D.k * (CR * (t - 0 + (N:ℝ) ^ (-10:ℝ))) := by
    rw [hsplitA]
    refine (Finset.sum_le_sum fun i _ => hrowA i).trans ?_
    rw [rfe_sum_ite]
    exact mul_le_mul_of_nonneg_right hcard hX0
  -- the regular partners: `crossI` up to the entry
  have hsplitP : ∫ u in (0:ℝ)..t, rfeI D (fun v i j => i ∈ H.before D n ∧ (v ≤ H.entry D i ∧ j ∈ H.partners D v i)) u =
      ∑ i, ∫ u in (0:ℝ)..t, ∑ j, (if i ∈ H.before D n ∧ (u ≤ H.entry D i ∧ j ∈ H.partners D u i) then
        D.F u i j else 0) := by
    unfold rfeI
    exact intervalIntegral.integral_finsetSum fun i _ => rfe_row_int D hD hN2 ht i
      (fun v j => i ∈ H.before D n ∧ (v ≤ H.entry D i ∧ j ∈ H.partners D v i))
      (fun j => rfe_and_meas _ (rfe_const_meas D _)
        (rfe_and_meas _ (rfe_le_entry_meas D H i) (rfe_partner_meas D hD hN2 H hH.range i j)))
  have hrowP : ∀ i, ∫ u in (0:ℝ)..t, ∑ j, (if i ∈ H.before D n ∧ (u ≤ H.entry D i ∧ j ∈ H.partners D u i) then
        D.F u i j else 0) ≤
      (if i ∈ H.before D n then sc eH N else 0) + (if i ∉ D.O then H.Amax D t i else 0) := by
    intro i
    have hAm0 : 0 ≤ H.Amax D t i := rh_Amax_nonneg D hD H hH ht.1 i
    by_cases hi : i ∈ H.before D n
    · rw [if_pos hi]
      have hentry0 : 0 ≤ H.entry D i := entry_nonneg D hD.range.1 H hH.range i
      have e : ∫ u in (0:ℝ)..t, ∑ j, (if i ∈ H.before D n ∧ (u ≤ H.entry D i ∧ j ∈ H.partners D u i) then
          D.F u i j else 0) = ∫ u in (0:ℝ)..(min t (H.entry D i)), ∑ j ∈ H.partners D u i, D.F u i j := by
        calc _ = ∫ u in (0:ℝ)..t, (if u ≤ H.entry D i then ∑ j ∈ H.partners D u i, D.F u i j else 0) :=
              intervalIntegral.integral_congr fun u _ => rfe_row_ind D H u hi
          _ = _ := rfe_ind (fun u => ∑ j ∈ H.partners D u i, D.F u i j) ht0' hentry0
      rw [e]
      by_cases hO : i ∈ D.O
      · have he : H.entry D i = 0 := by unfold Entries.entry; rw [if_pos hO]
        rw [he, min_eq_right ht0', intervalIntegral.integral_same, if_neg (not_not.2 hO)]
        linarith
      · rw [if_pos hO]
        have hu1 : min t (H.entry D i) ∈ Icc 0 t := ⟨le_min ht0' hentry0, min_le_left _ _⟩
        have hue : min t (H.entry D i) ≤ H.entry D i := min_le_right _ _
        have hb := (hX' f hC N hN0 D hD hpad hm hR H hH t hty htf i (min t (H.entry D i)) hu1 hue).2.2
        have hAu0 : 0 ≤ H.Amax D (min t (H.entry D i)) i :=
          rh_Amax_nonneg D hD H hH (le_min ht0' hentry0) i
        have hAm : H.Amax D (min t (H.entry D i)) i ≤ H.Amax D t i :=
          rh_Amax_mono D hD hN2 H hH (le_min ht0' hentry0) (min_le_left _ _) htf i
        calc ∫ u in (0:ℝ)..(min t (H.entry D i)), ∑ j ∈ H.partners D u i, D.F u i j
            = H.crossI D 0 (min t (H.entry D i)) i := rfl
          _ ≤ sc (-c) N * (sc eH N + H.Amax D (min t (H.entry D i)) i) := hb
          _ ≤ 1 * (sc eH N + H.Amax D (min t (H.entry D i)) i) :=
              mul_le_mul_of_nonneg_right hsc (add_nonneg hscH hAu0)
          _ ≤ sc eH N + H.Amax D t i := by linarith
    · rw [if_neg hi]
      have e0 : ∀ u : ℝ, ∑ j, (if i ∈ H.before D n ∧ (u ≤ H.entry D i ∧ j ∈ H.partners D u i) then
          D.F u i j else 0) = 0 := fun u => by simp [hi]
      simp only [e0, intervalIntegral.integral_zero, zero_add]
      split_ifs <;> linarith
  have hIP : ∫ u in (0:ℝ)..t, rfeI D (fun v i j => i ∈ H.before D n ∧ (v ≤ H.entry D i ∧ j ∈ H.partners D v i)) u ≤
      D.k * sc eH N + m₀ * H.Y D t := by
    rw [hsplitP]
    refine (Finset.sum_le_sum fun i _ => hrowP i).trans ?_
    rw [Finset.sum_add_distrib, rfe_sum_ite]
    have hA := rfd_sum_amax D hD hN2 H hH ht m₀ (fun i hi => hR.size i hi)
    have hsum2 : ∑ i : Fin N, (if i ∉ D.O then H.Amax D t i else 0) =
        ∑ i ∈ Finset.univ.filter (fun i => i ∉ D.O), H.Amax D t i :=
      (Finset.sum_filter _ _).symm
    rw [hsum2]
    have hcard' : ((H.before D n).card : ℝ) * sc eH N ≤ D.k * sc eH N :=
      mul_le_mul_of_nonneg_right hcard hscH
    linarith [hA]
  -- the mixed impulse and the displaced impulse
  have hY0 : 0 ≤ H.Y D t := by
    rw [eY]
    exact intervalIntegral.integral_nonneg ht0' fun u _ => rfeI_nonneg D _ u
  rw [eD] at hDimp
  rw [eEB, eEU]
  have h1 : (∫ u in (0:ℝ)..t, rfeI D (fun v i j => i ∈ H.cur D v ∧ j ∉ H.cur D v) u) ≤
      H.Y D t + (∫ u in (0:ℝ)..t, rfeI D (fun v i j => i ∈ H.before D n ∧ sc eb N < D.r v i j) u) := by
    rw [eY]; exact hIB
  have h2 : (∫ u in (0:ℝ)..t, rfeI D (fun v i j => i ∈ H.before D n ∧ j ∉ H.before D n) u) ≤
      H.Y D t + (∫ u in (0:ℝ)..t, rfeI D (fun v i j => i ∈ H.before D n ∧ sc eb N < D.r v i j) u) +
        (∫ u in (0:ℝ)..t, rfeI D (fun v i j => H.Displaced D v i ∧ (j ∉ H.cur D v ∧ j ∉ D.grp i ∧
          D.r v i j ≤ sc eb N)) u) * 2 +
        (∫ u in (0:ℝ)..t, rfeI D (fun v i j => i ∈ H.before D n ∧ (v ≤ H.entry D i ∧ j ∈ H.partners D v i)) u) := by
    rw [eY]; exact le_trans hIU (le_of_eq (by ring))
  nlinarith [h1, h2, hIA, hIP, hDimp, hkX, mul_nonneg hCR.le hY0, mul_nonneg hm0 hY0,
    mul_nonneg hm0 hkC, mul_nonneg hCR.le hkC, hY0, hkC]

end ChaosF.Proofs
