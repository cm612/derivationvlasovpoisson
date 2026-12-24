module

public import ChaosF.Section3.Proofs.EncCountB
public import ChaosF.Section3.Proofs.SparseMeas
public import ChaosF.Section3.Proofs.RegSecA
public import ChaosF.Section3.Proofs.RegFinalExt
public import ChaosF.Section3.MixedDefs

/-! # Part F, Section 3: integrability and the integral identities for the counting of encounter entries (prefix `ec_`)

The integrand `ec_ga` of the entry `α` is the test-function sum over the labels entered by the time `u`, switched on before `t_α`;
its integral over `[0,t]` is at least one (`ec_ga_one`), and it is interval integrable (`ec_ga_int`). The witnesses of the encounter
rule are extracted from the cause of the entry (`ec_enc_witness`), and the current sets before the time `t` are inside the prefix
set (`ec_cur_sub`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- An indicator of a half-open interval is interval integrable when the underlying function is continuous. -/
lemma ec_ite_Ico {g : ℝ → ℝ} {e tα s : ℝ} (hs : 0 ≤ s) (hg : ContinuousOn g (Icc 0 s)) :
    IntervalIntegrable (fun u => if e ≤ u ∧ u < tα then g u else 0) volume 0 s := by
  have heq : (fun u => if e ≤ u ∧ u < tα then g u else 0) = Set.indicator (Ico e tα) g := by
    funext u
    by_cases h : e ≤ u ∧ u < tα
    · simp [Set.indicator, h]
    · simp [Set.indicator, h]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs, heq]
  exact ((hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self).indicator measurableSet_Ico

/-- The test-function sum of the entry `α` over the labels of `before α` entered by the time `u`. -/
noncomputable def ec_Ia (D : Block N) (H : Entries N) (jj : ℕ → Fin N) (α : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ (H.before D α).filter (fun i => H.entry D i ≤ u), ec_gi D (sc eH N) (sc eWr N) (ec_cen D jj α) i u

/-- The integrand of the entry `α`: `ec_Ia` before the time `t_α`, and zero afterwards. -/
noncomputable def ec_ga (D : Block N) (H : Entries N) (jj : ℕ → Fin N) (α : ℕ) (u : ℝ) : ℝ :=
  if u < H.time α then ec_Ia D H jj α u else 0

lemma ec_ga_eq_sum (D : Block N) (H : Entries N) (jj : ℕ → Fin N) (α : ℕ) (u : ℝ) :
    ec_ga D H jj α u = ∑ i ∈ H.before D α, if (H.entry D i ≤ u ∧ u < H.time α) then
      ec_gi D (sc eH N) (sc eWr N) (ec_cen D jj α) i u else 0 := by
  unfold ec_ga ec_Ia
  rw [Finset.sum_filter]
  by_cases h : u < H.time α
  · simp [h]
  · simp [h]

/-- The integrand of the entry `α` is interval integrable on `[0,t]` when `t ≤ t_f`. -/
lemma ec_ga_int (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (jj : ℕ → Fin N) (α : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (htf : t ≤ D.tf) : IntervalIntegrable (ec_ga D H jj α) volume 0 t := by
  have hcont : ∀ i, ContinuousOn (ec_gi D (sc eH N) (sc eWr N) (ec_cen D jj α) i) (Icc 0 t) :=
    fun i => (ec_g_cont D hD hN i _ _ _).mono (Icc_subset_Icc le_rfl htf)
  have hS := IntervalIntegrable.sum (H.before D α) (f := fun i u => if (H.entry D i ≤ u ∧ u < H.time α) then
      ec_gi D (sc eH N) (sc eWr N) (ec_cen D jj α) i u else 0) (fun i _ => ec_ite_Ico ht0 (hcont i))
  have e : (ec_ga D H jj α) = ∑ i ∈ H.before D α, (fun u => if (H.entry D i ≤ u ∧ u < H.time α) then
      ec_gi D (sc eH N) (sc eWr N) (ec_cen D jj α) i u else 0) := by
    funext u
    rw [ec_ga_eq_sum, Finset.sum_apply]
  rw [e]
  exact hS

/-- The integral of the integrand of the entry `α` over `[0,t]` is at least one when `t_α ≤ t`. -/
lemma ec_ga_one {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    {Cf cf C c : ℝ} {m : ℕ} (hC : ChaosData T pad Cf cf f) (hRB : H.RegularBounds D f C c m) (hN : 2 ≤ N)
    (hN0 : 16 * sc eds N + 8 * |Cf| * sc eH N ≤ sc eWr N / 100)
    (hN1 : 10 * sc ehe N ≤ sc eH N * sc eWr N / 100) {α : ℕ} (hα : α < H.len) {jj : ℕ → Fin N}
    (hjα : jj α ∈ D.grp (H.rep α)) (hEnc : Entries.EncRule D (H.before D α) (H.time α) (jj α))
    {t : ℝ} (ht0 : 0 ≤ t) (htf : t ≤ D.tf) (hT : H.time α ≤ t) :
    1 ≤ ∫ u in (0 : ℝ)..t, ec_ga D H jj α u := by
  have hT0 : 0 ≤ H.time α := (hH.range α hα).1
  have hIt := ec_ga_int D H hD hN jj α ht0 htf
  have hI1 : IntervalIntegrable (ec_ga D H jj α) volume 0 (H.time α) :=
    hIt.mono_set (by rw [Set.uIcc_of_le hT0, Set.uIcc_of_le ht0]; exact Icc_subset_Icc le_rfl hT)
  have hI2 : IntervalIntegrable (ec_ga D H jj α) volume (H.time α) t :=
    hIt.mono_set (by rw [Set.uIcc_of_le hT, Set.uIcc_of_le ht0]; exact Icc_subset_Icc hT0 le_rfl)
  have h1 := (intervalIntegral.integral_add_adjacent_intervals hI1 hI2).symm
  have h2 : ∫ u in H.time α..t, ec_ga D H jj α u = 0 := by
    have hEq : EqOn (ec_ga D H jj α) (fun _ => (0 : ℝ)) (uIcc (H.time α) t) := by
      intro x hx
      rw [Set.uIcc_of_le hT] at hx
      unfold ec_ga
      rw [if_neg (not_lt.2 hx.1)]
    rw [intervalIntegral.integral_congr hEq]
    simp
  have h3 : ∫ u in (0 : ℝ)..H.time α, ec_ga D H jj α u = ∫ u in (0 : ℝ)..H.time α, ec_Ia D H jj α u := by
    apply intervalIntegral.integral_congr_ae
    have hae : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ ({H.time α} : Set ℝ) :=
      Set.Countable.ae_notMem (Set.countable_singleton _) volume
    filter_upwards [hae] with u hu hmem
    rw [Set.uIoc_of_le hT0] at hmem
    have hne : u ≠ H.time α := fun h => hu (by rw [h]; exact Set.mem_singleton _)
    unfold ec_ga
    rw [if_pos (lt_of_le_of_ne hmem.2 hne)]
  have h4 := ec_one_le_int hH hD hpad hC hRB hN hN0 hN1 hα hjα hEnc
  have h4' : 1 ≤ ∫ u in (0 : ℝ)..H.time α, ec_Ia D H jj α u := h4
  linarith [h1, h2, h3, h4']

/-- The witnesses of the encounter rule: an entry by the encounter rule has a group label which is not marked. -/
lemma ec_enc_witness {D : Block N} {H : Entries N} (hH : H.IsHistory D) {α : ℕ} (hα : α < H.len)
    (hE : H.ByEncounter D α) :
    ∃ j ∈ D.grp (H.rep α), Entries.EncRule D (H.before D α) (H.time α) j ∧ ¬ H.Marked D α (H.time α) j := by
  unfold Entries.ByEncounter Entries.ByPush Entries.ByMark at hE
  obtain ⟨hnM, hnP⟩ := hE
  rcases hH.cause α hα with ⟨j, hj, hm⟩ | ⟨_, j, hj, hr⟩
  · exact absurd ⟨j, hj, hm⟩ hnM
  · rcases hr with hv | he | hi
    · exact absurd ⟨hnM, j, hj, Or.inl hv⟩ hnP
    · exact ⟨j, hj, he, fun hm => hnM ⟨j, hj, hm⟩⟩
    · exact absurd ⟨hnM, j, hj, Or.inr hi⟩ hnP

/-- A choice of the triggering labels of the encounter entries. -/
lemma ec_choose_jj {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hN : 2 ≤ N) (𝒜 : Finset ℕ)
    (h𝒜 : ∀ α ∈ 𝒜, α < H.len ∧ H.ByEncounter D α) :
    ∃ jj : ℕ → Fin N, ∀ α ∈ 𝒜, jj α ∈ D.grp (H.rep α) ∧ Entries.EncRule D (H.before D α) (H.time α) (jj α) ∧
      ¬ H.Marked D α (H.time α) (jj α) := by
  have key : ∀ α, ∃ j : Fin N, α ∈ 𝒜 → (j ∈ D.grp (H.rep α) ∧ Entries.EncRule D (H.before D α) (H.time α) j ∧
      ¬ H.Marked D α (H.time α) j) := by
    intro α
    by_cases hα : α ∈ 𝒜
    · obtain ⟨j, hj, hr, hm⟩ := ec_enc_witness hH (h𝒜 α hα).1 (h𝒜 α hα).2
      exact ⟨j, fun _ => ⟨hj, hr, hm⟩⟩
    · exact ⟨⟨0, by omega⟩, fun h => absurd h hα⟩
  choose jj hjj using key
  exact ⟨jj, fun α hα => hjj α hα⟩

/-- Before the time `t`, the current set is inside the set of the prefix. -/
lemma ec_cur_sub {D : Block N} {H : Entries N} (hH : H.IsHistory D) {n : ℕ} {t u : ℝ} (hP : H.Current D n t) (hu : u < t) :
    H.cur D u ⊆ H.before D n := by
  obtain ⟨hn, -, -, hlt, hnt⟩ := hP
  intro x hx
  simp only [Entries.cur, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range] at hx
  simp only [Entries.before, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
  rcases hx with hO | ⟨i, ⟨hil, hti⟩, hxi⟩
  · exact Or.inl hO
  · have hin : i < n := by
      by_contra h
      push_neg at h
      rcases Nat.lt_or_ge n H.len with h1 | h1
      · have h2 := hH.mono n i h hil
        have h3 := hnt h1
        linarith
      · omega
    exact Or.inr ⟨i, lt_min hin hil, hxi⟩

/-- The sum of the integrand of `sparseSum` with the pair terms of `ec_T`. -/
noncomputable def ec_Xs (D : Block N) (H : Entries N) (n : ℕ) (R u : ℝ) : ℝ :=
  ∑ i ∈ H.before D n, ∑ j ∈ (H.before D n).filter (fun j => i < j ∧
      Sparse.pairLevel D.par (H.before D n) (H.entry D) D.γ u i j ≤ R),
    Sparse.pairF D.ζ D.par.ε (D.γ u) i j * min (Sparse.relSize D.par.H (D.γ u i) (D.γ u j))
      (Sparse.pairLevel D.par (H.before D n) (H.entry D) D.γ u i j) /
      Sparse.pairLevel D.par (H.before D n) (H.entry D) D.γ u i j ^ 2

lemma ec_T_sum_eq (D : Block N) (H : Entries N) (n : ℕ) (R u : ℝ) :
    ∑ i ∈ H.before D n, ∑ j ∈ H.before D n, (if i < j then ec_T D H n R u i j else 0) = ec_Xs D H n R u := by
  unfold ec_Xs
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold ec_T
  by_cases h1 : i < j <;> by_cases h2 : Sparse.pairLevel D.par (H.before D n) (H.entry D) D.γ u i j ≤ R <;>
    (simp [h1, h2]; try rfl)

/-- The integrand of the impulse of the current labels to the exterior, with the pair forces `D.F`. -/
lemma ec_Y_int (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hN : 2 ≤ N) {t : ℝ}
    (ht : t ∈ Icc 0 D.tf) :
    IntervalIntegrable (fun u => ∑ i ∈ H.cur D u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u), D.F u i j)
      volume 0 t := by
  have e : (fun u => ∑ i ∈ H.cur D u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u), D.F u i j) =
      rfeI D (fun v i j => i ∈ H.cur D v ∧ j ∉ H.cur D v) := by
    funext u
    rw [rfe_filter_mem (H.cur D u)]
    exact rfe_conv D (fun v i => i ∈ H.cur D v) (fun v i j => j ∉ H.cur D v) u
  rw [e]
  exact rfeI_int D hD hN ht _ (fun i j => rfe_and_meas _ (rfe_cur_meas D H i) (rfe_ncur_meas D H j))

end ChaosF.Proofs
