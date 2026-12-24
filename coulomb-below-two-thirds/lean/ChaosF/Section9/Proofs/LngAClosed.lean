module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section3.Proofs.HistoryMarked

/-! # Part F, Section 9. Closedness of the three entry rules

Adapted from the Section 3 history construction for the long-interval scales and rules. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 MeasureTheory Set Classical
open scoped ENNReal

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

lemma lngA_phys_gamma (D : Block N) (hD : Physical D T pad f) (i : Fin N) :
    ContinuousOn (fun u => (D.γ u i).1) (Icc 0 D.tf) :=
  fun t ht => (hD.system.position i (Finset.mem_univ _) t ht).continuousWithinAt

lemma lngA_phys_dist (D : Block N) (hD : Physical D T pad f) :
    ∀ t ∈ Icc 0 D.tf, ∀ i k, i ≠ k → (D.γ t i).1 ≠ (D.γ t k).1 :=
  fun t ht i k hik => hD.system.distinct t ht i (Finset.mem_univ _) k (Finset.mem_univ _) hik

lemma lngA_phys_F (D : Block N) (hD : Physical D T pad f) (hN : 2 ≤ N) (i k : Fin N) :
    ContinuousOn (fun u => D.F u i k) (Icc 0 D.tf) :=
  pairF_contOn hD.cut.smooth.continuousOn (block_eps_pos D hN) D.γ _ (lngA_phys_gamma D hD) (lngA_phys_dist D hD) i k

lemma lngA_phys_vel (D : Block N) (hD : Physical D T pad f) (i : Fin N) :
    ContinuousOn (fun u => (D.γ u i).2) (Icc 0 D.tf) :=
  fun t ht => (hD.system.velocity i (Finset.mem_univ _) t ht).continuousWithinAt

lemma lngA_closed_r (D : Block N) (hD : Physical D T pad f) (k j : Fin N) (c : ℝ) :
    IsClosed (Icc 0 D.tf ∩ {u | D.r u k j ≤ c}) := by
  have hf : ContinuousOn (fun u => D.r u k j) (Icc 0 D.tf) :=
    ((lngA_phys_gamma D hD k).sub (lngA_phys_gamma D hD j)).norm
  exact hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic

lemma lngA_closed_w (D : Block N) (hD : Physical D T pad f) (i j : Fin N) (c : ℝ) :
    IsClosed (Icc 0 D.tf ∩ {u | D.w u i j ≤ c}) := by
  have hf : ContinuousOn (fun u => D.w u i j) (Icc 0 D.tf) :=
    ((lngA_phys_vel D hD i).sub (lngA_phys_vel D hD j)).norm
  exact hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic

lemma lngA_closed_enc (D : Block N) (hD : Physical D T pad f) (B : Finset (Fin N)) (j : Fin N) :
    IsClosed (Icc 0 D.tf ∩ {u | S9.EncRule D B u j}) := by
  have hset : Icc 0 D.tf ∩ {u | S9.EncRule D B u j} =
      ⋃ i ∈ (B : Set (Fin N)), ((Icc 0 D.tf ∩ {u | D.r u i j ≤ sc (xT + xr) N}) ∩
        (Icc 0 D.tf ∩ {u | D.w u i j ≤ sc xr N})) := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_coe, S9.EncRule]
    constructor
    · rintro ⟨hu, i, hi, h1, h2⟩
      exact ⟨i, hi, ⟨⟨hu, h1⟩, ⟨hu, h2⟩⟩⟩
    · rintro ⟨i, hi, ⟨⟨hu, h1⟩, ⟨_, h2⟩⟩⟩
      exact ⟨hu, i, hi, h1, h2⟩
  rw [hset]
  exact Set.Finite.isClosed_biUnion (Finset.finite_toSet B) fun i _ =>
    ((lngA_closed_r D hD i j _).inter (lngA_closed_w D hD i j _))

lemma lngA_entry_nonneg (D : Block N) (htf : 0 ≤ D.tf) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (j : Fin N) : 0 ≤ entry D H j := by
  unfold S9.entry
  split_ifs with h
  · exact le_refl 0
  · apply Real.sInf_nonneg
    intro x hx
    rcases hx with hx | ⟨i, hi, _, rfl⟩
    · rw [mem_singleton_iff.1 hx]; linarith
    · exact (hrange i hi).1


lemma lngA_closed_trg (D : Block N) (hD : Physical D T pad f) (hN : 2 ≤ N)
    (H : Entries N) (hr : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (j : Fin N) :
    IsClosed (Icc 0 D.tf ∩ {u | TrgRule D H u j}) := by
  have hmeas (l : Fin N) :
      MeasurableSet (Icc 0 D.tf ∩ {u | l ∉ grp D j ∧ D.r u j l ≤ sc xb N}) := by
    by_cases h : l ∈ grp D j
    · simp [h]
    · simpa only [h, not_false_eq_true, true_and] using
        (lngA_closed_r D hD j l (sc xb N)).measurableSet
  have hcont : ContinuousOn (fun u => imp D H u j) (Icc 0 D.tf) := by
    unfold imp
    refine prim_comp D hD.range.1 ?_ _ (lngA_entry_nonneg D hD.range.1 H hr j)
    convert integrableOn_filter_sum (fun u l => D.F u j l)
      (fun u l => l ∉ grp D j ∧ D.r u j l ≤ sc xb N)
      (fun l => lngA_phys_F D hD hN j l) hmeas using 3 <;> ext i <;> simp
  exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici

lemma lngA_par_H_pos (D : Block N) (hN : 2 ≤ N) : 0 < (par D).H := by
  unfold S9.par; exact sc_pos N hN _

lemma lngA_par_Wr_pos (D : Block N) (hN : 2 ≤ N) : 0 < (par D).Wr := by
  unfold S9.par; exact sc_pos N hN _

lemma lngA_par_R1_pos (D : Block N) (hN : 2 ≤ N) : 0 < (par D).R1 N := by
  unfold Sparse.Params.R1
  unfold S9.par
  exact mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _) (sc_pos N hN _)

lemma lngA_par_HV_pos (D : Block N) (hN : 2 ≤ N) {V : ℝ} (hV : 0 < V) : 0 < (par D).HV N V := by
  unfold Sparse.Params.HV
  exact mul_pos (lngA_par_H_pos D hN) (lt_min one_pos (div_pos (lngA_par_R1_pos D hN) hV))

lemma lngA_cont_gamma (D : Block N) (hD : Physical D T pad f) (i : Fin N) :
    ContinuousOn (fun u => D.γ u i) (Icc 0 D.tf) :=
  ContinuousOn.prodMk (lngA_phys_gamma D hD i) (lngA_phys_vel D hD i)

lemma lngA_closed_datum (D : Block N) (hD : Physical D T pad f) (H : Entries N) (n : ℕ)
    (S : Finset (Fin N)) (Hh a ρ : ℝ) (c : Phase) :
    IsClosed {u : ℝ | u ∈ Icc 0 D.tf ∧ Current D H n u ∧
      ∀ i ∈ S, ‖Sparse.mark Hh a u (D.γ u i) - c‖ ≤ ρ} := by
  have hcur : IsClosed {u : ℝ | Current D H n u} := closed_current D H n
  have hterm : ∀ i ∈ S, IsClosed (Icc 0 D.tf ∩ {u : ℝ | ‖Sparse.mark Hh a u (D.γ u i) - c‖ ≤ ρ}) := by
    intro i _
    have hf : ContinuousOn (fun u => ‖Sparse.mark Hh a u (D.γ u i) - c‖) (Icc 0 D.tf) :=
      ((cont_mark a (lngA_cont_gamma D hD i)).sub continuousOn_const).norm
    exact hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have e : {u : ℝ | u ∈ Icc 0 D.tf ∧ Current D H n u ∧
      ∀ i ∈ S, ‖Sparse.mark Hh a u (D.γ u i) - c‖ ≤ ρ}
      = (Icc 0 D.tf ∩ {u | Current D H n u}) ∩
        ⋂ i ∈ S, (Icc 0 D.tf ∩ {u : ℝ | ‖Sparse.mark Hh a u (D.γ u i) - c‖ ≤ ρ}) := by
    ext u
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, fun i hi => ⟨h1, h3 i hi⟩⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun i hi => (h3 i hi).2⟩
  rw [e]
  exact (isClosed_Icc.inter hcur).inter (isClosed_biInter hterm)

/-- The witness condition of `Marked` without the bound `u' ≤ u`. -/
def lngA_Wit (D : Block N) (H : Entries N) (n : ℕ) (j : Fin N) (u : ℝ) : Prop :=
  ∃ n' ≤ n, Current D H n' u ∧ ∃ V c, (par D).IsSize N V ∧ Sparse.IsLattice V c ∧
    ((V ≤ (par D).R1 N ∧ (par D).crowd N V ≤ ((Sparse.near (before D H n') (par D).H 0 u (10 * V) c (D.γ u)).card : ℝ) ∧
        ‖Sparse.mark (par D).H 0 0 (D.γ 0 j) - c‖ ≤ 10000 * V) ∨
      ((par D).R1 N / logScale N ^ 5 < V ∧ ∃ l : ℕ,
        u ∈ Icc ((l : ℝ) * (par D).HV N V) ((l : ℝ) * (par D).HV N V + (par D).HV N V) ∧
        (par D).crowd N V ≤ ((Sparse.near (before D H n') ((par D).HV N V) ((l : ℝ) * (par D).HV N V) u
          (Sparse.bigRadius N V) c (D.γ u)).card : ℝ) ∧
        ‖Sparse.mark ((par D).HV N V) ((l : ℝ) * (par D).HV N V) 0 (D.γ 0 j) - c‖ ≤ 10000 * logScale N ^ 2 * V))

lemma lngA_marked_iff (D : Block N) (H : Entries N) (n : ℕ) (j : Fin N) (u : ℝ) :
    Marked D H n u j ↔ ∃ u' ≤ u, lngA_Wit D H n j u' := by
  constructor
  · rintro ⟨n', hn', u', hu', hc, hw⟩
    exact ⟨u', hu', n', hn', hc, hw⟩
  · rintro ⟨u', hu', n', hn', hc, hw⟩
    exact ⟨n', hn', u', hu', hc, hw⟩

/-- Index data of the first family: the constant conditions of the first branch. -/
def lngA_Idx1 (D : Block N) (H : Entries N) (n : ℕ) (j : Fin N) :
    Set ((ℕ × Finset (Fin N)) × (ℝ × Phase)) :=
  {x | x.1.1 ≤ n ∧ x.1.2 ⊆ before D H x.1.1 ∧ (par D).IsSize N x.2.1 ∧ x.2.1 ≤ (par D).R1 N ∧
    Sparse.IsLattice x.2.1 x.2.2 ∧ (par D).crowd N x.2.1 ≤ (x.1.2.card : ℝ) ∧
    ‖Sparse.mark (par D).H 0 0 (D.γ 0 j) - x.2.2‖ ≤ 10000 * x.2.1}

/-- Index data of the second family: the constant conditions of the second branch. -/
def lngA_Idx2 (D : Block N) (H : Entries N) (n : ℕ) (j : Fin N) :
    Set ((ℕ × Finset (Fin N)) × (ℝ × ℕ × Phase)) :=
  {x | x.1.1 ≤ n ∧ x.1.2 ⊆ before D H x.1.1 ∧ (par D).IsSize N x.2.1 ∧
    (par D).R1 N / logScale N ^ 5 < x.2.1 ∧ Sparse.IsLattice x.2.1 x.2.2.2 ∧
    (x.2.2.1 : ℝ) * (par D).HV N x.2.1 ≤ D.tf ∧ (par D).crowd N x.2.1 ≤ (x.1.2.card : ℝ) ∧
    ‖Sparse.mark ((par D).HV N x.2.1) ((x.2.2.1 : ℝ) * (par D).HV N x.2.1) 0 (D.γ 0 j) - x.2.2.2‖
      ≤ 10000 * logScale N ^ 2 * x.2.1}

/-- The times at which the first family witnesses the marking. -/
def lngA_C1 (D : Block N) (H : Entries N) (x : (ℕ × Finset (Fin N)) × (ℝ × Phase)) : Set ℝ :=
  {u : ℝ | u ∈ Icc 0 D.tf ∧ Current D H x.1.1 u ∧
    ∀ i ∈ x.1.2, ‖Sparse.mark (par D).H 0 u (D.γ u i) - x.2.2‖ ≤ 10 * x.2.1}

/-- The times at which the second family witnesses the marking. -/
def lngA_C2 (D : Block N) (H : Entries N) (x : (ℕ × Finset (Fin N)) × (ℝ × ℕ × Phase)) : Set ℝ :=
  {u : ℝ | (u ∈ Icc 0 D.tf ∧ Current D H x.1.1 u ∧
    ∀ i ∈ x.1.2, ‖Sparse.mark ((par D).HV N x.2.1) ((x.2.2.1 : ℝ) * (par D).HV N x.2.1) u (D.γ u i) - x.2.2.2‖
      ≤ Sparse.bigRadius N x.2.1) ∧
    u ∈ Icc ((x.2.2.1 : ℝ) * (par D).HV N x.2.1) ((x.2.2.1 : ℝ) * (par D).HV N x.2.1 + (par D).HV N x.2.1)}

def lngA_T1 (D : Block N) (j : Fin N) (L : ℕ) : Set (ℝ × Phase) :=
  ⋃ V ∈ sizeSet (par D) L, (fun c : Phase => (V, c)) ''
    {c : Phase | Sparse.IsLattice V c ∧ ‖Sparse.mark (par D).H 0 0 (D.γ 0 j) - c‖ ≤ 10000 * V}

def lngA_T2 (D : Block N) (j : Fin N) (L : ℕ) : Set (ℝ × ℕ × Phase) :=
  ⋃ V ∈ sizeSet (par D) L, ⋃ l ∈ {l : ℕ | (l : ℝ) * (par D).HV N V ≤ D.tf},
    (fun c : Phase => (V, l, c)) ''
      {c : Phase | Sparse.IsLattice V c ∧
        ‖Sparse.mark ((par D).HV N V) ((l : ℝ) * (par D).HV N V) 0 (D.γ 0 j) - c‖ ≤ 10000 * logScale N ^ 2 * V}

lemma lngA_T1_finite (D : Block N) (hN : 2 ≤ N) (L : ℕ) (j : Fin N) : (lngA_T1 D j L).Finite :=
  Set.Finite.biUnion (sizeSet_finite (par D) L) fun _ hV =>
    (finite_lattice_ball (sizeSet_pos (par D) (lngA_par_Wr_pos D hN) L hV) _ _).image _

lemma lngA_T2_finite (D : Block N) (hN : 2 ≤ N) (L : ℕ) (j : Fin N) : (lngA_T2 D j L).Finite :=
  Set.Finite.biUnion (sizeSet_finite (par D) L) fun _ hV =>
    Set.Finite.biUnion (finite_Lset (lngA_par_HV_pos D hN (sizeSet_pos (par D) (lngA_par_Wr_pos D hN) L hV))) fun _ _ =>
      (finite_lattice_ball (sizeSet_pos (par D) (lngA_par_Wr_pos D hN) L hV) _ _).image _

lemma lngA_Idx1_finite (D : Block N) (hN : 2 ≤ N) (H : Entries N) (n : ℕ) (j : Fin N) :
    (lngA_Idx1 D H n j).Finite := by
  obtain ⟨L, hL⟩ := sizes_levels (par D) N (lngA_par_Wr_pos D hN)
  refine (((Set.finite_Iic n).prod (Set.finite_univ (α := Finset (Fin N)))).prod (lngA_T1_finite D hN L j)).subset ?_
  rintro ⟨⟨n', S⟩, V, c⟩ hx
  simp only [lngA_Idx1, Set.mem_ofPred_eq] at hx
  obtain ⟨hn, _, hsz, _, hlat, _, hdist⟩ := hx
  obtain ⟨l, hl, hV⟩ := hL V hsz
  exact ⟨⟨hn, Set.mem_univ _⟩, Set.mem_iUnion₂.2 ⟨V, ⟨l, hl, hV.symm⟩, ⟨c, ⟨hlat, hdist⟩, rfl⟩⟩⟩

lemma lngA_Idx2_finite (D : Block N) (hN : 2 ≤ N) (H : Entries N) (n : ℕ) (j : Fin N) :
    (lngA_Idx2 D H n j).Finite := by
  obtain ⟨L, hL⟩ := sizes_levels (par D) N (lngA_par_Wr_pos D hN)
  refine (((Set.finite_Iic n).prod (Set.finite_univ (α := Finset (Fin N)))).prod (lngA_T2_finite D hN L j)).subset ?_
  rintro ⟨⟨n', S⟩, V, l, c⟩ hx
  simp only [lngA_Idx2, Set.mem_ofPred_eq] at hx
  obtain ⟨hn, _, hsz, _, hlat, hlt, _, hdist⟩ := hx
  obtain ⟨l0, hl0, hV⟩ := hL V hsz
  exact ⟨⟨hn, Set.mem_univ _⟩, Set.mem_iUnion₂.2 ⟨V, ⟨l0, hl0, hV.symm⟩,
    Set.mem_iUnion₂.2 ⟨l, hlt, ⟨c, ⟨hlat, hdist⟩, rfl⟩⟩⟩⟩

lemma lngA_closed_C1 (D : Block N) (hD : Physical D T pad f) (H : Entries N)
    (x : (ℕ × Finset (Fin N)) × (ℝ × Phase)) : IsClosed (lngA_C1 D H x) :=
  lngA_closed_datum D hD H x.1.1 x.1.2 (par D).H 0 (10 * x.2.1) x.2.2

lemma lngA_closed_C2 (D : Block N) (hD : Physical D T pad f) (H : Entries N)
    (x : (ℕ × Finset (Fin N)) × (ℝ × ℕ × Phase)) : IsClosed (lngA_C2 D H x) :=
  (lngA_closed_datum D hD H x.1.1 x.1.2 ((par D).HV N x.2.1) ((x.2.2.1 : ℝ) * (par D).HV N x.2.1)
    (Sparse.bigRadius N x.2.1) x.2.2.2).inter isClosed_Icc

lemma lngA_wit_iff_union (D : Block N) (H : Entries N) (n : ℕ) (j : Fin N) (u : ℝ) :
    lngA_Wit D H n j u ↔ u ∈ (⋃ x ∈ lngA_Idx1 D H n j, lngA_C1 D H x) ∪ ⋃ x ∈ lngA_Idx2 D H n j, lngA_C2 D H x := by
  constructor
  · rintro ⟨n', hn', hc, V, c, hsz, hlat, hb⟩
    have huI : u ∈ Icc 0 D.tf := ⟨hc.2.1, hc.2.2.1⟩
    rcases hb with ⟨hR1, hcr, hdist⟩ | ⟨hbig, l, hint, hcr, hdist⟩
    · let S := (before D H n').filter (fun i => ‖Sparse.mark (par D).H 0 u (D.γ u i) - c‖ ≤ 10 * V)
      have hx : ((n', S), (V, c)) ∈ lngA_Idx1 D H n j :=
        ⟨hn', Finset.filter_subset _ _, hsz, hR1, hlat, hcr, hdist⟩
      refine Set.mem_union_left _ (Set.mem_iUnion₂.2 ⟨((n', S), (V, c)), hx, ?_⟩)
      exact ⟨huI, hc, fun i hi => (Finset.mem_filter.1 hi).2⟩
    · let S := (before D H n').filter (fun i =>
        ‖Sparse.mark ((par D).HV N V) ((l : ℝ) * (par D).HV N V) u (D.γ u i) - c‖ ≤ Sparse.bigRadius N V)
      have hl : (l : ℝ) * (par D).HV N V ≤ D.tf := hint.1.trans huI.2
      have hx : ((n', S), (V, l, c)) ∈ lngA_Idx2 D H n j :=
        ⟨hn', Finset.filter_subset _ _, hsz, hbig, hlat, hl, hcr, hdist⟩
      refine Set.mem_union_right _ (Set.mem_iUnion₂.2 ⟨((n', S), (V, l, c)), hx, ?_⟩)
      exact ⟨⟨huI, hc, fun i hi => (Finset.mem_filter.1 hi).2⟩, hint⟩
  · intro hu
    rcases hu with hu | hu
    · obtain ⟨x, hx, hux⟩ := Set.mem_iUnion₂.1 hu
      obtain ⟨hI, hc, hall⟩ := hux
      simp only [lngA_Idx1, Set.mem_ofPred_eq] at hx
      obtain ⟨hn, hsub, hsz, hR1, hlat, hcr, hdist⟩ := hx
      have hsub' : x.1.2 ⊆ Sparse.near (before D H x.1.1) (par D).H 0 u (10 * x.2.1) x.2.2 (D.γ u) :=
        fun i hi => Finset.mem_filter.2 ⟨hsub hi, hall i hi⟩
      exact ⟨x.1.1, hn, hc, x.2.1, x.2.2, hsz, hlat,
        Or.inl ⟨hR1, hcr.trans (Nat.cast_le.2 (Finset.card_le_card hsub')), hdist⟩⟩
    · obtain ⟨x, hx, hux⟩ := Set.mem_iUnion₂.1 hu
      obtain ⟨⟨_, hc, hall⟩, hint⟩ := hux
      simp only [lngA_Idx2, Set.mem_ofPred_eq] at hx
      obtain ⟨hn, hsub, hsz, hbig, hlat, _, hcr, hdist⟩ := hx
      have hsub' : x.1.2 ⊆ Sparse.near (before D H x.1.1) ((par D).HV N x.2.1)
          ((x.2.2.1 : ℝ) * (par D).HV N x.2.1) u (Sparse.bigRadius N x.2.1) x.2.2.2 (D.γ u) :=
        fun i hi => Finset.mem_filter.2 ⟨hsub hi, hall i hi⟩
      exact ⟨x.1.1, hn, hc, x.2.1, x.2.2.2, hsz, hlat,
        Or.inr ⟨hbig, x.2.2.1, hint, hcr.trans (Nat.cast_le.2 (Finset.card_le_card hsub')), hdist⟩⟩

lemma lngA_closed_U (D : Block N) (hD : Physical D T pad f) (hN : 2 ≤ N) (H : Entries N) (n : ℕ) (j : Fin N) :
    IsClosed ((⋃ x ∈ lngA_Idx1 D H n j, lngA_C1 D H x) ∪ ⋃ x ∈ lngA_Idx2 D H n j, lngA_C2 D H x) :=
  ((lngA_Idx1_finite D hN H n j).isClosed_biUnion fun x _ => lngA_closed_C1 D hD H x).union
    ((lngA_Idx2_finite D hN H n j).isClosed_biUnion fun x _ => lngA_closed_C2 D hD H x)

lemma lngA_closed_marked (D : Block N) (hD : Physical D T pad f) (hN : 2 ≤ N) (H : Entries N) (n : ℕ) (j : Fin N) :
    IsClosed (Icc 0 D.tf ∩ {u | Marked D H n u j}) := by
  set U := (⋃ x ∈ lngA_Idx1 D H n j, lngA_C1 D H x) ∪ ⋃ x ∈ lngA_Idx2 D H n j, lngA_C2 D H x with hUdef
  have hU : IsClosed U := lngA_closed_U D hD hN H n j
  have hnn : ∀ u, u ∈ U → 0 ≤ u := by
    intro u hu
    obtain ⟨n', _, hc, _⟩ := (lngA_wit_iff_union D H n j u).2 hu
    exact hc.2.1
  have e1 : ∀ u, Marked D H n u j ↔ ∃ u' ≤ u, u' ∈ U := fun u =>
    (lngA_marked_iff D H n j u).trans (exists_congr fun u' => and_congr_right fun _ => lngA_wit_iff_union D H n j u')
  by_cases hne : U.Nonempty
  · have hbdd : BddBelow U := ⟨0, fun u hu => hnn u hu⟩
    have hm : sInf U ∈ U := hU.csInf_mem hne hbdd
    have e : Icc 0 D.tf ∩ {u | Marked D H n u j} = Icc 0 D.tf ∩ Ici (sInf U) := by
      ext u
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ici]
      constructor
      · rintro ⟨hI, hM⟩
        obtain ⟨u', hu', hU'⟩ := (e1 u).1 hM
        exact ⟨hI, (csInf_le hbdd hU').trans hu'⟩
      · rintro ⟨hI, hmu⟩
        exact ⟨hI, (e1 u).2 ⟨sInf U, hmu, hm⟩⟩
    rw [e]
    exact isClosed_Icc.inter isClosed_Ici
  · have e : Icc 0 D.tf ∩ {u | Marked D H n u j} = ∅ := by
      ext u
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro _ hM
      obtain ⟨u', _, hU'⟩ := (e1 u).1 hM
      exact hne ⟨u', hU'⟩
    rw [e]
    exact isClosed_empty

end ChaosF.Proofs
