module

public import ChaosF.Section3.Proofs.HistoryLocal

/-! # Part F, Section 3: continuity of the integrals along a physical path (FILE 2 of the history proof)

On `[0, tf]`, the forces `F u i j` (`i ≠ j`) are continuous, the integrands of `A`, `C` are integrable and their
primitives are continuous in the upper limit; `𝒜_j` and the sets `{u | c ≤ 𝒜_j(u)}` are closed. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology
open scoped ENNReal

/-! ### The force -/

section Force

lemma coreForce_contAt {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {ε : ℝ} (hε : 0 < ε) {x : Pos}
    (hx : x ≠ 0) : ContinuousAt (coreForce ζ ε) x := by
  have hr : 0 < ‖x‖ / ε := div_pos (norm_pos_iff.2 hx) hε
  have hζc : ContinuousAt ζ (‖x‖ / ε) := hζ.continuousAt (Ici_mem_nhds hr)
  have hg : ContinuousAt (coreProfile ζ) (‖x‖ / ε) := by
    unfold coreProfile
    refine ContinuousAt.add (ContinuousAt.mul hζc ?_) (ContinuousAt.mul (continuousAt_const.sub hζc) ?_)
    · exact continuousAt_id.rpow_const (Or.inl hr.ne')
    · exact continuousAt_id.rpow_const (Or.inl hr.ne')
  have hr' : ContinuousAt (fun y : Pos => ‖y‖ / ε) x := (continuous_norm.div_const ε).continuousAt
  have hprof : ContinuousAt (fun y : Pos => coreProfile ζ (‖y‖ / ε)) x :=
    ContinuousAt.comp (f := fun y : Pos => ‖y‖ / ε) hg hr'
  have hcf : ContinuousAt (fun y : Pos => (ε ^ (-2 : ℝ) * coreProfile ζ (‖y‖ / ε)) • (‖y‖⁻¹ • y)) x :=
    (continuousAt_const.mul hprof).smul
      ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id)
  refine hcf.congr ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  simp [coreForce, hy]

lemma pairF_contOn {ζ : ℝ → ℝ} {ε : ℝ} {N : ℕ} (hζ : ContinuousOn ζ (Ici 0)) (hε : 0 < ε)
    (γ : ℝ → Config N) (K : Set ℝ) (hγ : ∀ i, ContinuousOn (fun u => (γ u i).1) K)
    (hdist : ∀ t ∈ K, ∀ i k, i ≠ k → (γ t i).1 ≠ (γ t k).1) (i k : Fin N) :
    ContinuousOn (fun u => Sparse.pairF ζ ε (γ u) i k) K := by
  by_cases hik : i = k
  · subst hik
    have h0 : (fun u => Sparse.pairF ζ ε (γ u) i i) = fun _ => 0 := by
      funext u
      simp [Sparse.pairF, coreForce]
    rw [h0]
    exact continuousOn_const
  · intro t ht
    have hx : ContinuousWithinAt (fun u => (γ u i).1 - (γ u k).1) K t := (hγ i t ht).sub (hγ k t ht)
    have hne : (γ t i).1 - (γ t k).1 ≠ 0 := sub_ne_zero.2 (hdist t ht i k hik)
    have hc0 : ContinuousAt (coreForce ζ ε) ((γ t i).1 - (γ t k).1) := coreForce_contAt hζ hε hne
    have hcf := ContinuousAt.comp_continuousWithinAt (f := fun u => (γ u i).1 - (γ u k).1) hc0 hx
    exact continuousWithinAt_const.mul hcf.norm

end Force

/-! ### Integrability of the filtered sums -/

section Integrable

variable {N : ℕ}

lemma sum_filter_mem (s : Finset (Fin N)) (q : Fin N → Prop) [DecidablePred q] (f : Fin N → ℝ) :
    ∑ i ∈ s.filter q, f i = ∑ i ∈ Finset.univ.filter (fun i => i ∈ s ∧ q i), f i := by
  congr 1
  ext i
  simp [and_comm]

lemma integrableOn_filter_sum {a b : ℝ} (F : ℝ → Fin N → ℝ) (P : ℝ → Fin N → Prop)
    (hF : ∀ i, ContinuousOn (fun u => F u i) (Icc a b))
    (hP : ∀ i, MeasurableSet (Icc a b ∩ {u | P u i})) :
    IntegrableOn (fun u => ∑ i ∈ Finset.univ.filter (fun i => P u i), F u i) (Icc a b) := by
  have hfun : (fun u => ∑ i ∈ Finset.univ.filter (fun i => P u i), F u i) =
      fun u => ∑ i, if P u i then F u i else 0 := by
    funext u
    rw [Finset.sum_filter]
  rw [hfun]
  refine integrable_finsetSum _ fun i _ => ?_
  have hI : IntegrableOn (fun u => F u i) (Icc a b) volume := ContinuousOn.integrableOn_Icc (hF i)
  have h1 := hI.indicator (hP i)
  refine h1.congr_fun ?_ measurableSet_Icc
  intro u hu
  by_cases h : P u i <;> simp [Set.indicator, h, hu]

end Integrable


/-! ### The maximum over a finite group -/

section MaxFinset

lemma le_sSup_finset_iff {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) (c : ℝ) :
    c ≤ sSup (f '' (s : Set α)) ↔ ∃ k ∈ s, c ≤ f k := by
  have hfin : (f '' (s : Set α)).Finite := (s.finite_toSet).image f
  have hne : (f '' (s : Set α)).Nonempty := ((Finset.coe_nonempty.2 hs).image f)
  constructor
  · intro h
    obtain ⟨k, hk, hkeq⟩ := hne.csSup_mem hfin
    exact ⟨k, hk, by rw [hkeq]; exact h⟩
  · rintro ⟨k, hk, hck⟩
    exact hck.trans (le_csSup hfin.bddAbove ⟨k, hk, rfl⟩)

lemma sSup_finset_le_iff {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) (c : ℝ) :
    sSup (f '' (s : Set α)) ≤ c ↔ ∀ k ∈ s, f k ≤ c := by
  have hfin : (f '' (s : Set α)).Finite := (s.finite_toSet).image f
  have hne : (f '' (s : Set α)).Nonempty := ((Finset.coe_nonempty.2 hs).image f)
  constructor
  · intro h k hk
    exact (le_csSup hfin.bddAbove ⟨k, hk, rfl⟩).trans h
  · intro h
    exact csSup_le hne (by rintro x ⟨k, hk, rfl⟩; exact h k hk)

end MaxFinset

/-! ### History-dependent facts -/

section HistFacts

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

lemma block_eps_pos (D : Block N) (hN : 2 ≤ N) : 0 < D.ε := by
  unfold Block.ε coreRadius
  exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _

lemma phys_gamma (D : Block N) (hD : D.Physical T pad f) (i : Fin N) :
    ContinuousOn (fun u => (D.γ u i).1) (Icc 0 D.tf) :=
  fun t ht => (hD.system.position i (Finset.mem_univ _) t ht).continuousWithinAt

lemma phys_dist (D : Block N) (hD : D.Physical T pad f) :
    ∀ t ∈ Icc 0 D.tf, ∀ i k, i ≠ k → (D.γ t i).1 ≠ (D.γ t k).1 :=
  fun t ht i k hik => hD.system.distinct t ht i (Finset.mem_univ _) k (Finset.mem_univ _) hik

lemma phys_F (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (i k : Fin N) :
    ContinuousOn (fun u => D.F u i k) (Icc 0 D.tf) :=
  pairF_contOn hD.cut.smooth.continuousOn (block_eps_pos D hN) D.γ _ (phys_gamma D hD) (phys_dist D hD) i k

lemma mem_cur_meas (D : Block N) (H : Entries N) (k : Fin N) : MeasurableSet {u | k ∈ H.cur D u} := by
  have e : {u | k ∈ H.cur D u} = {_u | k ∈ D.O} ∪ ⋃ n : ℕ, {u | n < H.len ∧ k ∈ D.grp (H.rep n) ∧ H.time n ≤ u} := by
    ext u
    simp only [Entries.cur, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
      mem_setOf_eq, mem_union, mem_iUnion]
    constructor
    · rintro (h | ⟨n, ⟨hn, hu⟩, hk⟩)
      · exact Or.inl h
      · exact Or.inr ⟨n, hn, hk, hu⟩
    · rintro (h | ⟨n, hn, hk, hu⟩)
      · exact Or.inl h
      · exact Or.inr ⟨n, ⟨hn, hu⟩, hk⟩
  rw [e]
  refine MeasurableSet.union (MeasurableSet.const _) (MeasurableSet.iUnion fun n => ?_)
  by_cases h : n < H.len ∧ k ∈ D.grp (H.rep n)
  · have : {u | n < H.len ∧ k ∈ D.grp (H.rep n) ∧ H.time n ≤ u} = Ici (H.time n) := by
      ext u; simp [h.1, h.2]
    rw [this]; exact measurableSet_Ici
  · have : {u | n < H.len ∧ k ∈ D.grp (H.rep n) ∧ H.time n ≤ u} = ∅ := by
      ext u; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]; tauto
    rw [this]; exact MeasurableSet.empty

lemma closed_r (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (k j : Fin N) (c : ℝ) :
    IsClosed (Icc 0 D.tf ∩ {u | D.r u k j ≤ c}) := by
  have hf : ContinuousOn (fun u => D.r u k j) (Icc 0 D.tf) :=
    ((phys_gamma D hD k).sub (phys_gamma D hD j)).norm
  exact hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic

lemma meas_pred (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N) (i j : Fin N) (c : ℝ) :
    MeasurableSet (Icc 0 D.tf ∩ {u | i ∈ H.cur D u ∧ (i ≠ j ∧ D.r u i j ≤ c)}) := by
  have e : Icc 0 D.tf ∩ {u | i ∈ H.cur D u ∧ (i ≠ j ∧ D.r u i j ≤ c)} =
      ((Icc 0 D.tf ∩ {u | i ∈ H.cur D u}) ∩ (Icc 0 D.tf ∩ {u | D.r u i j ≤ c})) ∩ {_u | i ≠ j} := by
    ext u
    simp only [mem_inter_iff, mem_setOf_eq]
    tauto
  rw [e]
  exact ((measurableSet_Icc.inter (mem_cur_meas D H i)).inter
    (closed_r D hD hN i j c).measurableSet).inter (MeasurableSet.const _)

lemma A_integrable (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N) (j : Fin N) :
    IntegrableOn (fun u => ∑ i ∈ (H.cur D u).filter (fun i => i ≠ j ∧ D.r u i j ≤ D.bj j), D.F u i j)
      (Icc 0 D.tf) := by
  have hfun : (fun u => ∑ i ∈ (H.cur D u).filter (fun i => i ≠ j ∧ D.r u i j ≤ D.bj j), D.F u i j) =
      fun u => ∑ i ∈ Finset.univ.filter (fun i => i ∈ H.cur D u ∧ (i ≠ j ∧ D.r u i j ≤ D.bj j)), D.F u i j := by
    funext u
    have hs : Finset.univ.filter (fun i => i ∈ H.cur D u ∧ (i ≠ j ∧ D.r u i j ≤ D.bj j)) =
        (H.cur D u).filter (fun i => i ≠ j ∧ D.r u i j ≤ D.bj j) := by
      ext i
      simp [and_comm]
    rw [hs]
  rw [hfun]
  convert integrableOn_filter_sum (fun u i => D.F u i j)
    (fun u i => i ∈ H.cur D u ∧ (i ≠ j ∧ D.r u i j ≤ D.bj j))
    (fun i => phys_F D hD hN i j) (fun i => meas_pred D hD hN H i j (D.bj j)) using 3 <;> ext i <;> simp [and_comm]

lemma entry_nonneg (D : Block N) (htf : 0 ≤ D.tf) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (j : Fin N) : 0 ≤ H.entry D j := by
  unfold Entries.entry
  split_ifs with h
  · exact le_refl 0
  · apply Real.sInf_nonneg
    intro x hx
    rcases hx with hx | ⟨i, hi, _, rfl⟩
    · rw [mem_singleton_iff.1 hx]; linarith
    · exact (hrange i hi).1


lemma prim_comp (D : Block N) (htf : 0 ≤ D.tf) {g : ℝ → ℝ} (hg : IntegrableOn g (Icc 0 D.tf))
    (e : ℝ) (he : 0 ≤ e) : ContinuousOn (fun v => ∫ u in (0 : ℝ)..(min v e), g u) (Icc 0 D.tf) := by
  have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := D.tf)
    (f := g) (by rw [uIcc_of_le htf]; exact hg)
  rw [uIcc_of_le htf] at hp
  have hmin : ContinuousOn (fun v => min v e) (Icc 0 D.tf) := (continuous_id.min continuous_const).continuousOn
  have hmaps : MapsTo (fun v => min v e) (Icc 0 D.tf) (Icc 0 D.tf) := by
    intro v hv
    exact ⟨le_min hv.1 he, (min_le_left _ _).trans hv.2⟩
  exact hp.comp hmin hmaps

lemma A_contOn (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (j : Fin N) :
    ContinuousOn (fun v => H.A D v j) (Icc 0 D.tf) := by
  have htf : 0 ≤ D.tf := hD.range.1
  exact prim_comp D htf (A_integrable D hD hN H j) (H.entry D j) (entry_nonneg D htf H hrange j)

lemma closed_amax (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (j : Fin N) (c : ℝ) :
    IsClosed (Icc 0 D.tf ∩ {u | c ≤ H.Amax D u j}) := by
  have hne : (D.grp j).Nonempty := ⟨j, grp_self D j⟩
  have hset : Icc 0 D.tf ∩ {u | c ≤ H.Amax D u j} =
      ⋃ k ∈ D.grp j, (Icc 0 D.tf ∩ {u | c ≤ H.A D u k}) := by
    ext u
    simp only [mem_inter_iff, mem_setOf_eq, mem_iUnion, exists_prop]
    unfold Entries.Amax
    constructor
    · rintro ⟨hu, hc⟩
      obtain ⟨k, hk, hck⟩ := (le_sSup_finset_iff (D.grp j) hne (fun i => H.A D u i) c).1 hc
      exact ⟨k, hk, hu, hck⟩
    · rintro ⟨k, hk, hu, hck⟩
      exact ⟨hu, (le_sSup_finset_iff (D.grp j) hne (fun i => H.A D u i) c).2 ⟨k, hk, hck⟩⟩
  rw [hset]
  apply isClosed_biUnion_finset
  intro k _
  exact (A_contOn D hD hN H hrange k).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici

lemma meas_disp (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (j i : Fin N) :
    MeasurableSet (Icc 0 D.tf ∩ {u | H.Displaced D u i ∧ i ∉ D.grp j ∧ D.r u i j ≤ sc eb N}) := by
  have e : Icc 0 D.tf ∩ {u | H.Displaced D u i ∧ i ∉ D.grp j ∧ D.r u i j ≤ sc eb N} =
      ((Icc 0 D.tf ∩ {u | i ∈ H.cur D u}ᶜ) ∩ (Icc 0 D.tf ∩ {u | D.δ₀ i ≤ H.Amax D u i}) ∩
        (Icc 0 D.tf ∩ {u | D.r u i j ≤ sc eb N})) ∩ {_u | D.kind i ≠ .secondary ∧ i ∉ D.grp j} := by
    ext u
    simp only [mem_inter_iff, mem_setOf_eq, mem_compl_iff, Entries.Displaced, mem_Icc]
    tauto
  rw [e]
  exact ((((measurableSet_Icc.inter (mem_cur_meas D H i).compl).inter
    (closed_amax D hD hN H hrange i (D.δ₀ i)).measurableSet).inter
    (closed_r D hD hN i j (sc eb N)).measurableSet)).inter (MeasurableSet.const _)

lemma Cimp_contOn (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (j : Fin N) :
    ContinuousOn (fun v => H.Cimp D v j) (Icc 0 D.tf) := by
  have htf : 0 ≤ D.tf := hD.range.1
  have hg : IntegrableOn (fun u => ∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i ∧ i ∉ D.grp j ∧
      D.r u i j ≤ sc eb N), D.F u i j) (Icc 0 D.tf) := by
    convert integrableOn_filter_sum (fun u i => D.F u i j)
      (fun u i => H.Displaced D u i ∧ i ∉ D.grp j ∧ D.r u i j ≤ sc eb N)
      (fun i => phys_F D hD hN i j) (fun i => meas_disp D hD hN H hrange j i) using 3 <;> ext i <;> simp
  exact prim_comp D htf hg (H.entry D j) (entry_nonneg D htf H hrange j)

end HistFacts

end ChaosF.Proofs
