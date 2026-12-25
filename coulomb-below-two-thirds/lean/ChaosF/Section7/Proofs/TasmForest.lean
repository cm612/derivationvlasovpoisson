module

public import ChaosF.Section7.Proofs.ArrProbeIndependent
public import ChaosF.Section7.Proofs.TutAux

/-! # Column bound for a sparse pair event (prefix `tasm_`)

`tasm_forest`: if every fibre of the pair event `E` has mass `≤ N^(-1-c)` and `c M ≥ 2`, then off a small probability
there is a set `O` of at most `C p` labels such that **every** label `l` (also `l ∈ O`) has fewer than `M` partners
outside `O`.  (Greedy forest of stars: the edges of a forest are conditionally independent.  `tcl_star` gives this only
for `l ∉ O`.) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal
open Classical

/-- One new edge: if `A` does not depend on the mark `p`, the edge `(l, p)` costs the fibre bound. -/
theorem tasm_pi_edge {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ}
    (E : Set (α × α)) (hE : MeasurableSet E) (b : ℝ≥0∞) (hb : ∀ w : α, μ {w' | (w, w') ∈ E} ≤ b)
    (l p : Fin N) (hlp : l ≠ p) (A : Set (Fin N → α)) (hA : MeasurableSet A)
    (hind : ∀ (Z : Fin N → α) (x : α), Z ∈ A ↔ Function.update Z p x ∈ A) :
    (Measure.pi fun _ : Fin N => μ) (A ∩ {Z | (Z l, Z p) ∈ E}) ≤ b * (Measure.pi fun _ : Fin N => μ) A := by
  have hne : Nonempty α := μ.nonempty_of_neZero
  obtain ⟨x0⟩ := hne
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := p.isLt; omega⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) p
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) p
  obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq hlp
  have hsymm : ∀ (x : α) (v : Fin n → α), e.symm (x, v) = p.insertNth x v := fun x v => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  let A' : Set (Fin n → α) := {v | p.insertNth x0 v ∈ A}
  have hA' : MeasurableSet A' := by
    have : A' = (fun v => e.symm (x0, v)) ⁻¹' A := by
      ext v; simp [A', hsymm]
    rw [this]
    exact hA.preimage (e.symm.measurable.comp measurable_prodMk_left)
  have hiff : ∀ (x : α) (v : Fin n → α), p.insertNth x v ∈ A ↔ v ∈ A' := fun x v => by
    rw [hind _ x0, Fin.update_insertNth]
    rfl
  have key : ∀ S : Set (Fin (n + 1) → α), MeasurableSet S →
      (Measure.pi fun _ : Fin (n + 1) => μ) S =
        (μ.prod (Measure.pi fun _ : Fin n => μ)) (e.symm ⁻¹' S) := by
    intro S hS
    have hpre : e ⁻¹' (e.symm ⁻¹' S) = S := by
      ext w; simp
    have := he.measure_preimage (hS.preimage e.symm.measurable).nullMeasurableSet
    rw [hpre] at this
    exact this
  have hB : MeasurableSet {Z : Fin (n + 1) → α | (Z l, Z p) ∈ E} :=
    hE.preimage ((measurable_pi_apply l).prodMk (measurable_pi_apply p))
  have h1 : (Measure.pi fun _ : Fin (n + 1) => μ) A = (Measure.pi fun _ : Fin n => μ) A' := by
    rw [key A hA]
    have : e.symm ⁻¹' A = (univ : Set α) ×ˢ A' := by
      ext ⟨x, v⟩
      simp [hsymm, hiff]
    rw [this, Measure.prod_prod, measure_univ, one_mul]
  have hm : MeasurableSet (e.symm ⁻¹' (A ∩ {Z | (Z l, Z p) ∈ E})) := (hA.inter hB).preimage e.symm.measurable
  rw [key _ (hA.inter hB), h1, Measure.prod_apply_symm hm, ← lintegral_indicator_const hA' b]
  refine lintegral_mono fun v => ?_
  by_cases hv : v ∈ A'
  · rw [indicator_of_mem hv]
    refine (measure_mono fun x hx => ?_).trans (hb (v l'))
    have h2 : (e.symm (x, v) l, e.symm (x, v) p) ∈ E := hx.2
    rw [hsymm, ← hl', Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at h2
    exact h2
  · have : (fun x => (x, v)) ⁻¹' (e.symm ⁻¹' (A ∩ {Z | (Z l, Z p) ∈ E})) = ∅ := by
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro h
      rw [hsymm, hiff] at h
      exact absurd h hv
    rw [this]
    simp

/-- The edges of a forest listed so that every child is new: the product of the fibre bounds. -/
theorem tasm_pi_forest {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ}
    (E : Set (α × α)) (hE : MeasurableSet E) (b : ℝ≥0∞) (hb : ∀ w : α, μ {w' | (w, w') ∈ E} ≤ b) (K : ℕ)
    (g : Fin K → Fin N × Fin N)
    (hg : ∀ k, (g k).2 ≠ (g k).1 ∧ ∀ j < k, (g k).2 ≠ (g j).1 ∧ (g k).2 ≠ (g j).2) :
    (Measure.pi fun _ : Fin N => μ) {Z | ∀ k, (Z (g k).1, Z (g k).2) ∈ E} ≤ b ^ K := by
  induction K with
  | zero =>
    rw [pow_zero]
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin N => μ) := inferInstance
    exact prob_le_one
  | succ K ih =>
    obtain ⟨g', hg'⟩ : ∃ g' : Fin K → Fin N × Fin N, g' = fun k => g k.castSucc := ⟨_, rfl⟩
    have hA : MeasurableSet {Z : Fin N → α | ∀ k, (Z (g' k).1, Z (g' k).2) ∈ E} := by
      have : {Z : Fin N → α | ∀ k, (Z (g' k).1, Z (g' k).2) ∈ E} =
          ⋂ k, (fun Z : Fin N → α => (Z (g' k).1, Z (g' k).2)) ⁻¹' E := by
        ext Z; simp
      rw [this]
      exact MeasurableSet.iInter fun k => hE.preimage ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    have hset : {Z : Fin N → α | ∀ k, (Z (g k).1, Z (g k).2) ∈ E} =
        {Z : Fin N → α | ∀ k, (Z (g' k).1, Z (g' k).2) ∈ E} ∩
          {Z | (Z (g (Fin.last K)).1, Z (g (Fin.last K)).2) ∈ E} := by
      ext Z
      simp only [mem_setOf_eq, mem_inter_iff, hg']
      exact Fin.forall_fin_succ'
    rw [hset, pow_succ']
    refine (tasm_pi_edge μ E hE b hb _ _ (hg (Fin.last K)).1.symm _ hA ?_).trans (mul_le_mul_right ?_ b)
    · intro Z x
      have hfix : ∀ k, Function.update Z (g (Fin.last K)).2 x (g' k).1 = Z (g' k).1 ∧
          Function.update Z (g (Fin.last K)).2 x (g' k).2 = Z (g' k).2 := by
        intro k
        have h := (hg (Fin.last K)).2 k.castSucc (Fin.castSucc_lt_last k)
        rw [hg']
        exact ⟨Function.update_of_ne h.1.symm _ _, Function.update_of_ne h.2.symm _ _⟩
      simp only [mem_setOf_eq]
      exact forall_congr' fun k => by rw [(hfix k).1, (hfix k).2]
    · refine ih g' fun k => ?_
      rw [hg']
      exact ⟨(hg k.castSucc).1, fun j hj => (hg k.castSucc).2 j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hj)⟩

/-- A forest of `t` stars with `M` new children each. -/
def tasm_valid {N t M : ℕ} (c : Fin t → Fin N) (ch : Fin t → Fin M → Fin N) : Prop :=
  (∀ i m, ch i m ≠ c i) ∧ (∀ i m j m', (j < i ∨ (j = i ∧ m' ≠ m)) → ch i m ≠ ch j m') ∧
  (∀ i m j, j < i → ch i m ≠ c j)

/-- **Column bound** for a sparse pair event. -/
theorem tasm_forest (M : ℕ) (c : ℝ) (hM : 2 ≤ c * M) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N → ∀ (f : ℝ → Phase → ℝ) (t : ℝ) (E : Set (Phase × Phase)), MeasurableSet E →
      (∀ w : Phase, RepulsiveChaos.markLaw f t {w' | (w, w') ∈ E} ≤ ENNReal.ofReal ((N : ℝ) ^ (-1 - c))) →
      IsProbabilityMeasure (RepulsiveChaos.markLaw f t) →
      ∃ G : Set (Fin N → Phase), SampleGood a 1 (RepulsiveChaos.productLaw f t N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * likelihoodScale N ∧
          ∀ l, (Finset.univ.filter fun k => k ∉ O ∧ k ≠ l ∧ (Z l, Z k) ∈ E).card < M := by
  refine ⟨(a + 2) * ((M : ℝ) + 1), by positivity, fun N hN f t E hE hfib hprob => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  have hp1 : 1 ≤ likelihoodScale N := (tut_log_le_p N hN1).2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈a * likelihoodScale N⌉₊ + 1 := ⟨_, rfl⟩
  have hnlo : a * likelihoodScale N ≤ (n : ℝ) := by
    have := Nat.le_ceil (a * likelihoodScale N)
    rw [hn]; push_cast; linarith
  have hnup : (n : ℝ) ≤ (a + 2) * likelihoodScale N := by
    have := Nat.ceil_lt_add_one (mul_nonneg ha.le (zero_le_one.trans hp1))
    rw [hn]; push_cast
    nlinarith
  have hμeq : RepulsiveChaos.productLaw f t N = Measure.pi fun _ : Fin N => RepulsiveChaos.markLaw f t := rfl
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ≥0∞, b = ENNReal.ofReal ((N : ℝ) ^ (-1 - c)) := ⟨_, rfl⟩
  obtain ⟨Fo, hFo⟩ : ∃ Fo : ℕ → (Fin N → Phase) → Prop, Fo = fun s Z =>
      ∃ (cs : Fin s → Fin N) (ch : Fin s → Fin M → Fin N), tasm_valid cs ch ∧ ∀ i m, (Z (cs i), Z (ch i m)) ∈ E :=
    ⟨_, rfl⟩
  -- the probability of one forest
  have hone : ∀ (cs : Fin n → Fin N) (ch : Fin n → Fin M → Fin N), tasm_valid cs ch →
      RepulsiveChaos.productLaw f t N {Z | ∀ i m, (Z (cs i), Z (ch i m)) ∈ E} ≤ b ^ (n * M) := by
    intro cs ch hv
    obtain ⟨g, hg⟩ : ∃ g : Fin (n * M) → Fin N × Fin N, g = fun k =>
        (cs (finProdFinEquiv.symm k).1, ch (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := ⟨_, rfl⟩
    have hsub : {Z : Fin N → Phase | ∀ i m, (Z (cs i), Z (ch i m)) ∈ E} ⊆
        {Z | ∀ k, (Z (g k).1, Z (g k).2) ∈ E} := by
      intro Z hZ k
      rw [hg]
      exact hZ _ _
    rw [hμeq]
    refine (measure_mono hsub).trans (tasm_pi_forest _ E hE b (fun w => hbdef ▸ hfib w) _ g fun k => ?_)
    have hord : ∀ j < k, (finProdFinEquiv.symm j).1 < (finProdFinEquiv.symm k).1 ∨
        ((finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm k).1 ∧
          (finProdFinEquiv.symm j).2 ≠ (finProdFinEquiv.symm k).2) := by
      intro j hj
      have hne : finProdFinEquiv.symm j ≠ finProdFinEquiv.symm k :=
        fun h => hj.ne (finProdFinEquiv.symm.injective h)
      have hle : (finProdFinEquiv.symm j).1 ≤ (finProdFinEquiv.symm k).1 := by
        have e1 : ∀ x : Fin (n * M), ((finProdFinEquiv.symm x).1 : ℕ) = x.val / M := fun x => rfl
        rw [Fin.le_def, e1, e1]
        exact Nat.div_le_div_right (le_of_lt hj)
      rcases hle.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, fun h2 => hne (Prod.ext h h2)⟩
    rw [hg]
    refine ⟨hv.1 _ _, fun j hj => ⟨?_, ?_⟩⟩
    · rcases hord j hj with h | ⟨h, -⟩
      · exact hv.2.2 _ _ _ h
      · change ch _ _ ≠ cs (finProdFinEquiv.symm j).1
        rw [h]
        exact hv.1 _ _
    · exact hv.2.1 _ _ _ _ (hord j hj)
  -- the union bound
  have hB : RepulsiveChaos.productLaw f t N {Z | Fo n Z} ≤ ENNReal.ofReal (Real.exp (-(a * likelihoodScale N))) := by
    obtain ⟨V, hV⟩ : ∃ V : Finset ((Fin n → Fin N) × (Fin n → Fin M → Fin N)),
        V = Finset.univ.filter fun q => tasm_valid q.1 q.2 := ⟨_, rfl⟩
    have hsub : {Z | Fo n Z} ⊆ ⋃ q ∈ V, {Z | ∀ i m, (Z (q.1 i), Z (q.2 i m)) ∈ E} := by
      intro Z hZ
      rw [hFo] at hZ
      obtain ⟨cs, ch, hv, hm⟩ := hZ
      exact mem_iUnion₂.2 ⟨(cs, ch), by rw [hV]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, hm⟩
    have hcard : V.card ≤ N ^ n * (N ^ M) ^ n := by
      refine (Finset.card_le_univ _).trans (le_of_eq ?_)
      simp
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul V _ (b ^ (n * M)) fun q hq => ?_).trans ?_
    · rw [hV] at hq
      exact hone _ _ (Finset.mem_filter.1 hq).2
    rw [nsmul_eq_mul]
    refine (mul_le_mul_left (Nat.cast_le.2 hcard) _).trans ?_
    have hx : (0 : ℝ) ≤ (N : ℝ) ^ (-1 - c) := Real.rpow_nonneg hNpos.le _
    rw [hbdef, ← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have e1 : ((N ^ n * (N ^ M) ^ n : ℕ) : ℝ) * ((N : ℝ) ^ (-1 - c)) ^ (n * M) =
        (N : ℝ) ^ ((n : ℝ) * (1 - c * M)) := by
      have e0 : ((N ^ n * (N ^ M) ^ n : ℕ) : ℝ) = (N : ℝ) ^ ((n : ℝ) + (M : ℝ) * n) := by
        push_cast
        rw [← pow_mul, ← pow_add, ← Real.rpow_natCast]
        push_cast
        ring_nf
      have e2 : ((N : ℝ) ^ (-1 - c)) ^ (n * M) = (N : ℝ) ^ ((-1 - c) * ((n : ℝ) * M)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        push_cast
        ring_nf
      rw [e0, e2, ← Real.rpow_add hNpos]
      congr 1
      ring
    rw [e1]
    have h1 : (N : ℝ) ^ ((n : ℝ) * (1 - c * M)) ≤ (N : ℝ) ^ (-(n : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hNr ?_
      have := mul_le_mul_of_nonneg_left (show 1 - c * M ≤ -1 by linarith) (Nat.cast_nonneg (α := ℝ) n)
      linarith
    refine h1.trans ?_
    have hlog : 1 ≤ Real.log N := by
      rw [Real.le_log_iff_exp_le hNpos]
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN
      linarith [Real.exp_one_lt_d9]
    rw [Real.rpow_def_of_pos hNpos]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have : IsProbabilityMeasure (RepulsiveChaos.productLaw f t N) := by rw [hμeq]; infer_instance
  refine ⟨(toMeasurable (RepulsiveChaos.productLaw f t N) {Z | Fo n Z})ᶜ, ?_, fun Z hZ => ?_⟩
  · unfold SampleGood
    refine ⟨(measurableSet_toMeasurable _ _).compl, ?_⟩
    rw [compl_compl, measure_toMeasurable, one_mul, neg_mul]
    exact hB
  have hZB : ¬ Fo n Z := fun h => hZ (subset_toMeasurable _ _ h)
  have h0 : Fo 0 Z := by
    rw [hFo]
    exact ⟨Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = Nat.findGreatest (fun s => Fo s Z) n := ⟨_, rfl⟩
  have hsF : Fo s Z := hs ▸ Nat.findGreatest_spec (P := fun s => Fo s Z) (Nat.zero_le n) h0
  have hsn : s < n := by
    refine lt_of_le_of_ne (hs ▸ Nat.findGreatest_le n) fun h => ?_
    exact hZB (h ▸ hsF)
  have hsucc : ¬ Fo (s + 1) Z := by
    exact Nat.findGreatest_is_greatest (P := fun s => Fo s Z) (by omega : Nat.findGreatest (fun s => Fo s Z) n < s + 1)
      (by omega)
  rw [hFo] at hsF
  obtain ⟨cs, ch, hv, hm⟩ := hsF
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin N), O = Finset.univ.image cs ∪
      Finset.univ.image (fun q : Fin s × Fin M => ch q.1 q.2) := ⟨_, rfl⟩
  refine ⟨O, ?_, fun l => ?_⟩
  · have h1 : O.card ≤ s + s * M := by
      rw [hO]
      refine (Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans (by simp))
        (Finset.card_image_le.trans (by simp)))
    have h2 : (O.card : ℝ) ≤ (n : ℝ) * ((M : ℝ) + 1) := by
      have h3 : (O.card : ℝ) ≤ ((s + s * M : ℕ) : ℝ) := by exact_mod_cast h1
      have h4 : (s : ℝ) ≤ n := by exact_mod_cast hsn.le
      have h5 := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ (M : ℝ) + 1 by positivity)
      push_cast at h3
      linarith
    refine h2.trans ?_
    have := mul_le_mul_of_nonneg_right hnup (show (0 : ℝ) ≤ (M : ℝ) + 1 by positivity)
    linarith
  · by_contra hge
    obtain ⟨T', hsub', hcard'⟩ := Finset.exists_subset_card_eq (not_lt.1 hge)
    let g : Fin M → Fin N := fun r => (T'.equivFin.symm (Fin.cast hcard'.symm r)).1
    have hgmem : ∀ r, g r ∈ T' := fun r => (T'.equivFin.symm (Fin.cast hcard'.symm r)).2
    have ginj : Function.Injective g := by
      intro e e' h
      have h2 := congrArg Fin.val (T'.equivFin.symm.injective (Subtype.ext h))
      exact Fin.ext h2
    have hg : ∀ r, g r ∉ O ∧ g r ≠ l ∧ (Z l, Z (g r)) ∈ E := fun r =>
      (Finset.mem_filter.1 (hsub' (hgmem r))).2
    have hgc : ∀ r j, g r ≠ cs j := fun r j h =>
      (hg r).1 (hO ▸ Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, h.symm⟩))
    have hgch : ∀ r j m, g r ≠ ch j m := fun r j m h =>
      (hg r).1 (hO ▸ Finset.mem_union_right _ (Finset.mem_image.2 ⟨(j, m), Finset.mem_univ _, h.symm⟩))
    apply hsucc
    rw [hFo]
    refine ⟨Fin.snoc cs l, Fin.snoc ch g, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i m
      induction i using Fin.lastCases with
      | last => simpa using (hg m).2.1
      | cast i => simpa using hv.1 i m
    · intro i m j m' h
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last =>
          have hm' : m' ≠ m := by
            rcases h with h | ⟨-, h⟩
            exacts [absurd h (lt_irrefl _), h]
          simpa using ginj.ne hm'.symm
        | cast j => simpa using hgch m j m'
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rcases h with h | ⟨h, -⟩
          · exact absurd h (not_lt.2 (Fin.le_last _))
          · exact absurd h (Fin.castSucc_lt_last i).ne'
        | cast j =>
          simp only [Fin.snoc_castSucc]
          refine hv.2.1 i m j m' ?_
          simpa only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj] using h
    · intro i m j h
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd h (lt_irrefl _)
        | cast j => simpa using hgc m j
      | cast i =>
        induction j using Fin.lastCases with
        | last => exact absurd h (not_lt.2 (Fin.le_last _))
        | cast j =>
          simp only [Fin.snoc_castSucc]
          exact hv.2.2 i m j (Fin.castSucc_lt_castSucc_iff.1 h)
    · intro i m
      induction i using Fin.lastCases with
      | last => simpa using (hg m).2.2
      | cast i => simpa using hm i m

end ChaosF.Proofs
