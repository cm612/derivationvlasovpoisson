module

public import VPFPChaos.Tracking.X2.DCompCount

/-!
# X2: valid parent orderings and conversion of a grown tree into a parent code

A *parent code* for a `j`-element subset `S` containing `i` is a function
`q : Fin j → Fin j` on the canonical ordering of `S`.  It is *valid* if there is a
bijective enumeration `σ` of the non-root canonical indices such that every parent
index appears later in the enumeration (a leaf-removal ordering).  The type of valid
parent codes is a subtype of all functions `Fin j → Fin j`, hence has cardinal at most
`j^j`.  This file also converts a grown rooted tree on `S` into such a valid parent code.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- A valid leaf-removal ordering for a parent code on a subset `S`. -/
structure trkX2_ParentOrdering {N : ℕ} (S : Finset (Fin N)) (i : Fin N) (j : ℕ)
    (hcard : S.card = j) (q : Fin j → Fin j) where
  r0 : Fin j
  r0_eq : S.orderEmbOfFin hcard r0 = i
  σ : Fin (j - 1) → {k : Fin j // k ≠ r0}
  σ_bij : Function.Bijective σ
  parent_ok : ∀ t s : Fin (j - 1), s ≤ t → q (σ t).val ≠ (σ s).val

/-- A parent code is valid if it admits a leaf-removal ordering. -/
def trkX2_ValidParent {N : ℕ} (S : Finset (Fin N)) (i : Fin N) (j : ℕ)
    (hcard : S.card = j) (q : Fin j → Fin j) : Prop :=
  Nonempty (trkX2_ParentOrdering S i j hcard q)

/-- The canonical vertex of `k : Fin j` in the subset `S`. -/
noncomputable def trkX2_subsetVertex {N : ℕ} {S : Finset (Fin N)} {j : ℕ}
    (hcard : S.card = j) (k : Fin j) : Fin N :=
  S.orderEmbOfFin hcard k

/-- The ordered leaves of a valid parent code are distinct. -/
lemma trkX2_ParentOrdering.l_injective {N : ℕ} {S : Finset (Fin N)} {i : Fin N} {j : ℕ}
    {hcard : S.card = j} {q : Fin j → Fin j} (ord : trkX2_ParentOrdering S i j hcard q) :
    Function.Injective fun t : Fin (j - 1) =>
      trkX2_subsetVertex hcard (ord.σ t).val := by
  intro t s h
  have h' : (ord.σ t).val = (ord.σ s).val := by
    have := (S.orderEmbOfFin hcard).injective h
    simpa [trkX2_subsetVertex] using this
  have hσ : ord.σ t = ord.σ s := Subtype.ext h'
  exact ord.σ_bij.1 hσ

/-- A parent cannot occur among the previously removed leaves. -/
lemma trkX2_ParentOrdering.p_parent_ok {N : ℕ} {S : Finset (Fin N)} {i : Fin N} {j : ℕ}
    {hcard : S.card = j} {q : Fin j → Fin j} (ord : trkX2_ParentOrdering S i j hcard q) :
    ∀ t s : Fin (j - 1), s ≤ t →
      trkX2_subsetVertex hcard (q (ord.σ t).val) ≠
        trkX2_subsetVertex hcard (ord.σ s).val := by
  intro t s hst hEq
  have h' : q (ord.σ t).val = (ord.σ s).val :=
    (S.orderEmbOfFin hcard).injective hEq
  exact ord.parent_ok t s hst h'

/-- A grown rooted tree on `S` determines a valid parent code on the canonical ordering. -/
lemma trkX2_growth_to_valid_code {N j : ℕ} (hj : 2 ≤ j) {R : ℝ}
    (X : Fin N → Pos) (i : Fin N) {S : Finset (Fin N)} (hcard : S.card = j)
    (v : Fin j → Fin N) (hvmem : ∀ k, v k ∈ S) (hv0 : v ⟨0, by omega⟩ = i)
    (hvinj : Function.Injective v) (hsurj : ∀ x ∈ S, ∃ k, v k = x)
    (qvec : Fin (j - 1) → Fin j)
    (hqlt : ∀ t : Fin (j - 1), (qvec t).val < t.val + 1)
    (hqedge : ∀ t : Fin (j - 1),
      trkX2_edge R X (v ⟨t.val + 1, by omega⟩) (v (qvec t))) :
    ∃ q : Fin j → Fin j, Nonempty (trkX2_ParentOrdering S i j hcard q) ∧
      ∀ k : Fin j, trkX2_subsetVertex hcard k ≠ i →
        trkX2_dist X (trkX2_subsetVertex hcard k)
          (trkX2_subsetVertex hcard (q k)) ≤ R := by
  classical
  let z0 : Fin j := ⟨0, by omega⟩
  let e := S.orderIsoOfFin hcard
  let idx : Fin j → Fin j := fun k => e.symm ⟨v k, hvmem k⟩
  have h_idx : ∀ k, trkX2_subsetVertex hcard (idx k) = v k := by
    intro k
    rw [trkX2_subsetVertex, ← Finset.coe_orderIsoOfFin_apply S hcard (idx k)]
    let y : ↥S := ⟨v k, hvmem k⟩
    have h2 : e (idx k) = y := by
      change e (e.symm y) = y
      exact (e.toEquiv).apply_symm_apply y
    change ((e (idx k)).val) = v k
    rw [h2]
  have idx_inj : Function.Injective idx := by
    intro a b hab
    have h' : v a = v b := by
      rw [← h_idx a, ← h_idx b, hab]
    exact hvinj h'
  have idx_bij : Function.Bijective idx := by
    rw [Fintype.bijective_iff_injective_and_card idx]
    exact ⟨idx_inj, by simp⟩
  let posEquiv : Fin j ≃ Fin j := Equiv.ofBijective idx idx_bij
  have posEquiv_apply : ∀ k, posEquiv k = idx k := fun k => rfl
  let r0 : Fin j := idx z0
  have hr0_eq : trkX2_subsetVertex hcard r0 = i := by
    have h : trkX2_subsetVertex hcard r0 = v z0 := h_idx z0
    rw [h, hv0]
  let rev : Fin (j - 1) → Fin j := fun t => ⟨j - 1 - t.val, by omega⟩
  let prev : Fin (j - 1) → Fin (j - 1) := fun t => ⟨j - 2 - t.val, by omega⟩
  let predPos : Fin j → Fin (j - 1) := fun pos => ⟨pos.val - 1, by omega⟩
  let q : Fin j → Fin j := fun k =>
    let pos := posEquiv.symm k
    if h : pos.val = 0 then k else idx (qvec (predPos pos))
  let σ : Fin (j - 1) → {k : Fin j // k ≠ r0} := fun t =>
    ⟨idx (rev t), by
      intro h
      have h' : rev t = z0 := idx_inj (by simpa [r0] using h)
      have hval0 : (rev t).val = 0 := by rw [h']
      have hge : 1 ≤ (rev t).val := by dsimp [rev]; omega
      omega⟩
  have hσ_val : ∀ t, (σ t).val = idx (rev t) := fun t => rfl
  have hq_idx : ∀ (x k : Fin j), x.val ≠ 0 → idx x = k →
      q k = idx (qvec (predPos x)) := by
    intro x k hx0 hk
    have hpos : posEquiv.symm k = x := by
      rw [← hk]
      exact posEquiv.symm_apply_apply x
    simp only [q, hpos]
    rw [dif_neg hx0]
  have hqσ : ∀ t : Fin (j - 1), q (σ t).val = idx (qvec (prev t)) := by
    intro t
    have hrev0 : (rev t).val ≠ 0 := by dsimp [rev]; omega
    have h : q (idx (rev t)) = idx (qvec (predPos (rev t))) :=
      hq_idx (rev t) (idx (rev t)) hrev0 rfl
    have hpred : predPos (rev t) = prev t := by
      ext; dsimp [predPos, rev, prev]; omega
    rw [hpred] at h
    exact h
  -- injectivity and surjectivity of `σ`
  have hσ_inj : Function.Injective σ := by
    intro t s h
    have h1 : idx (rev t) = idx (rev s) := congrArg Subtype.val h
    have h2 : rev t = rev s := idx_inj h1
    have h3 : (rev t).val = (rev s).val := congrArg Fin.val h2
    ext
    dsimp [rev] at h3
    have ht := t.isLt
    have hs := s.isLt
    omega
  have hσ_surj : Function.Surjective σ := by
    intro k
    let pos := posEquiv.symm k.val
    have hidxpos : idx pos = k.val := by
      have := posEquiv.apply_symm_apply k.val
      simpa [posEquiv_apply] using this
    have hpos0 : pos.val ≠ 0 := by
      intro h0
      have hpos_eq0 : pos = z0 := Fin.ext h0
      have hkval : k.val = r0 := by rw [← hidxpos, hpos_eq0]
      exact k.2 hkval
    let t : Fin (j - 1) := ⟨j - 1 - pos.val, by omega⟩
    refine ⟨t, ?_⟩
    apply Subtype.ext
    rw [hσ_val]
    have hrev : rev t = pos := by
      ext
      dsimp [rev, t]
      omega
    rw [hrev, hidxpos]
  have hσ_bij : Function.Bijective σ := ⟨hσ_inj, hσ_surj⟩
  have hq_parent_ok : ∀ t s : Fin (j - 1), s ≤ t → q (σ t).val ≠ (σ s).val := by
    intro t s hst hEq
    rw [hqσ t, hσ_val s] at hEq
    have hpos_eq : qvec (prev t) = rev s := idx_inj hEq
    have hlt : (qvec (prev t)).val < (rev t).val := by
      have h1 := hqlt (prev t)
      have h2 : (prev t).val + 1 = (rev t).val := by
        dsimp [prev, rev]; omega
      omega
    have hs_le : (rev t).val ≤ (rev s).val := by
      dsimp [rev]
      have hle : s.val ≤ t.val := hst
      omega
    have : (qvec (prev t)).val < (rev s).val := lt_of_lt_of_le hlt hs_le
    rw [hpos_eq] at this
    exact lt_irrefl _ this
  have hord : trkX2_ParentOrdering S i j hcard q :=
    ⟨r0, hr0_eq, σ, hσ_bij, hq_parent_ok⟩
  refine ⟨q, ⟨hord⟩, ?_⟩
  intro k hk
  let pos := posEquiv.symm k
  have hidxpos : idx pos = k := by
    have := posEquiv.apply_symm_apply k
    simpa [posEquiv_apply] using this
  have hpos0 : pos.val ≠ 0 := by
    intro h0
    have hpos_eq0 : pos = z0 := Fin.ext h0
    have hkr : k = r0 := by rw [← hidxpos, hpos_eq0]
    apply hk
    rw [hkr]
    exact hr0_eq
  have hvertex_k : trkX2_subsetVertex hcard k = v pos := by
    rw [← hidxpos, h_idx pos]
  have hqk : q k = idx (qvec (predPos pos)) := hq_idx pos k hpos0 hidxpos
  have hvertex_parent : trkX2_subsetVertex hcard (q k) = v (qvec (predPos pos)) := by
    rw [hqk, h_idx]
  have hchild_idx : (⟨(predPos pos).val + 1, by omega⟩ : Fin j) = pos := by
    ext; dsimp [predPos]; omega
  have hedge := hqedge (predPos pos)
  rw [hchild_idx] at hedge
  have hdist := hedge.2
  simpa [trkX2_dist, hvertex_k, hvertex_parent] using hdist


/-- A valid parent code with all its edges present connects every vertex of `S` to `i`. -/
lemma trkX2_reach_of_valid_code {N j : ℕ} (hj : 2 ≤ j) {R : ℝ}
    (X : Fin N → Pos) {S : Finset (Fin N)} (i : Fin N) {hcard : S.card = j}
    {q : Fin j → Fin j} (hvalid : trkX2_ValidParent S i j hcard q)
    (hE : ∀ k : Fin j, trkX2_subsetVertex hcard k ≠ i →
      trkX2_dist X (trkX2_subsetVertex hcard k)
        (trkX2_subsetVertex hcard (q k)) ≤ R) :
    ∀ k : Fin j, trkX2_reach R X i (trkX2_subsetVertex hcard k) := by
  classical
  obtain ⟨ord⟩ := hvalid
  have hvertex_ne : ∀ a b : Fin j, a ≠ b →
      trkX2_subsetVertex hcard a ≠ trkX2_subsetVertex hcard b := by
    intro a b hab h
    exact hab ((S.orderEmbOfFin hcard).injective h)
  have hr0_vertex : trkX2_subsetVertex hcard ord.r0 = i := ord.r0_eq
  -- reachability of all non-root vertices, by strong induction on the reverse position
  have aux : ∀ m : ℕ, ∀ t : Fin (j - 1), j - 1 - t.val = m →
      trkX2_reach R X i (trkX2_subsetVertex hcard (ord.σ t).val) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro t ht
      by_cases hm0 : m = 0
      · subst hm0
        have := t.isLt
        omega
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        let k : Fin j := (ord.σ t).val
        have hk_ne_r0 : k ≠ ord.r0 := (ord.σ t).2
        have hk_neq_i : trkX2_subsetVertex hcard k ≠ i := by
          rw [← hr0_vertex]
          exact hvertex_ne k ord.r0 hk_ne_r0
        have hdist := hE k hk_neq_i
        by_cases hroot : q k = ord.r0
        · have hedgedist : trkX2_dist X (trkX2_subsetVertex hcard k)
              (trkX2_subsetVertex hcard (q k)) ≤ R := hdist
          have hedge : trkX2_edge R X (trkX2_subsetVertex hcard k) i := by
            refine ⟨hk_neq_i, ?_⟩
            simpa [trkX2_dist, hroot, hr0_vertex] using hedgedist
          exact Relation.ReflTransGen.single (trkX2_edge_symm hedge)
        · have hq_ne_r0 : q k ≠ ord.r0 := hroot
          obtain ⟨s, hs⟩ := ord.σ_bij.2 ⟨q k, hq_ne_r0⟩
          have hsval : (ord.σ s).val = q k := congrArg Subtype.val hs
          have hts : t < s := by
            rcases lt_or_ge t s with h | h
            · exact h
            · exfalso
              have hcontr := ord.parent_ok t s h
              rw [hsval] at hcontr
              exact hcontr rfl
          have hsm : j - 1 - s.val < m' + 1 := by
            have ht' := t.isLt
            have hs' := s.isLt
            have htsval : t.val < s.val := hts
            omega
          have hreach_s := ih (j - 1 - s.val) hsm s rfl
          have hedge : trkX2_edge R X
              (trkX2_subsetVertex hcard (ord.σ t).val)
              (trkX2_subsetVertex hcard (ord.σ s).val) := by
            refine ⟨hvertex_ne k (ord.σ s).val ?_, ?_⟩
            · rw [hsval]
              intro hkq
              exact (ord.parent_ok t t le_rfl) hkq.symm
            · have hdist' : trkX2_dist X (trkX2_subsetVertex hcard k)
                  (trkX2_subsetVertex hcard (q k)) ≤ R := hdist
              simpa [trkX2_dist, k, hsval] using hdist'
          exact Relation.ReflTransGen.tail hreach_s (trkX2_edge_symm hedge)
  have hnonroot : ∀ t : Fin (j - 1),
      trkX2_reach R X i (trkX2_subsetVertex hcard (ord.σ t).val) :=
    fun t => aux (j - 1 - t.val) t rfl
  intro k
  by_cases hk : k = ord.r0
  · rw [hk, hr0_vertex]
    exact Relation.ReflTransGen.refl
  · obtain ⟨t, ht⟩ := ord.σ_bij.2 ⟨k, hk⟩
    have htval : (ord.σ t).val = k := congrArg Subtype.val ht
    have := hnonroot t
    rwa [htval] at this

end VPFPChaos.Tracking.X2
