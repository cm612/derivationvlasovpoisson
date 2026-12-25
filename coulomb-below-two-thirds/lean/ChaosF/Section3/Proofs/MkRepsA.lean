module

public import ChaosF.Section3.Proofs.MkFirst
public import ChaosF.Section3.Proofs.SparseLevel

/-! # Part F, Section 3: representatives of the marked labels (FILE MkRepsA, prefix `mkr_`)

* `mkr_near_mono`: `near` is monotone in the set of labels.
* `mkr_before_mono`: `before` is monotone in the entry number.
* `mkr_cover`: a label marked on a prefix `(n, t)` is marked first at a time `τ ∈ [0, t]`, and there
  it is crowded for one of the two families, with a centre `c` of the family and the mark `z_j` near `c`.
* `mkr_fiber`: the labels of a finite set with centres in `S` number at most `#S` times the fibre bound.
* `mkr_pick`: a choice of times for the centres.
* `mkr_level`: before the first mark time, the level at the centre is at most `12 V`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology S3

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- `near` is monotone in the set of labels. -/
lemma mkr_near_mono {A B : Finset (Fin N)} (h : A ⊆ B) (H a t ρ : ℝ) (c : Phase) (Z : Config N) :
    ((Sparse.near A H a t ρ c Z).card : ℝ) ≤ ((Sparse.near B H a t ρ c Z).card : ℝ) := by
  unfold Sparse.near
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- `before` is monotone in the entry number. -/
lemma mkr_before_mono (D : Block N) (H : Entries N) {n n' : ℕ} (h : n' ≤ n) :
    H.before D n' ⊆ H.before D n := by
  unfold Entries.before
  refine Finset.union_subset_union (subset_refl _) (Finset.biUnion_subset_biUnion_of_subset_left _ ?_)
  intro i hi
  rw [Finset.mem_range] at hi ⊢
  exact lt_min (lt_of_lt_of_le hi (min_le_left _ _) |>.trans_le (le_refl _) |> fun h' => lt_of_lt_of_le h' h)
    (lt_of_lt_of_le hi (min_le_right _ _))

/-- The fibres of a centre map on a finite set: the set `J` is covered by `#S` fibres, each of
size at most `M`. -/
lemma mkr_fiber {ι : Type*} [DecidableEq ι] (J : Finset ι) (cen : ι → Phase) (M : ℝ)
    (hfib : ∀ c : Phase, ((J.filter fun j => cen j = c).card : ℝ) ≤ M) :
    (J.card : ℝ) ≤ ((J.image cen).card : ℝ) * M := by
  rw [Finset.card_eq_sum_card_image cen J]
  push_cast
  calc ∑ a ∈ J.image cen, ((J.filter fun j => cen j = a).card : ℝ)
      ≤ ∑ a ∈ J.image cen, M := Finset.sum_le_sum fun c _ => hfib c
    _ = ((J.image cen).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Choice of one representative label, hence one time, for each centre of a finite set of labels. -/
lemma mkr_pick {ι : Type*} (J : Finset ι) (cen : ι → Phase) (τf : ι → ℝ) :
    ∃ τ : Phase → ℝ, ∀ c ∈ J.image cen, ∃ j ∈ J, cen j = c ∧ τ c = τf j := by
  classical
  refine ⟨fun c => if h : ∃ j ∈ J, cen j = c then τf h.choose else 0, fun c hc => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc
  have h : ∃ j' ∈ J, cen j' = cen j := ⟨j, hj, rfl⟩
  have hs := h.choose_spec
  refine ⟨h.choose, hs.1, hs.2, ?_⟩
  simp only [dif_pos h]

/-- First family: the label `j` is crowded at the time `τ` (its first marking time) by the centre `c` of size `V ≤ R₁`
in the form used by `mk_small` and `mk_large1`. -/
def K1 (D : Block N) (H : Entries N) (n : ℕ) (t V : ℝ) (j : Fin N) (c : Phase) (τ : ℝ) : Prop :=
  τ ∈ Icc 0 t ∧ (∀ u < τ, ¬ H.Marked D n u j) ∧ Sparse.IsLattice V c ∧
    D.par.crowd N V ≤ ((Sparse.near (H.before D n) D.par.H 0 τ (10 * V) c (D.γ τ)).card : ℝ) ∧
    ‖Sparse.mark D.par.H 0 0 (D.γ 0 j) - c‖ ≤ 10000 * V

/-- Second family: the label `j` is crowded at the time `τ` on the slab `l · H_V` by the centre `c`. -/
def K2 (D : Block N) (H : Entries N) (n : ℕ) (t V : ℝ) (l : ℕ) (j : Fin N) (c : Phase) (τ : ℝ) : Prop :=
  τ ∈ Icc 0 t ∧ (∀ u < τ, ¬ H.Marked D n u j) ∧ Sparse.IsLattice V c ∧
    τ ∈ Icc ((l : ℝ) * D.par.HV N V) ((l : ℝ) * D.par.HV N V + D.par.HV N V) ∧
    D.par.crowd N V ≤ ((Sparse.near (H.before D n) (D.par.HV N V) ((l : ℝ) * D.par.HV N V) τ
      (Sparse.bigRadius N V) c (D.γ τ)).card : ℝ) ∧
    ‖Sparse.mark (D.par.HV N V) ((l : ℝ) * D.par.HV N V) 0 (D.γ 0 j) - c‖ ≤ 10000 * logScale N ^ 2 * V

/-- **Cover.** A label marked on the prefix `(n, t)` has a first marking time `τ ∈ [0, t]`, and at that
time it belongs to a class of the first family (with `V ≤ R₁`) or of the second family (with `V > R₁/L⁵`). -/
theorem mkr_cover (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (n : ℕ) {t : ℝ}
    (hP : H.Prefix D n t) (j : Fin N) (hm : H.Marked D n t j) :
    ∃ τ : ℝ, (∀ u < τ, ¬ H.Marked D n u j) ∧ τ ∈ Icc 0 t ∧
      ((∃ V c, D.par.IsSize N V ∧ V ≤ D.par.R1 N ∧ K1 D H n t V j c τ) ∨
        (∃ V c l, D.par.IsSize N V ∧ D.par.R1 N / logScale N ^ 5 < V ∧ K2 D H n t V l j c τ)) := by
  have ht0 : 0 ≤ t := hP.1.2.1
  have htf : t ≤ D.tf := hP.1.2.2.1
  obtain ⟨τ, hτ, hMτ, hmin⟩ := mk_first D H hD hN n ht0 htf j hm
  refine ⟨τ, hmin, hτ, ?_⟩
  obtain ⟨n', hn', u', hu', hcur, V, c, hV, hlat, hfam⟩ := hMτ
  have hu : u' = τ := by
    by_contra hne
    exact hmin u' (lt_of_le_of_ne hu' hne) ⟨n', hn', u', le_rfl, hcur, V, c, hV, hlat, hfam⟩
  subst hu
  rcases hfam with ⟨hVR, hcr, hz⟩ | ⟨hVR, l, hI, hcr, hz⟩
  · exact Or.inl ⟨V, c, hV, hVR, hτ, hmin, hlat,
      hcr.trans (mkr_near_mono (mkr_before_mono D H hn') _ _ _ _ _ _), hz⟩
  · exact Or.inr ⟨V, c, l, hV, hVR, hτ, hmin, hlat, hI,
      hcr.trans (mkr_near_mono (mkr_before_mono D H hn') _ _ _ _ _ _), hz⟩

/-- A size is at least `Wr`. -/
lemma mkr_size_ge (P : Sparse.Params) (hW : 0 ≤ P.Wr) {V : ℝ} (hV : P.IsSize N V) : P.Wr ≤ V := by
  obtain ⟨l, hl, -⟩ := hV
  rw [hl]
  have h1 : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  nlinarith

/-- **Level before the first mark.** For `u < τ`, the level at the centre `c` of a first-family class is at most `12 V`. -/
lemma mkr_level_bound (D : Block N) (H : Entries N) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (n : ℕ) {t : ℝ} (hP : H.Prefix D n t) {c₁ C₁ : ℝ} {m : ℕ} (hA : D.par.Admissible N c₁ C₁ m)
    (hL : 3 ≤ logScale N ^ 2) (j : Fin N) {V τ : ℝ} {c : Phase} (hK : K1 D H n t V j c τ)
    (hWr : D.par.Wr ≤ V) (hV0 : 0 ≤ V) (u : ℝ) (hu : u < τ) :
    Sparse.level D.par (H.before D n) (H.entry D) D.γ u c ≤ 12 * V := by
  have htτ : τ ≤ t := hK.1.2
  have hz := mk_level D H hH hD hN hP.1 j htτ hK.2.1 u hu
  have hut : u ≤ 2 * D.par.H := by
    have h1 : t ≤ D.tf := hP.1.2.2.1
    have h2 : D.tf ≤ 2 * sc eH N := hD.range.2
    have h3 : D.par.H = sc eH N := rfl
    rw [h3]
    linarith [hu, htτ, hK.1.1]
  have hlip := sl_lip D.par (H.before D n) (H.entry D) D.γ c₁ C₁ m hA hN hL u hut c
    (Sparse.mark D.par.H 0 0 (D.γ 0 j))
  have h1 := (abs_sub_le_iff.1 hlip).1
  have h2 := hK.2.2.2.2
  rw [norm_sub_rev] at h1
  linarith

/-- **One first-family class.** Let `J` be a finite set of labels, each with a centre `cen j` and a time
`τf j` satisfying `K1` at the size `V ≤ R₁`. Assume the `mk_small` bound (`hsm`, for `V ≤ R_flat`) and
the `mk_large1` bound (`hlg`, for `V ≥ R_flat`) for the centres chosen as in `mkr_pick`, and the fibre
bound `hfib`. Then `#J · n(V) ≤ (2 C_s + C_l) k M`. -/
theorem mkr_class1 (D : Block N) (H : Entries N) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (n : ℕ) {t : ℝ} (hP : H.Prefix D n t) {c₁ C₁ : ℝ} {m : ℕ} (hA : D.par.Admissible N c₁ C₁ m)
    (hL : 3 ≤ logScale N ^ 2) (V : ℝ) (hV : D.par.IsSize N V) (hVR : V ≤ D.par.R1 N)
    (J : Finset (Fin N)) (cen : Fin N → Phase) (τf : Fin N → ℝ)
    (hJ : ∀ j ∈ J, K1 D H n t V j (cen j) (τf j))
    (Cs Cl M : ℝ) (hCs : 0 ≤ Cs) (hCl : 0 ≤ Cl) (hM : 0 ≤ M)
    (hsm : V ≤ D.par.Rflat N → ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
      (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧ τ c ∈ Icc 0 t ∧
        D.par.crowd N V ≤ ((Sparse.near (H.before D n) D.par.H 0 (τ c) (10 * V) c (D.γ (τ c))).card : ℝ) ∧
        ∀ u, 0 ≤ u → u < τ c → Sparse.level D.par (H.before D n) (H.entry D) D.γ u c ≤ 12 * V) →
      (𝒞.card : ℝ) * D.par.crowd N V ≤
        Cs * (D.k + Sparse.sparseSum D.ζ D.par (H.before D n) (H.entry D) D.γ t (logScale N * D.par.Rflat N)))
    (hlg : D.par.Rflat N ≤ V → ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
      (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧ τ c ∈ Icc 0 t ∧
        D.par.crowd N V ≤ ((Sparse.near (H.before D n) D.par.H 0 (τ c) (10 * V) c (D.γ (τ c))).card : ℝ)) →
      (𝒞.card : ℝ) * D.par.crowd N V ≤ Cl * D.k)
    (hSp : V ≤ D.par.Rflat N → Sparse.sparseSum D.ζ D.par (H.before D n) (H.entry D) D.γ t
      (logScale N * D.par.Rflat N) ≤ D.k)
    (hfib : ∀ c : Phase, ((J.filter fun j => cen j = c).card : ℝ) ≤ M) :
    (J.card : ℝ) * D.par.crowd N V ≤ (2 * Cs + Cl) * D.k * M := by
  obtain ⟨hp, hk1, -, -, hWr0, hW0⟩ := hA.pos
  have hWr : 0 ≤ D.par.Wr := hWr0.le
  have hVWr : D.par.Wr ≤ V := mkr_size_ge D.par hWr hV
  have hV0 : 0 ≤ V := hWr.trans hVWr
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsup : 0 < D.par.sup N := ChaosF.Proofs.sup_pos D.par hNr hW0 hp
  have hR0 : 0 < D.par.R0 N := by
    unfold Sparse.Params.R0
    have hk : (0 : ℝ) < D.k := by linarith [(show (1 : ℝ) ≤ D.k from hk1)]
    exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hNr _) hk) (pow_pos hsup 2)) hWr0
  have hcrowd : 0 ≤ D.par.crowd N V := ChaosF.Proofs.crowd_nonneg D.par hNr hsup hR0 hW0 hV0
  have hk : 0 ≤ D.k := by linarith [(show (1 : ℝ) ≤ D.k from hk1)]
  obtain ⟨τ', hτ'⟩ := mkr_pick J cen τf
  have hcov := mkr_fiber J cen M hfib
  have hbound : ((J.image cen).card : ℝ) * D.par.crowd N V ≤ (2 * Cs + Cl) * D.k := by
    by_cases hR : V ≤ D.par.Rflat N
    · have hs := hsm hR (J.image cen) τ' (by
        intro c hc
        obtain ⟨j, hj, hcj, hτc⟩ := hτ' c hc
        obtain ⟨hK1, hK2, hK3, hK4, hK5⟩ := hJ j hj
        subst hcj
        refine ⟨hK3, ?_, ?_, ?_⟩
        · rw [hτc]; exact hK1
        · rw [hτc]; exact hK4
        · intro u hu0 hu
          rw [hτc] at hu
          exact mkr_level_bound D H hH hD hN n hP hA hL j (hJ j hj) hVWr hV0 u hu)
      have hsp := hSp hR
      nlinarith
    · have hR' : D.par.Rflat N ≤ V := le_of_lt (not_le.1 hR)
      have hl := hlg hR' (J.image cen) τ' (by
        intro c hc
        obtain ⟨j, hj, hcj, hτc⟩ := hτ' c hc
        obtain ⟨hK1, hK2, hK3, hK4, hK5⟩ := hJ j hj
        subst hcj
        refine ⟨hK3, ?_, ?_⟩
        · rw [hτc]; exact hK1
        · rw [hτc]; exact hK4)
      nlinarith
  have := mul_le_mul_of_nonneg_right hcov hcrowd
  nlinarith

/-- Positivity of the crowding number for a positive size. -/
lemma mkr_crowd_pos (P : Sparse.Params) {N : ℕ} (hN : 2 ≤ N) (hp : 0 < P.p) (hk : 0 < P.k) (hWr : 0 < P.Wr)
    (hW : 0 < P.W) {V : ℝ} (hV : 0 < V) : 0 < P.crowd N V := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsup : 0 < P.sup N := ChaosF.Proofs.sup_pos P hNr hW hp
  have hR0 : 0 < P.R0 N := by
    unfold Sparse.Params.R0
    exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hNr _) hk) (pow_pos hsup 2)) hWr
  unfold Sparse.Params.crowd
  have hmax : 0 < max V (P.R1 N) ^ 2 := by
    have : 0 < max V (P.R1 N) := lt_max_of_lt_left hV
    positivity
  have hRW : 0 < P.W * P.R0 N := mul_pos hW hR0
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hNr _) (div_pos hV hsup)) (div_pos hmax hRW)

/-- **The fibre bound from the marks.** Labels `j ∉ O` whose marks lie within `R` of one centre `c`
are counted by the marks field of the reference tests (`near` over `live O`). -/
lemma mkr_marks_fiber (O : Finset (Fin N)) (Z : Config N) (HV a R : ℝ) (c : Phase) (J : Finset (Fin N))
    (hJ : ∀ j ∈ J, j ∉ O ∧ ‖Sparse.mark HV a 0 (Z j) - c‖ ≤ R) (M : ℝ)
    (hM : ((Sparse.near (live O fun _ => True) HV a 0 R c Z).card : ℝ) ≤ M) :
    (J.card : ℝ) ≤ M := by
  have hsub : J ⊆ Sparse.near (live O fun _ => True) HV a 0 R c Z := by
    intro j hj
    obtain ⟨h1, h2⟩ := hJ j hj
    simp only [Sparse.near, live, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact ⟨h1, h2⟩
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hM

/-- **One second-family class.** The same as `mkr_class1` for the slab `l · H_V`, with the bound
`mk_large2`: `#J · n(V) ≤ C L^12 k M`. -/
theorem mkr_class2 (D : Block N) (H : Entries N) (n : ℕ) {t : ℝ} (V : ℝ) (l : ℕ)
    (J : Finset (Fin N)) (cen : Fin N → Phase) (τf : Fin N → ℝ)
    (hJ : ∀ j ∈ J, K2 D H n t V l j (cen j) (τf j))
    (Cl2 M : ℝ) (hCl2 : 0 ≤ Cl2) (hM : 0 ≤ M)
    (hlg : ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
      (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧ τ c ∈ Icc ((l : ℝ) * D.par.HV N V) ((l : ℝ) * D.par.HV N V + D.par.HV N V) ∩ Icc 0 t ∧
        D.par.crowd N V ≤ ((Sparse.near (H.before D n) (D.par.HV N V) ((l : ℝ) * D.par.HV N V) (τ c)
          (Sparse.bigRadius N V) c (D.γ (τ c))).card : ℝ)) →
      (𝒞.card : ℝ) * D.par.crowd N V ≤ Cl2 * logScale N ^ 12 * D.k)
    (hcrowd : 0 ≤ D.par.crowd N V) (hk : 0 ≤ D.k)
    (hfib : ∀ c : Phase, ((J.filter fun j => cen j = c).card : ℝ) ≤ M) :
    (J.card : ℝ) * D.par.crowd N V ≤ Cl2 * logScale N ^ 12 * D.k * M := by
  obtain ⟨τ', hτ'⟩ := mkr_pick J cen τf
  have hcov := mkr_fiber J cen M hfib
  have hs := hlg (J.image cen) τ' (by
    intro c hc
    obtain ⟨j, hj, hcj, hτc⟩ := hτ' c hc
    obtain ⟨hK1, hK2, hK3, hK4, hK5, hK6⟩ := hJ j hj
    subst hcj
    refine ⟨hK3, ?_, ?_⟩
    · rw [hτc]; exact ⟨hK4, hK1⟩
    · rw [hτc]; exact hK5)
  have h1 := mul_le_mul_of_nonneg_right hcov hcrowd
  nlinarith

end ChaosF.Proofs
