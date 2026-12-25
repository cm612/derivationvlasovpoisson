module

public import ChaosF.Section3.Proofs.MkRepsA
public import ChaosF.Section3.Proofs.SparseSum

/-! # Part F, Section 3: the count of the marked labels for one fixed setup (FILE MkRepsC, prefix `mkc_`)

For one fixed block `D`, history `H`, prefix `(n, t)`, the constants of the bounds of `mk_small`, `mk_large1`,
`mk_large2` are hypotheses (in the form of `mkr_class1`, `mkr_class2`).

* `mkc_HV_eq`, `mkc_HV_pos`, `mkc_HV_nonneg`: the slab length `HV` for sizes `V ≤ R₁` is `H`.
* `mkc_class1`, `mkc_class2`: the count of the labels of one size and one family, with the fibre bound
  from the field `marks` of the reference tests.
* `mkc_setup`: the count of the marked labels outside `O` is at most `K' L⁵² k ∑_V H M(V)/(H_V crowd(V))`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology S3

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
/-- For `V ≤ R₁` the slab length is `H`. -/
lemma mkc_HV_eq (P : Sparse.Params) (N : ℕ) {V : ℝ} (hV : 0 < V) (hR : V ≤ P.R1 N) : P.HV N V = P.H := by
  unfold Sparse.Params.HV
  rw [min_eq_left ((one_le_div hV).2 hR), mul_one]

lemma mkc_R1_pos (P : Sparse.Params) (N : ℕ) (hN : 2 ≤ N) (hW : 0 < P.W) : 0 < P.R1 N := by
  unfold Sparse.Params.R1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact mul_pos (Real.rpow_pos_of_pos hN0 _) hW

lemma mkc_HV_pos (P : Sparse.Params) (N : ℕ) {V : ℝ} (hH : 0 < P.H) (hR1 : 0 < P.R1 N) (hV : 0 < V) :
    0 < P.HV N V := by
  unfold Sparse.Params.HV
  exact mul_pos hH (lt_min one_pos (div_pos hR1 hV))

lemma mkc_HV_nonneg (P : Sparse.Params) (N : ℕ) {V : ℝ} (hH : 0 ≤ P.H) (hR : 0 ≤ P.R1 N) (hV : 0 ≤ V) :
    0 ≤ P.HV N V := by
  unfold Sparse.Params.HV
  exact mul_nonneg hH (le_min zero_le_one (div_nonneg hR hV))

lemma mkc_markMean_nonneg (P : Sparse.Params) (N : ℕ) {V : ℝ} (hH : 0 ≤ P.H) (hR : 0 ≤ P.R1 N) (hV : 0 ≤ V) :
    0 ≤ markMean P N V := by
  unfold markMean
  have h := mkc_HV_nonneg P N hH hR hV
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have : 0 ≤ (N : ℝ) * P.HV N V ^ 3 * V ^ 6 := mul_nonneg (mul_nonneg hN (pow_nonneg h 3)) (pow_nonneg hV 6)
  linarith
/-- The summand `H M(V) / (H_V crowd(V))` of the sum over the sizes. -/
lemma mkc_g_nonneg (P : Sparse.Params) (N : ℕ) {V : ℝ} (hH : 0 ≤ P.H) (hR : 0 ≤ P.R1 N) (hV : 0 ≤ V)
    (hcr : 0 ≤ P.crowd N V) :
    0 ≤ P.H * markMean P N V / (P.HV N V * P.crowd N V) :=
  div_nonneg (mul_nonneg hH (mkc_markMean_nonneg P N hH hR hV))
    (mul_nonneg (mkc_HV_nonneg P N hH hR hV) hcr)
/-- **First family, one size `V ≤ R₁`.** The labels `j ∉ O` marked by a centre of the first family number at most
`(2 Cs + Cl) · C_R · L⁴⁰ · k · M(V) / crowd(V)`, with the fibre bound from the field `marks` of the reference tests. -/
theorem mkc_class1 (D : Block N) (H : Entries N) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (m₀ : ℕ) (K CR : ℝ) (hR : RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O) (hCR : 1 ≤ CR)
    (n : ℕ) {t : ℝ} (hP : H.Prefix D n t)
    {c₁ C₁ : ℝ} {m : ℕ} (hA : D.par.Admissible N c₁ C₁ m) (hL : 3 ≤ logScale N ^ 2)
    (Cs Cl : ℝ) (hCs : 0 ≤ Cs) (hCl : 0 ≤ Cl)
    (hsm : ∀ V : ℝ, D.par.IsSize N V → V ≤ D.par.Rflat N → ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
      (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧ τ c ∈ Icc 0 t ∧
        D.par.crowd N V ≤ ((Sparse.near (H.before D n) D.par.H 0 (τ c) (10 * V) c (D.γ (τ c))).card : ℝ) ∧
        ∀ u, 0 ≤ u → u < τ c → Sparse.level D.par (H.before D n) (H.entry D) D.γ u c ≤ 12 * V) →
      (𝒞.card : ℝ) * D.par.crowd N V ≤
        Cs * (D.k + Sparse.sparseSum D.ζ D.par (H.before D n) (H.entry D) D.γ t (logScale N * D.par.Rflat N)))
    (hlg : ∀ V : ℝ, D.par.Rflat N ≤ V → V ≤ D.par.R1 N → ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
      (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧ τ c ∈ Icc 0 t ∧
        D.par.crowd N V ≤ ((Sparse.near (H.before D n) D.par.H 0 (τ c) (10 * V) c (D.γ (τ c))).card : ℝ)) →
      (𝒞.card : ℝ) * D.par.crowd N V ≤ Cl * D.k)
    (hSp : ∀ V : ℝ, V ≤ D.par.Rflat N →
      Sparse.sparseSum D.ζ D.par (H.before D n) (H.entry D) D.γ t (logScale N * D.par.Rflat N) ≤ D.k)
    (V : ℝ) (hV : D.par.IsSize N V) (hVR : V ≤ D.par.R1 N) :
    ((Finset.univ.filter fun j => j ∉ D.O ∧ ∃ c τ, K1 D H n t V j c τ).card : ℝ) ≤
      (2 * Cs + Cl) * (CR * logScale N ^ 40 * markMean D.par N V) * D.k / D.par.crowd N V := by
  obtain ⟨hp, hk1, -, hHpos, hWr, hW⟩ := hA.pos
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hV0 : 0 < V := lt_of_lt_of_le hWr (mkr_size_ge D.par hWr.le hV)
  have hR1 : 0 < D.par.R1 N := mkc_R1_pos D.par N hN hW
  have hHV : D.par.HV N V = D.par.H := mkc_HV_eq D.par N hV0 hVR
  have hcr : 0 < D.par.crowd N V := mkr_crowd_pos D.par hN hp (by linarith) hWr hW hV0
  have hL1 : (0 : ℝ) ≤ logScale N := Real.log_nonneg (by linarith)
  have hL1' : (1 : ℝ) ≤ logScale N := by nlinarith
  have hMnn : 0 ≤ CR * logScale N ^ 40 * markMean D.par N V :=
    mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hL1 _)) (mkc_markMean_nonneg D.par N hHpos.le hR1.le hV0.le)
  -- the centres and the times
  have hex : ∀ j : Fin N, ∃ c : Phase, ∃ τ : ℝ,
      (j ∉ D.O ∧ ∃ c' τ', K1 D H n t V j c' τ') → K1 D H n t V j c τ := by
    intro j
    by_cases h : j ∉ D.O ∧ ∃ c' τ', K1 D H n t V j c' τ'
    · obtain ⟨c', τ', hK⟩ := h.2
      exact ⟨c', τ', fun _ => hK⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose cen τf hcen using hex
  set J := Finset.univ.filter fun j => j ∉ D.O ∧ ∃ c τ, K1 D H n t V j c τ with hJdef
  have hJ : ∀ j ∈ J, K1 D H n t V j (cen j) (τf j) := fun j hj =>
    hcen j (Finset.mem_filter.1 hj).2
  -- the fibre bound
  have hfib : ∀ c : Phase, ((J.filter fun j => cen j = c).card : ℝ) ≤
      CR * logScale N ^ 40 * markMean D.par N V := by
    intro c
    have hJ' : ∀ j ∈ J.filter (fun j => cen j = c), j ∉ D.O ∧
        ‖Sparse.mark (D.par.HV N V) 0 0 (D.γ 0 j) - c‖ ≤ 20000 * logScale N ^ 2 * V := by
      intro j hj
      obtain ⟨hjJ, hcj⟩ := Finset.mem_filter.1 hj
      have hK := hJ j hjJ
      refine ⟨(Finset.mem_filter.1 hjJ).2.1, ?_⟩
      have hm : ‖Sparse.mark D.par.H 0 0 (D.γ 0 j) - cen j‖ ≤ 10000 * V := hK.2.2.2.2
      rw [hHV, ← hcj]
      refine le_trans hm ?_
      nlinarith [mul_nonneg (sub_nonneg.2 (by linarith : (1 : ℝ) ≤ logScale N ^ 2)) hV0.le]
    have hsc : 0 ≤ sc eH N := by unfold sc; positivity
    have hz : ((0 : ℕ) : ℝ) * D.par.HV N V ≤ 3 * sc eH N := by
      rw [Nat.cast_zero, zero_mul]
      exact mul_nonneg (by norm_num) hsc
    have hM := hR.marks V hV 0 hz c
    rw [Nat.cast_zero, zero_mul] at hM
    exact mkr_marks_fiber D.O (D.γ 0) (D.par.HV N V) 0 (20000 * logScale N ^ 2 * V) c
      (J.filter fun j => cen j = c) hJ' _ hM
  have key := mkr_class1 D H hH hD hN n hP hA hL V hV hVR J cen τf hJ Cs Cl _ hCs hCl hMnn
    (hsm V hV) (fun hRV => hlg V hRV hVR) (hSp V) hfib
  rw [le_div_iff₀ hcr]
  calc ((J.card : ℕ) : ℝ) * D.par.crowd N V ≤ (2 * Cs + Cl) * D.k * (CR * logScale N ^ 40 * markMean D.par N V) := key
    _ = _ := by ring
/-- **Second family, one size `V > R₁/L⁵` and one slab `l`.** The labels `j ∉ O` marked by a centre of the
second family in this slab number at most `Cl₂ L¹² k · C_R L⁴⁰ M(V) / crowd(V)`. -/
theorem mkc_class2 (D : Block N) (H : Entries N) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (m₀ : ℕ) (K CR : ℝ) (hR : RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O) (hCR : 1 ≤ CR)
    (n : ℕ) {t : ℝ} (hP : H.Prefix D n t)
    {c₁ C₁ : ℝ} {m : ℕ} (hA : D.par.Admissible N c₁ C₁ m) (hL : 3 ≤ logScale N ^ 2)
    (Cl2 : ℝ) (hCl2 : 0 ≤ Cl2)
    (hlg : ∀ V : ℝ, D.par.IsSize N V → D.par.R1 N / logScale N ^ 5 < V → ∀ l : ℕ,
      ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
      (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧
        τ c ∈ Icc ((l : ℝ) * D.par.HV N V) ((l : ℝ) * D.par.HV N V + D.par.HV N V) ∩ Icc 0 t ∧
        D.par.crowd N V ≤ ((Sparse.near (H.before D n) (D.par.HV N V) ((l : ℝ) * D.par.HV N V) (τ c)
          (Sparse.bigRadius N V) c (D.γ (τ c))).card : ℝ)) →
      (𝒞.card : ℝ) * D.par.crowd N V ≤ Cl2 * logScale N ^ 12 * D.k)
    (V : ℝ) (hV : D.par.IsSize N V) (hVR : D.par.R1 N / logScale N ^ 5 < V) (l : ℕ) :
    ((Finset.univ.filter fun j => j ∉ D.O ∧ ∃ c τ, K2 D H n t V l j c τ).card : ℝ) ≤
      Cl2 * logScale N ^ 12 * D.k * (CR * logScale N ^ 40 * markMean D.par N V) / D.par.crowd N V := by
  obtain ⟨hp, hk1, -, hHpos, hWr, hW⟩ := hA.pos
  have hk : 0 ≤ D.k := by have hk1' : 1 ≤ D.k := hk1; linarith
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hV0 : 0 < V := lt_of_lt_of_le hWr (mkr_size_ge D.par hWr.le hV)
  have hR1 : 0 < D.par.R1 N := mkc_R1_pos D.par N hN hW
  have hcr : 0 < D.par.crowd N V := mkr_crowd_pos D.par hN hp (by linarith) hWr hW hV0
  have hL1 : (0 : ℝ) ≤ logScale N := Real.log_nonneg (by linarith)
  have hL1' : (1 : ℝ) ≤ logScale N := by nlinarith
  have hMnn : 0 ≤ CR * logScale N ^ 40 * markMean D.par N V :=
    mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hL1 _)) (mkc_markMean_nonneg D.par N hHpos.le hR1.le hV0.le)
  have hex : ∀ j : Fin N, ∃ c : Phase, ∃ τ : ℝ,
      (j ∉ D.O ∧ ∃ c' τ', K2 D H n t V l j c' τ') → K2 D H n t V l j c τ := by
    intro j
    by_cases h : j ∉ D.O ∧ ∃ c' τ', K2 D H n t V l j c' τ'
    · obtain ⟨c', τ', hK⟩ := h.2
      exact ⟨c', τ', fun _ => hK⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose cen τf hcen using hex
  set J := Finset.univ.filter fun j => j ∉ D.O ∧ ∃ c τ, K2 D H n t V l j c τ with hJdef
  have hJ : ∀ j ∈ J, K2 D H n t V l j (cen j) (τf j) := fun j hj =>
    hcen j (Finset.mem_filter.1 hj).2
  have hfib : ∀ c : Phase, ((J.filter fun j => cen j = c).card : ℝ) ≤
      CR * logScale N ^ 40 * markMean D.par N V := by
    intro c
    have hsc : 0 ≤ sc eH N := by unfold sc; positivity
    rcases (J.filter fun j => cen j = c).eq_empty_or_nonempty with he | ⟨j0, hj0⟩
    · rw [he, Finset.card_empty]
      simpa using hMnn
    · have hJ0 := hJ j0 (Finset.mem_filter.1 hj0).1
      have hlH : (l : ℝ) * D.par.HV N V ≤ 3 * sc eH N := by
        have h1 : (l : ℝ) * D.par.HV N V ≤ τf j0 := hJ0.2.2.2.1.1
        have h2 : τf j0 ≤ t := hJ0.1.2
        have h3 : t ≤ D.tf := hP.1.2.2.1
        have h4 : D.tf ≤ 2 * sc eH N := hD.range.2
        linarith
      have hJ' : ∀ j ∈ J.filter (fun j => cen j = c), j ∉ D.O ∧
          ‖Sparse.mark (D.par.HV N V) ((l : ℝ) * D.par.HV N V) 0 (D.γ 0 j) - c‖ ≤
            20000 * logScale N ^ 2 * V := by
        intro j hj
        obtain ⟨hjJ, hcj⟩ := Finset.mem_filter.1 hj
        have hK := hJ j hjJ
        refine ⟨(Finset.mem_filter.1 hjJ).2.1, ?_⟩
        have hm : ‖Sparse.mark (D.par.HV N V) ((l : ℝ) * D.par.HV N V) 0 (D.γ 0 j) - cen j‖ ≤
            10000 * logScale N ^ 2 * V := hK.2.2.2.2.2
        rw [← hcj]
        refine le_trans hm ?_
        nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 10000) (by positivity : (0:ℝ) ≤ logScale N ^ 2)) hV0.le]
      have hM := hR.marks V hV l hlH c
      exact mkr_marks_fiber D.O (D.γ 0) (D.par.HV N V) ((l : ℝ) * D.par.HV N V) (20000 * logScale N ^ 2 * V) c
        (J.filter fun j => cen j = c) hJ' _ hM
  have key := mkr_class2 D H n V l J cen τf hJ Cl2 _ hCl2 hMnn (hlg V hV hVR l) hcr.le hk hfib
  rw [le_div_iff₀ hcr]
  calc ((J.card : ℕ) : ℝ) * D.par.crowd N V ≤ Cl2 * logScale N ^ 12 * D.k * (CR * logScale N ^ 40 * markMean D.par N V) := key
    _ = _ := by ring
/-- The size of a size is at most `2 Rmax` when `Wr ≤ 2 Rmax`. -/
lemma mkc_size_le (P : Sparse.Params) (N : ℕ) {V : ℝ} (hW2 : P.Wr ≤ 2 * P.Rmax N) (hV : P.IsSize N V) :
    V ≤ 2 * P.Rmax N := by
  obtain ⟨l, hl, hcase⟩ := hV
  rcases Nat.eq_zero_or_pos l with h | h
  · subst h
    rw [hl]
    simp only [pow_zero, one_mul]
    exact hW2
  · rcases hcase with h0 | h1
    · omega
    · have e : (2 : ℝ) ^ l = 2 * 2 ^ (l - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hl, e]
      calc 2 * 2 ^ (l - 1) * P.Wr = 2 * (2 ^ (l - 1) * P.Wr) := by ring
        _ ≤ 2 * P.Rmax N := mul_le_mul_of_nonneg_left h1.le (by norm_num)
/-- The first family, one size, in the form of the sum: `≤ (2Cs+Cl) C_R L⁵² k · H M/(H_V crowd)`. -/
theorem mkc_B1 (D : Block N) (H : Entries N) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (m₀ : ℕ) (K CR : ℝ) (hR : RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O) (hCR : 1 ≤ CR)
    (n : ℕ) {t : ℝ} (hP : H.Prefix D n t)
    {c₁ C₁ : ℝ} {m : ℕ} (hA : D.par.Admissible N c₁ C₁ m) (hL : 3 ≤ logScale N ^ 2)
    (Cs Cl : ℝ) (hCs : 0 ≤ Cs) (hCl : 0 ≤ Cl)
    (hsm : ∀ V : ℝ, D.par.IsSize N V → V ≤ D.par.Rflat N → ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
      (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧ τ c ∈ Icc 0 t ∧
        D.par.crowd N V ≤ ((Sparse.near (H.before D n) D.par.H 0 (τ c) (10 * V) c (D.γ (τ c))).card : ℝ) ∧
        ∀ u, 0 ≤ u → u < τ c → Sparse.level D.par (H.before D n) (H.entry D) D.γ u c ≤ 12 * V) →
      (𝒞.card : ℝ) * D.par.crowd N V ≤
        Cs * (D.k + Sparse.sparseSum D.ζ D.par (H.before D n) (H.entry D) D.γ t (logScale N * D.par.Rflat N)))
    (hlg : ∀ V : ℝ, D.par.Rflat N ≤ V → V ≤ D.par.R1 N → ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
      (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧ τ c ∈ Icc 0 t ∧
        D.par.crowd N V ≤ ((Sparse.near (H.before D n) D.par.H 0 (τ c) (10 * V) c (D.γ (τ c))).card : ℝ)) →
      (𝒞.card : ℝ) * D.par.crowd N V ≤ Cl * D.k)
    (hSp : ∀ V : ℝ, V ≤ D.par.Rflat N →
      Sparse.sparseSum D.ζ D.par (H.before D n) (H.entry D) D.γ t (logScale N * D.par.Rflat N) ≤ D.k)
    (V : ℝ) (hV : D.par.IsSize N V) (hVR : V ≤ D.par.R1 N) :
    ((Finset.univ.filter fun j => j ∉ D.O ∧ ∃ c τ, K1 D H n t V j c τ).card : ℝ) ≤
      (2 * Cs + Cl) * CR * logScale N ^ 52 * D.k *
        (D.par.H * markMean D.par N V / (D.par.HV N V * D.par.crowd N V)) := by
  have h1 := mkc_class1 D H hH hD hN m₀ K CR hR hCR n hP hA hL Cs Cl hCs hCl hsm hlg hSp V hV hVR
  obtain ⟨hp, hk1, -, hHpos, hWr, hW⟩ := hA.pos
  have hk : 0 ≤ D.k := by have hk1' : 1 ≤ D.k := hk1; linarith
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hV0 : 0 < V := lt_of_lt_of_le hWr (mkr_size_ge D.par hWr.le hV)
  have hR1 : 0 < D.par.R1 N := mkc_R1_pos D.par N hN hW
  have hcr : 0 < D.par.crowd N V := mkr_crowd_pos D.par hN hp (by linarith) hWr hW hV0
  have hL1 : (0 : ℝ) ≤ logScale N := Real.log_nonneg (by linarith)
  have hL1' : (1 : ℝ) ≤ logScale N := by nlinarith
  have hHV : D.par.HV N V = D.par.H := mkc_HV_eq D.par N hV0 hVR
  have hmM : 0 ≤ markMean D.par N V := mkc_markMean_nonneg D.par N hHpos.le hR1.le hV0.le
  have hg : D.par.H * markMean D.par N V / (D.par.HV N V * D.par.crowd N V) = markMean D.par N V / D.par.crowd N V := by
    rw [hHV]; field_simp
  rw [hg]
  have hQ : 0 ≤ (2 * Cs + Cl) * CR * D.k * (markMean D.par N V / D.par.crowd N V) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hk) (div_nonneg hmM hcr.le)
  have hL40 : logScale N ^ 40 ≤ logScale N ^ 52 := pow_le_pow_right₀ hL1' (by norm_num)
  refine le_trans h1 ?_
  calc (2 * Cs + Cl) * (CR * logScale N ^ 40 * markMean D.par N V) * D.k / D.par.crowd N V
      = (2 * Cs + Cl) * CR * D.k * (markMean D.par N V / D.par.crowd N V) * logScale N ^ 40 := by ring
    _ ≤ (2 * Cs + Cl) * CR * D.k * (markMean D.par N V / D.par.crowd N V) * logScale N ^ 52 :=
        mul_le_mul_of_nonneg_left hL40 hQ
    _ = (2 * Cs + Cl) * CR * logScale N ^ 52 * D.k * (markMean D.par N V / D.par.crowd N V) := by ring
/-- The second family, one size, summed over the slabs `l ≤ ⌊2H/H_V⌋`: at most `3 Cl₂ C_R L⁵² k · H M/(H_V crowd)`. -/
theorem mkc_B2 (D : Block N) (H : Entries N) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (m₀ : ℕ) (K CR : ℝ) (hR : RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O) (hCR : 1 ≤ CR)
    (n : ℕ) {t : ℝ} (hP : H.Prefix D n t)
    {c₁ C₁ : ℝ} {m : ℕ} (hA : D.par.Admissible N c₁ C₁ m) (hL : 3 ≤ logScale N ^ 2)
    (Cl2 : ℝ) (hCl2 : 0 ≤ Cl2)
    (hlg : ∀ V : ℝ, D.par.IsSize N V → D.par.R1 N / logScale N ^ 5 < V → ∀ l : ℕ,
      ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
      (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧
        τ c ∈ Icc ((l : ℝ) * D.par.HV N V) ((l : ℝ) * D.par.HV N V + D.par.HV N V) ∩ Icc 0 t ∧
        D.par.crowd N V ≤ ((Sparse.near (H.before D n) (D.par.HV N V) ((l : ℝ) * D.par.HV N V) (τ c)
          (Sparse.bigRadius N V) c (D.γ (τ c))).card : ℝ)) →
      (𝒞.card : ℝ) * D.par.crowd N V ≤ Cl2 * logScale N ^ 12 * D.k)
    (V : ℝ) (hV : D.par.IsSize N V) (hVR : D.par.R1 N / logScale N ^ 5 < V) :
    ∑ l ∈ Finset.range (⌊2 * D.par.H / D.par.HV N V⌋₊ + 1),
      ((Finset.univ.filter fun j => j ∉ D.O ∧ ∃ c τ, K2 D H n t V l j c τ).card : ℝ) ≤
      3 * Cl2 * CR * logScale N ^ 52 * D.k *
        (D.par.H * markMean D.par N V / (D.par.HV N V * D.par.crowd N V)) := by
  obtain ⟨hp, hk1, -, hHpos, hWr, hW⟩ := hA.pos
  have hk : 0 ≤ D.k := by have hk1' : 1 ≤ D.k := hk1; linarith
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hV0 : 0 < V := lt_of_lt_of_le hWr (mkr_size_ge D.par hWr.le hV)
  have hR1 : 0 < D.par.R1 N := mkc_R1_pos D.par N hN hW
  have hcr : 0 < D.par.crowd N V := mkr_crowd_pos D.par hN hp (by linarith) hWr hW hV0
  have hL1 : (0 : ℝ) ≤ logScale N := Real.log_nonneg (by linarith)
  have hL1' : (1 : ℝ) ≤ logScale N := by nlinarith
  have hHVpos : 0 < D.par.HV N V := mkc_HV_pos D.par N hHpos hR1 hV0
  have hHVle : D.par.HV N V ≤ D.par.H := by
    unfold Sparse.Params.HV
    exact mul_le_of_le_one_right hHpos.le (min_le_left _ _)
  have hmM : 0 ≤ markMean D.par N V := mkc_markMean_nonneg D.par N hHpos.le hR1.le hV0.le
  have hMnn : 0 ≤ CR * logScale N ^ 40 * markMean D.par N V :=
    mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hL1 _)) hmM
  have hB0 : 0 ≤ Cl2 * logScale N ^ 12 * D.k * (CR * logScale N ^ 40 * markMean D.par N V) / D.par.crowd N V :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCl2 (pow_nonneg hL1 _)) hk) hMnn) hcr.le
  have hsum1 : ∑ l ∈ Finset.range (⌊2 * D.par.H / D.par.HV N V⌋₊ + 1),
      ((Finset.univ.filter fun j => j ∉ D.O ∧ ∃ c τ, K2 D H n t V l j c τ).card : ℝ) ≤
      ∑ l ∈ Finset.range (⌊2 * D.par.H / D.par.HV N V⌋₊ + 1),
        Cl2 * logScale N ^ 12 * D.k * (CR * logScale N ^ 40 * markMean D.par N V) / D.par.crowd N V :=
    Finset.sum_le_sum fun l _ => mkc_class2 D H hH hD hN m₀ K CR hR hCR n hP hA hL Cl2 hCl2 hlg V hV hVR l
  have hsum2 : ∑ l ∈ Finset.range (⌊2 * D.par.H / D.par.HV N V⌋₊ + 1),
      Cl2 * logScale N ^ 12 * D.k * (CR * logScale N ^ 40 * markMean D.par N V) / D.par.crowd N V =
      ((⌊2 * D.par.H / D.par.HV N V⌋₊ + 1 : ℕ) : ℝ) *
        (Cl2 * logScale N ^ 12 * D.k * (CR * logScale N ^ 40 * markMean D.par N V) / D.par.crowd N V) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hx : 2 * D.par.H / D.par.HV N V = 2 * (D.par.H / D.par.HV N V) := by ring
  have hH1 : 1 ≤ D.par.H / D.par.HV N V := (one_le_div hHVpos).2 hHVle
  have hfl : (⌊2 * D.par.H / D.par.HV N V⌋₊ : ℝ) ≤ 2 * D.par.H / D.par.HV N V :=
    Nat.floor_le (div_nonneg (by linarith) hHVpos.le)
  have hM3 : ((⌊2 * D.par.H / D.par.HV N V⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * (D.par.H / D.par.HV N V) := by
    push_cast
    linarith
  calc _ ≤ _ := hsum1
    _ = _ := hsum2
    _ ≤ 3 * (D.par.H / D.par.HV N V) *
        (Cl2 * logScale N ^ 12 * D.k * (CR * logScale N ^ 40 * markMean D.par N V) / D.par.crowd N V) :=
        mul_le_mul_of_nonneg_right hM3 hB0
    _ = _ := by ring
/-- **The count for one setup.** The marked labels outside `O` number at most
`(2Cs + Cl + 3Cl₂) C_R L⁵² k ∑_V H M(V)/(H_V crowd(V))`, the sum over the sizes `ss_sizes`. -/
theorem mkc_setup (D : Block N) (H : Entries N) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (m₀ : ℕ) (K CR : ℝ) (hR : RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O) (hCR : 1 ≤ CR)
    (n : ℕ) {t : ℝ} (hP : H.Prefix D n t)
    {c₁ C₁ : ℝ} {m : ℕ} (hA : D.par.Admissible N c₁ C₁ m) (hL : 3 ≤ logScale N ^ 2)
    (Cs Cl Cl2 : ℝ) (hCs : 0 ≤ Cs) (hCl : 0 ≤ Cl) (hCl2 : 0 ≤ Cl2)
    (hsm : ∀ V : ℝ, D.par.IsSize N V → V ≤ D.par.Rflat N → ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
      (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧ τ c ∈ Icc 0 t ∧
        D.par.crowd N V ≤ ((Sparse.near (H.before D n) D.par.H 0 (τ c) (10 * V) c (D.γ (τ c))).card : ℝ) ∧
        ∀ u, 0 ≤ u → u < τ c → Sparse.level D.par (H.before D n) (H.entry D) D.γ u c ≤ 12 * V) →
      (𝒞.card : ℝ) * D.par.crowd N V ≤
        Cs * (D.k + Sparse.sparseSum D.ζ D.par (H.before D n) (H.entry D) D.γ t (logScale N * D.par.Rflat N)))
    (hlg1 : ∀ V : ℝ, D.par.Rflat N ≤ V → V ≤ D.par.R1 N → ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
      (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧ τ c ∈ Icc 0 t ∧
        D.par.crowd N V ≤ ((Sparse.near (H.before D n) D.par.H 0 (τ c) (10 * V) c (D.γ (τ c))).card : ℝ)) →
      (𝒞.card : ℝ) * D.par.crowd N V ≤ Cl * D.k)
    (hlg2 : ∀ V : ℝ, D.par.IsSize N V → D.par.R1 N / logScale N ^ 5 < V → ∀ l : ℕ,
      ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
      (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧
        τ c ∈ Icc ((l : ℝ) * D.par.HV N V) ((l : ℝ) * D.par.HV N V + D.par.HV N V) ∩ Icc 0 t ∧
        D.par.crowd N V ≤ ((Sparse.near (H.before D n) (D.par.HV N V) ((l : ℝ) * D.par.HV N V) (τ c)
          (Sparse.bigRadius N V) c (D.γ (τ c))).card : ℝ)) →
      (𝒞.card : ℝ) * D.par.crowd N V ≤ Cl2 * logScale N ^ 12 * D.k)
    (hSp : ∀ V : ℝ, V ≤ D.par.Rflat N →
      Sparse.sparseSum D.ζ D.par (H.before D n) (H.entry D) D.γ t (logScale N * D.par.Rflat N) ≤ D.k)
    (hW2 : D.par.Wr ≤ 2 * D.par.Rmax N) :
    ((Finset.univ.filter fun j => H.Marked D n t j ∧ j ∉ D.O).card : ℝ) ≤
      (2 * Cs + Cl + 3 * Cl2) * CR * logScale N ^ 52 * D.k *
        ∑ V ∈ ss_sizes D.par N (2 * D.par.Rmax N),
          D.par.H * markMean D.par N V / (D.par.HV N V * D.par.crowd N V) := by
  obtain ⟨hp, hk1, -, hHpos, hWr, hW⟩ := hA.pos
  have hk : 0 ≤ D.k := by have hk1' : 1 ≤ D.k := hk1; linarith
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hR1 : 0 < D.par.R1 N := mkc_R1_pos D.par N hN hW
  have hL1 : (0 : ℝ) ≤ logScale N := Real.log_nonneg (by linarith)
  have hL1' : (1 : ℝ) ≤ logScale N := by nlinarith
  set S := ss_sizes D.par N (2 * D.par.Rmax N) with hSdef
  have hmemS : ∀ V : ℝ, D.par.IsSize N V → V ∈ S := fun V hV =>
    (ss_mem D.par N _ V hWr).2 ⟨hV, mkc_size_le D.par N hW2 hV⟩
  have hSsize : ∀ V ∈ S, D.par.IsSize N V := fun V hV => ((ss_mem D.par N _ V hWr).1 hV).1
  have hSpos : ∀ V ∈ S, 0 < V := fun V hV => ss_pos D.par N _ V hWr hV
  have hgnn : ∀ V ∈ S, 0 ≤ D.par.H * markMean D.par N V / (D.par.HV N V * D.par.crowd N V) := fun V hV =>
    mkc_g_nonneg D.par N hHpos.le hR1.le (hSpos V hV).le
      (mkr_crowd_pos D.par hN hp (by linarith) hWr hW (hSpos V hV)).le
  set S1 := S.filter (fun V => V ≤ D.par.R1 N) with hS1
  set S2 := S.filter (fun V => D.par.R1 N / logScale N ^ 5 < V) with hS2
  set U1 := S1.biUnion (fun V => Finset.univ.filter fun j => j ∉ D.O ∧ ∃ c τ, K1 D H n t V j c τ) with hU1
  set U2 := S2.biUnion (fun V => (Finset.range (⌊2 * D.par.H / D.par.HV N V⌋₊ + 1)).biUnion
      (fun l => Finset.univ.filter fun j => j ∉ D.O ∧ ∃ c τ, K2 D H n t V l j c τ)) with hU2
  -- the cover of the marked labels by the two families
  have hcover : Finset.univ.filter (fun j => H.Marked D n t j ∧ j ∉ D.O) ⊆ U1 ∪ U2 := by
    intro j hj
    obtain ⟨-, hm, hO⟩ := Finset.mem_filter.1 hj
    obtain ⟨τ, -, hτ, hcase⟩ := mkr_cover D H hD hN n hP j hm
    rcases hcase with ⟨V, c, hV, hVR, hK⟩ | ⟨V, c, l, hV, hVR, hK⟩
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.2 ⟨V, Finset.mem_filter.2 ⟨hmemS V hV, hVR⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hO, c, τ, hK⟩⟩
    · apply Finset.mem_union_right
      have hVpos : 0 < V := lt_of_lt_of_le (ss_pos D.par N _ V hWr (hmemS V hV) |>.trans_le le_rfl) le_rfl
      have hl : l < ⌊2 * D.par.H / D.par.HV N V⌋₊ + 1 := by
        have hHVpos : 0 < D.par.HV N V := mkc_HV_pos D.par N hHpos hR1 hVpos
        have h1 : (l : ℝ) * D.par.HV N V ≤ τ := hK.2.2.2.1.1
        have h2 : τ ≤ t := hτ.2
        have h3 : t ≤ D.tf := hP.1.2.2.1
        have h4 : D.tf ≤ 2 * D.par.H := hD.range.2
        have hlle : (l : ℝ) ≤ 2 * D.par.H / D.par.HV N V := by
          rw [le_div_iff₀ hHVpos]
          linarith
        have := Nat.le_floor hlle
        omega
      exact Finset.mem_biUnion.2 ⟨V, Finset.mem_filter.2 ⟨hmemS V hV, hVR⟩,
        Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 hl, Finset.mem_filter.2 ⟨Finset.mem_univ _, hO, c, τ, hK⟩⟩⟩
  have hcard : ((Finset.univ.filter fun j => H.Marked D n t j ∧ j ∉ D.O).card : ℝ) ≤
      (U1.card : ℝ) + (U2.card : ℝ) := by
    have h : (Finset.univ.filter fun j => H.Marked D n t j ∧ j ∉ D.O).card ≤ U1.card + U2.card :=
      le_trans (Finset.card_le_card hcover) (Finset.card_union_le _ _)
    exact_mod_cast h
  have hU1c : (U1.card : ℝ) ≤ ∑ V ∈ S1, ((Finset.univ.filter fun j => j ∉ D.O ∧ ∃ c τ, K1 D H n t V j c τ).card : ℝ) := by
    have h : U1.card ≤ ∑ V ∈ S1, (Finset.univ.filter fun j => j ∉ D.O ∧ ∃ c τ, K1 D H n t V j c τ).card :=
      Finset.card_biUnion_le
    exact_mod_cast h
  have hU2c : (U2.card : ℝ) ≤ ∑ V ∈ S2, ∑ l ∈ Finset.range (⌊2 * D.par.H / D.par.HV N V⌋₊ + 1),
      ((Finset.univ.filter fun j => j ∉ D.O ∧ ∃ c τ, K2 D H n t V l j c τ).card : ℝ) := by
    have h : U2.card ≤ ∑ V ∈ S2, ∑ l ∈ Finset.range (⌊2 * D.par.H / D.par.HV N V⌋₊ + 1),
        (Finset.univ.filter fun j => j ∉ D.O ∧ ∃ c τ, K2 D H n t V l j c τ).card := by
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun V _ => Finset.card_biUnion_le)
    exact_mod_cast h
  have hb1 : ∀ V ∈ S1, ((Finset.univ.filter fun j => j ∉ D.O ∧ ∃ c τ, K1 D H n t V j c τ).card : ℝ) ≤
      (2 * Cs + Cl) * CR * logScale N ^ 52 * D.k *
        (D.par.H * markMean D.par N V / (D.par.HV N V * D.par.crowd N V)) := fun V hV =>
    mkc_B1 D H hH hD hN m₀ K CR hR hCR n hP hA hL Cs Cl hCs hCl hsm hlg1 hSp V
      (hSsize V (Finset.mem_filter.1 hV).1) (Finset.mem_filter.1 hV).2
  have hb2 : ∀ V ∈ S2, ∑ l ∈ Finset.range (⌊2 * D.par.H / D.par.HV N V⌋₊ + 1),
      ((Finset.univ.filter fun j => j ∉ D.O ∧ ∃ c τ, K2 D H n t V l j c τ).card : ℝ) ≤
      3 * Cl2 * CR * logScale N ^ 52 * D.k *
        (D.par.H * markMean D.par N V / (D.par.HV N V * D.par.crowd N V)) := fun V hV =>
    mkc_B2 D H hH hD hN m₀ K CR hR hCR n hP hA hL Cl2 hCl2 hlg2 V
      (hSsize V (Finset.mem_filter.1 hV).1) (Finset.mem_filter.1 hV).2
  have hc1nn : 0 ≤ (2 * Cs + Cl) * CR * logScale N ^ 52 * D.k :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (pow_nonneg hL1 _)) hk
  have hc2nn : 0 ≤ 3 * Cl2 * CR * logScale N ^ 52 * D.k :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (pow_nonneg hL1 _)) hk
  calc _ ≤ (U1.card : ℝ) + (U2.card : ℝ) := hcard
    _ ≤ (∑ V ∈ S1, (2 * Cs + Cl) * CR * logScale N ^ 52 * D.k *
          (D.par.H * markMean D.par N V / (D.par.HV N V * D.par.crowd N V))) +
        ∑ V ∈ S2, 3 * Cl2 * CR * logScale N ^ 52 * D.k *
          (D.par.H * markMean D.par N V / (D.par.HV N V * D.par.crowd N V)) :=
        add_le_add (le_trans hU1c (Finset.sum_le_sum hb1)) (le_trans hU2c (Finset.sum_le_sum hb2))
    _ ≤ (∑ V ∈ S, (2 * Cs + Cl) * CR * logScale N ^ 52 * D.k *
          (D.par.H * markMean D.par N V / (D.par.HV N V * D.par.crowd N V))) +
        ∑ V ∈ S, 3 * Cl2 * CR * logScale N ^ 52 * D.k *
          (D.par.H * markMean D.par N V / (D.par.HV N V * D.par.crowd N V)) := by
        refine add_le_add ?_ ?_
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun V hV _ =>
            mul_nonneg hc1nn (hgnn V hV)
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun V hV _ =>
            mul_nonneg hc2nn (hgnn V hV)
    _ = _ := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun V _ => ?_
        ring

end ChaosF.Proofs
