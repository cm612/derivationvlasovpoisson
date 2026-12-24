module

public import ChaosF.Section3.Proofs.MkGiven
public import ChaosF.Section3.Proofs.VisitCounts

/-! # Part F, Section 3: the regular counts of `Sparse.Given` on a prefix (FILE MkReg, prefix `mr_`)

The fields `regular1` and `regular2` of `Sparse.Given`: a label of `A \ members t` whose transported mark is near the centre `c`
at the time `t` was already near `c` at time `0` (`mk_free`, `mk_free_slab`), hence it is counted by the reference tests
`RefTests.marks`; their bound `CR L⁴⁰ M(V)` is at most the crowd `n(V)` by `mg_crowd`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- `V ≤ 2 R_max` for every size `V`, from the admissibility of the parameters. -/
lemma mr_V_le (β : ℝ) (N : ℕ) (k c C₁ : ℝ) (m : ℕ) (hN : 2 ≤ N) (hc : 0 < c) (hk : 0 < k)
    (hA : (params β N k).Admissible N c C₁ m) (V : ℝ) (hsz : (params β N k).IsSize N V) :
    V ≤ 2 * (params β N k).Rmax N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hW : 0 < (params β N k).W := sp_sc_pos hN' eW
  have hR0 : 0 < (params β N k).R0 N := sp_R0_pos N hN' β k hk
  have hν : 0 ≤ (params β N k).ν := by
    show (0 : ℝ) ≤ 6 * eta
    unfold eta; norm_num
  exact mg_V_le _ N V hsz (mg_Wr_le _ N c C₁ m hA hN1 hc hν hR0 hW)

/-- The width of the free labels: `3 W_r/100 · L⁵ ≤ R₁` for large `N`. -/
lemma mr_R1 : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β k : ℝ,
    3 * sc eWr N / 100 * logScale N ^ 5 ≤ (params β N k).R1 N := by
  obtain ⟨K, hK, hLK⟩ := mg_log_pow 5 (3 * eta) (by unfold eta; norm_num)
  obtain ⟨N₂, hN₂⟩ := mg_absorb (3 * K / 100) (3 * eta) (by unfold eta; norm_num)
  refine ⟨N₂, fun N hN hN2 β k => ?_⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have h5 : logScale N ^ 5 ≤ K * (N : ℝ) ^ (3 * eta) := hLK N hN2
  have hKN : 3 * K / 100 ≤ (N : ℝ) ^ (3 * eta) := hN₂ N hN
  have hsc : 0 ≤ sc eWr N := (sp_sc_pos hN' eWr).le
  have hmono : sc eWr N ≤ sc eW N := by
    unfold sc
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold eWr eW eta; norm_num)
  have hR1 : (params β N k).R1 N = (N : ℝ) ^ (6 * eta) * sc eW N := rfl
  have hpow : (N : ℝ) ^ (3 * eta) * (N : ℝ) ^ (3 * eta) = (N : ℝ) ^ (6 * eta) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have hp : 0 ≤ (N : ℝ) ^ (6 * eta) := by positivity
  rw [hR1]
  calc 3 * sc eWr N / 100 * logScale N ^ 5 ≤ 3 * sc eWr N / 100 * (K * (N : ℝ) ^ (3 * eta)) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = sc eWr N * (3 * K / 100) * (N : ℝ) ^ (3 * eta) := by ring
    _ ≤ sc eWr N * (N : ℝ) ^ (3 * eta) * (N : ℝ) ^ (3 * eta) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hKN hsc
    _ = sc eWr N * (N : ℝ) ^ (6 * eta) := by rw [mul_assoc, hpow]
    _ ≤ (N : ℝ) ^ (6 * eta) * sc eW N := by
        rw [mul_comm ((N : ℝ) ^ (6 * eta))]
        exact mul_le_mul_of_nonneg_right hmono hp

/-- The lower bound `W_r ≤ V` for every size. -/
lemma mr_Wr_le (N : ℕ) (hN' : (2 : ℝ) ≤ N) (β k : ℝ) (V : ℝ) (hV : (params β N k).IsSize N V) : sc eWr N ≤ V := by
  obtain ⟨l, hl, -⟩ := hV
  have h1 : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  have hW : 0 < sc eWr N := sp_sc_pos hN' eWr
  rw [hl]
  exact le_mul_of_one_le_left hW.le h1

/-- **The first family** (`regular1` of `Sparse.Given`): the labels of `A` not yet members at the time `t`, centre `c'`, size `V ≤ R₁`. -/
lemma mr_reg1 (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hpad : D.tf < pad) {C c : ℝ} {m : ℕ}
    (hC : ChaosData T pad Cf cf f) (hRB : H.RegularBounds D f C c m) (hN : 2 ≤ N)
    (hN0 : 16 * sc eds N + 8 * |Cf| * sc eH N ≤ sc eWr N / 100) {m₀ : ℕ} {K CR : ℝ}
    (ref : RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O)
    (hK : ∀ V, (params D.β N D.k).IsSize N V → V ≤ 2 * (params D.β N D.k).Rmax N →
      CR * logScale N ^ 40 * markMean (params D.β N D.k) N V ≤ (params D.β N D.k).crowd N V)
    (hV2 : ∀ V, (params D.β N D.k).IsSize N V → V ≤ 2 * (params D.β N D.k).Rmax N)
    (A : Finset (Fin N)) {t : ℝ} (ht : t ∈ Icc 0 D.tf) (c' : Phase) {V : ℝ}
    (hV : (params D.β N D.k).IsSize N V) (hVR : V ≤ (params D.β N D.k).R1 N) :
    ((Sparse.near (A \ Sparse.members A (H.entry D) t) (params D.β N D.k).H 0 t (10 * V) c' (D.γ t)).card : ℝ) ≤
      (params D.β N D.k).crowd N V := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hW0 : 0 < sc eWr N := sp_sc_pos hN' eWr
  have hWrV := mr_Wr_le N hN' D.β D.k V hV
  have hVpos : 0 < V := lt_of_lt_of_le hW0 hWrV
  have hL1 : 1 ≤ logScale N := vc_L_ge_one hN
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  have hH : (params D.β N D.k).HV N V = sc eH N := by
    have h1 : 1 ≤ (params D.β N D.k).R1 N / V := (one_le_div hVpos).2 hVR
    unfold Sparse.Params.HV
    rw [min_eq_left h1, mul_one]
    rfl
  have hm := ref.marks V hV 0 (by rw [Nat.cast_zero, zero_mul]; exact (by have := sp_sc_pos hN' eH; linarith)) c'
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (hm.trans (hK V hV (hV2 V hV)))
  intro j hj
  obtain ⟨hjs, hjd⟩ := Finset.mem_filter.1 hj
  have hjA : j ∈ A := (Finset.mem_sdiff.1 hjs).1
  have hjnot : j ∉ Sparse.members A (H.entry D) t := (Finset.mem_sdiff.1 hjs).2
  have hlt : t < H.entry D j := by
    by_contra h
    push_neg at h
    exact hjnot (Finset.mem_filter.2 ⟨hjA, h⟩)
  have hjO : j ∉ D.O := by
    intro hO
    have he : H.entry D j = 0 := by unfold Entries.entry; rw [if_pos hO]
    linarith [ht.1]
  have hfree := mk_free D H hD hpad hC hRB hN hN0 j ht hlt.le
  have hfree' : ‖Sparse.mark (sc eH N) 0 0 (D.γ 0 j) - Sparse.mark (sc eH N) 0 t (D.γ t j)‖ ≤ sc eWr N / 100 := by
    rw [norm_sub_rev]; exact hfree
  have hd : ‖Sparse.mark (sc eH N) 0 t (D.γ t j) - c'‖ ≤ 10 * V := hjd
  have hVle : 11 * V ≤ 20000 * logScale N ^ 2 * V := by nlinarith
  have hWle : sc eWr N / 100 ≤ V := by linarith
  have hsplit : Sparse.mark (sc eH N) 0 0 (D.γ 0 j) - c' =
      (Sparse.mark (sc eH N) 0 0 (D.γ 0 j) - Sparse.mark (sc eH N) 0 t (D.γ t j)) +
        (Sparse.mark (sc eH N) 0 t (D.γ t j) - c') := by abel
  have htri := norm_add_le (Sparse.mark (sc eH N) 0 0 (D.γ 0 j) - Sparse.mark (sc eH N) 0 t (D.γ t j))
    (Sparse.mark (sc eH N) 0 t (D.γ t j) - c')
  rw [← hsplit] at htri
  have hb : ‖Sparse.mark (sc eH N) 0 0 (D.γ 0 j) - c'‖ ≤ 20000 * logScale N ^ 2 * V :=
    calc ‖Sparse.mark (sc eH N) 0 0 (D.γ 0 j) - c'‖
        ≤ sc eWr N / 100 + 10 * V := le_trans htri (add_le_add hfree' hd)
      _ ≤ V + 10 * V := by linarith
      _ ≤ 20000 * logScale N ^ 2 * V := by linarith
  have hbound : ‖Sparse.mark ((params D.β N D.k).HV N V) (((0 : ℕ) : ℝ) * (params D.β N D.k).HV N V) 0 (D.γ 0 j) - c'‖ ≤
      20000 * logScale N ^ 2 * V := by
    rw [hH, Nat.cast_zero, zero_mul]
    exact hb
  exact Finset.mem_filter.2 ⟨(by simp [live, hjO]), hbound⟩

/-- **The second family** (`regular2` of `Sparse.Given`): on the slab `[a, a + H_V]`, `a = n H_V`. -/
lemma mr_reg2 (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hpad : D.tf < pad) {C c : ℝ} {m : ℕ}
    (hC : ChaosData T pad Cf cf f) (hRB : H.RegularBounds D f C c m) (hN : 2 ≤ N)
    (hN0 : 16 * sc eds N + 8 * |Cf| * sc eH N ≤ sc eWr N / 100) {m₀ : ℕ} {K CR : ℝ}
    (ref : RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O)
    (hK : ∀ V, (params D.β N D.k).IsSize N V → V ≤ 2 * (params D.β N D.k).Rmax N →
      CR * logScale N ^ 40 * markMean (params D.β N D.k) N V ≤ (params D.β N D.k).crowd N V)
    (hV2 : ∀ V, (params D.β N D.k).IsSize N V → V ≤ 2 * (params D.β N D.k).Rmax N)
    (hR1' : ∀ β k : ℝ, 3 * sc eWr N / 100 * logScale N ^ 5 ≤ (params β N k).R1 N)
    (A : Finset (Fin N)) {t : ℝ} (ht : t ∈ Icc 0 D.tf) (c' : Phase) {V : ℝ} (n : ℕ)
    (hV : (params D.β N D.k).IsSize N V) (hVbig : (params D.β N D.k).R1 N / logScale N ^ 5 < V)
    (ht2 : t ∈ Icc (n * (params D.β N D.k).HV N V) (n * (params D.β N D.k).HV N V + (params D.β N D.k).HV N V)) :
    ((Sparse.near (A \ Sparse.members A (H.entry D) t) ((params D.β N D.k).HV N V) (n * (params D.β N D.k).HV N V) t
      (Sparse.bigRadius N V) c' (D.γ t)).card : ℝ) ≤ (params D.β N D.k).crowd N V := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hW0 : 0 < sc eWr N := sp_sc_pos hN' eWr
  have hWrV := mr_Wr_le N hN' D.β D.k V hV
  have hVpos : 0 < V := lt_of_lt_of_le hW0 hWrV
  have hL1 : 1 ≤ logScale N := vc_L_ge_one hN
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  have hL0 : 0 < logScale N := by linarith
  have hR1 : 0 < (params D.β N D.k).R1 N := sp_R1_pos N hN' D.β D.k
  have hH : 0 < sc eH N := sp_sc_pos hN' eH
  have hHV : (params D.β N D.k).HV N V = sc eH N * min 1 ((params D.β N D.k).R1 N / V) := by
    unfold Sparse.Params.HV; rfl
  have hHVpos : 0 < (params D.β N D.k).HV N V := by
    rw [hHV]; exact mul_pos hH (lt_min one_pos (div_pos hR1 hVpos))
  have ha : 0 ≤ (n : ℝ) * (params D.β N D.k).HV N V := mul_nonneg (Nat.cast_nonneg n) hHVpos.le
  have hn : (n : ℝ) * (params D.β N D.k).HV N V ≤ 3 * sc eH N := by
    have h1 := hD.range.2
    have h2 := sp_sc_pos hN' eH
    have h3 : (n : ℝ) * (params D.β N D.k).HV N V ≤ D.tf := ht2.1.trans ht.2
    linarith
  have hm := ref.marks V hV n hn c'
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (hm.trans (hK V hV (hV2 V hV)))
  intro j hj
  obtain ⟨hjs, hjd⟩ := Finset.mem_filter.1 hj
  have hjA : j ∈ A := (Finset.mem_sdiff.1 hjs).1
  have hjnot : j ∉ Sparse.members A (H.entry D) t := (Finset.mem_sdiff.1 hjs).2
  have hlt : t < H.entry D j := by
    by_contra h
    push_neg at h
    exact hjnot (Finset.mem_filter.2 ⟨hjA, h⟩)
  have hjO : j ∉ D.O := by
    intro hO
    have he : H.entry D j = 0 := by unfold Entries.entry; rw [if_pos hO]
    linarith [ht.1]
  have hR1a : 3 * sc eWr N / 100 ≤ (params D.β N D.k).R1 N := by
    have h5 : 1 ≤ logScale N ^ 5 := one_le_pow₀ hL1
    have hnn : 0 ≤ 3 * sc eWr N / 100 := by positivity
    nlinarith [hR1' D.β D.k]
  have hR1b : 3 * sc eWr N / 100 ≤ (params D.β N D.k).R1 N / logScale N ^ 5 :=
    (le_div_iff₀ (pow_pos hL0 5)).2 (hR1' D.β D.k)
  have hfree := mk_free_slab D H hD hpad hC hRB hN hN0 j ht hlt.le hHV ha ht2.1 ht2.2 hR1 hL0 hVbig hR1a hR1b
  have hfree' : ‖Sparse.mark ((params D.β N D.k).HV N V) (n * (params D.β N D.k).HV N V) 0 (D.γ 0 j) -
      Sparse.mark ((params D.β N D.k).HV N V) (n * (params D.β N D.k).HV N V) t (D.γ t j)‖ ≤ V := by
    rw [norm_sub_rev]; exact hfree
  have hjd' : ‖Sparse.mark ((params D.β N D.k).HV N V) (n * (params D.β N D.k).HV N V) t (D.γ t j) - c'‖ ≤
      100 * logScale N ^ 2 * V := by
    unfold Sparse.bigRadius at hjd; exact hjd
  have hVle : V ≤ 100 * logScale N ^ 2 * V := by nlinarith
  have hpos : 0 ≤ logScale N ^ 2 * V := by positivity
  have hsplit : Sparse.mark ((params D.β N D.k).HV N V) (n * (params D.β N D.k).HV N V) 0 (D.γ 0 j) - c' =
      (Sparse.mark ((params D.β N D.k).HV N V) (n * (params D.β N D.k).HV N V) 0 (D.γ 0 j) -
        Sparse.mark ((params D.β N D.k).HV N V) (n * (params D.β N D.k).HV N V) t (D.γ t j)) +
      (Sparse.mark ((params D.β N D.k).HV N V) (n * (params D.β N D.k).HV N V) t (D.γ t j) - c') := by abel
  have htri := norm_add_le (Sparse.mark ((params D.β N D.k).HV N V) (n * (params D.β N D.k).HV N V) 0 (D.γ 0 j) -
      Sparse.mark ((params D.β N D.k).HV N V) (n * (params D.β N D.k).HV N V) t (D.γ t j))
    (Sparse.mark ((params D.β N D.k).HV N V) (n * (params D.β N D.k).HV N V) t (D.γ t j) - c')
  rw [← hsplit] at htri
  have hbound : ‖Sparse.mark ((params D.β N D.k).HV N V) (n * (params D.β N D.k).HV N V) 0 (D.γ 0 j) - c'‖ ≤
      20000 * logScale N ^ 2 * V :=
    calc _ ≤ V + 100 * logScale N ^ 2 * V := le_trans htri (add_le_add hfree' hjd')
      _ ≤ 20000 * logScale N ^ 2 * V := by linarith
  exact Finset.mem_filter.2 ⟨(by simp [live, hjO]), hbound⟩

end Proofs

end ChaosF
