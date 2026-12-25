module

public import ChaosF.Section3.Proofs.SparseLevel
public import ChaosF.Section3.Proofs.SparseCover
public import ChaosF.Section3.Proofs.EncCountB
public import ChaosF.Section3.Proofs.MxCnt

/-! # Part F, Section 3: the occupation count next to an unmarked source (FILE MxOccA, prefix `mxo_`)

Generic facts on `Sparse.Params`: the crowd function is linear in the size on `[W_r, R_1]`, and the number of labels within
relative size `U` of a current label `e` is at most `(1 + C₀) · 6 · crowd(U)`, provided the level at the mark of `e` is at most `2U`
and the regular count (hypothesis `hreg`) holds for the labels outside the members. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

lemma mxo_L2 {N : ℕ} (hN : 4 ≤ N) : 2 ≤ logScale N := by
  have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have he : Real.exp 2 ≤ 2 * (N : ℝ) := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1, h1]
  have h := Real.log_le_log (Real.exp_pos 2) he
  rw [Real.log_exp] at h
  exact h

lemma mxo_crowd_nonneg (P : Sparse.Params) (N : ℕ) (hW : 0 < P.W) {U : ℝ} (hU : 0 ≤ U)
    (hs : 0 ≤ P.sup N) (hR0 : 0 ≤ P.R0 N) : 0 ≤ P.crowd N U := by
  unfold Sparse.Params.crowd
  exact mul_nonneg (mul_nonneg (by positivity) (div_nonneg hU hs))
    (div_nonneg (sq_nonneg _) (mul_nonneg hW.le hR0))

lemma mxo_crowd_le (P : Sparse.Params) (N : ℕ) (hW : 0 < P.W) {U V : ℝ} (hU : 0 < U)
    (hUR : U ≤ P.R1 N) (hVR : V ≤ P.R1 N) (hV6 : V ≤ 6 * U) (hs : 0 ≤ P.sup N) (hR0 : 0 ≤ P.R0 N) :
    P.crowd N V ≤ 6 * P.crowd N U := by
  have hcU := mxo_crowd_nonneg P N hW hU.le hs hR0
  have hU' : U ≠ 0 := hU.ne'
  have hkey : P.crowd N V = (V / U) * P.crowd N U := by
    unfold Sparse.Params.crowd
    rw [max_eq_right hVR, max_eq_right hUR]
    field_simp
  rw [hkey]
  exact mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ hU]; linarith) hcU

/-- **The count next to an unmarked source** (`ad:active`, count part): at a time `u ∈ [0, 2H]` the labels `f` of the
set `A` with relative size `≤ U` from the current label `e` are at most `(1 + C₀) 6 crowd(U)`. -/
lemma mxo_count (P : Sparse.Params) (N : ℕ) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (u : ℝ) (hu0 : 0 ≤ u) (hu2 : u ≤ 2 * P.H) (hH : 0 < P.H) (hWr : 0 < P.Wr) (hR : 0 < P.R1 N)
    (hW : 0 < P.W) (hs : 0 ≤ P.sup N) (hR0 : 0 ≤ P.R0 N)
    (e : Fin N) {U C₀ : ℝ} (hU : 0 < U) (hUW : P.Wr ≤ U) (hUR : U ≤ P.R1 N) (h6 : 6 * U ≤ P.R1 N)
    (h3 : 3 * U ≤ P.Rmax N) (hC₀ : 0 ≤ C₀)
    (hzl : Sparse.level P A entry γ u (Sparse.mark P.H 0 u (γ u e)) ≤ 2 * U)
    (hreg : ∀ V c, P.IsSize N V → V ≤ P.R1 N → Sparse.IsLattice V c →
      ((Sparse.near (A \ Sparse.members A entry u) P.H 0 u (10 * V) c (γ u)).card : ℝ) ≤ C₀ * P.crowd N V) :
    ((A.filter fun f => Sparse.relSize P.H (γ u e) (γ u f) ≤ U).card : ℝ) ≤ (1 + C₀) * (6 * P.crowd N U) := by
  classical
  obtain ⟨V, hsz, hV3, hV6⟩ := sp_size_exists P N hWr (x := 3 * U) (by linarith) h3
  have hVpos : 0 < V := by linarith
  have hVR : V ≤ P.R1 N := by linarith
  obtain ⟨c, hc, hzc⟩ := sp_nearest hVpos (Sparse.mark P.H 0 u (γ u e))
  -- the labels of the members are fewer than the crowd (otherwise the centre is crowded and the level is large)
  have hnot : ((Sparse.near (Sparse.members A entry u) P.H 0 u (10 * V) c (γ u)).card : ℝ) < P.crowd N V := by
    by_contra hge
    push Not at hge
    have hcr : Sparse.Crowded1 P A entry γ u V c := ⟨hsz, hVR, hc, u, ⟨hu0, le_rfl⟩, hge⟩
    have h1 := sl_crowd1 P A entry γ u V c (Sparse.mark P.H 0 u (γ u e)) hWr hH hR hcr
    linarith
  have hsub : A.filter (fun f => Sparse.relSize P.H (γ u e) (γ u f) ≤ U) ⊆
      Sparse.near A P.H 0 u (10 * V) c (γ u) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [Sparse.near, Finset.mem_filter]
    refine ⟨hf.1, ?_⟩
    have hd := ec_mark_diff_le P.H u hH hu0 hu2 (γ u e) (γ u f)
    have hsplit : Sparse.mark P.H 0 u (γ u f) - c =
        (Sparse.mark P.H 0 u (γ u f) - Sparse.mark P.H 0 u (γ u e)) + (Sparse.mark P.H 0 u (γ u e) - c) := by
      abel
    have h1 : ‖Sparse.mark P.H 0 u (γ u f) - Sparse.mark P.H 0 u (γ u e)‖ ≤ 3 * U := by
      rw [norm_sub_rev]
      linarith [hd, hf.2]
    calc ‖Sparse.mark P.H 0 u (γ u f) - c‖
        = ‖(Sparse.mark P.H 0 u (γ u f) - Sparse.mark P.H 0 u (γ u e)) + (Sparse.mark P.H 0 u (γ u e) - c)‖ := by
          rw [hsplit]
      _ ≤ ‖Sparse.mark P.H 0 u (γ u f) - Sparse.mark P.H 0 u (γ u e)‖ + ‖Sparse.mark P.H 0 u (γ u e) - c‖ :=
          norm_add_le _ _
      _ ≤ 10 * V := by linarith
  have hcard : ((A.filter fun f => Sparse.relSize P.H (γ u e) (γ u f) ≤ U).card : ℝ) ≤
      ((Sparse.near A P.H 0 u (10 * V) c (γ u)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hsplit : ((Sparse.near A P.H 0 u (10 * V) c (γ u)).card : ℝ) =
      ((Sparse.near (Sparse.members A entry u) P.H 0 u (10 * V) c (γ u)).card : ℝ) +
        ((Sparse.near (A \ Sparse.members A entry u) P.H 0 u (10 * V) c (γ u)).card : ℝ) := by
    rw [near_split A entry u P.H 0 (10 * V) c (γ u), Nat.cast_add]
  have hr := hreg V c hsz hVR hc
  have hc6 := mxo_crowd_le P N hW hU hUR hVR (by linarith) hs hR0
  have hmul : (1 + C₀) * P.crowd N V ≤ (1 + C₀) * (6 * P.crowd N U) :=
    mul_le_mul_of_nonneg_left hc6 (by linarith)
  nlinarith [hmul, hr, hnot, hcard, hsplit]

end ChaosF.Proofs
