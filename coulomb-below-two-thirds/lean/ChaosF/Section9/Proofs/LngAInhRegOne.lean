module

public import ChaosF.Section9.Proofs.LongParams
public import ChaosF.Section3.Proofs.SparseCells

/-! # Comparing unentered labels to launch marks for the first crowding family -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc live)
open S9 Classical

lemma lngA_inh_size_lower {N : ℕ} (D : Block N) (V : ℝ)
    (hsz : (par D).IsSize N V) : sc xr N ≤ V := by
  obtain ⟨l, rfl, _⟩ := hsz
  change sc xr N ≤ (2 : ℝ) ^ l * sc xr N
  exact le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (one_le_pow₀ (by norm_num))

theorem lngA_inh_reg_one {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N) (H : Entries N)
    (A : Finset (Fin N)) (hL : LaunchTests P D) (u : ℝ) (hu : 0 ≤ u)
    (hfree : ∀ j, u ≤ entry D H j →
      ‖Sparse.mark (sc xT N) 0 u (D.γ u j) - Sparse.mark (sc xT N) 0 0 (D.γ 0 j)‖ ≤
        sc xr N / 100)
    (V : ℝ) (c : Phase) (hsz : (par D).IsSize N V) (hv : V ≤ (par D).R1 N)
    (hK : P.Lc N * S3.markMean (par D) N V ≤ (par D).crowd N V) :
    ((Sparse.near (A \ Sparse.members A (entry D H) u) (par D).H 0 u (10 * V) c
      (D.γ u)).card : ℝ) ≤ (par D).crowd N V := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hVr := lngA_inh_size_lower D V hsz
  have hV : 0 < V := (lp_sc_pos hNr xr).trans_le hVr
  have hHV : (par D).HV N V = sc xT N := by
    unfold Sparse.Params.HV
    rw [min_eq_left ((one_le_div hV).2 hv), mul_one]
    rfl
  have hmarks := hL.marks V hsz 0 (by simpa using (lp_sc_pos hNr xT).le) c
  refine (Nat.cast_le.2 (Finset.card_le_card ?_)).trans (hmarks.trans hK)
  intro j hj
  obtain ⟨hjs, hjd⟩ := Finset.mem_filter.mp hj
  obtain ⟨hjA, hjnot⟩ := Finset.mem_sdiff.mp hjs
  have hlt : u < entry D H j := lt_of_not_ge fun h => hjnot (Finset.mem_filter.mpr ⟨hjA, h⟩)
  have hjO : j ∉ D.O := by
    intro hO
    rw [S9.entry, if_pos hO] at hlt
    exact hlt.not_ge hu
  have hdiff := hfree j hlt.le
  have hlog : 1 ≤ logScale N ^ 2 := one_le_pow₀ (st_logScale_one hN)
  have hradius : 11 * V ≤ 20000 * logScale N ^ 2 * V := by
    have hh := mul_le_mul_of_nonneg_right hlog hV.le
    linarith
  have hbound : ‖Sparse.mark (sc xT N) 0 0 (D.γ 0 j) - c‖ ≤
      20000 * logScale N ^ 2 * V := by
    have htriangle := norm_sub_le_norm_sub_add_norm_sub
      (Sparse.mark (sc xT N) 0 0 (D.γ 0 j)) (Sparse.mark (sc xT N) 0 u (D.γ u j)) c
    rw [norm_sub_rev] at hdiff
    change ‖Sparse.mark (sc xT N) 0 u (D.γ u j) - c‖ ≤ 10 * V at hjd
    exact (htriangle.trans (add_le_add hdiff hjd)).trans (by linarith)
  apply Finset.mem_filter.mpr
  refine ⟨by simp [live, hjO], ?_⟩
  simpa [hHV] using hbound

end ChaosF.Proofs
