module

public import ChaosF.Section9.Proofs.LngAInhRegOne
public import ChaosF.Section9.Proofs.LngAInhSlab

/-! # Comparing unentered labels to slab launch marks for the second crowding family -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc live)
open S9 Set Classical

theorem lngA_inh_reg_two {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N) (H : Entries N)
    (A : Finset (Fin N)) (hL : LaunchTests P D) (u : ℝ) (hu : 0 ≤ u)
    (hfree : ∀ j, u ≤ entry D H j →
      ‖Sparse.mark (sc xT N) 0 u (D.γ u j) - Sparse.mark (sc xT N) 0 0 (D.γ 0 j)‖ ≤
        sc xr N / 100)
    (V : ℝ) (c : Phase) (hsz : (par D).IsSize N V) (hu2 : u ≤ 2 * sc xT N) (l : ℕ)
    (hsl : u ∈ Icc (l * (par D).HV N V) (l * (par D).HV N V + (par D).HV N V))
    (hK : P.Lc N * S3.markMean (par D) N V ≤ (par D).crowd N V) :
    ((Sparse.near (A \ Sparse.members A (entry D H) u) ((par D).HV N V) (l * (par D).HV N V)
      u (Sparse.bigRadius N V) c (D.γ u)).card : ℝ) ≤ (par D).crowd N V := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hVr := lngA_inh_size_lower D V hsz
  have hV := (lp_sc_pos hn xr).trans_le hVr
  have hH := lp_sc_pos hn xT
  let L := (par D).HV N V
  let a := (l : ℝ) * L
  have hLpos : 0 < L := mul_pos hH (lt_min one_pos (div_pos (lp_R1_pos N hn D.β D.k) hV))
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hLpos.le
  have ha' : a ≤ 3 * sc xT N := hsl.1.trans (hu2.trans (by linarith))
  have hmarks := hL.marks V hsz l ha' c
  refine (Nat.cast_le.2 (Finset.card_le_card ?_)).trans (hmarks.trans hK)
  intro j hj
  obtain ⟨hjs, hjd⟩ := Finset.mem_filter.mp hj
  obtain ⟨hjA, hjnot⟩ := Finset.mem_sdiff.mp hjs
  have hlt : u < entry D H j := lt_of_not_ge fun h => hjnot (Finset.mem_filter.mpr ⟨hjA, h⟩)
  have hjO : j ∉ D.O := by
    intro hO
    rw [S9.entry, if_pos hO] at hlt
    exact hlt.not_ge hu
  have hd : ‖Sparse.mark L a u (D.γ u j) - Sparse.mark L a 0 (D.γ 0 j)‖ ≤ V :=
    lngA_inh_slab hN D j ha hsl.1 hu2 hVr (hfree j hlt.le)
  rw [norm_sub_rev] at hd
  have hlog := one_le_pow₀ (st_logScale_one hN) (n := 2)
  have hrad := mul_le_mul_of_nonneg_right hlog hV.le
  have hjd' : ‖Sparse.mark L a u (D.γ u j) - c‖ ≤ 100 * logScale N ^ 2 * V := hjd
  have htriangle := norm_sub_le_norm_sub_add_norm_sub
    (Sparse.mark L a 0 (D.γ 0 j)) (Sparse.mark L a u (D.γ u j)) c
  refine Finset.mem_filter.mpr ⟨by simp [live, hjO], ?_⟩
  exact (htriangle.trans (add_le_add hd hjd')).trans (by linarith)

end ChaosF.Proofs
