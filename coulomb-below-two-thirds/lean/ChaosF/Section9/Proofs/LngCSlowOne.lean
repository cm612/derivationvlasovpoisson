module

public import ChaosF.Section9.Proofs.LngCSlowDefs
public import ChaosF.Section9.Proofs.LngCSlowSum

/-! The active endpoint of a pair gives control by the sparse integrand. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set Classical

variable {N : ℕ}

lemma lngC_slow_T_nonneg (D : Block N) (H : Entries N) (hN : 2 ≤ N)
    (n : ℕ) (R u : ℝ) (i l : Fin N) : 0 ≤ lngB_inh_T D H n R u i l := by
  have hh := lngB_inh_enc_par_pos D hN
  have hp := hh.1.le.trans (lngB_inh_enc_K_ge D H hN (before D H n) u i l)
  have hr : 0 ≤ Sparse.relSize (sc xT N) (D.γ u i) (D.γ u l) :=
    add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hh.2.1.le)
  unfold lngB_inh_T
  split
  · exact div_nonneg (mul_nonneg (mul_nonneg (ec_charge_nonneg N) (norm_nonneg _))
      (le_min hr hp)) (sq_nonneg _)
  · exact le_rfl

lemma lngC_slow_one {L C C' a U σ u R : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hD' : 0 ≤ C')
    (h : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ C)
    (h' : ∀ x y, ‖fderiv ℝ ec_theta x - fderiv ℝ ec_theta y‖ ≤ C' * ‖x-y‖)
    (ha : 0 < a) (hU : 0 < U) (hs : u-σ ∈ Icc 0 a) (hR : 10*U ≤ R)
    (D : Block N) (H : Entries N) (hN : 2 ≤ N) (hε : 0 < D.ε) (n : ℕ)
    (j : cp_Lat → Fin N) (d : cp_Lat → Pos) (e : cp_Lat) (hd : ‖d e‖ = 1)
    (hx : ∀ i, |lngC_slow_log D.ε (lngC_slow_X D j d u e i)| ≤ L)
    (hE : U * (Real.exp (-L) / D.ε) ≤ 1/a)
    (i l : Fin N) (v : Pos) (hv : ‖v‖ = D.F u i l) (hFr : ‖v‖ * D.r u i l ≤ 8*(charge N / D.ε))
    (hk : lngC_slow_k D H n u i ≤ 10*U) :
    |lngC_slow_f D j d L a U σ u e i v - lngC_slow_f D j d L a U σ u e l v| ≤
      lngC_slow_A C C' * L^3 * (200 * lngB_inh_T D H n R u i l +
        if Sparse.relSize (par D).H (D.γ u i) (D.γ u l) ≤ U ∧ lngC_slow_k D H n u i ≤ 10*U
        then 16 * (charge N / D.ε) / U^2 * (1/a + U * lngC_slow_q D j d L a U σ u e i)
        else 0) := by
  have hh := lngB_inh_enc_par_pos D hN
  have hr : 0 ≤ Sparse.relSize (par D).H (D.γ u i) (D.γ u l) :=
    add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hh.2.1.le)
  have hdist := lngC_slow_mark_dist ha hh.2.1 hs (D.γ u i) (D.γ u l)
  have hxy := lngC_slow_proj_lip hd (D.γ u i).1 (D.γ u l).1 (D.γ u (j e)).1
  refine (lngC_slow_pair hL hC hD' h h' ha hU hε hs ((U/1000) • mx_pt e) _ _
    (hx i) (hx l) v hxy hr hdist (div_nonneg (ec_charge_nonneg N) hε.le) hFr hE).trans ?_
  have hA := lngC_slow_A_pos hC hD'
  have h0 := zero_le_one.trans hL
  simp only [hk, and_true]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add ?_ le_rfl
  have hp := hh.1.trans_le (lngB_inh_enc_K_ge D H hN (before D H n) u i l)
  have hle : Sparse.pairLevel (par D) (before D H n) (entry D H) D.γ u i l ≤ 10*U :=
    (min_le_left _ _).trans hk
  rw [lngB_inh_T, if_pos (hle.trans hR)]
  have hbound := lngC_slow_ratio (norm_nonneg v) hU hp hle hr
  rw [hv] at hbound ⊢
  exact hbound

end ChaosF.Proofs
