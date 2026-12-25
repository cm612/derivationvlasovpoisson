module

public import ChaosF.Section9.Proofs.LongParams
public import ChaosF.Section3.Proofs.EncGeom

/-! # The free-mark displacement on long slabs -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc eW)
open S9

theorem lngA_inh_slab {N : ℕ} (hN : 2 ≤ N) (D : Block N) (j : Fin N) {u a V : ℝ}
    (ha : 0 ≤ a) (hau : a ≤ u) (hu : u ≤ 2 * sc xT N) (hv : sc xr N ≤ V)
    (hfree : ‖Sparse.mark (sc xT N) 0 u (D.γ u j) - Sparse.mark (sc xT N) 0 0 (D.γ 0 j)‖ ≤
      sc xr N / 100) :
    ‖Sparse.mark ((par D).HV N V) a u (D.γ u j) -
      Sparse.mark ((par D).HV N V) a 0 (D.γ 0 j)‖ ≤ V := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hH := lp_sc_pos hn xT
  have hWr := lp_sc_pos hn xr
  have hV := hWr.trans_le hv
  let R := (par D).R1 N
  let L := (par D).HV N V
  have hR : 0 < R := lp_R1_pos N hn D.β D.k
  have hRL : sc xr N ≤ R := by
    change sc xr N ≤ (lp_prm D.β N D.k).R1 N
    apply lp_le_of_log hWr hR
    change Real.log (sc xr N) ≤ Real.log ((lp_prm D.β N D.k).R1 N)
    rw [lp_sc_log hn, lp_R1_log N hn D.β D.k]
    have hlog : 0 < Real.log N := Real.log_pos (by linarith)
    apply mul_le_mul_of_nonneg_right _ hlog.le
    norm_num [xr, eta]
  have hL : 0 < L := mul_pos hH (lt_min one_pos (div_pos hR hV))
  have hkey : 3 * sc xT N * (sc xr N / 100) ≤ L * V := by
    change _ ≤ (sc xT N * min 1 (R / V)) * V
    rcases le_total V R with h | h
    · rw [min_eq_left ((one_le_div hV).2 h), mul_one]
      nlinarith [mul_le_mul_of_nonneg_left hv hH.le]
    · rw [min_eq_right (div_le_one_of_le₀ h hV.le), mul_assoc (sc xT N) (R / V) V, div_mul_cancel₀ _ hV.ne']
      nlinarith [mul_le_mul_of_nonneg_left hRL hH.le]
  rw [ec_mark_sub] at hfree
  have hvel : ‖(D.γ u j).2 - (D.γ 0 j).2‖ ≤ sc xr N / 100 :=
    (norm_snd_le _).trans hfree
  have hpos : ‖(D.γ u j).1 - u • (D.γ u j).2 - (D.γ 0 j).1‖ ≤ sc xT N * (sc xr N / 100) := by
    have h := (norm_fst_le _).trans hfree
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hH.le), inv_mul_le_iff₀ hH] at h
    exact h
  have heq : Sparse.mark L a u (D.γ u j) - Sparse.mark L a 0 (D.γ 0 j) =
      (L⁻¹ • ((D.γ u j).1 - u • (D.γ u j).2 - (D.γ 0 j).1 +
        a • ((D.γ u j).2 - (D.γ 0 j).2)), (D.γ u j).2 - (D.γ 0 j).2) := by
    refine Prod.ext ?_ ?_
    · simp only [Sparse.mark, Prod.fst_sub]
      rw [← smul_sub]
      congr 1
      module
    · simp [Sparse.mark]
  change ‖Sparse.mark L a u (D.γ u j) - Sparse.mark L a 0 (D.γ 0 j)‖ ≤ V
  rw [heq, Prod.norm_def]
  refine max_le ?_ (hvel.trans (by linarith))
  change ‖L⁻¹ • _‖ ≤ V
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), inv_mul_le_iff₀ hL]
  calc
    _ ≤ sc xT N * (sc xr N / 100) + a * (sc xr N / 100) := by
      refine (norm_add_le _ _).trans (add_le_add hpos ?_)
      rw [norm_smul, Real.norm_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left hvel ha
    _ ≤ 3 * sc xT N * (sc xr N / 100) := by
      nlinarith [mul_le_mul_of_nonneg_right (hau.trans hu) (by positivity : 0 ≤ sc xr N / 100)]
    _ ≤ _ := hkey

end ChaosF.Proofs
