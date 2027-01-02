module

public import VPFPChaos.Tracking.H4.Close.WG2

/-!
# H4 weight: Lipschitz and bounded drift

The drift `b_i = E(clamp s)(x_i) + N⁻¹ ∑_{j≠i} A_R(x_i - x_j)` is Lipschitz in the
configuration, with constant `C0 + 2 n L_A`, and bounded by `C0 + n M_A`, where `L_A` and
`M_A` bound the regularised force `A_R`. The time clamp keeps `E` evaluated on `[0, T]`.

Main declarations: `trkH4w_drift_lip`, `trkH4w_drift_bdd`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface VPFPChaos.Tracking.S2

/-- The drift is Lipschitz in the configuration, uniformly in the time. -/
lemma trkH4w_drift_lip (φ : Pos → ℝ) (N : ℕ) (hN : 2 ≤ N) (T C0 : ℝ) (hT : 0 < T)
    (hC0 : 0 ≤ C0) (E : ℝ → Pos → Pos)
    (hElip : ∀ s ∈ Icc (0 : ℝ) T, ∀ x y, ‖E s x - E s y‖ ≤ C0 * ‖x - y‖)
    {n : ℕ} (LA : NNReal) (hLA : LipschitzWith LA (trkH4c_AR φ N)) (s : ℝ) :
    LipschitzWith (Real.toNNReal (C0 + 2 * (n : ℝ) * (LA : ℝ)))
      (trkH4c_driftR φ N T E n s) := by
  have hLA0 : (0 : ℝ) ≤ (LA : ℝ) := NNReal.coe_nonneg LA
  have hK0 : 0 ≤ C0 + 2 * (n : ℝ) * (LA : ℝ) := by positivity
  have hNinv : (N : ℝ)⁻¹ ≤ 1 := by
    have h2 : (1 : ℝ) ≤ (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    exact inv_le_one_of_one_le₀ h2
  have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  apply LipschitzWith.of_dist_le' (K := C0 + 2 * (n : ℝ) * (LA : ℝ))
  intro z z'
  apply (dist_pi_le_iff (mul_nonneg hK0 dist_nonneg)).2
  intro i
  set d := dist z z' with hd
  have hd0 : 0 ≤ d := dist_nonneg
  -- coordinate distances are bounded by the distance in configuration space
  have hxd : ∀ j : Fin n, ‖(z j).1 - (z' j).1‖ ≤ d := fun j => by
    calc ‖(z j).1 - (z' j).1‖ = dist (z j).1 (z' j).1 := (dist_eq_norm _ _).symm
      _ ≤ dist (z j) (z' j) := by rw [Prod.dist_eq]; exact le_max_left _ _
      _ ≤ d := dist_le_pi_dist z z' j
  have hEc : ‖E (trkS2_clamp 0 T s) (z i).1 - E (trkS2_clamp 0 T s) (z' i).1‖ ≤ C0 * d :=
    le_trans (hElip _ (VPFPChaos.Tracking.S2.trkS2_clamp_mem hT.le s) _ _)
      (mul_le_mul_of_nonneg_left (hxd i) hC0)
  have hAR : ∀ j ∈ Finset.univ.erase i,
      ‖trkH4c_AR φ N ((z i).1 - (z j).1) - trkH4c_AR φ N ((z' i).1 - (z' j).1)‖
        ≤ (LA : ℝ) * (2 * d) := by
    intro j _
    have h1 := hLA.dist_le_mul ((z i).1 - (z j).1) ((z' i).1 - (z' j).1)
    rw [dist_eq_norm, dist_eq_norm] at h1
    have h2 : ‖((z i).1 - (z j).1) - ((z' i).1 - (z' j).1)‖ ≤ 2 * d := by
      have e : ((z i).1 - (z j).1) - ((z' i).1 - (z' j).1)
          = ((z i).1 - (z' i).1) - ((z j).1 - (z' j).1) := by abel
      rw [e]
      calc ‖((z i).1 - (z' i).1) - ((z j).1 - (z' j).1)‖
          ≤ ‖(z i).1 - (z' i).1‖ + ‖(z j).1 - (z' j).1‖ := norm_sub_le _ _
        _ ≤ d + d := add_le_add (hxd i) (hxd j)
        _ = 2 * d := by ring
    calc _ ≤ (LA : ℝ) * ‖((z i).1 - (z j).1) - ((z' i).1 - (z' j).1)‖ := h1
      _ ≤ (LA : ℝ) * (2 * d) := mul_le_mul_of_nonneg_left h2 hLA0
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (n : ℝ) := by
    have : (Finset.univ.erase i).card ≤ n :=
      (Finset.card_erase_le).trans (by simp)
    exact_mod_cast this
  have hsum : ‖∑ j ∈ Finset.univ.erase i,
      (trkH4c_AR φ N ((z i).1 - (z j).1) - trkH4c_AR φ N ((z' i).1 - (z' j).1))‖
        ≤ (n : ℝ) * ((LA : ℝ) * (2 * d)) := by
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum hAR) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  rw [dist_eq_norm]
  have e : trkH4c_driftR φ N T E n s z i - trkH4c_driftR φ N T E n s z' i
      = (E (trkS2_clamp 0 T s) (z i).1 - E (trkS2_clamp 0 T s) (z' i).1)
        + (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
            (trkH4c_AR φ N ((z i).1 - (z j).1) - trkH4c_AR φ N ((z' i).1 - (z' j).1)) := by
    rw [Finset.sum_sub_distrib, smul_sub]
    unfold trkH4c_driftR
    abel
  rw [e]
  calc ‖(E (trkS2_clamp 0 T s) (z i).1 - E (trkS2_clamp 0 T s) (z' i).1)
        + (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
            (trkH4c_AR φ N ((z i).1 - (z j).1) - trkH4c_AR φ N ((z' i).1 - (z' j).1))‖
      ≤ ‖E (trkS2_clamp 0 T s) (z i).1 - E (trkS2_clamp 0 T s) (z' i).1‖
          + ‖(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
            (trkH4c_AR φ N ((z i).1 - (z j).1) - trkH4c_AR φ N ((z' i).1 - (z' j).1))‖ :=
        norm_add_le _ _
    _ = ‖E (trkS2_clamp 0 T s) (z i).1 - E (trkS2_clamp 0 T s) (z' i).1‖
          + (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i,
            (trkH4c_AR φ N ((z i).1 - (z j).1) - trkH4c_AR φ N ((z' i).1 - (z' j).1))‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hN0]
    _ ≤ C0 * d + 1 * ((n : ℝ) * ((LA : ℝ) * (2 * d))) :=
        add_le_add hEc (mul_le_mul hNinv hsum (norm_nonneg _) zero_le_one)
    _ = (C0 + 2 * (n : ℝ) * (LA : ℝ)) * d := by ring

/-- The drift is bounded, uniformly in the time and the configuration. -/
lemma trkH4w_drift_bdd (φ : Pos → ℝ) (N : ℕ) (hN : 2 ≤ N) (T C0 : ℝ) (hT : 0 < T)
    (hC0 : 0 ≤ C0) (E : ℝ → Pos → Pos)
    (hE : ∀ s ∈ Icc (0 : ℝ) T, ∀ x, ‖E s x‖ ≤ C0)
    {n : ℕ} (MA : ℝ) (hMA : ∀ x, ‖trkH4c_AR φ N x‖ ≤ MA) (s : ℝ) (z : Fin n → Phase) :
    ‖trkH4c_driftR φ N T E n s z‖ ≤ C0 + (n : ℝ) * MA := by
  have hMA0 : 0 ≤ MA := (norm_nonneg _).trans (hMA 0)
  have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hNinv : (N : ℝ)⁻¹ ≤ 1 := by
    have h2 : (1 : ℝ) ≤ (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    exact inv_le_one_of_one_le₀ h2
  have hE' : ∀ x : Pos, ‖E (trkS2_clamp 0 T s) x‖ ≤ C0 :=
    fun x => hE _ (VPFPChaos.Tracking.S2.trkS2_clamp_mem hT.le s) x
  have hcard : ∀ i : Fin n, ((Finset.univ.erase i).card : ℝ) ≤ (n : ℝ) := fun i => by
    have : (Finset.univ.erase i).card ≤ n := (Finset.card_erase_le).trans (by simp)
    exact_mod_cast this
  rw [pi_norm_le_iff_of_nonneg (add_nonneg hC0 (mul_nonneg (by positivity) hMA0))]
  intro i
  unfold trkH4c_driftR
  have hS : ‖∑ j ∈ Finset.univ.erase i, trkH4c_AR φ N ((z i).1 - (z j).1)‖ ≤ (n : ℝ) * MA := by
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum fun j _ => hMA _) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcard i) hMA0
  calc ‖E (trkS2_clamp 0 T s) (z i).1
        + (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, trkH4c_AR φ N ((z i).1 - (z j).1)‖
      ≤ ‖E (trkS2_clamp 0 T s) (z i).1‖
          + ‖(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, trkH4c_AR φ N ((z i).1 - (z j).1)‖ :=
        norm_add_le _ _
    _ = ‖E (trkS2_clamp 0 T s) (z i).1‖
          + (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, trkH4c_AR φ N ((z i).1 - (z j).1)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hN0]
    _ ≤ C0 + 1 * ((n : ℝ) * MA) :=
        add_le_add (hE' _) (mul_le_mul hNinv hS (norm_nonneg _) zero_le_one)
    _ = C0 + (n : ℝ) * MA := by ring

end VPFPChaos.Tracking.H4.Close
