module

public import ChaosF.Section7.Proofs.PthWorkScore
public import ChaosF.Section6.Proofs.PairCapFast
public import ChaosF.Section6.Proofs.PairCapScales

@[expose] public section

namespace ChaosF.Proofs
open Set ChaosF.S6 ChaosF.S7
set_option backward.isDefEq.respectTransparency false

private theorem pth_direct_step_lower {N : ℕ} (L : Restart N) (hn : 1 ≤ N)
    (hlevel : L.Outer ∨ L.InnerL) : scH N ≤ L.I.h := by
  rcases hlevel with h | h
  · rw [h.1]
    unfold scH sch1 powScale
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num [eta])
  · rw [h.1]

/-- The smallest step scale times the speed cutoff dominates the reference-position error. -/
theorem pth_direct_visit_scale (κ : ℝ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
    ∀ L : Restart N, L.Outer ∨ L.InnerL → (κ+3)*scRf N ≤ L.I.h * (scBf N/2) := by
  let A := max 1 (κ+3)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨N₀, hlarge⟩ := cap_small_power (151039 * eta) (1 / (2*A)) (by norm_num [eta]) (by positivity)
  refine ⟨N₀, ?_⟩
  intro N hN hN₂ L hlevel
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hH : 0 < scH N := Real.rpow_pos_of_pos hn _
  have hb : 0 < scBf N := Real.rpow_pos_of_pos hn _
  have he : scRf N / (scH N * scBf N) = (N : ℝ) ^ (-(151039*eta)) := by
    unfold scRf scH scBf powScale
    rw [← Real.rpow_add hn, ← Real.rpow_sub hn]
    congr 1
    push_cast
    ring
  have hr := (div_le_iff₀ (mul_pos hH hb)).mp (he ▸ hlarge N hN)
  calc
    _ ≤ A*scRf N := mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le
    _ ≤ A * (1 / (2*A) * (scH N * scBf N)) := mul_le_mul_of_nonneg_left hr hA.le
    _ = scH N * (scBf N/2) := by field_simp [hA.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (pth_direct_step_lower L (by omega) hlevel) (by positivity)

/-- A visit of the varied predictor is a visit of the reference at the step-length scale. -/
theorem pth_direct_visit {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ κ z : ℝ) (b : Bool)
    (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N) (hok : L.Ok F Λ) (i j : Fin N)
    (hκ : 0 ≤ κ) (hz : z ≤ scRho N) (hsm : (κ+3)*scRf N ≤ L.I.h * (scBf N / 2))
    (hw : scBf N/2 ≤ pth_work_speed F L Z i j b) (t : ℝ) (ht : t ∈ Icc L.I.b L.T')
    (hy : ‖yv F L Z U b i j t‖ ≤ κ*z) (hq : ‖dzQ F L U (Z L.I.a) i j t‖ ≤ scRho N) :
    ‖(F.rel (L.I.from' b) (Z (L.I.from' b)) i j t).1‖ ≤ L.I.h * pth_work_speed F L Z i j b := by
  let s := L.I.from' b
  let u := (F.rel s (Z s) i j t).1
  let p := (F.dz s (Z s) i j t).1
  let q := if b = true ∨ F.mult L.I.a (Z L.I.a) i j = 0 then (0 : Pos) else dzQ F L U (Z L.I.a) i j t
  have hN : 2 ≤ N := h.two
  have hn : 1 ≤ N := by omega
  have hnr : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hnp : (0 : ℝ) < N := zero_lt_one.trans_le hnr
  have hρ : 0 < scRho N := Real.rpow_pos_of_pos hnp _
  have hH : 0 < scH N := Real.rpow_pos_of_pos hnp _
  have hh : 0 < L.I.h := hH.trans_le (pth_direct_step_lower L hn hok.level)
  have hρR : scRho N ≤ scRf N := by
    unfold scRho scRf powScale
    exact Real.rpow_le_rpow_of_exponent_le hnr (by norm_num [eta])
  have hs : s ≤ L.I.b := by cases b <;> simp [s, Step.from', hok.order]
  have ht' : t ∈ Icc s F.θ := ⟨hs.trans ht.1, ht.2.trans hok.stop⟩
  have hp : ‖p-u‖ ≤ 2*scRf N := (cap_pred_rel_errors s (Z s) P Bs T pad Cf cf h i j t ht').1
  have hq' : ‖q‖ ≤ scRho N := by
    unfold q
    split
    · simpa only [norm_zero] using hρ.le
    · exact hq
  have hxy : p + q = yv F L Z U b i j t := rfl
  have hdist : ‖u‖ ≤ ‖p+q‖ + ‖q‖ + ‖p-u‖ := by
    have he : u = ((p+q)-q) - (p-u) := by abel
    conv_lhs => rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  change ‖u‖ ≤ _
  calc
    _ ≤ κ*z + scRho N + 2*scRf N := by rw [hxy] at hdist; exact hdist.trans (add_le_add (add_le_add hy hq') hp)
    _ ≤ (κ+3)*scRf N := by linarith [mul_le_mul_of_nonneg_left (hz.trans hρR) hκ]
    _ ≤ L.I.h * (scBf N/2) := hsm
    _ ≤ _ := mul_le_mul_of_nonneg_left hw hh.le

end ChaosF.Proofs
