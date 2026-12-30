module

public import RieszChaos.ProofsB.Cut.DiscardKernel

@[expose] public section
namespace RieszChaos.ProofsB

open Set
open scoped InnerProductSpace ENNReal

/-- The raw source retains its inner annulus cutoff when it is bounded by
a radial kernel. The inner cutoff is needed for its second moment. -/
theorem cut_source_kernel_radial (D : CutTrial) (N : ℕ) (s : ℝ) (z w : Phase)
    (hN : 1 ≤ N) (hR : 2 * signRstar D.row N ≤ 1)
    {M : ℝ} (hM : ‖D.a N s z - D.a N s w‖ ≤ M) :
    ENNReal.ofReal |cut_Q D N s z w| ≤ ENNReal.ofReal M *
      ({y : Pos | signA D.row N < ‖y‖} : Set Pos).indicator
        (cut_tree_radial (signRstar D.row N) D.row.d) (position z - position w) := by
  let r := ‖position z - position w‖
  let v := ‖velocity z - velocity w‖
  let A := signA D.row N
  let R := signRstar D.row N
  let W := signW D.row N
  let c := (1 - D.χ (v / W)) * (D.χ (r / R) - D.χ (r / A))
  have hAp : 0 < A := signA_pos D.row hN
  have hRp : 0 < R := signRstar_pos D.row hN
  have hWp : 0 < W := lengthScale_pos _ hN
  have hAR : A ≤ R := signA_le_signRstar D.hrow hN
  have hrc : 0 ≤ r / R := div_nonneg (norm_nonneg _) hRp.le
  have hac : 0 ≤ r / A := div_nonneg (norm_nonneg _) hAp.le
  have hwc : 0 ≤ v / W := div_nonneg (norm_nonneg _) hWp.le
  have hmono : D.χ (r / A) ≤ D.χ (r / R) :=
    D.hχ.antitoneOn hrc hac (div_le_div_of_nonneg_left (norm_nonneg _) hAp hAR)
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr (D.hχ.le_one hwc)) (sub_nonneg.mpr hmono)
  have hc' : c ≤ 1 := calc
    _ ≤ 1 * (D.χ (r / R) - D.χ (r / A)) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ (D.hχ.nonneg hwc)) (sub_nonneg.mpr hmono)
    _ ≤ _ := by simpa only [one_mul] using
      (sub_le_self _ (D.hχ.nonneg hac)).trans (D.hχ.le_one hrc)
  have heq : cut_Q D N s z w = c * symbolKernel D.α (D.a N) s z w := by
    rw [cut_discard_cut_Q_eq]
    dsimp [cut_discard_slow, cut_discard_outer, cut_discard_short, c, r, v, R, A, W]
    ring
  have houter (hr : 2 * R ≤ r) : c = 0 := by
    dsimp [c]
    rw [D.hχ.eq_zero _ ((le_div_iff₀ hRp).2 hr),
      D.hχ.eq_zero _ ((le_div_iff₀ hAp).2 (by linarith))]
    simp
  rw [heq]
  by_cases hinner : A < r
  · rw [indicator_of_mem (show position z - position w ∈ {y : Pos | A < ‖y‖} from hinner)]
    exact cut_discard_kernel_radial D N s z w hR hc hc' houter hM
  · have hr := le_of_not_gt hinner
    have hcz : c = 0 := by
      dsimp [c]
      rw [D.hχ.eq_one _ hrc ((div_le_one hRp).2 (hr.trans hAR)),
        D.hχ.eq_one _ hac ((div_le_one hAp).2 hr)]
      simp
    rw [hcz]
    simp

end RieszChaos.ProofsB
