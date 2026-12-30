module

public import RieszChaos.ProofsB.Cut.DiscardSplit
public import RieszChaos.ProofsB.Cut.TreePair

@[expose] public section
namespace RieszChaos.ProofsB

open Set
open scoped InnerProductSpace ENNReal

/-- An arbitrary nonnegative cutoff multiplier bounded by one keeps the
radial majorant of the symbol kernel on its support. -/
theorem cut_discard_kernel_radial (D : CutTrial) (N : ℕ) (s : ℝ) (z w : Phase)
    {R c M : ℝ} (hR : 2 * R ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hsupp : 2 * R ≤ ‖position z - position w‖ → c = 0)
    (hM : ‖D.a N s z - D.a N s w‖ ≤ M) :
    ENNReal.ofReal |c * symbolKernel D.α (D.a N) s z w| ≤ ENNReal.ofReal M *
      cut_tree_radial R D.row.d (position z - position w) := by
  let y := position z - position w
  have hM₀ := (norm_nonneg _).trans hM
  by_cases hy : y ∈ Metric.ball (0 : Pos) (2 * R)
  · have hn : ‖y‖ < 2 * R := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    have hk : ‖rieszKernel D.α y‖ ≤ ‖y‖ ^ (-2 + (D.row.d : ℝ)) := by
      by_cases h : y = 0
      · simp only [h, rieszKernel_zero, norm_zero]
        exact Real.rpow_nonneg le_rfl _
      · rw [norm_rieszKernel D.α h]
        apply Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr h) (hn.le.trans hR)
        linarith [D.hd]
    unfold cut_tree_radial
    rw [indicator_of_mem hy, ← ENNReal.ofReal_mul hM₀]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_mul, abs_of_nonneg hc]
    calc
      _ ≤ |symbolKernel D.α (D.a N) s z w| := mul_le_of_le_one_left (abs_nonneg _) hc'
      _ ≤ ‖D.a N s z - D.a N s w‖ * ‖rieszKernel D.α y‖ := abs_real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul hM hk (norm_nonneg _) hM₀
  · have hn : 2 * R ≤ ‖y‖ := le_of_not_gt (by simpa only [Metric.mem_ball, dist_zero_right] using hy)
    simp [hsupp hn]

theorem cut_discard_cutoff_radial (D : CutTrial) (N : ℕ) (s : ℝ) (z w : Phase)
    {R M : ℝ} (hR₀ : 0 < R) (hR : 2 * R ≤ 1)
    (hM : ‖D.a N s z - D.a N s w‖ ≤ M) :
    ENNReal.ofReal |D.χ (‖position z - position w‖ / R) * symbolKernel D.α (D.a N) s z w| ≤
      ENNReal.ofReal M * cut_tree_radial R D.row.d (position z - position w) := by
  have hn := div_nonneg (norm_nonneg (position z - position w)) hR₀.le
  exact cut_discard_kernel_radial D N s z w hR (D.hχ.nonneg hn) (D.hχ.le_one hn)
    (fun hy => D.hχ.eq_zero _ ((le_div_iff₀ hR₀).2 hy)) hM

/-- At slow relative velocity the symbol difference supplies one further
power of the speed cutoff when the two spatial radii are at most the
speed radius. -/
theorem cut_discard_slow_radial (D : CutTrial) (N : ℕ) (s : ℝ) (z w : Phase)
    (hN : 1 ≤ N) (hR : 2 * signRstar D.row N ≤ 1)
    (hRW : signRstar D.row N ≤ signW D.row N) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ‖D.a N s z - D.a N s w‖ ≤ L *
      (‖position z - position w‖ + ‖velocity z - velocity w‖)) :
    ENNReal.ofReal |cut_discard_slow D N s z w| ≤
      ENNReal.ofReal (4 * L * signW D.row N) *
      (Metric.ball (0 : Pos) (2 * signW D.row N)).indicator (fun _ => (1 : ℝ≥0∞))
        (velocity z - velocity w) *
      cut_tree_radial (signRstar D.row N) D.row.d (position z - position w) := by
  let r := ‖position z - position w‖
  let v := ‖velocity z - velocity w‖
  let R := signRstar D.row N
  let A := signA D.row N
  let W := signW D.row N
  have hRp : 0 < R := signRstar_pos D.row hN
  have hAp : 0 < A := signA_pos D.row hN
  have hWp : 0 < W := lengthScale_pos _ hN
  have hAR : A ≤ R := signA_le_signRstar D.hrow hN
  let c := D.χ (v / W) * (D.χ (r / R) - D.χ (r / A))
  have hrc : 0 ≤ r / R := div_nonneg (norm_nonneg _) hRp.le
  have hac : 0 ≤ r / A := div_nonneg (norm_nonneg _) hAp.le
  have hwc : 0 ≤ v / W := div_nonneg (norm_nonneg _) hWp.le
  have hmono : D.χ (r / A) ≤ D.χ (r / R) :=
    D.hχ.antitoneOn hrc hac (div_le_div_of_nonneg_left (norm_nonneg _) hAp hAR)
  have hc : 0 ≤ c := mul_nonneg (D.hχ.nonneg hwc) (sub_nonneg.mpr hmono)
  have hc' : c ≤ 1 := calc
    _ ≤ 1 * (D.χ (r / R) - D.χ (r / A)) :=
      mul_le_mul_of_nonneg_right (D.hχ.le_one hwc) (sub_nonneg.mpr hmono)
    _ ≤ _ := by simpa only [one_mul] using
      (sub_le_self _ (D.hχ.nonneg hac)).trans (D.hχ.le_one hrc)
  have heq : cut_discard_slow D N s z w = c * symbolKernel D.α (D.a N) s z w := by
    dsimp [cut_discard_slow, cut_discard_outer, cut_discard_short, c, r, v, R, A, W]
    ring
  have hsupp (hr : 2 * R ≤ r) : c = 0 := by
    dsimp [c]
    rw [D.hχ.eq_zero _ ((le_div_iff₀ hRp).2 hr),
      D.hχ.eq_zero _ ((le_div_iff₀ hAp).2 (by linarith))]
    simp
  by_cases hv : v < 2 * W
  · have hb : velocity z - velocity w ∈ Metric.ball (0 : Pos) (2 * W) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hv
    rw [indicator_of_mem hb, mul_one]
    by_cases hr : r < 2 * R
    · rw [heq]
      apply cut_discard_kernel_radial D N s z w hR hc hc' hsupp
      refine hLip.trans ?_
      change L * (r + v) ≤ 4 * L * W
      calc
        _ ≤ L * (4 * W) := mul_le_mul_of_nonneg_left (by linarith) hL
        _ = _ := by ring
    · rw [heq, hsupp (le_of_not_gt hr)]
      simp
  · have hz : D.χ (v / W) = 0 := D.hχ.eq_zero _ ((le_div_iff₀ hWp).2 (le_of_not_gt hv))
    rw [heq]
    simp [c, hz]

end RieszChaos.ProofsB
