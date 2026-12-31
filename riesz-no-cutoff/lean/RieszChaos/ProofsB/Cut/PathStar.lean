module
public import RieszChaos.ProofsB.Cut.PathStarInverse
public import RieszChaos.ProofsB.Cut.PathGood

public import RieszChaos.ProofsB.Cut.TreeStarInverse
public import RieszChaos.ProofsB.Cut.ChartMixed

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory Function Filter
open scoped ENNReal NNReal

/-- The two-prediction chart for a shared root, independent offsets and
fixed satellite velocities. Its inverse distortion is at most four in
six dimensions. -/
theorem cut_path_star (D : CutTrial) (hf : SgcPath D.α D.T D.g) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
    ∀ u ∈ Icc 0 (signH D.row N), ∀ t ∈ Icc 0 (signH D.row N),
    ∀ Z : Config N, ∀ v w : Pos,
    let A := cut_chart_section Z j k v w
    let F := fun p => (cut_tree_position D n N s i j u (A p), cut_tree_position D n N s i k t (A p))
    let vol := (volume : Measure Pos).prod volume
    Measure.map F (vol.restrict (A ⁻¹' cut_chart_good D s N)) ≤ (4096:ℝ≥0∞) • vol := by
  filter_upwards [cut_path_star_inverse D.flow D.hα hf D.hχ D.row D.hrow D.hd] with N hInv
  intro s hs n hn i j k hij hik hjk u hu t ht Z v w A F vol
  have hA := cut_chart_section_meas Z j k v w
  have hG : MeasurableSet (cut_chart_good D s N) :=
    cut_path_good_meas D.hα hf D.hχ D.hrow D.flow hs N
  have hF : Measurable F := ((cut_chart_Y_meas D n N s i j u).comp hA).prodMk
    ((cut_chart_Y_meas D n N s i k t).comp hA)
  let F' := cut_star_position D.flow D.χ D.row n N s i j k u t Z v w
  have he (p : Pos × Pos) : cut_star_section Z j k v w p.swap = A p := by
    unfold cut_star_section A cut_chart_section
    rw [update_comm hjk]
    rfl
  have hF' (p : Pos × Pos) : F' p.swap = -F p := by
    simp only [F', cut_star_position, he, F, cut_tree_position, Prod.neg_mk, neg_sub]
  have H (p : Pos × Pos) (hp : p ∈ A ⁻¹' cut_chart_good D s N)
      (q : Pos × Pos) (hq : q ∈ A ⁻¹' cut_chart_good D s N) :
      dist p q ≤ ((4 : ℝ≥0) : ℝ) * dist (F p) (F q) := by
    have hp' : PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N
        (cut_star_section Z j k v w p.swap) := by rw [he]; exact hp
    have hq' : PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N
        (cut_star_section Z j k v w q.swap) := by rw [he]; exact hq
    have h := hInv s hs n hn i j k hij hik hjk u hu t ht Z v w p.swap hp' q.swap hq'
    change dist p.swap q.swap ≤ 4 * dist (F' p.swap) (F' q.swap) at h
    rw [hF', hF', dist_neg_neg] at h
    simpa only [Prod.dist_eq, Prod.fst_swap, Prod.snd_swap, max_comm, NNReal.coe_ofNat] using h
  have hcmp := cut_chart_map_le_of_coercive vol (hG.preimage hA) hF H
    (g := fun _ => 1) (M := 1) (fun _ _ => le_rfl)
  have hdim : Module.finrank ℝ (Pos × Pos) = 6 := by
    rw [Module.finrank_prod]
    rw [finrank_euclideanSpace_fin]
  simpa [withDensity_one, hdim, ENNReal.rpow_natCast, show (4 : ℝ≥0∞)^6 = 4096 by norm_num] using hcmp

end RieszChaos.ProofsB
