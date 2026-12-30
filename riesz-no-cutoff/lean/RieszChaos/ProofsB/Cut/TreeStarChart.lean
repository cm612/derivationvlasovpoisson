module

public import RieszChaos.ProofsB.Cut.TreeChart
public import RieszChaos.ProofsB.Cut.TreePreimageForest
public import RieszChaos.ProofsB.Cut.CutRepeatGoodMeas
public import RieszChaos.ProofsB.Cut.CutPathMeas

@[expose] public section

namespace RieszChaos.ProofsB

open Set Metric MeasureTheory Function Filter
open scoped ENNReal

/-- The fixed-velocity section of two satellite marks. -/
noncomputable def cut_star_section {N : ℕ} (Z : Config N) (j k : Fin N)
    (v w : Pos) (x : Pos × Pos) : Config N :=
  update (update Z j (x.1,v)) k (x.2,w)

/-- Both relative coordinates point from the fixed root to the satellite. -/
noncomputable def cut_star_position {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (χ : ℝ → ℝ) (row : ScalesRow)
    (n N : ℕ) (s : ℝ) (i j k : Fin N) (u t : ℝ)
    (Z : Config N) (v w : Pos) (x : Pos × Pos) : Pos × Pos :=
  let Y := cut_star_section Z j k v w x
  let P := fun l a r => position (predictedPath α χ row flow.Φ n s N i l a r Y)
  (P j j u - P j i u, P k k t - P k i t)

private theorem cut_star_section_measurable {N : ℕ} (Z : Config N) (j k : Fin N) (v w : Pos) :
    Measurable (cut_star_section Z j k v w) := by
  apply measurable_pi_iff.mpr
  intro a
  by_cases hak : a = k
  · subst a
    simpa [cut_star_section] using (measurable_snd.prodMk measurable_const :
      Measurable (fun x : Pos × Pos => (x.2,w)))
  by_cases haj : a = j
  · subst a
    simpa [cut_star_section, hak] using (measurable_fst.prodMk measurable_const :
      Measurable (fun x : Pos × Pos => (x.1,v)))
  · simp [cut_star_section, hak, haj]

/-- Density domination for the actual two-prediction chart, from a joint
position derivative estimate near each point of the one-row good locus. -/
theorem cut_star_chart_of_local_deriv {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
      ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      ∀ u ∈ Icc 0 (signH row N), ∀ t ∈ Icc 0 (signH row N),
      ∀ (Z : Config N) (v w : Pos),
      let G := {x | PredictionGoodRow 1 α T f χ row flow s N (cut_star_section Z j k v w x)}
      let F := cut_star_position flow χ row n N s i j k u t Z v w
      (∀ x ∈ G, ∀ y ∈ closedBall x (signBPrime row N), DifferentiableAt ℝ F y ∧
        ‖fderiv ℝ F y - ContinuousLinearMap.id ℝ (Pos × Pos)‖ < δ) →
      ∀ (g : Pos × Pos → ℝ) (M : ℝ), 0 ≤ M → (∀ x ∈ G, g x ≤ M) →
      Measure.map F (((volume : Measure (Pos × Pos)).withDensity (fun x => ENNReal.ofReal (g x))).restrict G) ≤
        ENNReal.ofReal (2 * M) • volume := by
  let L := ContinuousLinearMap.id ℝ (Pos × Pos)
  have hL : L.det = 1 := LinearMap.det_id
  obtain ⟨δ₀, hδ₀, hdet⟩ := cut_chart_eventually_det_lower L (by rw [hL]; norm_num)
  let δ := min δ₀ (1/2 : ℝ)
  refine ⟨δ, lt_min hδ₀ (by norm_num), ?_⟩
  filter_upwards [cut_tree_predicted_preimage_edge flow hα hf hχ row hrow hd,
    cut_tree_preimage_scale row hrow 0, eventually_ge_atTop (1 : ℕ)] with N hedge hscale hN
  intro s hs n hn i j k hij hik hjk u hu t ht Z v w G F hlocal g M hM hg
  have hS := cut_star_section_measurable Z j k v w
  have hG : MeasurableSet G := (cut_repeat_good_meas hα hf.toC2 hχ hrow flow hs N).preimage hS
  have hP (l a : Fin N) (r : ℝ) : Measurable (fun x : Pos × Pos => position
      (predictedPath α χ row flow.Φ n s N i l a r (cut_star_section Z j k v w x))) := by
    exact measurable_fst.comp ((cut_meas_predictedPath (α := α) hχ row flow.measurable n N i l a).comp
      (measurable_const.prodMk (measurable_const.prodMk hS)))
  have hF : Measurable F := ((hP j j u).sub (hP j i u)).prodMk ((hP k k t).sub (hP k i t))
  have hclose (x y : Pos × Pos) (hx : x ∈ G) (hy : y ∈ G) (he : F x = F y) :
      ‖x - y‖ ≤ signBPrime row N := by
    have hroot (z : Pos × Pos) : cut_star_section Z j k v w z i = Z i := by
      simp [cut_star_section, hij, hik]
    have hj (z : Pos × Pos) : cut_star_section Z j k v w z j = (z.1,v) := by
      simp [cut_star_section, hjk]
    have hk (z : Pos × Pos) : cut_star_section Z j k v w z k = (z.2,w) := by simp [cut_star_section]
    let X := cut_star_section Z j k v w x
    let Y := cut_star_section Z j k v w y
    have hvi : velocity (X i) = velocity (Y i) := by dsimp [X,Y]; rw [hroot, hroot]
    have hvj : velocity (X j) = velocity (Y j) := by dsimp [X,Y]; rw [hj, hj]; rfl
    have hvk : velocity (X k) = velocity (Y k) := by dsimp [X,Y]; rw [hk, hk]; rfl
    have hpj := hedge s hs n hn i j hij u hu X Y hx hy hvi hvj
      (by simpa only [F, cut_star_position, neg_sub] using congrArg (fun p : Pos × Pos => -p.1) he)
    have hpk := hedge s hs n hn i k hik t ht X Y hx hy hvi hvk
      (by simpa only [F, cut_star_position, neg_sub] using congrArg (fun p : Pos × Pos => -p.2) he)
    simp only [X, Y, hroot, hj, hk, position, sub_self, norm_zero, mul_zero, zero_add] at hpj hpk
    rw [Prod.norm_def, max_le_iff]
    simp only [pow_zero, one_mul] at hscale
    exact ⟨hpj.trans hscale, hpk.trans hscale⟩
  have hLnorm (x : Pos × Pos) : (1 : ℝ) * ‖x‖ ≤ ‖L x‖ := by simp [L]
  have hinj : InjOn F G := cut_chart_injOn_of_segment (b := 1) (c := 1/2) (by norm_num) hLnorm
    (F' := fderiv ℝ F) (by
      intro x hx y hy he z hz
      have hyb : y ∈ closedBall x (signBPrime row N) := by
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
        exact hclose x y hx hy he
      have hxb : x ∈ closedBall x (signBPrime row N) := mem_closedBall_self (signBPrime_pos' row hN).le
      have hzb := (convex_closedBall x (signBPrime row N)).segment_subset hxb hyb hz
      have h := hlocal x hx z hzb
      exact ⟨h.1.hasFDerivAt.hasFDerivWithinAt, h.2.le.trans (min_le_right _ _)⟩)
  have hh (x : Pos × Pos) : x ∈ closedBall x (signBPrime row N) :=
    mem_closedBall_self (signBPrime_pos' row hN).le
  have hdif x hx := (hlocal x hx x (hh x)).1.hasFDerivAt.hasFDerivWithinAt (s := G)
  have hdet' (x : Pos × Pos) (hx : x ∈ G) : (1/2 : ℝ) ≤ |(fderiv ℝ F x).det| := by
    have h := hdet (fderiv ℝ F x) ((hlocal x hx x (hh x)).2.trans_le (min_le_left _ _))
    simpa [hL] using h
  simpa [div_eq_mul_inv, mul_comm] using
    cut_chart_map_le_of_det volume hG hF hdif hinj (by norm_num) hM hdet' hg

end RieszChaos.ProofsB
