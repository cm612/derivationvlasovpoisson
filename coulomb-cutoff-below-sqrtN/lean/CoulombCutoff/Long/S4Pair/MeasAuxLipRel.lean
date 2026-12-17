module

public import CoulombCutoff.Long.S4Pair.MeasAuxLipTools

/-!
# Relative positions and `d_{ik}`: local Lipschitz bounds (auxiliary to node B.2.1)

Auxiliary to `PairEnv.measAuxAe_dik_locLip` and `PairEnv.measAuxAe_weight_locLip` (`MeasAuxAe`);
realises no numbered statement.  On a bounded box `|t| ≤ T₀`, `‖z‖, ‖z'‖ ≤ ρ` the relative position
`R_s(t, z, z') = x(φ_{t+s,t} z) - x(φ_{t+s,t} z')` is bounded and Lipschitz in `(t, z, z')`
uniformly in `|s| ≤ S` (`MeasAuxLipFlow`); `d_{ik} = dPair` is the parametric integral of a Lipschitz
function of `R_{-s}` (`MeasAuxLipTools`), hence Lipschitz on boxes, hence locally Lipschitz.

Main declarations: `relPos_box`, `locLip_of_boxLip`, `AvgCtx.dPair_locLip`.
-/

@[expose] public section

namespace CoulombCutoff

open Set MeasureTheory Filter Topology

/-- The bounded box `|t| ≤ T₀`, `‖z‖, ‖z'‖ ≤ ρ` of `ℝ × Phase × Phase`. -/
def lipBox (T0 ρ : ℝ) : Set (ℝ × Phase × Phase) :=
  {q | |q.1| ≤ T0 ∧ ‖q.2.1‖ ≤ ρ ∧ ‖q.2.2‖ ≤ ρ}

theorem lipBox_dist_fst (q q' : ℝ × Phase × Phase) : |q.1 - q'.1| ≤ dist q q' := by
  rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _

theorem lipBox_dist_snd_fst (q q' : ℝ × Phase × Phase) : dist q.2.1 q'.2.1 ≤ dist q q' := by
  rw [Prod.dist_eq (x := q)]
  refine le_trans ?_ (le_max_right _ _)
  rw [Prod.dist_eq (x := q.2)]; exact le_max_left _ _

theorem lipBox_dist_snd_snd (q q' : ℝ × Phase × Phase) : dist q.2.2 q'.2.2 ≤ dist q q' := by
  rw [Prod.dist_eq (x := q)]
  refine le_trans ?_ (le_max_right _ _)
  rw [Prod.dist_eq (x := q.2)]; exact le_max_right _ _

/-- The unit ball around `q₀` lies in a box. -/
theorem ball_subset_lipBox (q₀ : ℝ × Phase × Phase) :
    Metric.ball q₀ 1 ⊆ lipBox (|q₀.1| + 1) (max ‖q₀.2.1‖ ‖q₀.2.2‖ + 1) := by
  intro q hq
  rw [Metric.mem_ball] at hq
  have h1 := lipBox_dist_fst q q₀
  have h2 := lipBox_dist_snd_fst q q₀
  have h3 := lipBox_dist_snd_snd q q₀
  refine ⟨?_, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub q.1 q₀.1
    linarith
  · have := norm_le_norm_add_norm_sub' q.2.1 q₀.2.1
    rw [← dist_eq_norm] at this
    have := le_max_left ‖q₀.2.1‖ ‖q₀.2.2‖
    linarith
  · have := norm_le_norm_add_norm_sub' q.2.2 q₀.2.2
    rw [← dist_eq_norm] at this
    have := le_max_right ‖q₀.2.1‖ ‖q₀.2.2‖
    linarith

/-- Local Lipschitz continuity from Lipschitz bounds on all boxes. -/
theorem locLip_of_boxLip {V : Type*} [PseudoMetricSpace V] {F : ℝ × Phase × Phase → V}
    (h : ∀ T0 ρ : ℝ, 0 ≤ T0 → 0 ≤ ρ → LipOnSet (lipBox T0 ρ) F) : LocallyLipschitz F := by
  intro q₀
  obtain ⟨L, hL, hLip⟩ := h (|q₀.1| + 1) (max ‖q₀.2.1‖ ‖q₀.2.2‖ + 1) (by positivity)
    (by positivity)
  refine ⟨L.toNNReal, Metric.ball q₀ 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.coe_toNNReal _ hL]
  exact hLip x (ball_subset_lipBox q₀ hx) y (ball_subset_lipBox q₀ hy)

/-- Boundedness and Lipschitz continuity of the relative position on a box, uniformly in
`|s| ≤ S`. -/
theorem relPos_box (c : AvgCtx) (hf : IsClassicalVPSolution c.ω c.f)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) {T0 S ρ : ℝ} (hT0 : 0 ≤ T0) (hS : 0 ≤ S)
    (hρ : 0 ≤ ρ) :
    ∃ M B : ℝ, 0 ≤ M ∧ (∀ q ∈ lipBox T0 ρ, ∀ s ∈ Icc (-S) S,
        ‖c.relPos q.1 s q.2.1 q.2.2‖ ≤ B) ∧
      ∀ s ∈ Icc (-S) S, ∀ q ∈ lipBox T0 ρ, ∀ q' ∈ lipBox T0 ρ,
        dist (c.relPos q.1 s q.2.1 q.2.2) (c.relPos q'.1 s q'.2.1 q'.2.2) ≤ M * dist q q' := by
  have hT : 0 ≤ T0 + S := by linarith
  obtain ⟨M, hM0, hM⟩ := flow_lipschitz_box hf hφ hT hρ
  obtain ⟨B, hB⟩ := flow_bound_box hf hφ (ρ := ρ) hT
  have hmem : ∀ (t s : ℝ), |t| ≤ T0 → s ∈ Icc (-S) S → t + s ∈ Icc (-(T0 + S)) (T0 + S) ∧
      t ∈ Icc (-(T0 + S)) (T0 + S) := by
    intro t s ht hs
    have := abs_le.1 ht
    have := hs.1; have := hs.2
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine ⟨6 * M, 2 * B, by positivity, fun q hq s hs => ?_, fun s hs q hq q' hq' => ?_⟩
  · have h := hB (q.1 + s) (hmem q.1 s hq.1 hs).1 q.1 (hmem q.1 s hq.1 hs).2 q.2.1 hq.2.1
    have h' := hB (q.1 + s) (hmem q.1 s hq.1 hs).1 q.1 (hmem q.1 s hq.1 hs).2 q.2.2 hq.2.2
    unfold AvgCtx.relPos AvgCtx.pathAt
    calc _ ≤ ‖(c.φ (q.1 + s) q.1 q.2.1).1‖ + ‖(c.φ (q.1 + s) q.1 q.2.2).1‖ := norm_sub_le _ _
      _ ≤ ‖c.φ (q.1 + s) q.1 q.2.1‖ + ‖c.φ (q.1 + s) q.1 q.2.2‖ :=
          add_le_add (norm_fst_le _) (norm_fst_le _)
      _ ≤ 2 * B := by linarith
  · have hq1 := hmem q.1 s hq.1 hs
    have hq1' := hmem q'.1 s hq'.1 hs
    have h1 := hM _ hq1.1 _ hq1'.1 _ hq1.2 _ hq1'.2 q.2.1 q'.2.1 hq.2.1 hq'.2.1
    have h2 := hM _ hq1.1 _ hq1'.1 _ hq1.2 _ hq1'.2 q.2.2 q'.2.2 hq.2.2 hq'.2.2
    have e : |q.1 + s - (q'.1 + s)| = |q.1 - q'.1| := by congr 1; ring
    rw [e] at h1 h2
    have d1 := lipBox_dist_fst q q'
    have d2 := lipBox_dist_snd_fst q q'
    have d3 := lipBox_dist_snd_snd q q'
    unfold AvgCtx.relPos AvgCtx.pathAt
    rw [dist_eq_norm]
    calc _ = ‖((c.φ (q.1 + s) q.1 q.2.1).1 - (c.φ (q'.1 + s) q'.1 q'.2.1).1) -
            ((c.φ (q.1 + s) q.1 q.2.2).1 - (c.φ (q'.1 + s) q'.1 q'.2.2).1)‖ := by congr 1; abel
      _ ≤ ‖(c.φ (q.1 + s) q.1 q.2.1).1 - (c.φ (q'.1 + s) q'.1 q'.2.1).1‖ +
            ‖(c.φ (q.1 + s) q.1 q.2.2).1 - (c.φ (q'.1 + s) q'.1 q'.2.2).1‖ := norm_sub_le _ _
      _ ≤ dist (c.φ (q.1 + s) q.1 q.2.1) (c.φ (q'.1 + s) q'.1 q'.2.1) +
            dist (c.φ (q.1 + s) q.1 q.2.2) (c.φ (q'.1 + s) q'.1 q'.2.2) := by
          rw [dist_eq_norm, dist_eq_norm]
          refine add_le_add ?_ ?_
          · rw [← Prod.fst_sub]; exact norm_fst_le _
          · rw [← Prod.fst_sub]; exact norm_fst_le _
      _ ≤ M * (dist q.2.1 q'.2.1 + |q.1 - q'.1| + |q.1 - q'.1|) +
            M * (dist q.2.2 q'.2.2 + |q.1 - q'.1| + |q.1 - q'.1|) := add_le_add h1 h2
      _ ≤ _ := by nlinarith [mul_nonneg hM0 (dist_nonneg (x := q) (y := q'))]

/-- The relative position is continuous in the time shift `s`. -/
theorem relPos_continuous_s (c : AvgCtx) (hf : IsClassicalVPSolution c.ω c.f)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) (t : ℝ) (z z' : Phase) :
    Continuous fun s : ℝ => c.relPos t s z z' := by
  have hc := IsVlasovCharacteristic.continuous_aux hf hφ
  have h1 : ∀ w : Phase, Continuous fun s : ℝ => c.φ (t + s) t w := fun w =>
    hc.comp (by fun_prop : Continuous fun s : ℝ => (t + s, t, w))
  unfold AvgCtx.relPos AvgCtx.pathAt
  exact (continuous_fst.comp (h1 z)).sub (continuous_fst.comp (h1 z'))

/-- `d_{ik}` (`dPair`) is locally Lipschitz in `(t, z, z')` (`m > 0`, `K_ε` Lipschitz with
`K_ε 0 = 0`, `χ` a cutoff profile). -/
theorem AvgCtx.dPair_locLip (c : AvgCtx) (hf : IsClassicalVPSolution c.ω c.f)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) (hχ : IsCutoffProfile c.χ) {Kε : Pos → Pos}
    {Lk : ℝ} (hLk : 0 ≤ Lk) (hK : ∀ x y, ‖Kε x - Kε y‖ ≤ Lk * ‖x - y‖) (hK0 : Kε 0 = 0)
    (N : ℕ) {m : ℝ} (hm : 0 < m) :
    LocallyLipschitz (fun q : ℝ × Phase × Phase => c.dPair Kε N m q.1 q.2.1 q.2.2) := by
  refine locLip_of_boxLip fun T0 ρ hT0 hρ => ?_
  obtain ⟨M, B, hM0, hB, hM⟩ := relPos_box c hf hφ hT0 hm.le hρ
  obtain ⟨Lc, hLc, hKc⟩ := lipOnSet_kernelCut hχ hLk hK hK0 hm (max B 0)
  have hKcont : Continuous fun x : Pos => c.χ (‖x‖ / m) • Kε x := by
    have hKε : Continuous Kε := by
      refine (LipschitzWith.of_dist_le_mul (K := Lk.toNNReal) fun x y => ?_).continuous
      rw [Real.coe_toNNReal _ hLk, dist_eq_norm, dist_eq_norm]; exact hK x y
    exact (hχ.contDiff.continuous.comp (continuous_norm.div_const m)).smul hKε
  unfold AvgCtx.dPair
  refine LipOnSet.const_smul ?_ _
  refine LipOnSet.integral hm.le (L := Lc * M) (mul_nonneg hLc hM0) ?_ ?_
  · intro s hs q hq q' hq'
    have hs' : -s ∈ Icc (-m) m := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hR := hB q hq (-s) hs'
    have hR' := hB q' hq' (-s) hs'
    have hd := hM (-s) hs' q hq q' hq'
    have hmem : ∀ R : Pos, ‖R‖ ≤ B → R ∈ Metric.closedBall (0 : Pos) (max B 0) := fun R h => by
      rw [mem_closedBall_zero_iff]; exact h.trans (le_max_left _ _)
    have hk := hKc _ (hmem _ hR) _ (hmem _ hR')
    have hsc : |1 - s / m| ≤ 1 := by
      rw [abs_le]; constructor
      · have := div_le_one hm |>.2 hs.2; linarith
      · have := div_nonneg hs.1 hm.le; linarith
    unfold AvgCtx.shiftK
    rw [dist_smul₀, Real.norm_eq_abs]
    calc |1 - s / m| * dist (c.χ (‖c.relPos q.1 (-s) q.2.1 q.2.2‖ / m) • Kε (c.relPos q.1 (-s) q.2.1 q.2.2))
          (c.χ (‖c.relPos q'.1 (-s) q'.2.1 q'.2.2‖ / m) • Kε (c.relPos q'.1 (-s) q'.2.1 q'.2.2))
        ≤ 1 * (Lc * dist (c.relPos q.1 (-s) q.2.1 q.2.2) (c.relPos q'.1 (-s) q'.2.1 q'.2.2)) :=
          mul_le_mul hsc hk dist_nonneg zero_le_one
      _ ≤ 1 * (Lc * (M * dist q q')) := by gcongr
      _ = _ := by ring
  · intro q hq
    refine Continuous.intervalIntegrable ?_ _ _
    have hr : Continuous fun s : ℝ => c.relPos q.1 (-s) q.2.1 q.2.2 :=
      (relPos_continuous_s c hf hφ q.1 q.2.1 q.2.2).comp continuous_neg
    exact (continuous_const.sub (continuous_id.div_const m)).smul
      (show Continuous fun s : ℝ => c.χ (‖c.relPos q.1 (-s) q.2.1 q.2.2‖ / m) •
          Kε (c.relPos q.1 (-s) q.2.1 q.2.2) from hKcont.comp hr)

end CoulombCutoff
