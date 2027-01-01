module

public import VPFPChaos.Tracking.A2.WeakTrunc

/-!
# A2: uniform weak type `(1,1)` for `φ_a * DK *`

We extend the bounded box-supported estimate to every measurable field `Q` by truncation
in space and height and pointwise convergence along the `L¹`-convergent truncations.  The
result is the unconditional uniform weak `(1,1)` bound for `trkA2_DKQ φ a`, with a constant
depending only on the mollifier `φ` and not on `a`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- **Block A2 weak `(1,1)` input**: there exists `A > 0`, independent of `a > 0`, such
that `trkA2_DKQ φ a` is of weak type `(1,1)` with constant `A`. -/
theorem trkA2_weak11_uniform {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) :
    ∃ A : ℝ, 0 < A ∧ ∀ a : ℝ, 0 < a →
      trkA2_WeakType11 (trkA2_DKQ φ a) A := by
  obtain ⟨A0, hA0pos, hbounded⟩ := trkA2_weak11_bounded_box hφ
  refine ⟨2 * A0, by positivity, ?_⟩
  intro a ha Q hQm t ht
  by_cases htop : trkA2_lp 1 Q = ⊤
  · rw [htop]
    have hcoef : ENNReal.ofReal (2 * A0 / t) ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]
      positivity
    rw [ENNReal.mul_top hcoef]
    exact le_top
  · have hlint_ne : (∫⁻ z : Pos, ENNReal.ofReal ‖Q z‖) ≠ ⊤ := by
      intro h
      apply htop
      rw [trkA2_lp_one_eq_lintegral]
      exact h
    have hQint : Integrable Q (volume : Measure Pos) := by
      have hnorm : Integrable (fun z : Pos => ‖Q z‖) (volume : Measure Pos) :=
        (lintegral_ofReal_ne_top_iff_integrable hQm.norm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => norm_nonneg _)).mp hlint_ne
      exact (integrable_norm_iff hQm.aestronglyMeasurable).mp hnorm
    let Qn : ℕ → Pos → Pos := fun n => trkA2_truncField n Q
    have hQnm : ∀ n : ℕ, Measurable (Qn n) := fun n =>
      trkA2_truncField_measurable hQm n
    have hQnint : ∀ n : ℕ, Integrable (Qn n) (volume : Measure Pos) := fun n =>
      trkA2_truncField_integrable hQm hQint n
    have hQnbdd : ∀ (n : ℕ) (z : Pos), ‖Qn n z‖ ≤ (n : ℝ) := fun n z =>
      trkA2_truncField_norm_le n Q z
    have hQnbox : ∀ (n : ℕ) (z : Pos), z ∉ trkA2_box (n + 1) → Qn n z = 0 :=
      fun n z hz => trkA2_truncField_eq_zero_of_notMem_box n Q hz
    have hL1 : Tendsto (fun n : ℕ => ∫ z : Pos, ‖Qn n z - Q z‖) atTop (𝓝 0) :=
      trkA2_truncField_tendsto_L1 hQm hQint
    have hconv : ∀ y : Pos,
        Tendsto (fun n : ℕ => trkA2_DKQ φ a (Qn n) y) atTop
          (𝓝 (trkA2_DKQ φ a Q y)) := fun y =>
      trkA2_DKQ_tendsto_of_L1 hφ ha hQm hQint hQnm hQnint hL1 y
    set C : ENNReal := ENNReal.ofReal (A0 / (t / 2)) * trkA2_lp 1 Q with hCdef
    have hvol_n : ∀ n : ℕ,
        volume {y : Pos | t / 2 < ‖trkA2_DKQ φ a (Qn n) y‖} ≤ C := by
      intro n
      have hb := hbounded a ha (Qn n) (n + 1) (n : ℝ) (by positivity) (hQnm n)
        (hQnbdd n) (hQnbox n) (t / 2) (by linarith)
      refine hb.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [trkA2_lp_one_eq_lintegral, trkA2_lp_one_eq_lintegral]
      refine lintegral_mono fun z => ?_
      exact ENNReal.ofReal_le_ofReal (trkA2_truncField_norm_le_norm n Q z)
    let An : ℕ → Set Pos := fun n =>
      {y : Pos | t / 2 < ‖trkA2_DKQ φ a (Qn n) y‖}
    let BN : ℕ → Set Pos := fun N => ⋂ n ∈ Set.Ici N, An n
    have hcover : {y : Pos | t < ‖trkA2_DKQ φ a Q y‖} ⊆ ⋃ N : ℕ, BN N := by
      intro y hy
      have hy' : t < ‖trkA2_DKQ φ a Q y‖ := hy
      set eps : ℝ := (‖trkA2_DKQ φ a Q y‖ - t) / 2 with heps
      have heps_pos : 0 < eps := by dsimp [eps]; linarith
      have hball := (hconv y).eventually
        (Metric.ball_mem_nhds (trkA2_DKQ φ a Q y) heps_pos)
      have hev : ∀ᶠ n : ℕ in atTop, t / 2 < ‖trkA2_DKQ φ a (Qn n) y‖ := by
        filter_upwards [hball] with n hn
        have hdist : ‖trkA2_DKQ φ a (Qn n) y - trkA2_DKQ φ a Q y‖ < eps := by
          simpa [dist_eq_norm] using hn
        have hrev : ‖trkA2_DKQ φ a Q y - trkA2_DKQ φ a (Qn n) y‖ < eps := by
          simpa [norm_sub_rev] using hdist
        have htri := norm_sub_norm_le (trkA2_DKQ φ a Q y) (trkA2_DKQ φ a (Qn n) y)
        dsimp [eps] at hrev
        linarith [hy', htri, hrev]
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      refine Set.mem_iUnion.mpr ⟨N, ?_⟩
      simp only [BN, Set.mem_iInter, Set.mem_Ici]
      intro n hn
      exact hN n hn
    have hBN_le : ∀ N : ℕ, volume (BN N) ≤ C := by
      intro N
      have hsub : BN N ⊆ An N := by
        intro y hy
        simp only [BN, Set.mem_iInter, Set.mem_Ici] at hy
        exact hy N le_rfl
      exact (measure_mono hsub).trans (hvol_n N)
    have hmono : Monotone BN := by
      intro N M hNM y hy
      simp only [BN, Set.mem_iInter, Set.mem_Ici] at hy ⊢
      intro n hn
      exact hy n (le_trans hNM hn)
    have htend_union := tendsto_measure_iUnion_atTop
      (μ := (volume : Measure Pos)) (s := BN) hmono
    have hunion_le : volume (⋃ N : ℕ, BN N) ≤ C :=
      le_of_tendsto htend_union (Filter.Eventually.of_forall fun N => hBN_le N)
    have hCeq : C = ENNReal.ofReal (2 * A0 / t) * trkA2_lp 1 Q := by
      rw [hCdef]
      congr 1
      field_simp [ht.ne']
    calc volume {y : Pos | t < ‖trkA2_DKQ φ a Q y‖}
        ≤ volume (⋃ N : ℕ, BN N) := measure_mono hcover
      _ ≤ C := hunion_le
      _ = ENNReal.ofReal (2 * A0 / t) * trkA2_lp 1 Q := hCeq

end VPFPChaos.Tracking.A2
