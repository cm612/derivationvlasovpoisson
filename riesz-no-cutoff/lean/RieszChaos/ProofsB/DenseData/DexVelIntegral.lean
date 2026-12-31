module

public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoVelIntegral

/-! # Port of `ex_velocity_integral_holder` to an arbitrary time index type

The old lemma is stated for the index type `TI = ↥[-1,2]`; its proof only uses the
index abstractly, so the port takes a topological index type `ι` as a parameter. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology RieszChaos

namespace RepulsiveChaos.ExampleSplit

theorem dex_velocity_integral_holder {ι : Type} [TopologicalSpace ι] (m : ℕ) {c : ℝ} (hc : 0 < c) {β : ℝ} (hβ0 : 0 ≤ β)
    (F : ι → Phase → ℝ) (hF : JetH (expW c) β m ℝ F) (hK : ∃ K : ℝ, ∀ t z, ‖F t z‖ ≤ K * expW c z) :
    ∃ H : ℝ, ∀ (t : ι) (x y : Pos), ‖x - y‖ ≤ 1 →
      ‖iteratedFDeriv ℝ m (fun x : Pos => ∫ v : Pos, F t (x, v)) x -
          iteratedFDeriv ℝ m (fun x : Pos => ∫ v : Pos, F t (x, v)) y‖ ≤ H * ‖x - y‖ ^ β := by
  obtain ⟨hcd, ⟨Kb, hKb⟩, -, ⟨H, hH⟩⟩ := jet_to_contDiff m hF
  obtain ⟨K0, hK0⟩ := hK
  have hKc0 : (0 : ℝ) ≤ max (max K0 Kb) 0 := le_max_right _ _
  have hKall : ∀ t : ι, ∀ j ≤ m, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (F t) z‖ ≤ max (max K0 Kb) 0 * expW c z := by
    intro t j hj z
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      rw [norm_iteratedFDeriv_zero]
      exact (hK0 t z).trans (mul_le_mul_of_nonneg_right
        ((le_max_left K0 Kb).trans (le_max_left _ _)) (vi_expW_nonneg c z))
    · exact (hKb t z j hpos hj).trans (mul_le_mul_of_nonneg_right
        ((le_max_right K0 Kb).trans (le_max_left _ _)) (vi_expW_nonneg c z))
  refine ⟨|H| * ∫ v : Pos, Real.exp (-(c * ‖v‖)), ?_⟩
  intro t x y hxy
  have hFt : ContDiff ℝ m (F t) := hcd t
  have hsl : ∀ j ≤ m, ∀ p v : Pos,
      ‖iteratedFDeriv ℝ j (fun q : Pos => F t (q, v)) p‖ ≤
        max (max K0 Kb) 0 * Real.exp (-(c * ‖v‖)) := by
    intro j hj p v
    rw [vi_slice hFt j hj p v]
    calc _ ≤ ‖iteratedFDeriv ℝ j (F t) (p, v)‖ := vi_comp_norm_le _ _
      _ ≤ max (max K0 Kb) 0 * expW c ((p, v) : Phase) := hKall t j hj _
      _ ≤ max (max K0 Kb) 0 * Real.exp (-(c * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (vi_expW_le hc p v) hKc0
  have hint : ∀ j ≤ m, ∀ p : Pos,
      Integrable (fun v : Pos => iteratedFDeriv ℝ j (fun q : Pos => F t (q, v)) p) := by
    intro j hj p
    exact Integrable.mono' ((integrable_exp_neg_norm_val hc).const_mul _)
      (vi_cont hFt j hj p).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => hsl j hj p v)
  obtain ⟨-, hV0⟩ := contDiffOn_integral_of_dom (P := Pos) (G := ℝ) (U := univ) isOpen_univ
    (n := m) (F := fun q v => F t (q, v))
    (Filter.Eventually.of_forall fun v =>
      (hFt.comp (contDiff_id.prodMk contDiff_const)).contDiffOn)
    (fun j hj p _ => (vi_cont hFt j hj p).aestronglyMeasurable)
    (fun j hj => ⟨fun v => max (max K0 Kb) 0 * Real.exp (-(c * ‖v‖)),
      (integrable_exp_neg_norm_val hc).const_mul _,
      Filter.Eventually.of_forall fun v p _ => hsl j hj p v⟩)
  have hrho : ∀ p : Pos, iteratedFDeriv ℝ m (fun x : Pos => ∫ v : Pos, F t (x, v)) p =
      ∫ v : Pos, iteratedFDeriv ℝ m (fun q : Pos => F t (q, v)) p :=
    fun p => hV0 m le_rfl p (Set.mem_univ p)
  rw [hrho x, hrho y, ← integral_sub (hint m le_rfl x) (hint m le_rfl y)]
  have hI : ∀ v : Pos,
      ‖iteratedFDeriv ℝ m (fun q : Pos => F t (q, v)) x -
          iteratedFDeriv ℝ m (fun q : Pos => F t (q, v)) y‖ ≤
        |H| * ‖x - y‖ ^ β * Real.exp (-(c * ‖v‖)) := by
    intro v
    rw [vi_slice hFt m le_rfl x v, vi_slice hFt m le_rfl y v, ← map_sub (vi_comp m)]
    refine (vi_comp_norm_le _ _).trans ?_
    have hdist : ‖((x, v) : Phase) - (y, v)‖ = ‖x - y‖ := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
      exact max_eq_left (norm_nonneg _)
    have hH' := hH t (x, v) (y, v) (by rw [hdist]; exact hxy)
    rw [hdist] at hH'
    calc _ ≤ H * ‖x - y‖ ^ β * expW c ((x, v) : Phase) := hH'
      _ ≤ |H| * ‖x - y‖ ^ β * expW c ((x, v) : Phase) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self H)
            (Real.rpow_nonneg (norm_nonneg _) _)) (vi_expW_nonneg c _)
      _ ≤ |H| * ‖x - y‖ ^ β * Real.exp (-(c * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (vi_expW_le hc x v)
            (mul_nonneg (abs_nonneg H) (Real.rpow_nonneg (norm_nonneg _) _))
  calc _ ≤ ∫ v : Pos, ‖iteratedFDeriv ℝ m (fun q : Pos => F t (q, v)) x -
          iteratedFDeriv ℝ m (fun q : Pos => F t (q, v)) y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : Pos, |H| * ‖x - y‖ ^ β * Real.exp (-(c * ‖v‖)) :=
          integral_mono ((hint m le_rfl x).sub (hint m le_rfl y)).norm
            ((integrable_exp_neg_norm_val hc).const_mul _) hI
    _ = |H| * ‖x - y‖ ^ β * ∫ v : Pos, Real.exp (-(c * ‖v‖)) := integral_const_mul _ _
    _ = (|H| * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖x - y‖ ^ β := by ring

end RepulsiveChaos.ExampleSplit
