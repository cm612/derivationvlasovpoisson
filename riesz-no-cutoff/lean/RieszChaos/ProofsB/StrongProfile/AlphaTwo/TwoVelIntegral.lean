module

public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoDefs
public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoParametric
public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoHolderJet
public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoVelocity

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace RepulsiveChaos.ExampleSplit

open MeasureTheory Set Filter Topology RieszChaos
open RieszChaos.I1.AlphaTwo
open scoped ContDiff

lemma integrable_exp_neg_norm_val {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : Pos => Real.exp (-(c * ‖v‖))) (volume : Measure Pos) :=
  RieszChaos.I1.spExp_integrable_exp_neg_norm hc

/-- A family with a local `1/2`-Hölder bound and a uniform bound is globally Hölder. -/
theorem kl_holder_global {F : Type} [NormedAddCommGroup F] {A : Pos → F} {H R : ℝ}
    (hbd : ∀ x, ‖A x‖ ≤ R) (hloc : ∀ x y : Pos, ‖x - y‖ ≤ 1 → ‖A x - A y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ)) :
    ∀ x y : Pos, ‖A x - A y‖ ≤ (|H| + 2 * R) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  intro x y
  have hR : 0 ≤ R := (norm_nonneg _).trans (hbd 0)
  have hr : 0 ≤ ‖x - y‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  by_cases h1 : ‖x - y‖ ≤ 1
  · calc ‖A x - A y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ) := hloc x y h1
      _ ≤ |H| * ‖x - y‖ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self H) hr
      _ ≤ (|H| + 2 * R) * ‖x - y‖ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hr
  · push Not at h1
    have h1' : 1 ≤ ‖x - y‖ ^ (1 / 2 : ℝ) := Real.one_le_rpow h1.le (by norm_num)
    have htri : ‖A x - A y‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith [hbd x, hbd y])
    calc ‖A x - A y‖ ≤ 2 * R := htri
      _ ≤ 2 * R * ‖x - y‖ ^ (1 / 2 : ℝ) := le_mul_of_one_le_right (by linarith) h1'
      _ ≤ (|H| + 2 * R) * ‖x - y‖ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg H]) hr

/-- Composition with the slice inclusion `q ↦ (q, 0)` on the first factor (norm `≤ 1`). -/
noncomputable def vi_comp (i : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin i => Phase) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin i => Pos) ℝ :=
  ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin i => ContinuousLinearMap.inl ℝ Pos Pos)

theorem vi_comp_norm_le (i : ℕ) (A : ContinuousMultilinearMap ℝ (fun _ : Fin i => Phase) ℝ) :
    ‖vi_comp i A‖ ≤ ‖A‖ := by
  have h1 : ‖vi_comp i‖ ≤ 1 := by
    have := ContinuousMultilinearMap.norm_compContinuousLinearMapL_le ℝ
      (fun _ : Fin i => ContinuousLinearMap.inl ℝ Pos Pos)
    simpa [vi_comp, ContinuousLinearMap.norm_inl] using this
  calc ‖vi_comp i A‖ ≤ ‖vi_comp i‖ * ‖A‖ := (vi_comp i).le_opNorm A
    _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖A‖ := one_mul _

/-- Derivatives of the slice `q ↦ F (q, v)` in terms of the derivatives of `F`. -/
theorem vi_slice {F : Phase → ℝ} {n : ℕ} (hF : ContDiff ℝ n F) (i : ℕ) (hi : i ≤ n) (x v : Pos) :
    iteratedFDeriv ℝ i (fun q : Pos => F (q, v)) x = vi_comp i (iteratedFDeriv ℝ i F (x, v)) := by
  have h1 : (fun q : Pos => F (q, v)) =
      (fun z : Phase => F (z + ((0 : Pos), v))) ∘ ContinuousLinearMap.inl ℝ Pos Pos := by
    funext q; simp
  have hG : ContDiff ℝ n (fun z : Phase => F (z + ((0 : Pos), v))) :=
    hF.comp (contDiff_id.add contDiff_const)
  have h3 : ContinuousLinearMap.inl ℝ Pos Pos x + ((0 : Pos), v) = (x, v) := by simp
  rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right _ hG x (by exact_mod_cast hi),
    iteratedFDeriv_comp_add_right, h3]
  rfl

theorem vi_cont {F : Phase → ℝ} {n : ℕ} (hF : ContDiff ℝ n F) (i : ℕ) (hi : i ≤ n) (x : Pos) :
    Continuous (fun v : Pos => iteratedFDeriv ℝ i (fun q : Pos => F (q, v)) x) := by
  have e : (fun v : Pos => iteratedFDeriv ℝ i (fun q : Pos => F (q, v)) x) =
      fun v => vi_comp i (iteratedFDeriv ℝ i F (x, v)) := by
    funext v; exact vi_slice hF i hi x v
  rw [e]
  exact (vi_comp i).continuous.comp
    ((hF.continuous_iteratedFDeriv (by exact_mod_cast hi)).comp (continuous_const.prodMk continuous_id))

theorem vi_expW_nonneg (c : ℝ) (z : Phase) : 0 ≤ expW c z := (Real.exp_pos _).le

theorem vi_expW_le {c : ℝ} (hc : 0 < c) (p v : Pos) :
    expW c ((p, v) : Phase) ≤ Real.exp (-(c * ‖v‖)) := by
  unfold expW
  apply Real.exp_le_exp.mpr
  have h2 : ‖v‖ ≤ ‖((p, v) : Phase)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have := mul_le_mul_of_nonneg_left h2 hc.le
  linarith

theorem ex_velocity_integral_holder (m : ℕ) {c : ℝ} (hc : 0 < c) {β : ℝ} (hβ0 : 0 ≤ β)
    (F : TI → Phase → ℝ) (hF : JetH (expW c) β m ℝ F) (hK : ∃ K : ℝ, ∀ t z, ‖F t z‖ ≤ K * expW c z) :
    ∃ H : ℝ, ∀ (t : TI) (x y : Pos), ‖x - y‖ ≤ 1 →
      ‖iteratedFDeriv ℝ m (fun x : Pos => ∫ v : Pos, F t (x, v)) x -
          iteratedFDeriv ℝ m (fun x : Pos => ∫ v : Pos, F t (x, v)) y‖ ≤ H * ‖x - y‖ ^ β := by
  obtain ⟨hcd, ⟨Kb, hKb⟩, -, ⟨H, hH⟩⟩ := jet_to_contDiff m hF
  obtain ⟨K0, hK0⟩ := hK
  have hKc0 : (0 : ℝ) ≤ max (max K0 Kb) 0 := le_max_right _ _
  have hKall : ∀ t : TI, ∀ j ≤ m, ∀ z : Phase,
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

theorem ex_expW_slow {V : Type} [NormedAddCommGroup V] {c : ℝ} (hc : 0 ≤ c) :
    SlowW (expW (V := V) c) := by
  refine ⟨fun y => ?_, Real.exp c, fun y y' hyy => ?_⟩
  · unfold expW; positivity
  · unfold expW
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : ‖y‖ ≤ ‖y'‖ + 1 := by
      have := norm_sub_norm_le y y'
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hc]


end RepulsiveChaos.ExampleSplit
