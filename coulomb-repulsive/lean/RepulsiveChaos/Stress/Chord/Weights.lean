module
public import RepulsiveChaos.Stress.Setting
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Elementary weights (part B of `STRESS-CHORD.md`): `μ`, `ψ`, `χ`, frame sums, projections,
the Hessian Cauchy-Schwarz and the gradient bound. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressChord

open MeasureTheory Set Filter Topology

/-! ## Auxiliaries on the smooth switch -/

lemma smoothSwitch_contDiff : ContDiff ℝ (⊤ : ℕ∞) smoothSwitch := by
  have h : smoothSwitch = Real.smoothTransition := funext smoothSwitch_eq_smoothTransition
  rw [h]
  exact Real.smoothTransition.contDiff

lemma smoothSwitch_hasDerivAt (x : ℝ) : HasDerivAt smoothSwitch (deriv smoothSwitch x) x :=
  (smoothSwitch_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt

lemma smoothSwitch_deriv_contDiff : ContDiff ℝ (⊤ : ℕ∞) (deriv smoothSwitch) :=
  (contDiff_infty_iff_deriv.1 smoothSwitch_contDiff).2

lemma smoothSwitch_deriv_hasDerivAt (x : ℝ) :
    HasDerivAt (deriv smoothSwitch) (deriv (deriv smoothSwitch) x) x :=
  (smoothSwitch_deriv_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt

/-- A continuous function vanishing on an open set vanishes on its closure. -/
lemma zero_on_closure {g : ℝ → ℝ} (hg : Continuous g) {U : Set ℝ} (hU : ∀ x ∈ U, g x = 0) :
    ∀ x ∈ closure U, g x = 0 := by
  have hc : closure U ⊆ {x | g x = 0} :=
    closure_minimal (fun x hx => hU x hx) (isClosed_eq hg continuous_const)
  exact fun x hx => hc hx

lemma closure_Iio_union_Ioi :
    closure (Iio (0:ℝ) ∪ Ioi 1) = Iic 0 ∪ Ici 1 := by
  rw [closure_union, closure_Iio' ⟨-1, by norm_num⟩, closure_Ioi' ⟨2, by norm_num⟩]

lemma not_mem_Ioo_mem_closure {x : ℝ} (hx : x ∉ Ioo (0:ℝ) 1) :
    x ∈ closure (Iio (0:ℝ) ∪ Ioi 1) := by
  rw [closure_Iio_union_Ioi]
  by_contra h'
  apply hx
  simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le] at h'
  exact ⟨h'.1, h'.2⟩

/-- The derivative of the smooth switch vanishes off `(0,1)`. -/
lemma smoothSwitch_deriv_zero {x : ℝ} (hx : x ∉ Ioo (0:ℝ) 1) : deriv smoothSwitch x = 0 := by
  have hU : ∀ y ∈ Iio (0:ℝ) ∪ Ioi 1, deriv smoothSwitch y = 0 := by
    rintro y (hy | hy)
    · have hev : smoothSwitch =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hy] with z hz
        unfold smoothSwitch
        rw [if_pos hz.le]
      rw [hev.deriv_eq, deriv_const]
    · have hev : smoothSwitch =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hy] with z hz
        unfold smoothSwitch
        have h1 : ¬ z ≤ 0 := not_le.2 (lt_trans zero_lt_one hz)
        rw [if_neg h1, if_pos (le_of_lt hz)]
      rw [hev.deriv_eq, deriv_const]
  exact zero_on_closure smoothSwitch_deriv_contDiff.continuous hU x (not_mem_Ioo_mem_closure hx)

/-- The second derivative of the smooth switch vanishes off `(0,1)`. -/
lemma smoothSwitch_deriv2_zero {x : ℝ} (hx : x ∉ Ioo (0:ℝ) 1) :
    deriv (deriv smoothSwitch) x = 0 := by
  have hU : ∀ y ∈ Iio (0:ℝ) ∪ Ioi 1, deriv (deriv smoothSwitch) y = 0 := by
    rintro y (hy | hy)
    · have hev : deriv smoothSwitch =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hy] with z hz
        exact smoothSwitch_deriv_zero (fun h => absurd h.1 (not_lt.2 hz.le))
      rw [hev.deriv_eq, deriv_const]
    · have hev : deriv smoothSwitch =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hy] with z hz
        exact smoothSwitch_deriv_zero (fun h => absurd h.2 (not_lt.2 (le_of_lt hz)))
      rw [hev.deriv_eq, deriv_const]
  exact zero_on_closure (contDiff_infty_iff_deriv.1 smoothSwitch_deriv_contDiff).2.continuous hU x
    (not_mem_Ioo_mem_closure hx)

/-- A continuous function vanishing off `(a,b)` is bounded. -/
lemma bdd_of_zero_off {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (h : ∀ x, x ∉ Ioo a b → f x = 0) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc a b
  · have := hM x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · rw [h x (fun hy => hx (Ioo_subset_Icc_self hy)), abs_zero]
    exact le_max_right _ _

lemma smoothSwitch_zero {x : ℝ} (h : x ≤ 0) : smoothSwitch x = 0 := by
  unfold smoothSwitch
  rw [if_pos h]

lemma smoothSwitch_one {x : ℝ} (h : 1 ≤ x) : smoothSwitch x = 1 := by
  unfold smoothSwitch
  have h0 : ¬ x ≤ 0 := not_le.2 (lt_of_lt_of_le zero_lt_one h)
  rw [if_neg h0, if_pos h]

/-! ## B1. The weight `μ` -/

/-- The denominator `1 + σ(r-1)(r-1)` of `stressMu`. -/
noncomputable def muDen (r : ℝ) : ℝ := 1 + smoothSwitch (r - 1) * (r - 1)

/-- `D'(r) = σ'(r-1)(r-1) + σ(r-1)`. -/
noncomputable def muDen1 (r : ℝ) : ℝ := deriv smoothSwitch (r - 1) * (r - 1) + smoothSwitch (r - 1)

/-- `D''(r) = σ''(r-1)(r-1) + 2σ'(r-1)`. -/
noncomputable def muDen2 (r : ℝ) : ℝ :=
  deriv (deriv smoothSwitch) (r - 1) * (r - 1) + 2 * deriv smoothSwitch (r - 1)

lemma stressMu_eq_inv (r : ℝ) : stressMu r = (muDen r)⁻¹ := rfl

lemma hasDerivAt_sw_shift (r : ℝ) :
    HasDerivAt (fun r => smoothSwitch (r - 1)) (deriv smoothSwitch (r - 1)) r :=
  HasDerivAt.comp_sub_const r 1 (smoothSwitch_hasDerivAt (r - 1))

lemma hasDerivAt_sw1_shift (r : ℝ) :
    HasDerivAt (fun r => deriv smoothSwitch (r - 1)) (deriv (deriv smoothSwitch) (r - 1)) r :=
  HasDerivAt.comp_sub_const r 1 (smoothSwitch_deriv_hasDerivAt (r - 1))

lemma hasDerivAt_muDen (r : ℝ) : HasDerivAt muDen (muDen1 r) r := by
  have h := ((hasDerivAt_sw_shift r).mul ((hasDerivAt_id' r).sub_const 1)).const_add 1
  refine h.congr_deriv ?_
  unfold muDen1
  ring

lemma hasDerivAt_muDen1 (r : ℝ) : HasDerivAt muDen1 (muDen2 r) r := by
  have h := ((hasDerivAt_sw1_shift r).mul ((hasDerivAt_id' r).sub_const 1)).add
    (hasDerivAt_sw_shift r)
  refine h.congr_deriv ?_
  unfold muDen2
  ring

lemma muDen_ge_one (r : ℝ) : 1 ≤ muDen r := by
  unfold muDen
  rcases le_total (r - 1) 0 with h | h
  · rw [smoothSwitch_zero h]
    simp
  · have hs := smoothSwitch_mem_Icc (r - 1)
    have := mul_nonneg hs.1 h
    linarith

lemma muDen_pos (r : ℝ) : 0 < muDen r := lt_of_lt_of_le zero_lt_one (muDen_ge_one r)

lemma muDen_le (r : ℝ) (hr : 0 ≤ r) : muDen r ≤ 1 + r := by
  unfold muDen
  rcases le_total (r - 1) 0 with h | h
  · rw [smoothSwitch_zero h]
    linarith
  · have hs := smoothSwitch_mem_Icc (r - 1)
    have := mul_le_of_le_one_left h hs.2
    linarith

lemma stressMu_ne (r : ℝ) : muDen r ≠ 0 := (muDen_pos r).ne'

lemma hasDerivAt_stressMu (r : ℝ) :
    HasDerivAt stressMu (-(muDen1 r) * (stressMu r * stressMu r)) r := by
  have h := (hasDerivAt_muDen r).inv (stressMu_ne r)
  refine h.congr_deriv ?_
  rw [stressMu_eq_inv]
  ring

lemma deriv_stressMu (r : ℝ) : deriv stressMu r = -(muDen1 r) * (stressMu r * stressMu r) :=
  (hasDerivAt_stressMu r).deriv

lemma stressMu_mul_muDen (r : ℝ) : stressMu r * muDen r = 1 := by
  rw [stressMu_eq_inv, inv_mul_cancel₀ (stressMu_ne r)]

lemma deriv_deriv_stressMu (r : ℝ) :
    deriv (deriv stressMu) r =
      (-(muDen2 r) * muDen r + 2 * muDen1 r ^ 2) * stressMu r ^ 3 := by
  have hfun : deriv stressMu = fun r => -(muDen1 r) * (stressMu r * stressMu r) :=
    funext deriv_stressMu
  rw [hfun]
  have h := ((hasDerivAt_muDen1 r).neg.mul ((hasDerivAt_stressMu r).mul (hasDerivAt_stressMu r)))
  refine h.deriv.trans ?_
  simp only [Pi.mul_apply, Pi.neg_apply, Pi.add_apply]
  linear_combination (muDen2 r * stressMu r ^ 2) * stressMu_mul_muDen r

lemma stressMu_le_one (r : ℝ) : stressMu r ≤ 1 := by
  rw [stressMu_eq_inv]
  exact inv_le_one_of_one_le₀ (muDen_ge_one r)

lemma stressMu_nonneg (r : ℝ) : 0 ≤ stressMu r := by
  rw [stressMu_eq_inv]
  exact (inv_pos.2 (muDen_pos r)).le

lemma muDen_contDiff : ContDiff ℝ (⊤ : ℕ∞) muDen := by
  have hsh : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => smoothSwitch (r - 1)) :=
    smoothSwitch_contDiff.comp (contDiff_id.sub contDiff_const)
  exact contDiff_const.add (hsh.mul (contDiff_id.sub contDiff_const))

/-- (B1) The weight `μ`: `μ = 1` and `μ' = μ'' = 0` for `r ≤ 1`, `1/(1+r) ≤ μ`, `r μ ≤ 2`,
`|μ'| ≤ C μ²`, `|μ''| ≤ C μ³`. -/
theorem stressMu_facts :
    ContDiff ℝ (⊤ : ℕ∞) stressMu ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      (r ≤ 1 → stressMu r = 1 ∧ deriv stressMu r = 0 ∧ deriv (deriv stressMu) r = 0) ∧
      1 / (1 + r) ≤ stressMu r ∧ r * stressMu r ≤ 2 ∧
      |deriv stressMu r| ≤ C * stressMu r ^ 2 ∧ |deriv (deriv stressMu) r| ≤ C * stressMu r ^ 3 := by
  have hC : ContDiff ℝ (⊤ : ℕ∞) stressMu := by
    have := muDen_contDiff.inv (fun r => (muDen_pos r).ne')
    exact this
  obtain ⟨M1, hM1, hb1⟩ := bdd_of_zero_off smoothSwitch_deriv_contDiff.continuous
    (a := 0) (b := 1) (fun x hx => smoothSwitch_deriv_zero hx)
  obtain ⟨M2, hM2, hb2⟩ := bdd_of_zero_off
    (contDiff_infty_iff_deriv.1 smoothSwitch_deriv_contDiff).2.continuous (a := 0) (b := 1)
    (fun x hx => smoothSwitch_deriv2_zero hx)
  -- products with `x = r - 1`
  have hP1 : ∀ x : ℝ, |deriv smoothSwitch x * x| ≤ M1 := by
    intro x
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · rw [abs_mul]
      have hx1 : |x| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], hx.2.le⟩
      calc |deriv smoothSwitch x| * |x| ≤ M1 * 1 :=
            mul_le_mul (hb1 x) hx1 (abs_nonneg _) hM1
        _ = M1 := mul_one _
    · rw [smoothSwitch_deriv_zero hx, zero_mul, abs_zero]
      exact hM1
  have hP2 : ∀ x : ℝ, |deriv (deriv smoothSwitch) x * x| ≤ M2 := by
    intro x
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · rw [abs_mul]
      have hx1 : |x| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], hx.2.le⟩
      calc |deriv (deriv smoothSwitch) x| * |x| ≤ M2 * 1 :=
            mul_le_mul (hb2 x) hx1 (abs_nonneg _) hM2
        _ = M2 := mul_one _
    · rw [smoothSwitch_deriv2_zero hx, zero_mul, abs_zero]
      exact hM2
  set K1 : ℝ := M1 + 1 with hK1
  have hK1nn : 0 ≤ K1 := by rw [hK1]; linarith
  have hD1 : ∀ r, |muDen1 r| ≤ K1 := by
    intro r
    unfold muDen1
    have h1 := hP1 (r - 1)
    have h2 : |smoothSwitch (r - 1)| ≤ 1 := by
      rw [abs_of_nonneg (smoothSwitch_mem_Icc _).1]
      exact (smoothSwitch_mem_Icc _).2
    calc |deriv smoothSwitch (r - 1) * (r - 1) + smoothSwitch (r - 1)|
        ≤ |deriv smoothSwitch (r - 1) * (r - 1)| + |smoothSwitch (r - 1)| := abs_add_le _ _
      _ ≤ M1 + 1 := add_le_add h1 h2
  have hD2 : ∀ r, |muDen2 r| ≤ M2 + 2 * M1 := by
    intro r
    unfold muDen2
    have h1 := hP2 (r - 1)
    have h2 : |2 * deriv smoothSwitch (r - 1)| ≤ 2 * M1 := by
      rw [abs_mul, abs_two]
      linarith [hb1 (r - 1)]
    calc |deriv (deriv smoothSwitch) (r - 1) * (r - 1) + 2 * deriv smoothSwitch (r - 1)|
        ≤ |deriv (deriv smoothSwitch) (r - 1) * (r - 1)| + |2 * deriv smoothSwitch (r - 1)| :=
          abs_add_le _ _
      _ ≤ M2 + 2 * M1 := add_le_add h1 h2
  -- the product `D'' D` is bounded
  have hD2D : ∀ r, |muDen2 r * muDen r| ≤ 2 * (M2 + 2 * M1) := by
    intro r
    rw [abs_mul, abs_of_pos (muDen_pos r)]
    by_cases hx : r - 1 ∈ Ioo (0:ℝ) 1
    · have hmu : muDen r ≤ 2 := by
        have hs := smoothSwitch_mem_Icc (r - 1)
        have hm := mul_le_of_le_one_left (by linarith [hx.1] : (0:ℝ) ≤ r - 1) hs.2
        unfold muDen
        linarith [hx.2]
      have hnn : 0 ≤ |muDen2 r| := abs_nonneg _
      calc |muDen2 r| * muDen r ≤ (M2 + 2 * M1) * 2 :=
            mul_le_mul (hD2 r) hmu (muDen_pos r).le (by linarith)
        _ = 2 * (M2 + 2 * M1) := by ring
    · have h0 : muDen2 r = 0 := by
        unfold muDen2
        rw [smoothSwitch_deriv2_zero hx, smoothSwitch_deriv_zero hx]
        ring
      rw [h0, abs_zero, zero_mul]
      have : 0 ≤ M2 + 2 * M1 := by linarith
      linarith
  set K2 : ℝ := 2 * (M2 + 2 * M1) + 2 * K1 ^ 2 with hK2
  have hK2nn : 0 ≤ K2 := by rw [hK2]; nlinarith
  refine ⟨hC, K1 + K2, by linarith, fun r hr => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro hr1
    have hx : r - 1 ≤ 0 := by linarith
    have hsw : smoothSwitch (r - 1) = 0 := smoothSwitch_zero hx
    have hd0 : deriv smoothSwitch (r - 1) = 0 := smoothSwitch_deriv_zero (fun h => absurd h.1 (not_lt.2 hx))
    have hd2 : deriv (deriv smoothSwitch) (r - 1) = 0 :=
      smoothSwitch_deriv2_zero (fun h => absurd h.1 (not_lt.2 hx))
    have hD1z : muDen1 r = 0 := by unfold muDen1; rw [hd0, hsw]; ring
    have hD2z : muDen2 r = 0 := by unfold muDen2; rw [hd2, hd0]; ring
    have hμ : stressMu r = 1 := by
      rw [stressMu_eq_inv]
      unfold muDen
      rw [hsw]
      simp
    refine ⟨hμ, ?_, ?_⟩
    · rw [deriv_stressMu, hD1z]
      ring
    · rw [deriv_deriv_stressMu, hD2z, hD1z]
      ring
  · rw [stressMu_eq_inv, ← one_div]
    exact one_div_le_one_div_of_le (muDen_pos r) (muDen_le r hr)
  · rcases le_total r 2 with h | h
    · calc r * stressMu r ≤ r * 1 := mul_le_mul_of_nonneg_left (stressMu_le_one r) hr
        _ ≤ 2 := by linarith
    · have hs : smoothSwitch (r - 1) = 1 := smoothSwitch_one (by linarith)
      have hmu : muDen r = r := by
        unfold muDen
        rw [hs]
        ring
      rw [stressMu_eq_inv, hmu, mul_inv_cancel₀ (by linarith : (0:ℝ) < r).ne']
      norm_num
  · have hμ2 : 0 ≤ stressMu r * stressMu r := mul_self_nonneg _
    rw [deriv_stressMu, abs_mul, abs_neg, abs_of_nonneg hμ2]
    calc |muDen1 r| * (stressMu r * stressMu r)
        ≤ (K1 + K2) * (stressMu r * stressMu r) :=
          mul_le_mul_of_nonneg_right (by linarith [hD1 r]) hμ2
      _ = (K1 + K2) * stressMu r ^ 2 := by ring
  · have hA : |-(muDen2 r) * muDen r + 2 * muDen1 r ^ 2| ≤ K2 := by
      have h1 : |-(muDen2 r) * muDen r| ≤ 2 * (M2 + 2 * M1) := by
        rw [neg_mul, abs_neg]
        exact hD2D r
      have hsq : muDen1 r ^ 2 ≤ K1 ^ 2 := by
        nlinarith [abs_nonneg (muDen1 r), hD1 r, sq_abs (muDen1 r)]
      have h2 : |2 * muDen1 r ^ 2| ≤ 2 * K1 ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        linarith
      calc |-(muDen2 r) * muDen r + 2 * muDen1 r ^ 2|
          ≤ |-(muDen2 r) * muDen r| + |2 * muDen1 r ^ 2| := abs_add_le _ _
        _ ≤ K2 := by rw [hK2]; linarith
    rw [deriv_deriv_stressMu, abs_mul, abs_of_nonneg (pow_nonneg (stressMu_nonneg r) 3)]
    exact mul_le_mul_of_nonneg_right (by linarith [hA, hK1nn]) (pow_nonneg (stressMu_nonneg r) 3)

/-! ## B2. The cutoff `ψ` -/

lemma psi_eq_one_of_le {w : Pos} (h : ‖w‖ ≤ 10) : stressPsi w = 1 := by
  unfold stressPsi
  rw [smoothSwitch_zero (by linarith), sub_zero]

lemma psi_eq_zero_of_ge {w : Pos} (h : 11 ≤ ‖w‖) : stressPsi w = 0 := by
  unfold stressPsi
  rw [smoothSwitch_one (by linarith), sub_self]

lemma stressPsi_eventually_one {w : Pos} (hw : w = 0) :
    stressPsi =ᶠ[𝓝 w] fun _ => (1:ℝ) := by
  rw [hw]
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
    (show ‖(0:Pos)‖ < 10 by simp)] with v hv
  exact psi_eq_one_of_le hv.le

lemma stressPsi_contDiff : ContDiff ℝ (⊤ : ℕ∞) stressPsi := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (stressPsi_eventually_one hw)
  · have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : Pos => ‖v‖ - 10) w :=
      (contDiffAt_norm ℝ hw).sub contDiffAt_const
    have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : Pos => smoothSwitch (‖v‖ - 10)) w :=
      ContDiffAt.comp w (smoothSwitch_contDiff.contDiffAt) hn
    exact contDiffAt_const.sub hs

lemma hasFDerivAt_norm_sub {w : Pos} (hw : w ≠ 0) :
    HasFDerivAt (fun v : Pos => ‖v‖ - 10) (fderiv ℝ (fun v : Pos => ‖v‖) w) w :=
  (((contDiffAt_norm ℝ hw : ContDiffAt ℝ 1 (fun v : Pos => ‖v‖) w)).differentiableAt (by norm_num)).hasFDerivAt.sub_const 10

lemma fderiv_stressPsi_of_ne {w : Pos} (hw : w ≠ 0) :
    fderiv ℝ stressPsi w = -(deriv smoothSwitch (‖w‖ - 10) •
      fderiv ℝ (fun v : Pos => ‖v‖) w) := by
  have h1 : HasFDerivAt (smoothSwitch ∘ fun v : Pos => ‖v‖ - 10)
      (deriv smoothSwitch (‖w‖ - 10) • fderiv ℝ (fun v : Pos => ‖v‖) w) w :=
    HasDerivAt.comp_hasFDerivAt w (smoothSwitch_hasDerivAt (‖w‖ - 10)) (hasFDerivAt_norm_sub hw)
  have h2 : HasFDerivAt (fun v : Pos => 1 - (smoothSwitch ∘ fun v : Pos => ‖v‖ - 10) v)
      (-(deriv smoothSwitch (‖w‖ - 10) • fderiv ℝ (fun v : Pos => ‖v‖) w)) w := by
    have := (hasFDerivAt_const (1:ℝ) w).sub h1
    rwa [zero_sub] at this
  have hψ : stressPsi = fun v : Pos => 1 - (smoothSwitch ∘ fun v : Pos => ‖v‖ - 10) v := rfl
  rw [hψ, h2.fderiv]

lemma norm_fderiv_norm_le_one (w : Pos) : ‖fderiv ℝ (fun v : Pos => ‖v‖) w‖ ≤ 1 := by
  have := norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := Pos)) (x₀ := w)
  simpa using this

/-- (B2) The cutoff `ψ`: smooth, `0 ≤ ψ ≤ 1`, `= 1` through speed `10`, `= 0` from `11`, bounded
gradient, which vanishes where `ψ` vanishes identically nearby and at `‖w‖ = 11`. -/
theorem stressPsi_facts :
    ContDiff ℝ (⊤ : ℕ∞) stressPsi ∧ (∀ w, 0 ≤ stressPsi w ∧ stressPsi w ≤ 1) ∧
      (∀ w : Pos, ‖w‖ ≤ 10 → stressPsi w = 1) ∧ (∀ w : Pos, 11 ≤ ‖w‖ → stressPsi w = 0) ∧
      (∀ w : Pos, 11 ≤ ‖w‖ → fderiv ℝ stressPsi w = 0) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖fderiv ℝ stressPsi w‖ ≤ C := by
  obtain ⟨M, hM, hb⟩ := bdd_of_zero_off smoothSwitch_deriv_contDiff.continuous
    (a := 0) (b := 1) (fun x hx => smoothSwitch_deriv_zero hx)
  refine ⟨stressPsi_contDiff, ?_, fun w hw => psi_eq_one_of_le hw,
    fun w hw => psi_eq_zero_of_ge hw, ?_, M, hM, ?_⟩
  · intro w
    have := smoothSwitch_mem_Icc (‖w‖ - 10)
    unfold stressPsi
    constructor <;> linarith [this.1, this.2]
  · intro w hw
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, norm_zero] at hw
      linarith
    rw [fderiv_stressPsi_of_ne hw0, smoothSwitch_deriv_zero
      (fun h => absurd h.2 (not_lt.2 (by linarith : (1:ℝ) ≤ ‖w‖ - 10))), zero_smul, neg_zero]
  · intro w
    by_cases hw0 : w = 0
    · rw [(stressPsi_eventually_one hw0).fderiv_eq]
      simp [hM]
    · rw [fderiv_stressPsi_of_ne hw0, norm_neg, norm_smul, Real.norm_eq_abs]
      calc |deriv smoothSwitch (‖w‖ - 10)| * ‖fderiv ℝ (fun v : Pos => ‖v‖) w‖
          ≤ M * 1 := mul_le_mul (hb _) (norm_fderiv_norm_le_one w) (norm_nonneg _) hM
        _ = M := mul_one M

/-! ## B5. Strength of force against `μ` -/

lemma stressMu_eq_one_of_le {r : ℝ} (hr : r ≤ 1) : stressMu r = 1 := by
  rw [stressMu_eq_inv]
  unfold muDen
  rw [smoothSwitch_zero (by linarith), zero_mul, add_zero, inv_one]

lemma one_div_one_add_le_stressMu (r : ℝ) (hr : 0 ≤ r) : 1 / (1 + r) ≤ stressMu r := by
  rw [stressMu_eq_inv, ← one_div]
  exact one_div_le_one_div_of_le (muDen_pos r) (muDen_le r hr)

lemma mul_stressMu_le_two (r : ℝ) (hr : 0 ≤ r) : r * stressMu r ≤ 2 := by
  rcases le_total r 2 with h | h
  · calc r * stressMu r ≤ r * 1 := mul_le_mul_of_nonneg_left (stressMu_le_one r) hr
      _ ≤ 2 := by linarith
  · have hs : smoothSwitch (r - 1) = 1 := smoothSwitch_one (by linarith)
    have hmu : muDen r = r := by
      unfold muDen
      rw [hs]
      ring
    rw [stressMu_eq_inv, hmu, mul_inv_cancel₀ (by linarith : (0:ℝ) < r).ne']
    norm_num

lemma rpow_neg_two_eq {r : ℝ} (hr : 0 < r) : r ^ (-2:ℝ) = (r ^ 2)⁻¹ := by
  rw [Real.rpow_neg hr.le, Real.rpow_two]

/-- (B5) Strength of the force and stress against `μ`: `S_H ≤ 2 ℓ μ`, `ℓ μ² ≤ 4 F_H` for `r ≥ 1`,
and `ℓ ≤ λ`, `ℓ > 0` (for `1 ≤ H`). -/
theorem force_vs_mu {p : StressParams} (hp : p.Valid) {H : ℝ} (hH : 1 ≤ H) :
    ell p H ≤ p.lam ∧ 0 < ell p H ∧
      (∀ r : ℝ, 0 < r → dimStress p r / H ^ 2 ≤ 2 * ProfileFamily.Cg * ell p H * stressMu r) ∧
      ∀ r : ℝ, 1 ≤ r → ell p H * stressMu r ^ 2 ≤ 4 * (dimForce p r / H ^ 2) := by
  obtain ⟨-, -, -, -, -, hσ0, hσ1, hlam, -, -, -⟩ := hp
  have hH2 : 1 ≤ H ^ 2 := by nlinarith
  have hH2pos : 0 < H ^ 2 := by linarith
  have hℓ : 0 < ell p H := div_pos hlam hH2pos
  have hℓle : ell p H ≤ p.lam := by
    unfold ell
    exact div_le_self hlam.le hH2
  refine ⟨hℓle, hℓ, ?_, ?_⟩
  · intro r hr
    have hCg1 : 1 ≤ ProfileFamily.Cg := ProfileFamily.one_le
    have hCg0 : 0 < ProfileFamily.Cg := by linarith
    have hdS : dimStress p r / H ^ 2 ≤
        ell p H * (ProfileFamily.Cg * (r * min (r ^ (1 - p.sigma)) (r ^ (-2:ℝ)))) := by
      have h := dimForce_le_env hσ0 hσ1 hlam.le hr
      have : dimStress p r / H ^ 2 = ell p H * (r * dimForce p r / p.lam) := by
        unfold dimStress ell
        field_simp
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ hℓ.le
      have h2 : dimForce p r / p.lam ≤ ProfileFamily.Cg * min (r ^ (1 - p.sigma)) (r ^ (-2:ℝ)) := by
        rw [div_le_iff₀ hlam]; nlinarith [h]
      rw [mul_div_assoc]
      nlinarith [mul_le_mul_of_nonneg_left h2 hr.le]
    refine hdS.trans ?_
    have hμ2 : 0 ≤ 2 * ProfileFamily.Cg * ell p H * stressMu r := by
      have := stressMu_nonneg r
      positivity
    rw [show 2 * ProfileFamily.Cg * ell p H * stressMu r =
      ell p H * (ProfileFamily.Cg * (2 * stressMu r)) by ring]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCg0.le) hℓ.le
    rcases le_total r 1 with h1 | h1
    · have hμ : stressMu r = 1 := stressMu_eq_one_of_le h1
      have hpow : r ^ (1 - p.sigma) ≤ 1 := Real.rpow_le_one hr.le h1 (by linarith)
      have hpow0 : 0 ≤ r ^ (1 - p.sigma) := Real.rpow_nonneg hr.le _
      have hm := min_le_left (r ^ (1 - p.sigma)) (r ^ (-2:ℝ))
      rw [hμ]
      nlinarith
    · have hμ := one_div_one_add_le_stressMu r hr.le
      have hmin : min (r ^ (1 - p.sigma)) (r ^ (-2:ℝ)) ≤ (r ^ 2)⁻¹ := by
        rw [← rpow_neg_two_eq hr]
        exact min_le_right _ _
      have hkey : r * (r ^ 2)⁻¹ ≤ 2 * (1 / (1 + r)) := by
        have hr0 : 0 < r := by linarith
        have h1r : 0 < 1 + r := by linarith
        have e : r * (r ^ 2)⁻¹ = 1 / r := by field_simp
        rw [e, show 2 * (1 / (1 + r)) = 2 / (1 + r) by ring, div_le_div_iff₀ hr0 h1r]
        nlinarith
      calc r * min (r ^ (1 - p.sigma)) (r ^ (-2:ℝ)) ≤ r * (r ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hmin hr.le
        _ ≤ 2 * (1 / (1 + r)) := hkey
        _ ≤ 2 * stressMu r := by linarith
  · intro r hr
    have hF : dimForce p r = p.lam * (r ^ 2)⁻¹ := by
      rw [dimForce_eq_of_one_le hσ0 hσ1 hr, rpow_neg_two_eq (by linarith)]
    have hμsq : stressMu r ^ 2 ≤ 4 * (r ^ 2)⁻¹ := by
      have hr0 : 0 < r := by linarith
      have hrμ := mul_stressMu_le_two r hr0.le
      have hμ0 := stressMu_nonneg r
      have h4 : (r * stressMu r) ^ 2 ≤ 2 ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hr0.le hμ0) hrμ 2
      have hid : stressMu r ^ 2 = (r * stressMu r) ^ 2 * (r ^ 2)⁻¹ := by
        field_simp
      rw [hid]
      nlinarith [inv_nonneg.2 (sq_nonneg r)]
    rw [hF]
    have hcoef : 0 ≤ ell p H := hℓ.le
    calc ell p H * stressMu r ^ 2 ≤ ell p H * (4 * (r ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hμsq hcoef
      _ = 4 * (p.lam * (r ^ 2)⁻¹ / H ^ 2) := by unfold ell; ring

/-! ## B6. Projections and space-time vectors -/

lemma spaceTimeVector_apply {d : ℕ} (t : ℝ) (y : Space d) (k : Fin (d + 1)) :
    spaceTimeVector t y k = Fin.cases t (fun j => y j) k := by
  unfold spaceTimeVector
  simp [Finset.sum_apply, PiLp.single_apply]

lemma norm_sq_spaceTimeVector {d : ℕ} (t : ℝ) (y : Space d) :
    ‖spaceTimeVector t y‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [spaceTimeVector_apply]

lemma norm_projection_sq_le {d : ℕ} (P : CoordinateProj d) (x : Pos) :
    ‖projection P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h1 : ∑ i : Fin d, ‖projection P x i‖ ^ 2 = ∑ c ∈ Finset.univ.map P, ‖x c‖ ^ 2 := by
    rw [Finset.sum_map]
    simp [projection]
  rw [h1]
  exact Finset.sum_le_univ_sum_of_nonneg (fun c => sq_nonneg _)

/-- (B6) Projections and space-time vectors have norm at most one (`‖(0,P x)‖ ≤ ‖x‖`,
`‖(1,P x)‖ ≤ 1 + ‖x‖`), for every `d` (including `d = 0`). -/
theorem projection_norms {d : ℕ} (P : CoordinateProj d) (x : Pos) (t : ℝ) :
    ‖projection P x‖ ≤ ‖x‖ ∧ ‖spaceTimeVector 0 (projection P x)‖ ≤ ‖x‖ ∧
      ‖spaceTimeVector t (projection P x)‖ ≤ |t| + ‖x‖ := by
  have hp := norm_projection_sq_le P x
  have hpn : 0 ≤ ‖projection P x‖ := norm_nonneg _
  have hxn : 0 ≤ ‖x‖ := norm_nonneg _
  have h1 : ‖projection P x‖ ≤ ‖x‖ := by nlinarith
  have hs0 : ‖spaceTimeVector 0 (projection P x)‖ ≤ ‖x‖ := by
    have hsq := norm_sq_spaceTimeVector (0:ℝ) (projection P x)
    have hn : 0 ≤ ‖spaceTimeVector 0 (projection P x)‖ := norm_nonneg _
    nlinarith
  refine ⟨h1, hs0, ?_⟩
  have hsq := norm_sq_spaceTimeVector t (projection P x)
  have hn : 0 ≤ ‖spaceTimeVector t (projection P x)‖ := norm_nonneg _
  have hab : 0 ≤ |t| + ‖x‖ := by positivity
  have hsq2 : ‖spaceTimeVector t (projection P x)‖ ^ 2 ≤ (|t| + ‖x‖) ^ 2 := by
    rw [hsq, add_sq, sq_abs]
    nlinarith [abs_nonneg t]
  exact (pow_le_pow_iff_left₀ hn hab two_ne_zero).1 hsq2

/-! ## B7. Linearity of the chord -/

lemma projection_chord {d : ℕ} (P : CoordinateProj d) (u : ℝ) (x y : Pos) :
    projection P (chord u x y) = chord u (projection P x) (projection P y) := by
  ext i
  simp [projection, chord]

lemma spaceTimeVector_chord {d : ℕ} (t u : ℝ) (x y : Space d) :
    spaceTimeVector t (chord u x y) = chord u (spaceTimeVector t x) (spaceTimeVector t y) := by
  ext k
  rw [spaceTimeVector_apply]
  simp only [chord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [spaceTimeVector_apply, spaceTimeVector_apply]
  cases k using Fin.cases with
  | zero => simp; ring
  | succ j => simp

/-- (B7) `spaceTimeVector` is additive and linear in the space argument, and `(0,P ·)` is a
bounded linear map: `chord`, differences and `u`-derivatives commute with it. -/
theorem spaceTimeVector_linear {d : ℕ} (P : CoordinateProj d) (u : ℝ) (x y : Pos) :
    spaceTimeVector 0 (projection P (chord u x y)) =
      chord u (spaceTimeVector 0 (projection P x)) (spaceTimeVector 0 (projection P y)) ∧
    spaceTimeVector 1 (projection P (chord u x y)) =
      chord u (spaceTimeVector 1 (projection P x)) (spaceTimeVector 1 (projection P y)) := by
  simp only [projection_chord, spaceTimeVector_chord, and_self]

/-! ## B8. The Hessian of an admissible test; Cauchy-Schwarz -/

theorem hessian_symm {m : ℕ} {φ : Space m → ℝ} (hφ : AdmissibleTest φ) (z x y : Space m) :
    inner ℝ (fderiv ℝ (gradient φ) z x) y = inner ℝ (fderiv ℝ (gradient φ) z y) x := by
  have hC : ContDiff ℝ (⊤ : ℕ∞) φ := hφ.2.1
  have hCa : ContDiffAt ℝ (⊤ : ℕ∞) φ z := hC.contDiffAt
  have hsymm := ContDiffAt.isSymmSndFDerivAt hCa (by simp)
  have hfd : Differentiable ℝ (fderiv ℝ φ) :=
    (hC.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have hL : fderiv ℝ (gradient φ) z =
      (InnerProductSpace.toDual ℝ (Space m)).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ φ) z) :=
    ((InnerProductSpace.toDual ℝ (Space m)).symm.toContinuousLinearMap.hasFDerivAt.comp z
      (hfd z).hasFDerivAt).fderiv
  have hL' : ∀ h, fderiv ℝ (gradient φ) z h =
      (InnerProductSpace.toDual ℝ (Space m)).symm (fderiv ℝ (fderiv ℝ φ) z h) := by
    intro h
    rw [hL]
    rfl
  rw [hL', hL', InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  exact hsymm x y

theorem hessian_cauchy {m : ℕ} {φ : Space m → ℝ} (hφ : AdmissibleTest φ) (z x y : Space m) :
    0 ≤ quad φ z x ∧ |inner ℝ (fderiv ℝ (gradient φ) z x) y| ≤ Real.sqrt (quad φ z x * quad φ z y) := by
  have hq : ∀ h : Space m, 0 ≤ quad φ z h := fun h =>
    quad_nonneg_of_convex (show ConvexOn ℝ univ φ ∧ LipschitzWith 1 φ from hφ.1).1 hφ.2.1 z h
  refine ⟨hq x, ?_⟩
  set B := inner ℝ (fderiv ℝ (gradient φ) z x) y with hB
  have hsym := hessian_symm hφ z x y
  have key : ∀ t : ℝ, 0 ≤ quad φ z y * (t * t) + (2 * B) * t + quad φ z x := by
    intro t
    have h := hq (x + t • y)
    have hexp : quad φ z (x + t • y) = quad φ z y * (t * t) + (2 * B) * t + quad φ z x := by
      unfold quad
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
      rw [← hsym]
      ring
    rw [← hexp]
    exact h
  have hd := discrim_le_zero key
  unfold discrim at hd
  have hsq : B ^ 2 ≤ quad φ z x * quad φ z y := by nlinarith
  exact Real.abs_le_sqrt hsq

/-! ## B9. Gradient of a convex 1-Lipschitz test -/

/-- (B9) A convex 1-Lipschitz function has gradient of norm at most one (`‖gradient φ z‖ ≤ 1`
for `φ` differentiable); used for every `G`. -/
theorem norm_gradient_le {m : ℕ} {φ : Space m → ℝ} (hφ : AdmissibleTest φ) (z : Space m) :
    ‖gradient φ z‖ ≤ 1 := by
  have hL : LipschitzWith 1 φ := (show ConvexOn ℝ univ φ ∧ LipschitzWith 1 φ from hφ.1).2
  have h1 : ‖fderiv ℝ φ z‖ ≤ 1 := by
    have := norm_fderiv_le_of_lipschitz ℝ hL (x₀ := z)
    simpa using this
  unfold gradient
  rw [LinearIsometryEquiv.norm_map]
  exact h1

/-! ## B3. The velocity weight `χ = exp(-√(1+‖w‖²))` -/

/-- The exponent `√(1+‖w‖²)` of `velocityWeight`. -/
noncomputable def vwS (w : Pos) : ℝ := Real.sqrt (1 + ‖w‖ ^ 2)

lemma vwS_pos (w : Pos) : 0 < vwS w := by
  unfold vwS
  exact Real.sqrt_pos.2 (by positivity)

lemma one_le_vwS (w : Pos) : 1 ≤ vwS w := by
  unfold vwS
  exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖w‖])

lemma norm_le_vwS (w : Pos) : ‖w‖ ≤ vwS w := by
  unfold vwS
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

lemma vwS_contDiff : ContDiff ℝ (⊤ : ℕ∞) vwS := by
  unfold vwS
  exact ContDiff.sqrt (contDiff_const.add (contDiff_norm_sq ℝ)) (fun w => by positivity)

lemma hasFDerivAt_vwS (w : Pos) : HasFDerivAt vwS ((vwS w)⁻¹ • innerSL ℝ w) w := by
  have h1 : HasFDerivAt (fun v : Pos => 1 + ‖v‖ ^ 2) (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_add 1
  have h2 := h1.sqrt (by positivity)
  unfold vwS
  convert h2 using 1
  simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_smul]
  congr 1
  have hs : 0 < Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp

lemma fderiv_vwS_apply (y h : Pos) : fderiv ℝ vwS y h = (vwS y)⁻¹ * inner ℝ y h := by
  rw [(hasFDerivAt_vwS y).fderiv]
  simp [innerSL_apply_apply]

lemma norm_fderiv_vwS_le (w : Pos) : ‖fderiv ℝ vwS w‖ ≤ 1 := by
  rw [(hasFDerivAt_vwS w).fderiv, norm_smul, norm_inv, Real.norm_of_nonneg (vwS_pos w).le,
    innerSL_apply_norm, inv_mul_le_iff₀ (vwS_pos w)]
  linarith [norm_le_vwS w]

lemma velocityWeight_eq (w : Pos) : velocityWeight w = Real.exp (-vwS w) := rfl

lemma fderiv_velocityWeight_le (w : Pos) :
    ‖fderiv ℝ velocityWeight w‖ ≤ velocityWeight w := by
  have h : HasFDerivAt (fun x => Real.exp (-vwS x))
      (Real.exp (-vwS w) • -((vwS w)⁻¹ • innerSL ℝ w)) w := (hasFDerivAt_vwS w).neg.exp
  rw [velocityWeight_eq]
  show ‖fderiv ℝ (fun x => Real.exp (-vwS x)) w‖ ≤ Real.exp (-vwS w)
  rw [h.fderiv, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_neg, norm_smul,
    norm_inv, Real.norm_of_nonneg (vwS_pos w).le, innerSL_apply_norm]
  apply mul_le_of_le_one_right (Real.exp_pos _).le
  rw [inv_mul_le_iff₀ (vwS_pos w)]
  linarith [norm_le_vwS w]

lemma vwS_le_add (w v : Pos) : vwS w ≤ vwS v + ‖w - v‖ := by
  unfold vwS
  set a := ‖w‖ with ha
  set b := ‖v‖ with hb
  set d := ‖w - v‖ with hd
  set y := Real.sqrt (1 + b ^ 2) with hy
  have hy2 : y ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hbd : |a - b| ≤ d := abs_norm_sub_norm_le w v
  have hb' : |b| ≤ y := Real.abs_le_sqrt (by linarith)
  apply Real.sqrt_le_iff.2 ⟨by positivity, _⟩
  have h1 : (a - b) ^ 2 ≤ d ^ 2 := by nlinarith [abs_nonneg (a - b), sq_abs (a - b)]
  have h2 : b * (a - b) ≤ y * d := by
    calc b * (a - b) ≤ |b * (a - b)| := le_abs_self _
      _ = |b| * |a - b| := abs_mul _ _
      _ ≤ y * d := mul_le_mul hb' hbd (abs_nonneg _) hy0
  nlinarith [h1, h2, hy2]

lemma velocityWeight_harnack (w δ : Pos) :
    velocityWeight (w + δ) ≤ Real.exp ‖δ‖ * velocityWeight w := by
  have h := vwS_le_add w (w + δ)
  have e : ‖w - (w + δ)‖ = ‖δ‖ := by
    rw [show w - (w + δ) = -δ by abel, norm_neg]
  rw [e] at h
  rw [velocityWeight_eq, velocityWeight_eq, ← Real.exp_add]
  apply Real.exp_le_exp.2
  linarith

lemma fderiv_clm_apply_const {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {A : Pos → (Pos →L[ℝ] M)} {y : Pos} (hA : DifferentiableAt ℝ A y) (k h : Pos) :
    fderiv ℝ (fun z => A z k) y h = fderiv ℝ A y h k := by
  rw [fderiv_clm_apply hA (differentiableAt_const k)]
  simp

lemma fderiv_inner_right (y h k : Pos) : fderiv ℝ (fun z => inner ℝ z k) y h = inner ℝ h k := by
  have := fderiv_inner_apply ℝ (f := fun z : Pos => z) (g := fun _ : Pos => k)
    (x := y) differentiableAt_id (differentiableAt_const k) h
  simpa using this

lemma fderiv_inv_vwS_apply (y h : Pos) :
    fderiv ℝ (fun z => (vwS z)⁻¹) y h =
      -((vwS y)⁻¹ * (vwS y)⁻¹ * (vwS y)⁻¹) * inner ℝ y h := by
  have hd : HasDerivAt (fun t : ℝ => t⁻¹) (-((vwS y) ^ 2)⁻¹) (vwS y) :=
    hasDerivAt_inv (vwS_pos y).ne'
  have h2 : HasFDerivAt (fun z => (vwS z)⁻¹) ((-((vwS y) ^ 2)⁻¹) • ((vwS y)⁻¹ • innerSL ℝ y)) y :=
    hd.comp_hasFDerivAt y (hasFDerivAt_vwS y)
  rw [h2.fderiv]
  simp [innerSL_apply_apply] <;> ring

lemma fderiv_fderiv_vwS_apply (y h k : Pos) :
    fderiv ℝ (fderiv ℝ vwS) y h k =
      -((vwS y)⁻¹ * (vwS y)⁻¹ * (vwS y)⁻¹) * inner ℝ y h * inner ℝ y k +
        (vwS y)⁻¹ * inner ℝ h k := by
  have hdv : Differentiable ℝ vwS := vwS_contDiff.differentiable (by simp)
  have hA : DifferentiableAt ℝ (fderiv ℝ vwS) y :=
    ((vwS_contDiff.fderiv_right (m := 1) (by simp)).differentiable (by simp)) y
  rw [← fderiv_clm_apply_const hA k h]
  have e : (fun z => fderiv ℝ vwS z k) = fun z => (vwS z)⁻¹ * inner ℝ z k :=
    funext fun z => by rw [fderiv_vwS_apply]
  rw [e]
  have hc : DifferentiableAt ℝ (fun z => (vwS z)⁻¹) y := (hdv y).inv (vwS_pos y).ne'
  have hi : DifferentiableAt ℝ (fun z => inner ℝ z k) y :=
    DifferentiableAt.inner ℝ differentiableAt_id (differentiableAt_const k)
  rw [show (fun z => (vwS z)⁻¹ * inner ℝ z k) = ((fun z => (vwS z)⁻¹) * fun z => inner ℝ z k) from rfl,
    fderiv_mul hc hi]
  simp [fderiv_inv_vwS_apply, fderiv_inner_right] <;> ring

lemma vw_facts (y : Pos) : 0 ≤ (vwS y)⁻¹ ∧ (vwS y)⁻¹ ≤ 1 ∧ (vwS y)⁻¹ * ‖y‖ ≤ 1 := by
  refine ⟨inv_nonneg.2 (vwS_pos y).le, inv_le_one_of_one_le₀ (one_le_vwS y), ?_⟩
  exact (inv_mul_le_iff₀ (vwS_pos y)).2 (by linarith [norm_le_vwS y])

lemma fderiv_F3_formula (y h k l : Pos) :
    fderiv ℝ (fun z => -((vwS z)⁻¹ * (vwS z)⁻¹ * (vwS z)⁻¹) * inner ℝ z k * inner ℝ z l +
      (vwS z)⁻¹ * inner ℝ k l) y h =
      3 * (vwS y)⁻¹ ^ 5 * inner ℝ y h * inner ℝ y k * inner ℝ y l
        - (vwS y)⁻¹ ^ 3 * (inner ℝ h k * inner ℝ y l + inner ℝ y k * inner ℝ h l)
        - (vwS y)⁻¹ ^ 3 * inner ℝ y h * inner ℝ k l := by
  have hdv : Differentiable ℝ vwS := vwS_contDiff.differentiable (by simp)
  have hinv : Differentiable ℝ (fun z => (vwS z)⁻¹) := hdv.inv (fun z => (vwS_pos z).ne')
  have hcc : HasFDerivAt (fun z => (vwS z)⁻¹) (fderiv ℝ (fun z => (vwS z)⁻¹) y) y :=
    (hinv y).hasFDerivAt
  have hk : HasFDerivAt (fun z => inner ℝ z k) (fderiv ℝ (fun z => inner ℝ z k) y) y :=
    (DifferentiableAt.inner ℝ differentiableAt_id (differentiableAt_const k)).hasFDerivAt
  have hl : HasFDerivAt (fun z => inner ℝ z l) (fderiv ℝ (fun z => inner ℝ z l) y) y :=
    (DifferentiableAt.inner ℝ differentiableAt_id (differentiableAt_const l)).hasFDerivAt
  have hF : HasFDerivAt (fun z => -((vwS z)⁻¹ * (vwS z)⁻¹ * (vwS z)⁻¹) * inner ℝ z k * inner ℝ z l +
      (vwS z)⁻¹ * inner ℝ k l) _ y :=
    ((((hcc.mul hcc).mul hcc).neg.mul hk).mul hl).add (hcc.mul (hasFDerivAt_const (inner ℝ k l) y))
  rw [hF.fderiv]
  simp [fderiv_inv_vwS_apply, fderiv_inner_right] <;> ring

lemma fderiv3_vwS_eq (y h k l : Pos) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ vwS)) y h k l =
      fderiv ℝ (fun z => -((vwS z)⁻¹ * (vwS z)⁻¹ * (vwS z)⁻¹) * inner ℝ z k * inner ℝ z l +
        (vwS z)⁻¹ * inner ℝ k l) y h := by
  have hA : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ vwS)) y :=
    ((vwS_contDiff.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) y
  have hA' : DifferentiableAt ℝ (fun z => fderiv ℝ (fderiv ℝ vwS) z k) y :=
    DifferentiableAt.clm_apply hA (differentiableAt_const k)
  rw [← fderiv_clm_apply_const hA k h, ← fderiv_clm_apply_const hA' l h]
  simp only [fderiv_fderiv_vwS_apply]

lemma norm_fderiv2_vwS_le (y h k : Pos) :
    ‖fderiv ℝ (fderiv ℝ vwS) y h k‖ ≤ 2 * (‖h‖ * ‖k‖) := by
  rw [fderiv_fderiv_vwS_apply, Real.norm_eq_abs]
  obtain ⟨hc0, hc1, hcA⟩ := vw_facts y
  have hc2 : (vwS y)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hc0 hc1
  have ha : |inner ℝ y h| ≤ ‖y‖ * ‖h‖ := abs_real_inner_le_norm y h
  have hp : |inner ℝ y k| ≤ ‖y‖ * ‖k‖ := abs_real_inner_le_norm y k
  have hu : |inner ℝ h k| ≤ ‖h‖ * ‖k‖ := abs_real_inner_le_norm h k
  have hC3 : |(vwS y)⁻¹ * (vwS y)⁻¹ * (vwS y)⁻¹| = (vwS y)⁻¹ * (vwS y)⁻¹ * (vwS y)⁻¹ :=
    abs_of_nonneg (mul_nonneg (mul_nonneg hc0 hc0) hc0)
  have t1 : |-((vwS y)⁻¹ * (vwS y)⁻¹ * (vwS y)⁻¹) * inner ℝ y h * inner ℝ y k| ≤ ‖h‖ * ‖k‖ := by
    rw [abs_mul, abs_mul, abs_neg, hC3]
    have hX : (vwS y)⁻¹ * (vwS y)⁻¹ * (vwS y)⁻¹ * |inner ℝ y h| * |inner ℝ y k|
        ≤ (vwS y)⁻¹ * (vwS y)⁻¹ * (vwS y)⁻¹ * (‖y‖ * ‖h‖) * (‖y‖ * ‖k‖) := by
      gcongr
    have hY : (vwS y)⁻¹ * (vwS y)⁻¹ * (vwS y)⁻¹ * (‖y‖ * ‖h‖) * (‖y‖ * ‖k‖)
        = ((vwS y)⁻¹ * ‖y‖) ^ 2 * (vwS y)⁻¹ * (‖h‖ * ‖k‖) := by ring
    have hZ : ((vwS y)⁻¹ * ‖y‖) ^ 2 * (vwS y)⁻¹ * (‖h‖ * ‖k‖) ≤ 1 * 1 * (‖h‖ * ‖k‖) := by
      have h2 : ((vwS y)⁻¹ * ‖y‖) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hc0 (norm_nonneg _)) hcA
      gcongr
    linarith
  have t2 : |(vwS y)⁻¹ * inner ℝ h k| ≤ ‖h‖ * ‖k‖ := by
    rw [abs_mul, abs_of_nonneg hc0]
    have : (vwS y)⁻¹ * |inner ℝ h k| ≤ 1 * (‖h‖ * ‖k‖) := by
      gcongr
    linarith
  have := abs_add_le (-((vwS y)⁻¹ * (vwS y)⁻¹ * (vwS y)⁻¹) * inner ℝ y h * inner ℝ y k)
    ((vwS y)⁻¹ * inner ℝ h k)
  linarith

lemma norm_fderiv3_vwS_le (y h k l : Pos) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ vwS)) y h k l‖ ≤ 6 * (‖h‖ * ‖k‖ * ‖l‖) := by
  rw [fderiv3_vwS_eq, fderiv_F3_formula, Real.norm_eq_abs]
  obtain ⟨hc0, hc1, hcA⟩ := vw_facts y
  have hc2 : (vwS y)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hc0 hc1
  have hBKL : 0 ≤ ‖h‖ * ‖k‖ * ‖l‖ := by positivity
  have ha : |inner ℝ y h| ≤ ‖y‖ * ‖h‖ := abs_real_inner_le_norm y h
  have hp : |inner ℝ y k| ≤ ‖y‖ * ‖k‖ := abs_real_inner_le_norm y k
  have hq : |inner ℝ y l| ≤ ‖y‖ * ‖l‖ := abs_real_inner_le_norm y l
  have hu : |inner ℝ h k| ≤ ‖h‖ * ‖k‖ := abs_real_inner_le_norm h k
  have hv : |inner ℝ h l| ≤ ‖h‖ * ‖l‖ := abs_real_inner_le_norm h l
  have hw : |inner ℝ k l| ≤ ‖k‖ * ‖l‖ := abs_real_inner_le_norm k l
  have hc5 : (vwS y)⁻¹ ^ 5 = (vwS y)⁻¹ ^ 2 * (vwS y)⁻¹ ^ 3 := by ring
  have t1 : |3 * (vwS y)⁻¹ ^ 5 * inner ℝ y h * inner ℝ y k * inner ℝ y l|
      ≤ 3 * (‖h‖ * ‖k‖ * ‖l‖) := by
    simp only [abs_mul, abs_pow, abs_of_nonneg hc0, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    have hX : 3 * (vwS y)⁻¹ ^ 5 * |inner ℝ y h| * |inner ℝ y k| * |inner ℝ y l|
        ≤ 3 * (vwS y)⁻¹ ^ 5 * (‖y‖ * ‖h‖) * (‖y‖ * ‖k‖) * (‖y‖ * ‖l‖) := by gcongr
    have hY : 3 * (vwS y)⁻¹ ^ 5 * (‖y‖ * ‖h‖) * (‖y‖ * ‖k‖) * (‖y‖ * ‖l‖)
        = 3 * ((vwS y)⁻¹ * ‖y‖) ^ 3 * (vwS y)⁻¹ ^ 2 * (‖h‖ * ‖k‖ * ‖l‖) := by ring
    have h3 : ((vwS y)⁻¹ * ‖y‖) ^ 3 ≤ 1 := pow_le_one₀ (mul_nonneg hc0 (norm_nonneg _)) hcA
    have hZ : 3 * ((vwS y)⁻¹ * ‖y‖) ^ 3 * (vwS y)⁻¹ ^ 2 * (‖h‖ * ‖k‖ * ‖l‖)
        ≤ 3 * 1 * 1 * (‖h‖ * ‖k‖ * ‖l‖) := by
      gcongr
    linarith
  have t2 : |(vwS y)⁻¹ ^ 3 * (inner ℝ h k * inner ℝ y l + inner ℝ y k * inner ℝ h l)|
      ≤ 2 * (‖h‖ * ‖k‖ * ‖l‖) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hc0 3)]
    have hs : |inner ℝ h k * inner ℝ y l + inner ℝ y k * inner ℝ h l|
        ≤ ‖h‖ * ‖k‖ * (‖y‖ * ‖l‖) + ‖y‖ * ‖k‖ * (‖h‖ * ‖l‖) := by
      have h0 := abs_add_le (inner ℝ h k * inner ℝ y l) (inner ℝ y k * inner ℝ h l)
      rw [abs_mul, abs_mul] at h0
      have e1 : |inner ℝ h k| * |inner ℝ y l| ≤ (‖h‖ * ‖k‖) * (‖y‖ * ‖l‖) := by gcongr
      have e2 : |inner ℝ y k| * |inner ℝ h l| ≤ (‖y‖ * ‖k‖) * (‖h‖ * ‖l‖) := by gcongr
      linarith
    have hW : (vwS y)⁻¹ ^ 3 * |inner ℝ h k * inner ℝ y l + inner ℝ y k * inner ℝ h l|
        ≤ (vwS y)⁻¹ ^ 3 * (‖h‖ * ‖k‖ * (‖y‖ * ‖l‖) + ‖y‖ * ‖k‖ * (‖h‖ * ‖l‖)) := by
      gcongr
    have hY : (vwS y)⁻¹ ^ 3 * (‖h‖ * ‖k‖ * (‖y‖ * ‖l‖) + ‖y‖ * ‖k‖ * (‖h‖ * ‖l‖))
        = 2 * (((vwS y)⁻¹ * ‖y‖) * (vwS y)⁻¹ ^ 2 * (‖h‖ * ‖k‖ * ‖l‖)) := by ring
    have hZ : 2 * (((vwS y)⁻¹ * ‖y‖) * (vwS y)⁻¹ ^ 2 * (‖h‖ * ‖k‖ * ‖l‖))
        ≤ 2 * (1 * 1 * (‖h‖ * ‖k‖ * ‖l‖)) := by
      gcongr
    linarith
  have t3 : |(vwS y)⁻¹ ^ 3 * inner ℝ y h * inner ℝ k l| ≤ ‖h‖ * ‖k‖ * ‖l‖ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hc0 3)]
    have hX : (vwS y)⁻¹ ^ 3 * |inner ℝ y h| * |inner ℝ k l|
        ≤ (vwS y)⁻¹ ^ 3 * (‖y‖ * ‖h‖) * (‖k‖ * ‖l‖) := by gcongr
    have hY : (vwS y)⁻¹ ^ 3 * (‖y‖ * ‖h‖) * (‖k‖ * ‖l‖)
        = ((vwS y)⁻¹ * ‖y‖) * (vwS y)⁻¹ ^ 2 * (‖h‖ * ‖k‖ * ‖l‖) := by ring
    have hZ : ((vwS y)⁻¹ * ‖y‖) * (vwS y)⁻¹ ^ 2 * (‖h‖ * ‖k‖ * ‖l‖)
        ≤ 1 * 1 * (‖h‖ * ‖k‖ * ‖l‖) := by
      gcongr
    linarith
  have s1 := abs_sub ((3 * (vwS y)⁻¹ ^ 5 * inner ℝ y h * inner ℝ y k * inner ℝ y l) -
    (vwS y)⁻¹ ^ 3 * (inner ℝ h k * inner ℝ y l + inner ℝ y k * inner ℝ h l))
    ((vwS y)⁻¹ ^ 3 * inner ℝ y h * inner ℝ k l)
  have s2 := abs_sub (3 * (vwS y)⁻¹ ^ 5 * inner ℝ y h * inner ℝ y k * inner ℝ y l)
    ((vwS y)⁻¹ ^ 3 * (inner ℝ h k * inner ℝ y l + inner ℝ y k * inner ℝ h l))
  linarith

lemma iteratedFDeriv_two_vwS_le (z : Pos) : ‖iteratedFDeriv ℝ 2 vwS z‖ ≤ 2 := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by norm_num)
  intro m
  rw [iteratedFDeriv_two_apply, Fin.prod_univ_two]
  exact norm_fderiv2_vwS_le z (m 0) (m 1)

lemma iteratedFDeriv_three_vwS_le (z : Pos) : ‖iteratedFDeriv ℝ 3 vwS z‖ ≤ 6 := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by norm_num)
  intro m
  have hm : iteratedFDeriv ℝ 3 vwS z m = fderiv ℝ (fderiv ℝ (fderiv ℝ vwS)) z (m 0) (m 1) (m 2) := by
    simp [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply, Fin.init]
  rw [hm, Fin.prod_univ_three]
  exact norm_fderiv3_vwS_le z (m 0) (m 1) (m 2)

lemma iteratedFDeriv_vwS_le_pow (i : ℕ) (h1 : 1 ≤ i) (h3 : i ≤ 3) (z : Pos) :
    ‖iteratedFDeriv ℝ i vwS z‖ ≤ 6 ^ i := by
  interval_cases i
  · rw [norm_iteratedFDeriv_one]
    have := norm_fderiv_vwS_le z
    norm_num
    linarith
  · have := iteratedFDeriv_two_vwS_le z
    norm_num
    linarith
  · have := iteratedFDeriv_three_vwS_le z
    norm_num
    linarith

lemma velocityWeight_eq_exp_one (z : Pos) : velocityWeight z = Real.exp (-1 * vwS z) := by
  rw [velocityWeight_eq, neg_one_mul]

lemma iteratedFDeriv_velocityWeight_le (n : ℕ) (hn : n ≤ 3) (z : Pos) :
    ‖iteratedFDeriv ℝ n velocityWeight z‖ ≤ (n.factorial : ℝ) * velocityWeight z * 6 ^ n := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.exp (-1 * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hn' : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hC : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i (fun t : ℝ => Real.exp (-1 * t)) (vwS z)‖
      ≤ Real.exp (-1 * vwS z) := by
    intro i _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_rfl
  have hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i vwS z‖ ≤ 6 ^ i :=
    fun i h1 h2 => iteratedFDeriv_vwS_le_pow i h1 (h2.trans hn) z
  have hc := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := fun t : ℝ => Real.exp (-1 * t))
    (f := vwS) (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) hg vwS_contDiff hn' z hC hD
  have e : velocityWeight = (fun t : ℝ => Real.exp (-1 * t)) ∘ vwS := by
    funext w
    simp [velocityWeight_eq]
  rw [velocityWeight_eq_exp_one, e]
  exact hc

/-- (B3) The velocity weight `χ`: smooth, `0 < χ ≤ 1`, `|Dχ| ≤ χ`, `|D²χ| ≤ C χ`, `|D³χ| ≤ C χ`,
and the Harnack inequality `χ(w + δ) ≤ e^{‖δ‖} χ(w)`. -/
theorem velocityWeight_facts :
    ContDiff ℝ (⊤ : ℕ∞) velocityWeight ∧ (∀ w, 0 < velocityWeight w ∧ velocityWeight w ≤ 1) ∧
      (∀ w, ‖fderiv ℝ velocityWeight w‖ ≤ velocityWeight w) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖iteratedFDeriv ℝ 2 velocityWeight w‖ ≤ C * velocityWeight w ∧
        ‖iteratedFDeriv ℝ 3 velocityWeight w‖ ≤ C * velocityWeight w) ∧
      ∀ w δ : Pos, velocityWeight (w + δ) ≤ Real.exp ‖δ‖ * velocityWeight w := by
  have hvw : ContDiff ℝ (⊤ : ℕ∞) velocityWeight := by
    have e : velocityWeight = fun w => Real.exp (-vwS w) := rfl
    rw [e]
    exact Real.contDiff_exp.comp vwS_contDiff.neg
  refine ⟨hvw, fun w => ⟨Real.exp_pos _, ?_⟩, fderiv_velocityWeight_le,
    ⟨1296, by norm_num, fun w => ⟨?_, ?_⟩⟩, velocityWeight_harnack⟩
  · rw [velocityWeight_eq]
    exact Real.exp_le_one_iff.2 (by linarith [vwS_pos w])
  · have h := iteratedFDeriv_velocityWeight_le 2 (by norm_num) w
    norm_num [Nat.factorial] at h
    linarith [velocityWeight_nonneg w]
  · have h := iteratedFDeriv_velocityWeight_le 3 (by norm_num) w
    norm_num [Nat.factorial] at h
    linarith [velocityWeight_nonneg w]


/-! ## B4. Frame sums -/

lemma poly_exp_bound (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
    (1 + t) ^ m * Real.exp (-t) ≤ K * Real.exp (-(t / 2)) := by
  refine ⟨2 ^ m * (1 + 2 ^ m * (m.factorial : ℝ)), by positivity, fun t ht => ?_⟩
  have hf : (t / 2) ^ m / (m.factorial : ℝ) ≤ Real.exp (t / 2) :=
    Real.pow_div_factorial_le_exp (t / 2) (by positivity) m
  have hfact : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hf' : (t / 2) ^ m ≤ Real.exp (t / 2) * m.factorial := (div_le_iff₀ hfact).1 hf
  have htm : t ^ m ≤ 2 ^ m * (m.factorial * Real.exp (t / 2)) := by
    have e : t = 2 * (t / 2) := by ring
    calc t ^ m = (2 * (t / 2)) ^ m := by rw [← e]
      _ = 2 ^ m * (t / 2) ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (Real.exp (t / 2) * m.factorial) :=
        mul_le_mul_of_nonneg_left hf' (by positivity)
      _ = 2 ^ m * (m.factorial * Real.exp (t / 2)) := by ring
  have hpoly : (1 + t) ^ m ≤ 2 ^ m * (1 + t ^ m) := by
    rcases le_total t 1 with h1 | h1
    · have h2 : (1 + t) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      have h3 : 0 ≤ 2 ^ m * t ^ m := by positivity
      nlinarith
    · have h2 : (1 + t) ^ m ≤ (2 * t) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      rw [mul_pow] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (by linarith [pow_nonneg ht m]) (by positivity))
  have he : 1 ≤ Real.exp (t / 2) := Real.one_le_exp (by positivity)
  have hA : (1 + t) ^ m ≤ (2 ^ m * (1 + 2 ^ m * (m.factorial : ℝ))) * Real.exp (t / 2) := by
    refine hpoly.trans ?_
    have h4 : 2 ^ m * (1 + t ^ m) ≤ 2 ^ m * (1 + 2 ^ m * (m.factorial * Real.exp (t / 2))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine h4.trans ?_
    have h5 : (0:ℝ) ≤ 2 ^ m * (m.factorial : ℝ) := by positivity
    nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) m]
  calc (1 + t) ^ m * Real.exp (-t)
      ≤ (2 ^ m * (1 + 2 ^ m * (m.factorial : ℝ))) * Real.exp (t / 2) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
    _ = (2 ^ m * (1 + 2 ^ m * (m.factorial : ℝ))) * Real.exp (-(t / 2)) := by
        rw [mul_assoc, ← Real.exp_add, show t / 2 + -t = -(t / 2) by ring]

lemma summable_exp_neg_abs_int {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * |(n : ℝ)|)) := by
  have hq : Real.exp (-c) < 1 := by simpa using Real.exp_lt_exp.2 (show -c < 0 by linarith)
  have hgeo := summable_geometric_of_lt_one (Real.exp_pos (-c)).le hq
  apply Summable.of_nat_of_neg
  · refine hgeo.congr (fun n => ?_)
    rw [← Real.exp_natCast_mul]
    congr 1
    simp [abs_of_nonneg]
    ring
  · refine hgeo.congr (fun n => ?_)
    rw [← Real.exp_natCast_mul]
    congr 1
    simp [abs_of_nonneg]
    ring

lemma sum_exp_int_bound {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ∀ S : Finset ℤ,
      ∑ n ∈ S, Real.exp (-c * |x - n|) ≤ B := by
  have hsum := summable_exp_neg_abs_int hc
  refine ⟨Real.exp c * ∑' n : ℤ, Real.exp (-c * |(n : ℝ)|),
    mul_nonneg (Real.exp_pos c).le (tsum_nonneg fun n => (Real.exp_pos _).le), fun x S => ?_⟩
  set k : ℤ := ⌊x⌋ with hk
  have hxk1 : x - k ≤ 1 := by
    have := Int.lt_floor_add_one x
    rw [hk]; linarith
  have hxk0 : 0 ≤ x - k := by
    have := Int.floor_le x
    rw [hk]; linarith
  have hxk : |x - k| ≤ 1 := abs_le.2 ⟨by linarith, hxk1⟩
  have hpt : ∀ n : ℤ, Real.exp (-c * |x - n|) ≤
      Real.exp c * Real.exp (-c * |((k - n : ℤ) : ℝ)|) := by
    intro n
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have htri : |((k - n : ℤ) : ℝ)| ≤ |x - n| + 1 := by
      have h0 := abs_sub (x - n) (x - k)
      have e : (x - n) - (x - k) = ((k - n : ℤ) : ℝ) := by push_cast; ring
      rw [e] at h0
      linarith
    have := mul_le_mul_of_nonneg_left htri hc.le
    nlinarith
  calc ∑ n ∈ S, Real.exp (-c * |x - n|)
      ≤ ∑ n ∈ S, Real.exp c * Real.exp (-c * |((k - n : ℤ) : ℝ)|) :=
        Finset.sum_le_sum (fun n _ => hpt n)
    _ = Real.exp c * ∑ n ∈ S, Real.exp (-c * |((k - n : ℤ) : ℝ)|) := by rw [Finset.mul_sum]
    _ ≤ Real.exp c * ∑' n : ℤ, Real.exp (-c * |(n : ℝ)|) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos c).le
        have himg : ∑ n ∈ S, Real.exp (-c * |((k - n : ℤ) : ℝ)|)
            = ∑ m ∈ S.image (fun n => k - n), Real.exp (-c * |(m : ℝ)|) := by
          rw [Finset.sum_image]
          intro a _ b _ h
          simpa using h
        rw [himg]
        exact hsum.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)

lemma frame_box_bound {c B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x : ℝ, ∀ S : Finset ℤ,
      ∑ n ∈ S, Real.exp (-c * |x - n|) ≤ B) (F : Finset Frame) (V : Pos) :
    ∑ b ∈ F, ∏ i : Fin 3, Real.exp (-c * |V i - ((b i : ℤ) : ℝ)|) ≤ B ^ 3 := by
  set R : ℤ := ∑ b ∈ F, ∑ i : Fin 3, |b i| with hR
  have hbR : ∀ b ∈ F, ∀ i : Fin 3, b i ∈ Finset.Icc (-R) R := by
    intro b hb i
    rw [Finset.mem_Icc]
    have h1 : |b i| ≤ ∑ j : Fin 3, |b j| :=
      Finset.single_le_sum (f := fun j => |b j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ j : Fin 3, |b j| ≤ R :=
      Finset.single_le_sum (f := fun b' => ∑ j : Fin 3, |b' j|)
        (fun b' _ => Finset.sum_nonneg fun j _ => abs_nonneg _) hb
    have h3 := abs_le.1 (h1.trans h2)
    exact ⟨h3.1, h3.2⟩
  have hsub : F ⊆ Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-R) R) := by
    intro b hb
    rw [Fintype.mem_piFinset]
    exact hbR b hb
  calc ∑ b ∈ F, ∏ i : Fin 3, Real.exp (-c * |V i - ((b i : ℤ) : ℝ)|)
      ≤ ∑ b ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-R) R),
          ∏ i : Fin 3, Real.exp (-c * |V i - ((b i : ℤ) : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)
    _ = ∏ i : Fin 3, ∑ n ∈ Finset.Icc (-R) R, Real.exp (-c * |V i - (n : ℝ)|) :=
        (Finset.prod_univ_sum (fun _ : Fin 3 => Finset.Icc (-R) R)
          (fun (i : Fin 3) (n : ℤ) => Real.exp (-c * |V i - (n : ℝ)|))).symm
    _ ≤ ∏ _i : Fin 3, B :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun n _ => (Real.exp_pos _).le)
          (fun i _ => hB (V i) _)
    _ = B ^ 3 := by simp [Finset.prod_const]

lemma frame_term_bound (m : ℕ) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ m * Real.exp (-t) ≤ K * Real.exp (-(t / 2))) (V : Pos) (b : Frame) :
    (1 + ‖V - frameVec b‖) ^ m * velocityWeight (V - frameVec b) ≤
      K * ∏ i : Fin 3, Real.exp (-(1 / 6) * |V i - ((b i : ℤ) : ℝ)|) := by
  set x := V - frameVec b with hx
  have hxi : ∀ i : Fin 3, x i = V i - ((b i : ℤ) : ℝ) := by
    intro i
    simp [hx, frameVec]
  have h1 : velocityWeight x ≤ Real.exp (-‖x‖) := by
    rw [velocityWeight_eq]
    exact Real.exp_le_exp.2 (neg_le_neg (norm_le_vwS x))
  have hpow : 0 ≤ (1 + ‖x‖) ^ m := by positivity
  have h2 := hK ‖x‖ (norm_nonneg _)
  have h3 : (1 + ‖x‖) ^ m * velocityWeight x ≤ K * Real.exp (-(‖x‖ / 2)) :=
    (mul_le_mul_of_nonneg_left h1 hpow).trans h2
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ hK0)
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.2
  have hb : ∀ i : Fin 3, |V i - ((b i : ℤ) : ℝ)| ≤ ‖x‖ := fun i => by
    rw [← hxi i, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le x i
  rw [Fin.sum_univ_three]
  have h0 := hb 0
  have h1' := hb 1
  have h2' := hb 2
  linarith

theorem frame_sum (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Finset Frame) (V : Pos),
      ∑ b ∈ F, (1 + ‖V - frameVec b‖) ^ m * velocityWeight (V - frameVec b) ≤ C := by
  obtain ⟨K, hK0, hK⟩ := poly_exp_bound m
  obtain ⟨B, hB0, hB⟩ := sum_exp_int_bound (c := 1 / 6) (by norm_num)
  refine ⟨K * B ^ 3, mul_nonneg hK0 (pow_nonneg hB0 3), fun F V => ?_⟩
  calc ∑ b ∈ F, (1 + ‖V - frameVec b‖) ^ m * velocityWeight (V - frameVec b)
      ≤ ∑ b ∈ F, K * ∏ i : Fin 3, Real.exp (-(1 / 6) * |V i - ((b i : ℤ) : ℝ)|) :=
        Finset.sum_le_sum fun b _ => frame_term_bound m hK0 hK V b
    _ = K * ∑ b ∈ F, ∏ i : Fin 3, Real.exp (-(1 / 6) * |V i - ((b i : ℤ) : ℝ)|) := by
        rw [Finset.mul_sum]
    _ ≤ K * B ^ 3 := mul_le_mul_of_nonneg_left (frame_box_bound hB0 hB F V) hK0

end RepulsiveChaos.StressChord
