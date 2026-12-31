module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.MaxwellLayer.MxeB
public import RieszChaos.ProofsB.MaxwellLayer.MxeC
public import RieszChaos.ProofsB.MaxwellLayer.MxeH
public import RieszChaos.ProofsB.MaxwellLayer.MxeI
public import RieszChaos.ProofsB.MaxwellLayer.MxeM1
public import RieszChaos.ProofsB.MaxwellLayer.MxeN1
public import RieszChaos.ProofsB.MaxwellLayer.MxkA
public import RieszChaos.ProofsB.MaxwellLayer.MxkB2
public import RieszChaos.ProofsB.MaxwellLayer.MxkB3
public import RieszChaos.ProofsB.MaxwellLayer.MxkK1

/-! # Step 6, second part: the second moment of the velocity correction

The kernel `⟪v - v', ∇Y(x - x')⟫` has square at most `C (|v|² + |v'|²) |x - x'|⁻⁴ 1_{|x-x'| ≥ r}`;
the uniform bounds of the density give `∫∫ P² ≤ C / r`, and `mxk_second` transfers this to the
centred pair average. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

lemma mxeKr_measurable (r : ℝ) : Measurable (mxeKr r) := by
  unfold mxeKr
  refine Measurable.indicator ?_ (measurableSet_le measurable_const measurable_norm)
  unfold mxeK4
  exact (measurable_norm.pow_const 4).inv

lemma mxeKr_even (r : ℝ) (y : Pos) : mxeKr r (-y) = mxeKr r y := by
  unfold mxeKr
  simp only [Set.indicator_apply, Set.mem_setOf_eq, norm_neg, mxeK4]

/-- The weight `(1 + |y|²)^(-3)`, integrable on `Pos`. -/
noncomputable def mxeW3 (y : Pos) : ℝ := (1 + ‖y‖ ^ 2) ^ (-(3 : ℝ))

lemma mxeW3_integrable : Integrable mxeW3 (volume : Measure Pos) := by
  have hd : (Module.finrank ℝ Pos : ℝ) < 6 := by
    rw [RieszChaos.Geometry.finrank_pos_eq_three]; norm_num
  have h := integrable_rpow_neg_one_add_norm_sq (E := Pos) (μ := (volume : Measure Pos)) (r := 6) hd
  have e : (fun x : Pos => ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(6 : ℝ) / 2)) = mxeW3 := by
    funext x
    unfold mxeW3
    norm_num
  rw [← e]
  exact h

lemma mxeW3_nonneg (y : Pos) : 0 ≤ mxeW3 y := by
  unfold mxeW3; positivity

/-- The velocity second moment of the density weight is finite. -/
lemma mxe_n2_Y2_lt_top :
    ∫⁻ v : Pos, ENNReal.ofReal (mxeW4 v) * ENNReal.ofReal (‖v‖ ^ 2) < ⊤ := by
  have hle : ∀ v : Pos, ENNReal.ofReal (mxeW4 v) * ENNReal.ofReal (‖v‖ ^ 2) ≤
      ENNReal.ofReal (mxeW3 v) := by
    intro v
    rw [← ENNReal.ofReal_mul (mxeW4_nonneg v)]
    apply ENNReal.ofReal_le_ofReal
    rw [mxeW4_eq]
    unfold mxeW3
    have hb : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
    have e3 : (1 + ‖v‖ ^ 2) ^ (-(3 : ℝ)) = ((1 + ‖v‖ ^ 2) ^ 3)⁻¹ := by
      rw [Real.rpow_neg hb.le]
      norm_num
    rw [e3]
    have hsq : ‖v‖ ^ 2 ≤ 1 + ‖v‖ ^ 2 := by linarith
    calc ((1 + ‖v‖ ^ 2) ^ 4)⁻¹ * ‖v‖ ^ 2 = ‖v‖ ^ 2 * ((1 + ‖v‖ ^ 2) ^ 4)⁻¹ := mul_comm _ _
      _ ≤ (1 + ‖v‖ ^ 2) * ((1 + ‖v‖ ^ 2) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = ((1 + ‖v‖ ^ 2) ^ 3)⁻¹ := by field_simp
  have hnn : ∀ v : Pos, 0 ≤ mxeW3 v := mxeW3_nonneg
  have hfin := (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).1 mxeW3_integrable.2
  exact lt_of_le_of_lt (lintegral_mono hle) hfin

/-- The two density bounds used throughout: for every time of the profile and all weights, the
integral of a kernel against the Vlasov measure is bounded by a constant times the radial integral,
and the outer integral of a weight by the weighted mass. -/
lemma mxe_n2_bounds {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) :
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ s ∈ profileTimeInterval T, ∀ r : ℝ, 0 < r → ∀ (x0 : Pos) (w : Pos → ENNReal),
        Measurable w → ∫⁻ z : Phase, ENNReal.ofReal (mxeKr r (x0 - z.1)) * w z.2
          ∂(vlasovMeasure f s) ≤
            ENNReal.ofReal A * (∫⁻ v : Pos, ENNReal.ofReal (mxeW4 v) * w v) *
              ENNReal.ofReal (mxeI / r)) ∧
      (∀ s ∈ profileTimeInterval T, ∀ (w : Pos → ENNReal), Measurable w →
        ∫⁻ z : Phase, w z.2 ∂(vlasovMeasure f s) ≤
          ENNReal.ofReal A * (∫⁻ v : Pos, ENNReal.ofReal (mxeW4 v) * w v) *
            ∫⁻ v : Pos, ENNReal.ofReal (mxeW4 v)) := by
  obtain ⟨A, hA, hmaj⟩ := mxe_m1_major h
  refine ⟨A, hA, ?_, ?_⟩
  · intro s hs r hr x0 w hw
    have hfm : Measurable (f s) := mxk_meas_of_cont h hs
    have hh : Measurable (fun x : Pos => ENNReal.ofReal (mxeKr r (x0 - x))) :=
      ENNReal.measurable_ofReal.comp ((mxeKr_measurable r).comp (measurable_const.sub measurable_id))
    have hF : Measurable (fun z : Phase => ENNReal.ofReal (mxeKr r (x0 - z.1)) * w z.2) :=
      ((ENNReal.measurable_ofReal.comp ((mxeKr_measurable r).comp
        (measurable_const.sub measurable_fst))).mul (hw.comp measurable_snd))
    rw [mxk_vlasov_lintegral hfm _ hF]
    have e : ∫⁻ z : Phase, ENNReal.ofReal (f s z) * (ENNReal.ofReal (mxeKr r (x0 - z.1)) * w z.2)
        = ∫⁻ z : Phase, ENNReal.ofReal (f s z) * (w z.2 * (fun x : Pos => ENNReal.ofReal (mxeKr r (x0 - x))) z.1) :=
      lintegral_congr fun z => by simp only [mul_comm]
    rw [e]
    refine (mxe_m1_tonelli (t := s) (hmaj s hs) hA w (fun x : Pos => ENNReal.ofReal (mxeKr r (x0 - x)))
      hw hh).trans ?_
    refine mul_le_mul' le_rfl ?_
    have hbound : ∫⁻ x : Pos, ENNReal.ofReal (mxeW4 x) * ENNReal.ofReal (mxeKr r (x0 - x)) ≤
        ∫⁻ x : Pos, ENNReal.ofReal (mxeKr r (x0 - x)) :=
      lintegral_mono fun x => mul_le_of_le_one_left (by positivity)
        (ENNReal.ofReal_le_one.2 (mxeW4_le_one x))
    refine hbound.trans (le_of_eq ?_)
    rw [lintegral_sub_left_eq_self (fun y : Pos => ENNReal.ofReal (mxeKr r y)) x0]
    exact mxe_n1_lintegral hr
  · intro s hs w hw
    have hfm : Measurable (f s) := mxk_meas_of_cont h hs
    have hF : Measurable (fun z : Phase => w z.2) := hw.comp measurable_snd
    rw [mxk_vlasov_lintegral hfm _ hF]
    have e : ∫⁻ z : Phase, ENNReal.ofReal (f s z) * w z.2 =
        ∫⁻ z : Phase, ENNReal.ofReal (f s z) * (w z.2 * (fun _ : Pos => (1 : ENNReal)) z.1) :=
      lintegral_congr fun z => by simp
    rw [e]
    refine (mxe_m1_tonelli (t := s) (hmaj s hs) hA w (fun _ : Pos => (1 : ENNReal)) hw
      measurable_const).trans (le_of_eq ?_)
    simp

/-- Pointwise bound of the squared velocity kernel by the radial kernel. -/
lemma mxe_n2_kernel_sq_le {χ : ℝ → ℝ} {τ r Cg : ℝ} (hCg : 0 ≤ Cg)
    (hgrad : ∀ y : Pos, ‖gradient (Y χ τ r) y‖ ^ 2 ≤ Cg * mxeKr r y) (z z' : Phase) :
    ker velocity (gradient (Y χ τ r)) z z' ^ 2 ≤
      2 * Cg * (‖z.2‖ ^ 2 + ‖z'.2‖ ^ 2) * mxeKr r (position z - position z') := by
  unfold ker
  have hb : ‖gradient (Y χ τ r) (position z - position z')‖ ^ 2 ≤
      Cg * mxeKr r (position z - position z') := hgrad _
  have ha : ‖velocity z - velocity z'‖ ^ 2 ≤ 2 * (‖z.2‖ ^ 2 + ‖z'.2‖ ^ 2) := by
    have h1 : ‖velocity z - velocity z'‖ ≤ ‖z.2‖ + ‖z'.2‖ := norm_sub_le _ _
    have h0 : 0 ≤ ‖velocity z - velocity z'‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖z.2‖ - ‖z'.2‖), norm_nonneg z.2, norm_nonneg z'.2]
  have hin : ⟪velocity z - velocity z', gradient (Y χ τ r) (position z - position z')⟫_ℝ ^ 2 ≤
      ‖velocity z - velocity z'‖ ^ 2 * ‖gradient (Y χ τ r) (position z - position z')‖ ^ 2 := by
    have h0 := abs_real_inner_le_norm (velocity z - velocity z')
      (gradient (Y χ τ r) (position z - position z'))
    have h1 : |⟪velocity z - velocity z', gradient (Y χ τ r) (position z - position z')⟫_ℝ| ^ 2 ≤
        (‖velocity z - velocity z'‖ * ‖gradient (Y χ τ r) (position z - position z')‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h0 2
    rw [sq_abs, mul_pow] at h1
    exact h1
  have hmul : ‖velocity z - velocity z'‖ ^ 2 * ‖gradient (Y χ τ r) (position z - position z')‖ ^ 2 ≤
      (2 * (‖z.2‖ ^ 2 + ‖z'.2‖ ^ 2)) * (Cg * mxeKr r (position z - position z')) :=
    mul_le_mul ha hb (sq_nonneg _) (by positivity)
  calc _ ≤ _ := hin
    _ ≤ _ := hmul
    _ = 2 * Cg * (‖z.2‖ ^ 2 + ‖z'.2‖ ^ 2) * mxeKr r (position z - position z') := by ring

/-- Splitting of an `ENNReal` product of a real constant with a sum. -/
lemma mxe_n2_split (c a b g : ℝ) (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) :
    ENNReal.ofReal (c * (a * g + b * g)) =
      ENNReal.ofReal c * (ENNReal.ofReal a * ENNReal.ofReal g + ENNReal.ofReal b * ENNReal.ofReal g) := by
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_add (mul_nonneg ha hg) (mul_nonneg hb hg),
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]

end RieszChaos.ProofsB.Mxw
