module
public import RieszChaos.ProofsB.ECM1Geometric

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.M6

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- **Energy comparison.**  `‖V‖² + L‖X‖²` is comparable along a `C²` trajectory with
`|X''| ≤ L|X|`. -/
theorem m4_energy_cmp {X V G : ℝ → Pos} {T0 L : ℝ} (hL : 0 < L) (hT0 : 0 ≤ T0)
    (hX : ∀ r ∈ Set.Icc 0 T0, HasDerivWithinAt X (V r) (Set.Icc 0 T0) r)
    (hV : ∀ r ∈ Set.Icc 0 T0, HasDerivWithinAt V (G r) (Set.Icc 0 T0) r)
    (hG : ∀ r ∈ Set.Icc 0 T0, ‖G r‖ ≤ L * ‖X r‖)
    {r r' : ℝ} (hr : r ∈ Set.Icc 0 T0) (hr' : r' ∈ Set.Icc 0 T0) :
    ‖V r‖ ^ 2 + L * ‖X r‖ ^ 2 ≤ Real.exp (2 * Real.sqrt L * T0) *
      (‖V r'‖ ^ 2 + L * ‖X r'‖ ^ 2) := by
  set c : ℝ := 2 * Real.sqrt L with hcdef
  have hc : 0 < c := by positivity
  -- the energy and its derivative
  have hPsi : ∀ r ∈ Set.Icc 0 T0, HasDerivWithinAt
      (fun r => ‖V r‖ ^ 2 + L * ‖X r‖ ^ 2)
      (2 * ⟪V r, G r⟫_ℝ + 2 * L * ⟪X r, V r⟫_ℝ) (Set.Icc 0 T0) r := by
    intro r hr
    have h1 : HasDerivWithinAt (fun r => ‖V r‖ ^ 2) (2 * ⟪V r, G r⟫_ℝ) (Set.Icc 0 T0) r := by
      have h := (hV r hr).inner ℝ (hV r hr)
      have hfun : (fun r => ‖V r‖ ^ 2) = fun r => ⟪V r, V r⟫_ℝ := by
        funext x; exact (real_inner_self_eq_norm_sq (V x)).symm
      rw [hfun]
      have hcomm : ⟪G r, V r⟫_ℝ = ⟪V r, G r⟫_ℝ := (real_inner_comm (G r) (V r)).symm
      have heq : ⟪V r, G r⟫_ℝ + ⟪G r, V r⟫_ℝ = 2 * ⟪V r, G r⟫_ℝ := by rw [hcomm]; ring
      exact heq ▸ h
    have h2 : HasDerivWithinAt (fun r => L * ⟪X r, X r⟫_ℝ) (L * (2 * ⟪X r, V r⟫_ℝ))
        (Set.Icc 0 T0) r := by
      have h := (hX r hr).inner ℝ (hX r hr)
      have hcomm : ⟪V r, X r⟫_ℝ = ⟪X r, V r⟫_ℝ := (real_inner_comm (V r) (X r)).symm
      have heq : ⟪X r, V r⟫_ℝ + ⟪V r, X r⟫_ℝ = 2 * ⟪X r, V r⟫_ℝ := by rw [hcomm]; ring
      exact (heq ▸ h).const_mul L
    have h0' : HasDerivWithinAt (fun t => ⟪V t, V t⟫_ℝ) (2 * ⟪V r, G r⟫_ℝ)
        (Set.Icc 0 T0) r := by
      have h := (hV r hr).inner ℝ (hV r hr)
      have hcomm : ⟪G r, V r⟫_ℝ = ⟪V r, G r⟫_ℝ := (real_inner_comm (G r) (V r)).symm
      have heq : ⟪V r, G r⟫_ℝ + ⟪G r, V r⟫_ℝ = 2 * ⟪V r, G r⟫_ℝ := by rw [hcomm]; ring
      exact heq ▸ h
    have h3 : HasDerivWithinAt (fun r => ⟪V r, V r⟫_ℝ + L * ⟪X r, X r⟫_ℝ)
        (2 * ⟪V r, G r⟫_ℝ + L * (2 * ⟪X r, V r⟫_ℝ)) (Set.Icc 0 T0) r :=
      h0'.add h2
    have hfun : (fun r => ‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) =
        fun r => ⟪V r, V r⟫_ℝ + L * ⟪X r, X r⟫_ℝ := by
      funext x
      rw [real_inner_self_eq_norm_sq (V x), real_inner_self_eq_norm_sq (X x)]
    rw [hfun]
    have heq : 2 * ⟪V r, G r⟫_ℝ + L * (2 * ⟪X r, V r⟫_ℝ) =
        2 * ⟪V r, G r⟫_ℝ + 2 * L * ⟪X r, V r⟫_ℝ := by ring
    exact heq ▸ h3
  -- the derivative is bounded by `c * energy`
  have hbdd : ∀ r ∈ Set.Icc 0 T0,
      |2 * ⟪V r, G r⟫_ℝ + 2 * L * ⟪X r, V r⟫_ℝ| ≤
        c * (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) := by
    intro r hr
    have h1 : |⟪V r, G r⟫_ℝ| ≤ L * ‖V r‖ * ‖X r‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have hg := hG r hr
      have hx : 0 ≤ ‖X r‖ := norm_nonneg _
      have hv : 0 ≤ ‖V r‖ := norm_nonneg _
      calc ‖V r‖ * ‖G r‖ ≤ ‖V r‖ * (L * ‖X r‖) :=
            mul_le_mul_of_nonneg_left hg hv
        _ = L * ‖V r‖ * ‖X r‖ := by ring
    have h2 : |⟪X r, V r⟫_ℝ| ≤ ‖V r‖ * ‖X r‖ := by
      have := abs_real_inner_le_norm (X r) (V r)
      have hcomm : ‖X r‖ * ‖V r‖ = ‖V r‖ * ‖X r‖ := mul_comm _ _
      rwa [hcomm] at this
    have hamgm : ‖V r‖ * ‖X r‖ ≤ (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) / (2 * Real.sqrt L) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : ‖V r‖ * ‖X r‖ * (2 * Real.sqrt L) =
          2 * (‖V r‖ * (Real.sqrt L * ‖X r‖)) := by ring
      rw [hsq]
      have hL2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
      nlinarith [sq_nonneg (‖V r‖ - Real.sqrt L * ‖X r‖), hL2,
        norm_nonneg (X r), norm_nonneg (V r), Real.sqrt_nonneg L]
    have hbound : |2 * ⟪V r, G r⟫_ℝ + 2 * L * ⟪X r, V r⟫_ℝ| ≤
        c * (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) := by
      calc |2 * ⟪V r, G r⟫_ℝ + 2 * L * ⟪X r, V r⟫_ℝ|
          ≤ |2 * ⟪V r, G r⟫_ℝ| + |2 * L * ⟪X r, V r⟫_ℝ| := abs_add_le _ _
      _ = 2 * |⟪V r, G r⟫_ℝ| + 2 * L * |⟪X r, V r⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
            abs_of_pos (by positivity : (0:ℝ) < 2 * L)]
      _ ≤ 2 * (L * ‖V r‖ * ‖X r‖) + 2 * L * (‖V r‖ * ‖X r‖) := by
          have hL0 : 0 ≤ 2 * L := by positivity
          have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2)
          have := mul_le_mul_of_nonneg_left h2 hL0
          linarith
      _ = 4 * L * (‖V r‖ * ‖X r‖) := by ring
      _ ≤ 4 * L * ((‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) / (2 * Real.sqrt L)) := by
          apply mul_le_mul_of_nonneg_left hamgm (by positivity)
      _ = c * (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) := by
          rw [hcdef]
          have hsqL : Real.sqrt L ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL)
          field_simp
          rw [Real.sq_sqrt hL.le]
          ring
    exact hbound
  -- the rescaled energy is antitone
  set h : ℝ → ℝ := fun r => Real.exp (-c * r) * (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) with hhdef
  have hh_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) T0, HasDerivAt h
      (Real.exp (-c * r) * ((2 * ⟪V r, G r⟫_ℝ + 2 * L * ⟪X r, V r⟫_ℝ) -
        c * (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2))) r := by
    intro r hr
    have hrI : r ∈ Set.Icc 0 T0 := ⟨hr.1.le, hr.2.le⟩
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (-c * r)) (Real.exp (-c * r) * (-c)) r := by
      have h1 : HasDerivAt (fun r : ℝ => -c * r) (-c) r := by
        have := ((hasDerivAt_id r).const_mul (-c))
        simpa using this
      exact h1.exp
    have hPsi' : HasDerivAt (fun r => ‖V r‖ ^ 2 + L * ‖X r‖ ^ 2)
        (2 * ⟪V r, G r⟫_ℝ + 2 * L * ⟪X r, V r⟫_ℝ) r :=
      (hPsi r hrI).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    have := hexp.mul hPsi'
    convert this using 1
    ring
  have hh_cont : ContinuousOn h (Set.Icc 0 T0) := by
    apply ContinuousOn.mul
    · have hcont : Continuous (fun r : ℝ => Real.exp (-c * r)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      exact hcont.continuousOn
    · exact fun r hr => (hPsi r hr).continuousWithinAt
  have hh_anti : AntitoneOn h (Set.Icc 0 T0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T0) hh_cont ?_ ?_
    · intro r hr
      rw [interior_Icc] at hr
      exact (hh_deriv r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hh_deriv r hr).deriv]
      have hb := hbdd r ⟨hr.1.le, hr.2.le⟩
      have hb2 : 2 * ⟪V r, G r⟫_ℝ + 2 * L * ⟪X r, V r⟫_ℝ ≤
          c * (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) := le_trans (le_abs_self _) hb
      have hexp0 : 0 ≤ Real.exp (-c * r) := (Real.exp_pos _).le
      have hsub : 2 * ⟪V r, G r⟫_ℝ + 2 * L * ⟪X r, V r⟫_ℝ -
          c * (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos hexp0 hsub
  -- the positively rescaled energy is monotone
  set g : ℝ → ℝ := fun r => Real.exp (c * r) * (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) with hgdef
  have hg_mono : MonotoneOn g (Set.Icc 0 T0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T0) ?_ ?_ ?_
    · apply ContinuousOn.mul
      · have hcont : Continuous (fun r : ℝ => Real.exp (c * r)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_id)
        exact hcont.continuousOn
      · exact fun r hr => (hPsi r hr).continuousWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hexp : HasDerivAt (fun r : ℝ => Real.exp (c * r)) (Real.exp (c * r) * c) r := by
        have h1 : HasDerivAt (fun r : ℝ => c * r) c r := by
          have := ((hasDerivAt_id r).const_mul c)
          simpa using this
        exact h1.exp
      have hPsi' : HasDerivAt (fun r => ‖V r‖ ^ 2 + L * ‖X r‖ ^ 2)
          (2 * ⟪V r, G r⟫_ℝ + 2 * L * ⟪X r, V r⟫_ℝ) r := by
        refine (hPsi r ⟨hr.1.le, hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
      have hder := hexp.mul hPsi'
      exact hder.differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hexp : HasDerivAt (fun r : ℝ => Real.exp (c * r)) (Real.exp (c * r) * c) r := by
        have h1 : HasDerivAt (fun r : ℝ => c * r) c r := by
          have := ((hasDerivAt_id r).const_mul c)
          simpa using this
        exact h1.exp
      have hPsi' : HasDerivAt (fun r => ‖V r‖ ^ 2 + L * ‖X r‖ ^ 2)
          (2 * ⟪V r, G r⟫_ℝ + 2 * L * ⟪X r, V r⟫_ℝ) r := by
        refine (hPsi r ⟨hr.1.le, hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
      have hder := hexp.mul hPsi'
      have hder' : HasDerivAt g (Real.exp (c * r) * c * (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) +
          Real.exp (c * r) * (2 * ⟪V r, G r⟫_ℝ + 2 * L * ⟪X r, V r⟫_ℝ)) r := by
        rw [show g = fun r => Real.exp (c * r) * (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) from hgdef]
        exact hder
      rw [hder'.deriv]
      have hb := hbdd r ⟨hr.1.le, hr.2.le⟩
      have hb2 : -(c * (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2)) ≤
          2 * ⟪V r, G r⟫_ℝ + 2 * L * ⟪X r, V r⟫_ℝ := by
        have hneg := neg_abs_le (2 * ⟪V r, G r⟫_ℝ + 2 * L * ⟪X r, V r⟫_ℝ)
        linarith [hb, hneg]
      have hexp0 : 0 ≤ Real.exp (c * r) := (Real.exp_pos _).le
      have hsub : 0 ≤ 2 * ⟪V r, G r⟫_ℝ + 2 * L * ⟪X r, V r⟫_ℝ +
          c * (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) := by linarith
      nlinarith [hexp0, hsub]
  -- conclude
  have hhpos : ∀ r, 0 < Real.exp (-c * r) := fun r => Real.exp_pos _
  have hPsi_pos : ∀ r, 0 ≤ ‖V r‖ ^ 2 + L * ‖X r‖ ^ 2 := fun r => by positivity
  rcases le_total r' r with hle | hle
  · have h1 := hh_anti hr' hr hle
    simp only [hhdef] at h1
    have h2 : ‖V r‖ ^ 2 + L * ‖X r‖ ^ 2 ≤
        Real.exp (-c * r') / Real.exp (-c * r) * (‖V r'‖ ^ 2 + L * ‖X r'‖ ^ 2) := by
      have hstep : (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) * Real.exp (-c * r) ≤
          Real.exp (-c * r') * (‖V r'‖ ^ 2 + L * ‖X r'‖ ^ 2) := by
        calc (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) * Real.exp (-c * r)
            = Real.exp (-c * r) * (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) := by ring
          _ ≤ Real.exp (-c * r') * (‖V r'‖ ^ 2 + L * ‖X r'‖ ^ 2) := h1
      rw [div_mul_eq_mul_div, le_div_iff₀ (hhpos r)]
      exact hstep
    have h3 : Real.exp (-c * r') / Real.exp (-c * r) ≤ Real.exp (c * T0) := by
      rw [← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      have hle1 : 0 ≤ r - r' := by linarith
      have hle2 : r - r' ≤ T0 := by linarith [hr.2, hr'.1]
      nlinarith [hc]
    have h4 : Real.exp (-c * r') / Real.exp (-c * r) * (‖V r'‖ ^ 2 + L * ‖X r'‖ ^ 2) ≤
        Real.exp (c * T0) * (‖V r'‖ ^ 2 + L * ‖X r'‖ ^ 2) :=
      mul_le_mul_of_nonneg_right h3 (hPsi_pos r')
    exact h2.trans h4
  · have h1 := hg_mono hr hr' hle
    simp only [hgdef] at h1
    have hstep : (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) * Real.exp (c * r) ≤
        Real.exp (c * r') * (‖V r'‖ ^ 2 + L * ‖X r'‖ ^ 2) := by
      have hcomm : (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) * Real.exp (c * r) =
          Real.exp (c * r) * (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) := by ring
      rw [hcomm]; exact h1
    have h2 : ‖V r‖ ^ 2 + L * ‖X r‖ ^ 2 ≤
        Real.exp (c * (r' - r)) * (‖V r'‖ ^ 2 + L * ‖X r'‖ ^ 2) := by
      have hpos : 0 < Real.exp (c * r) := Real.exp_pos _
      have hdiv : (‖V r‖ ^ 2 + L * ‖X r‖ ^ 2) ≤
          Real.exp (c * r') * (‖V r'‖ ^ 2 + L * ‖X r'‖ ^ 2) / Real.exp (c * r) := by
        rw [le_div_iff₀ hpos]; exact hstep
      have he : Real.exp (c * r') * (‖V r'‖ ^ 2 + L * ‖X r'‖ ^ 2) / Real.exp (c * r) =
          Real.exp (c * (r' - r)) * (‖V r'‖ ^ 2 + L * ‖X r'‖ ^ 2) := by
        set A : ℝ := ‖V r'‖ ^ 2 + L * ‖X r'‖ ^ 2
        calc Real.exp (c * r') * A / Real.exp (c * r)
            = Real.exp (c * r') * A * Real.exp (-(c * r)) := by
              rw [div_eq_mul_inv, ← Real.exp_neg]
          _ = (Real.exp (c * r') * Real.exp (-(c * r))) * A := by ring
          _ = Real.exp (c * r' + -(c * r)) * A := by rw [Real.exp_add]
          _ = Real.exp (c * (r' - r)) * A := by
              congr 2
              ring
      rwa [he] at hdiv
    have h3 : Real.exp (c * (r' - r)) ≤ Real.exp (c * T0) := by
      apply Real.exp_le_exp.mpr
      have hle2 : r' - r ≤ T0 := by linarith [hr.1, hr'.2]
      nlinarith [hc]
    have h4 : Real.exp (c * (r' - r)) * (‖V r'‖ ^ 2 + L * ‖X r'‖ ^ 2) ≤
        Real.exp (c * T0) * (‖V r'‖ ^ 2 + L * ‖X r'‖ ^ 2) :=
      mul_le_mul_of_nonneg_right h3 (hPsi_pos r')
    have h5 : c * T0 = 2 * Real.sqrt L * T0 := by rw [hcdef]
    calc ‖V r‖ ^ 2 + L * ‖X r‖ ^ 2
        ≤ Real.exp (c * (r' - r)) * (‖V r'‖ ^ 2 + L * ‖X r'‖ ^ 2) := h2
      _ ≤ Real.exp (c * T0) * (‖V r'‖ ^ 2 + L * ‖X r'‖ ^ 2) := h4
      _ = Real.exp (2 * Real.sqrt L * T0) * (‖V r'‖ ^ 2 + L * ‖X r'‖ ^ 2) := by rw [h5]

end RieszChaos.ProofsB.M6
