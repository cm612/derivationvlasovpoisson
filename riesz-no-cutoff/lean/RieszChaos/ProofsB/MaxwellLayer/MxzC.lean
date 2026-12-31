module

public import RieszChaos.ProofsB.MaxwellLayer.MxzA
public import RieszChaos.ProofsB.MaxwellLayer.MxzK
public import RieszChaos.ProofsB.MaxwellLayer.MxuI
public import RieszChaos.ProofsB.MaxwellLayer.MxeC
public import RieszChaos.ProofsB.MaxwellLayer.MxeD

/-! # The Taylor splitting of the linearised interaction, and additivity in the velocity field -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The velocity is bounded by the Japanese bracket. -/
lemma mxz_vel_le (z : Phase) : ‖velocity z‖ ≤ japaneseBracket z := by
  have hsq := mxk_bracket_sq z
  have h1 := mxk_bracket_one_le z
  unfold velocity
  nlinarith [norm_nonneg z.1, norm_nonneg z.2, sq_nonneg (‖z.2‖ - japaneseBracket z)]

/-- The position is bounded by the Japanese bracket. -/
lemma mxz_pos_le (z : Phase) : ‖position z‖ ≤ japaneseBracket z := by
  have hsq := mxk_bracket_sq z
  have h1 := mxk_bracket_one_le z
  unfold position
  nlinarith [norm_nonneg z.1, norm_nonneg z.2, sq_nonneg (‖z.1‖ - japaneseBracket z)]

/-- The linearised interaction splits into the velocity, the energy and the general symbol parts. -/
theorem mxz_split : MxzSplit := by
  intro T f h β u c a k M hcc hac hcb hab s hs hv N Z
  have hM : 0 ≤ M := by
    have h0 := hcb 0
    simp only [norm_zero, add_zero, one_pow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hbr : ∀ z : Phase, 1 ≤ japaneseBracket z := mxk_bracket_one_le
  -- the position part of the Taylor coefficient
  have hvb : ∀ z : Phase, ‖velocity z‖ ≤ japaneseBracket z ^ (k + 1) := fun z =>
    (mxz_vel_le z).trans (le_self_pow₀ (hbr z) (Nat.succ_ne_zero k))
  have hcpos : ∀ z : Phase, ‖c (position z)‖ ≤ (M * 2 ^ k) * japaneseBracket z ^ (k + 1) := by
    intro z
    have h1 : 1 + ‖position z‖ ≤ 2 * japaneseBracket z := by
      linarith [mxz_pos_le z, hbr z]
    calc ‖c (position z)‖ ≤ M * (1 + ‖position z‖) ^ k := hcb (position z)
      _ ≤ M * (2 * japaneseBracket z) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 k) hM
      _ = (M * 2 ^ k) * japaneseBracket z ^ k := by rw [mul_pow]; ring
      _ ≤ (M * 2 ^ k) * japaneseBracket z ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hbr z) (Nat.le_succ k))
            (mul_nonneg hM (by positivity))
  have habd : ∀ z : Phase, ‖a z‖ ≤ M * japaneseBracket z ^ (k + 1) := fun z =>
    (hab z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hbr z) (Nat.le_succ k)) hM)
  have hmv : Measurable (fun z : Phase => (-β) • velocity z) :=
    (continuous_snd.const_smul (-β)).measurable
  have hmc : Measurable (fun z : Phase => s • c (position z)) :=
    ((hcc.comp continuous_fst).const_smul s).measurable
  have hma : Measurable (fun z : Phase => u • a z) :=
    (hac.const_smul u).measurable
  have hmvc : Measurable (fun z : Phase => (-β) • velocity z + s • c (position z)) :=
    hmv.add hmc
  have hb1 : ∀ z : Phase, ‖(-β) • velocity z + s • c (position z)‖ ≤
      (|β| + |s| * (M * 2 ^ k)) * japaneseBracket z ^ (k + 1) := by
    intro z
    calc ‖(-β) • velocity z + s • c (position z)‖
        ≤ ‖(-β) • velocity z‖ + ‖s • c (position z)‖ := norm_add_le _ _
      _ = |β| * ‖velocity z‖ + |s| * ‖c (position z)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
      _ ≤ |β| * japaneseBracket z ^ (k + 1) + |s| * ((M * 2 ^ k) * japaneseBracket z ^ (k + 1)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hvb z) (abs_nonneg β))
            (mul_le_mul_of_nonneg_left (hcpos z) (abs_nonneg s))
      _ = _ := by ring
  have hb2 : ∀ z : Phase, ‖u • a z‖ ≤ (|u| * M) * japaneseBracket z ^ (k + 1) := by
    intro z
    rw [norm_smul, Real.norm_eq_abs]
    calc |u| * ‖a z‖ ≤ |u| * (M * japaneseBracket z ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left (habd z) (abs_nonneg u)
      _ = _ := by ring
  have hbv : ∀ z : Phase, ‖(-β) • velocity z‖ ≤ |β| * japaneseBracket z ^ (k + 1) := by
    intro z
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    exact mul_le_mul_of_nonneg_left (hvb z) (abs_nonneg β)
  have hbc : ∀ z : Phase, ‖s • c (position z)‖ ≤ (|s| * (M * 2 ^ k)) * japaneseBracket z ^ (k + 1) := by
    intro z
    rw [norm_smul, Real.norm_eq_abs]
    calc |s| * ‖c (position z)‖ ≤ |s| * ((M * 2 ^ k) * japaneseBracket z ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left (hcpos z) (abs_nonneg s)
      _ = _ := by ring
  have hLm : Measurable (rieszKernel 2) := RieszChaos.Proofs.pr_rieszKernel_measurable 2
  have hLodd : ∀ y : Pos, rieszKernel 2 (-y) = -rieszKernel 2 y := fun y => rieszKernel_neg 2 y
  have hLb : ∀ y : Pos, ‖rieszKernel 2 y‖ ≤ 1 * (‖y‖ ^ (-(2 : ℝ)) + 1) := fun y => by
    rw [norm_rieszKernel_two, one_mul]
    exact le_add_of_nonneg_right zero_le_one
  have E1 : B f s (fun z => (-β) • velocity z + s • c (position z) + u • a z) (rieszKernel 2) Z =
      B f s (fun z => (-β) • velocity z + s • c (position z)) (rieszKernel 2) Z +
        B f s (fun z => u • a z) (rieszKernel 2) Z :=
    mxi_B_add h (k + 1) (k + 1) hLm hLodd zero_le_one hLb hs hmvc hma
      (add_nonneg (abs_nonneg β) (mul_nonneg (abs_nonneg s) (mul_nonneg hM (by positivity))))
      (mul_nonneg (abs_nonneg u) hM) hb1 hb2 Z
  have E2 : B f s (fun z => (-β) • velocity z + s • c (position z)) (rieszKernel 2) Z =
      B f s (fun z => (-β) • velocity z) (rieszKernel 2) Z +
        B f s (fun z => s • c (position z)) (rieszKernel 2) Z :=
    mxi_B_add h (k + 1) (k + 1) hLm hLodd zero_le_one hLb hs hmv hmc (abs_nonneg β)
      (mul_nonneg (abs_nonneg s) (mul_nonneg hM (by positivity))) hbv hbc Z
  have E3 : B f s (fun z => (-β) • velocity z) (rieszKernel 2) Z =
      (-β) * B f s velocity (rieszKernel 2) Z :=
    mxi_B_smul f s (-β) velocity (rieszKernel 2) Z
  have E4 : B f s (fun z => s • c (position z)) (rieszKernel 2) Z =
      s * B f s (fun z => c (position z)) (rieszKernel 2) Z :=
    mxi_B_smul f s s (fun z => c (position z)) (rieszKernel 2) Z
  have E5 : B f s (fun z => u • a z) (rieszKernel 2) Z = u * B f s a (rieszKernel 2) Z :=
    mxi_B_smul f s u a (rieszKernel 2) Z
  have hg : velocityScore f s = fun z => (-β) • velocity z + s • c (position z) + u • a z :=
    funext hv
  rw [mxz_kernel h s hs]
  show B f s (velocityScore f s) (rieszKernel 2) Z = _
  rw [hg, E1, E2, E3, E4, E5]

/-- Additivity in the vector field: the velocity part of the kernel is additive in the field. -/
theorem mxz_split_field : MxzSplitField := by
  intro T f h χ hχ τ r hr hrτ s hs N Z
  have hτ : 0 < τ := lt_of_lt_of_le hr hrτ
  obtain ⟨G, hG, hGb⟩ := mxe_gradient_Y_bound hχ hτ hr hrτ
  have hC1 := mxe_Y_contDiff hχ hτ hr hrτ
  have hgm : Measurable (gradient (Y χ τ r)) := by
    have hcont : Continuous (gradient (Y χ τ r)) := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp
        (hC1.continuous_fderiv (by norm_num))
    exact hcont.measurable
  have hLb : ∀ y : Pos, ‖gradient (Y χ τ r) y‖ ≤ G * (‖y‖ ^ (-(2 : ℝ)) + 1) := fun y =>
    (hGb y).trans (le_mul_of_one_le_right hG (by linarith [Real.rpow_nonneg (norm_nonneg y) (-(2 : ℝ))]))
  have hodd := mxe_gradient_Y_odd hχ hτ hr hrτ
  have hLm : Measurable (rieszKernel 2) := RieszChaos.Proofs.pr_rieszKernel_measurable 2
  have hLodd : ∀ y : Pos, rieszKernel 2 (-y) = -rieszKernel 2 y := fun y => rieszKernel_neg 2 y
  have hKb : ∀ y : Pos, ‖rieszKernel 2 y‖ ≤ 1 * (‖y‖ ^ (-(2 : ℝ)) + 1) := fun y => by
    rw [norm_rieszKernel_two, one_mul]
    exact le_add_of_nonneg_right zero_le_one
  have hvel : ∀ z : Phase, ‖velocity z‖ ≤ 1 * japaneseBracket z ^ 1 := fun z => by
    rw [one_mul, pow_one]
    exact mxz_vel_le z
  have hvm : Measurable (velocity : Phase → Pos) := continuous_snd.measurable
  obtain ⟨Φ, hΦ⟩ := mxe_frame h
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := mxe_prob h hΦ hs
  obtain ⟨-, hKp, hKr, hKc⟩ := mxi_ker_hyp h 1 hLm hLodd zero_le_one hKb hs hvm zero_le_one hvel
  obtain ⟨-, hGp, hGr, hGc⟩ := mxi_ker_hyp h 1 hgm hodd hG hLb hs hvm zero_le_one hvel
  unfold B
  rw [show ker velocity (fun y => rieszKernel 2 y + gradient (Y χ τ r) y) =
      fun z z' => ker velocity (rieszKernel 2) z z' + ker velocity (gradient (Y χ τ r)) z z' from
        funext fun z => funext fun z' => by unfold ker; exact inner_add_right _ _ _]
  rw [mxi_sepC_add hKp hGp hKr hGr hKc hGc, RieszChaos.ProofsB.E4Inc.pairKernelAverage_add']

end RieszChaos.ProofsB.Mxw
