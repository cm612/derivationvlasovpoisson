module
public import RepulsiveChaos.Restart.Repeated.PairLayer
public import RepulsiveChaos.Restart.Shells

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Calculus: `∫_0^D ∫_{s0}^{s1} (ρ+u'+v)^{-2} du' dv ≤ log (1 + D/(ρ+s0))`. -/
theorem double_time_integral {ρ s0 s1 D : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s0) (hs1 : s0 ≤ s1) (hD : 0 ≤ D) :
    ∫ v in (0:ℝ)..D, ∫ u' in s0..s1, (ρ+u'+v)^(-2:ℝ) ≤ Real.log (1 + D/(ρ+s0)) := by
  have inner_pow_two : ∀ v : ℝ, 0 ≤ v → ∫ u' in s0..s1, (ρ+u'+v)^(-2:ℝ) =
      (ρ+s0+v)⁻¹ - (ρ+s1+v)⁻¹ := by
    intro v hv
    have hpos : ∀ x ∈ uIcc s0 s1, 0 < ρ + x + v := by
      intro x hx
      rw [uIcc_of_le hs1] at hx
      linarith [hx.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -(ρ+x+v)⁻¹)]
    · ring
    · intro x hx
      have h := hpos x hx
      have h1 : HasDerivAt (fun x : ℝ => ρ+x+v) 1 x := by
        simpa using ((hasDerivAt_id x).const_add ρ).add_const v
      have h2 := (h1.inv h.ne').neg
      refine h2.congr_deriv ?_
      rw [Real.rpow_neg h.le, Real.rpow_two]
      field_simp
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.rpow_const (by fun_prop)
      intro x hx
      left
      rw [uIcc_of_le hs1] at hx
      exact ne_of_gt (by linarith [hx.1])
  have cont_inv_shift : ∀ c : ℝ, 0 < c → ContinuousOn (fun v : ℝ => (c+v)⁻¹) (uIcc 0 D) := by
    intro c hc
    have hf : ContinuousOn (fun v : ℝ => c+v) (uIcc 0 D) :=
      (continuous_const.add continuous_id : Continuous fun v : ℝ => c+v).continuousOn
    refine hf.inv₀ (fun x hx => ?_)
    rw [uIcc_of_le hD] at hx
    show c + x ≠ 0
    exact ne_of_gt (by linarith [hx.1])
  have hc : ∫ v in (0:ℝ)..D, ∫ u' in s0..s1, (ρ+u'+v)^(-2:ℝ) =
      ∫ v in (0:ℝ)..D, ((ρ+s0+v)⁻¹ - (ρ+s1+v)⁻¹) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hD] at hv
    exact inner_pow_two v hv.1
  rw [hc]
  have hF : ∀ x ∈ uIcc (0:ℝ) D, HasDerivAt (fun v => Real.log (ρ+s0+v) - Real.log (ρ+s1+v))
      ((ρ+s0+x)⁻¹ - (ρ+s1+x)⁻¹) x := by
    intro x hx
    rw [uIcc_of_le hD] at hx
    have ha : ρ+s0+x ≠ 0 := ne_of_gt (by linarith [hx.1])
    have hb : ρ+s1+x ≠ 0 := ne_of_gt (by linarith [hx.1])
    have h1 : HasDerivAt (fun v : ℝ => ρ+s0+v) 1 x := by
      simpa using ((hasDerivAt_id x).const_add (ρ+s0))
    have h2 : HasDerivAt (fun v : ℝ => ρ+s1+v) 1 x := by
      simpa using ((hasDerivAt_id x).const_add (ρ+s1))
    exact ((h1.log ha).sub (h2.log hb)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
  · have hlog : Real.log (ρ+s1) ≤ Real.log (ρ+s1+D) :=
      Real.log_le_log (by linarith) (by linarith)
    have hdiv : Real.log (ρ+s0+D) - Real.log (ρ+s0) = Real.log (1 + D/(ρ+s0)) := by
      rw [← Real.log_div (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
      congr 1
      field_simp
    simp only [add_zero]
    linarith
  · apply ContinuousOn.intervalIntegrable
    exact (cont_inv_shift (ρ+s0) (by linarith)).sub (cont_inv_shift (ρ+s1) (by linarith))

/-- Algebra of the splitting constant: `2 m G + R/G²` with `G = max ρ g`, `m = min 1 (ρ³/g³)`. -/
lemma split_constant_le {B ρ g : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ) (hg : 0 < g) :
    2*B*min 1 (ρ^3/g^3)*max ρ g + B*ρ^3/(max ρ g)^2 ≤ 12*B*ρ^3/(ρ+g)^2 := by
  rcases le_total ρ g with h | h
  · have hG : max ρ g = g := max_eq_right h
    have hm : min 1 (ρ^3/g^3) = ρ^3/g^3 := by
      apply min_eq_right
      rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ hρ.le h 3
    rw [hG, hm]
    have h1 : 2*B*(ρ^3/g^3)*g + B*ρ^3/g^2 = 3*B*ρ^3/g^2 := by
      field_simp
      ring
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (ρ+g)^2 ≤ 4*g^2 := by nlinarith
    have hρ3 : 0 ≤ B*ρ^3 := mul_nonneg hB (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left this hρ3]
  · have hG : max ρ g = ρ := max_eq_left h
    have hm : min 1 (ρ^3/g^3) = 1 := by
      apply min_eq_left
      rw [one_le_div (by positivity)]
      exact pow_le_pow_left₀ hg.le h 3
    rw [hG, hm]
    have h1 : 2*B*1*ρ + B*ρ^3/ρ^2 = 3*B*ρ := by
      field_simp
      ring
    rw [h1, div_eq_mul_inv, ← div_eq_mul_inv]
    rw [le_div_iff₀ (by positivity)]
    have : (ρ+g)^2 ≤ 4*ρ^2 := by nlinarith
    have hBρ : 0 ≤ 3*B*ρ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hBρ]


/-- Pointwise bound of the layer-cake integrand by `2B min(m, ρ³ y^{-3})`. -/
lemma layer_integrand_le {B ε ρ g y : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hρ : 0 < ρ) (hg : 0 < g)
    (hy : 0 < y) :
    2*(ε+y)^(-3:ℝ) * (B * min (min (y^3) (ρ^3)) (y^3*ρ^3/g^3)) ≤
      2*B*min (min 1 (ρ^3/g^3)) (ρ^3 * y^(-3:ℝ)) := by
  have hinv : y^(-3:ℝ) = (y^3)⁻¹ := by
    rw [show (-3:ℝ) = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg hy.le, Real.rpow_natCast]
  have hA : (ε+y)^(-3:ℝ) ≤ (y^3)⁻¹ := by
    rw [← hinv]
    exact Real.rpow_le_rpow_of_nonpos hy (by linarith) (by norm_num)
  have ht : 0 < y^3 := by positivity
  have hM0 : 0 ≤ min (min (y^3) (ρ^3)) (y^3*ρ^3/g^3) :=
    le_min (le_min ht.le (by positivity)) (by positivity)
  have hMρ : min (min (y^3) (ρ^3)) (y^3*ρ^3/g^3) ≤ ρ^3 :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hMm : min (min (y^3) (ρ^3)) (y^3*ρ^3/g^3) ≤ y^3 * min 1 (ρ^3/g^3) := by
    have e : y^3 * min 1 (ρ^3/g^3) = min (y^3) (y^3*ρ^3/g^3) := by
      rw [mul_min_of_nonneg _ _ ht.le, mul_one]
      congr 1
      ring
    rw [e]
    exact le_min (le_trans (min_le_left _ _) (min_le_left _ _)) (min_le_right _ _)
  have hBM : 0 ≤ B * min (min (y^3) (ρ^3)) (y^3*ρ^3/g^3) := mul_nonneg hB hM0
  have hcommon : 2*(ε+y)^(-3:ℝ) * (B * min (min (y^3) (ρ^3)) (y^3*ρ^3/g^3)) ≤
      2*(y^3)⁻¹ * (B * min (min (y^3) (ρ^3)) (y^3*ρ^3/g^3)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num)) hBM
  have hr : (2:ℝ)*B*min (min 1 (ρ^3/g^3)) (ρ^3 * y^(-3:ℝ)) =
      min (2*B*min 1 (ρ^3/g^3)) (2*B*(ρ^3 * y^(-3:ℝ))) :=
    mul_min_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 2*B)
  rw [hr]
  apply le_min
  · calc _ ≤ _ := hcommon
      _ ≤ 2*(y^3)⁻¹ * (B * (y^3 * min 1 (ρ^3/g^3))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMm hB) (by positivity)
      _ = 2*B*min 1 (ρ^3/g^3) := by field_simp
  · rw [hinv]
    calc _ ≤ _ := hcommon
      _ ≤ 2*(y^3)⁻¹ * (B * ρ^3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMρ hB) (by positivity)
      _ = 2*B*(ρ^3 * (y^3)⁻¹) := by ring


/-- The `y`-integral of `min(m, R y^{-3})` over `(0,∞)` is at most `2 m G + R/G²`-type constant,
with the split point `G > 0`. -/
lemma layer_integral_le {B m R G : ℝ} (hB : 0 ≤ B) (hm : 0 ≤ m) (hR : 0 ≤ R) (hG : 0 < G) :
    ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (2*B*min m (R*y^(-3:ℝ))) ≤
      ENNReal.ofReal (2*B*m*G + B*R/G^2) := by
  have hsub : Ioi (0:ℝ) ⊆ Ioc 0 G ∪ Ioi G := by
    intro y hy
    by_cases h : y ≤ G
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr (not_le.1 h)
  have hpt1 : ∀ y : ℝ, ENNReal.ofReal (2*B*min m (R*y^(-3:ℝ))) ≤ ENNReal.ofReal (2*B*m) := by
    intro y
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have hpt2 : ∀ y : ℝ, ENNReal.ofReal (2*B*min m (R*y^(-3:ℝ))) ≤
      ENNReal.ofReal (2*B*R*y^(-3:ℝ)) := by
    intro y
    apply ENNReal.ofReal_le_ofReal
    calc 2*B*min m (R*y^(-3:ℝ)) ≤ 2*B*(R*y^(-3:ℝ)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 2*B*R*y^(-3:ℝ) := by ring
  have hint2 : IntegrableOn (fun y : ℝ => 2*B*R*y^(-3:ℝ)) (Ioi G) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hG).const_mul (2*B*R)
  have hnn2 : (fun _ : ℝ => (0:ℝ)) ≤ᵐ[volume.restrict (Ioi G)] (fun y : ℝ => 2*B*R*y^(-3:ℝ)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => by
      have hy0 : 0 < y := lt_trans hG (mem_Ioi.1 hy)
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hy0.le _))
  have hval : ∫ y in Ioi G, 2*B*R*y^(-3:ℝ) = B*R/G^2 := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hG]
    have hp : G^(-3+1:ℝ) = (G^2)⁻¹ := by
      rw [show (-3+1:ℝ) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg hG.le, Real.rpow_natCast]
    rw [hp]
    ring
  calc ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (2*B*min m (R*y^(-3:ℝ)))
      ≤ ∫⁻ y in Ioc 0 G ∪ Ioi G, ENNReal.ofReal (2*B*min m (R*y^(-3:ℝ))) :=
        lintegral_mono_set hsub
    _ ≤ (∫⁻ y in Ioc 0 G, ENNReal.ofReal (2*B*min m (R*y^(-3:ℝ)))) +
          ∫⁻ y in Ioi G, ENNReal.ofReal (2*B*min m (R*y^(-3:ℝ))) := lintegral_union_le _ _ _
    _ ≤ (∫⁻ y in Ioc 0 G, ENNReal.ofReal (2*B*m)) +
          ∫⁻ y in Ioi G, ENNReal.ofReal (2*B*R*y^(-3:ℝ)) :=
        add_le_add (lintegral_mono hpt1) (lintegral_mono hpt2)
    _ = ENNReal.ofReal (2*B*m*G) + ENNReal.ofReal (B*R/G^2) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
          ← ofReal_integral_eq_lintegral_ofReal hint2 hnn2, hval,
          ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (2*B*m*G + B*R/G^2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]


/-- The reference flow is continuous in the initial phase, for times in the window. -/
lemma flow_phase_continuous {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {s t : ℝ} (hs : s ∈ paddedWindow T pad)
    (ht : t ∈ paddedWindow T pad) : Continuous (fun z : Phase => φ s t z) := by
  have h : ContinuousOn (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2)
      (paddedWindow T pad ×ˢ (paddedWindow T pad ×ˢ (univ : Set Phase))) := hφ.joint_continuous
  have h2 : ContinuousOn (fun z : Phase => φ s t z) univ := by
    refine h.comp (f := fun z : Phase => (s, t, z)) ?_ ?_
    · exact (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
    · intro z _
      exact ⟨hs, ht, mem_univ _⟩
  exact continuousOn_univ.1 h2


/-- Single-mark bound: for a fixed first mark `w`, the `ν`-integral of the singular kernel
restricted to `{‖Φ w - Φ w'‖ ≤ ρ}` is at most `12 B ρ³/(ρ+g)²`, where `ν` is the law at time `u`. -/
lemma past_future_core {T pad Cdata cdata : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : RepulsiveData T pad Cdata cdata f) (hφ : TransportsReference T pad f φ)
    {B u₀ : ℝ} (hB : 0 < B) (hTM : ∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
      0 < s-t → s-t ≤ u₀ → ∀ (z : Phase) (y r : ℝ), 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {z' | ‖z.1-z'.1‖ ≤ y ∧ ‖(φ s t z).1-(φ s t z').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y^3) (r^3)) (y^3*r^3/(s-t)^3)))
    {u b u' ε ρ : ℝ} (hu : u ∈ paddedWindow T pad) (hbu' : b+u' ∈ paddedWindow T pad)
    (hg : 0 < b+u'-u) (hgu : b+u'-u ≤ u₀)
    (hε : 0 < ε) (hρ : 0 < ρ) (w : Phase) :
    ∫ w', (if ‖(φ (b+u') u w).1-(φ (b+u') u w').1‖ ≤ ρ then
        (ε+‖w.1-w'.1‖)^(-2:ℝ) else 0) ∂(markLaw f u) ≤
      12*B*ρ^3/(ρ+(b+u'-u))^2 := by
  have hprob : IsProbabilityMeasure (markLaw f u) := (markLaw_facts hf u hu).1
  have hΦc : Continuous (φ (b+u') u) := flow_phase_continuous hφ.1 hbu' hu
  let E : Set Phase := {w' | ‖(φ (b+u') u w).1-(φ (b+u') u w').1‖ ≤ ρ}
  let X : Phase → ℝ := fun w' => ‖w.1-w'.1‖
  have hXm : Measurable X := (measurable_const.sub measurable_fst).norm
  have hX0 : ∀ w', 0 ≤ X w' := fun w' => norm_nonneg _
  have hEm : MeasurableSet E := by
    have hcont : Continuous (fun w' : Phase => ‖(φ (b+u') u w).1-(φ (b+u') u w').1‖) :=
      (continuous_const.sub (continuous_fst.comp hΦc)).norm
    exact measurableSet_le hcont.measurable measurable_const
  have hfun : (fun w' => if ‖(φ (b+u') u w).1-(φ (b+u') u w').1‖ ≤ ρ then
      (ε+X w')^(-2:ℝ) else 0) = E.indicator (fun w' => (ε + X w')^(-2:ℝ)) := by
    funext w'
    by_cases h : ‖(φ (b+u') u w).1-(φ (b+u') u w').1‖ ≤ ρ
    · simp [E, h, X]
    · simp [E, h, X]
  rw [hfun]
  have hmeas : AEStronglyMeasurable (E.indicator fun w' => (ε + X w')^(-2:ℝ)) (markLaw f u) := by
    apply Measurable.aestronglyMeasurable
    exact Measurable.indicator ((measurable_const.add hXm).pow_const _) hEm
  have hnn : 0 ≤ᵐ[markLaw f u] (E.indicator fun w' => (ε + X w')^(-2:ℝ)) :=
    ae_of_all _ (Set.indicator_nonneg (fun w' _ =>
      Real.rpow_nonneg (by linarith [hX0 w']) _))
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, layer_cake_mass (markLaw f u) X hXm hX0 E hEm hε]
  have hL : ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (2*(ε+y)^(-3:ℝ)) * markLaw f u (E ∩ {a | X a < y}) ≤
      ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (2*B*min (min 1 ((ρ^3/(b+u'-u)^3))) (ρ^3*y^(-3:ℝ))) := by
    apply setLIntegral_mono' measurableSet_Ioi
    intro y hy
    have hy0 : 0 < y := hy
    have hmass : markLaw f u (E ∩ {a | X a < y}) ≤
        ENNReal.ofReal (B * min (min (y^3) (ρ^3)) (y^3*ρ^3/(b+u'-u)^3)) := by
      refine le_trans (measure_mono ?_) (hTM u hu (b+u') hbu' hg hgu w y ρ hy0 hρ)
      rintro w' ⟨hw'E, hw'X⟩
      exact ⟨le_of_lt hw'X, hw'E⟩
    calc ENNReal.ofReal (2*(ε+y)^(-3:ℝ)) * markLaw f u (E ∩ {a | X a < y})
        ≤ ENNReal.ofReal (2*(ε+y)^(-3:ℝ)) *
            ENNReal.ofReal (B * min (min (y^3) (ρ^3)) (y^3*ρ^3/(b+u'-u)^3)) :=
          by gcongr
      _ = ENNReal.ofReal (2*(ε+y)^(-3:ℝ) * (B * min (min (y^3) (ρ^3)) (y^3*ρ^3/(b+u'-u)^3))) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (layer_integrand_le hB.le hε hρ hg hy0)
  have hG : 0 < max ρ (b+u'-u) := lt_of_lt_of_le hρ (le_max_left _ _)
  have hm0 : 0 ≤ min 1 (ρ^3/(b+u'-u)^3) := le_min zero_le_one (by positivity)
  have hfin := le_trans hL (layer_integral_le (B := B) (m := min 1 (ρ^3/(b+u'-u)^3))
    (R := ρ^3) (G := max ρ (b+u'-u)) hB.le hm0 (by positivity) hG)
  have hK0 : 0 ≤ 12*B*ρ^3/(ρ+(b+u'-u))^2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB.le) (by positivity)) (by positivity)
  apply ENNReal.toReal_le_of_le_ofReal hK0
  exact le_trans hfin (ENNReal.ofReal_le_ofReal (split_constant_le hB.le hρ hg))


/-- Inner (fixed first mark) form of the past-future bound, used in `past_future_pair_mass`. -/
lemma past_future_inner {T pad Cdata cdata B u₀ : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hB : 0 < B) (hf : RepulsiveData T pad Cdata cdata f)
    (hφ : TransportsReference T pad f φ)
    (hTM : ∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
      0 < s-t → s-t ≤ u₀ → ∀ (z : Phase) (y r : ℝ), 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {z' | ‖z.1-z'.1‖ ≤ y ∧ ‖(φ s t z).1-(φ s t z').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y^3) (r^3)) (y^3*r^3/(s-t)^3)))
    {b u u' ε ρ : ℝ} (hb : b ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad)
    (hbu' : b+u' ∈ paddedWindow T pad) (hg : 0 < b+u'-u) (hgu : b+u'-u ≤ u₀)
    (hε : 0 < ε) (hρ : 0 < ρ) (z : Phase) :
    ∫ z', (if ‖(φ (b+u') b z).1-(φ (b+u') b z').1‖ ≤ ρ then
      (ε+‖(φ u b z).1-(φ u b z').1‖)^(-2:ℝ) else 0) ∂markLaw f b ≤
      12*B*ρ^3/(ρ+(b+u'-u))^2 := by
  have hbu'W := hbu'
  have huW := hu
  have hbW := hb
  have hrew : ∀ z' : Phase, φ (b+u') b z' = φ (b+u') u (φ u b z') := fun z' =>
    (hφ.1.comp (b+u') hbu' u hu b hb z').symm
  simp only [hrew]
  have hψ : Measurable (φ u b) := (flow_phase_continuous hφ.1 hu hb).measurable
  have hGm : Measurable (fun y : Phase => if ‖(φ (b+u') u (φ u b z)).1-(φ (b+u') u y).1‖ ≤ ρ then
      (ε+‖(φ u b z).1-y.1‖)^(-2:ℝ) else 0) := by
    have hcont : Continuous (fun y : Phase => ‖(φ (b+u') u (φ u b z)).1-(φ (b+u') u y).1‖) :=
      (continuous_const.sub (continuous_fst.comp (flow_phase_continuous hφ.1 hbu' hu))).norm
    apply Measurable.ite (measurableSet_le hcont.measurable measurable_const)
    · exact ((measurable_const.add (measurable_const.sub measurable_fst).norm).pow_const _)
    · exact measurable_const
  calc ∫ z', (if ‖(φ (b+u') u (φ u b z)).1-(φ (b+u') u (φ u b z')).1‖ ≤ ρ then
          (ε+‖(φ u b z).1-(φ u b z').1‖)^(-2:ℝ) else 0) ∂markLaw f b
      = ∫ y, (if ‖(φ (b+u') u (φ u b z)).1-(φ (b+u') u y).1‖ ≤ ρ then
          (ε+‖(φ u b z).1-y.1‖)^(-2:ℝ) else 0) ∂((markLaw f b).map (φ u b)) := by
        rw [integral_map hψ.aemeasurable hGm.aestronglyMeasurable]
    _ = ∫ y, (if ‖(φ (b+u') u (φ u b z)).1-(φ (b+u') u y).1‖ ≤ ρ then
          (ε+‖(φ u b z).1-y.1‖)^(-2:ℝ) else 0) ∂(markLaw f u) := by
        rw [hφ.2 b hb u hu]
    _ ≤ 12*B*ρ^3/(ρ+(b+u'-u))^2 :=
        past_future_core hf hφ hB hTM hu hbu' hg hgu hε hρ (φ u b z)

/-- (RS3) Two-time mass of the singular weight: for the past time `u ∈ [a,b]` and the future lag `u'`,
`∫∫ 1[|rel_{b+u'}| ≤ ρ] (ε + |rel_u|)^{-2} dμ_b dμ_b ≤ C ρ³/(ρ + u' + (b-u))²`. -/
theorem past_future_pair_mass (T pad Cdata cdata : ℝ) :
    ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ u₀/2 →
    ∀ u ∈ Icc a b, ∀ u' : ℝ, 0 < u' → u' ≤ u₀/2 → b+u' ∈ paddedWindow T pad →
    ∀ ε ρ : ℝ, 0 < ε → 0 < ρ →
      ∫ z, ∫ z', (if ‖(φ (b+u') b z).1-(φ (b+u') b z').1‖ ≤ ρ then
          (ε+‖(φ u b z).1-(φ u b z').1‖)^(-2:ℝ) else 0) ∂markLaw f b ∂markLaw f b ≤
        C*ρ^3/(ρ+u'+(b-u))^2 := by
  obtain ⟨B, u₀, hB, hu₀, hTM0⟩ := two_time_mass T pad Cdata cdata
  refine ⟨12*B, u₀, by linarith, hu₀, ?_⟩
  intro f hf φ hφ a b ha hb hba u hu u' hu' hu'2 hbu' ε ρ hε hρ
  have hTM := hTM0 f hf φ hφ.1 (fun t ht s hs => hφ.2 t ht s hs)
  have hpad := hf.pad_pos
  have hT := hf.T_pos
  have hWt : ∀ t ∈ Icc 0 T, t ∈ paddedWindow T pad := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbW : b ∈ paddedWindow T pad := hWt b ⟨le_trans ha.1 hb.1, hb.2⟩
  have huW : u ∈ paddedWindow T pad := hWt u ⟨le_trans ha.1 hu.1, le_trans hu.2 hb.2⟩
  have hbu'W : b+u' ∈ paddedWindow T pad := hbu'
  have hg : 0 < b+u'-u := by linarith [hu.2]
  have hgu : b+u'-u ≤ u₀ := by linarith [hu.1, ha.1]
  have hμb : IsProbabilityMeasure (markLaw f b) := (markLaw_facts hf b hbW).1
  have hinner : ∀ z : Phase, ∫ z', (if ‖(φ (b+u') b z).1-(φ (b+u') b z').1‖ ≤ ρ then
      (ε+‖(φ u b z).1-(φ u b z').1‖)^(-2:ℝ) else 0) ∂markLaw f b ≤
      12*B*ρ^3/(ρ+(b+u'-u))^2 :=
    fun z => past_future_inner hB hf hφ hTM hbW huW hbu'W hg hgu hε hρ z
  calc ∫ z, ∫ z', (if ‖(φ (b+u') b z).1-(φ (b+u') b z').1‖ ≤ ρ then
          (ε+‖(φ u b z).1-(φ u b z').1‖)^(-2:ℝ) else 0) ∂markLaw f b ∂markLaw f b
      ≤ ∫ z, (12*B*ρ^3/(ρ+(b+u'-u))^2) ∂markLaw f b :=
        integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg fun z' => by
          by_cases h : ‖(φ (b+u') b z).1-(φ (b+u') b z').1‖ ≤ ρ
          · rw [if_pos h]
            exact Real.rpow_nonneg (by linarith [norm_nonneg ((φ u b z).1-(φ u b z').1)]) _
          · rw [if_neg h]; exact le_rfl)
          (integrable_const _) (ae_of_all _ hinner)
    _ = 12*B*ρ^3/(ρ+u'+(b-u))^2 := by
        rw [integral_const, probReal_univ, one_smul]
        congr 1
        ring

end RepulsiveChaos
