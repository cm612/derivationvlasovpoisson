module
public import RepulsiveChaos.Restart.Repeated.Visits
public import RepulsiveChaos.Restart.Repeated.PairMass

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Deterministic majorant of the lagged singular bound, continuous on all of `ℝ²` (the max keeps
the base away from zero; on the relevant domain the max is inactive). -/
noncomputable def Ft (B ρ b : ℝ) (p : ℝ × ℝ) : ℝ :=
  12*B*ρ^3 / (max (ρ + p.1 + (b - p.2)) (ρ/2))^2

lemma Ft_continuous (B ρ b : ℝ) (hρ : 0 < ρ) : Continuous (Ft B ρ b) := by
  unfold Ft
  refine Continuous.div continuous_const ?_ ?_
  · exact ((continuous_const.add continuous_fst).add (continuous_const.sub continuous_snd)
      |>.max continuous_const).pow 2
  · intro p
    have h1 : ρ/2 ≤ max (ρ + p.1 + (b - p.2)) (ρ/2) := le_max_right _ _
    have h2 : 0 < max (ρ + p.1 + (b - p.2)) (ρ/2) := lt_of_lt_of_le (by linarith) h1
    exact pow_ne_zero 2 h2.ne'

lemma Ft_eq_of_mem {B ρ b u' u : ℝ} (hρ : 0 < ρ) (hu' : 0 ≤ u') (hu : u ≤ b) :
    Ft B ρ b (u', u) = 12*B*ρ^3 / (ρ + (b + u' - u))^2 := by
  unfold Ft
  simp only
  rw [max_eq_left (by linarith [hu, hu'] : ρ/2 ≤ ρ + u' + (b - u))]
  congr 2
  ring

/-- The `J·K` mean bound: the lagged visit indicator times the singular kernel, averaged over the
second mark, is dominated by the double integral of the deterministic majorant `Ft`. -/
lemma JK_mean_le {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : RepulsiveData T pad Cd cd f) (hφ : TransportsReference T pad f φ)
    {B u₀ ε ball r ls L M a b : ℝ} (hB : 0 < B) (hε : 0 < ε) (hball : 0 < ball) (hr : 0 < r)
    (hTM : ∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
      0 < s-t → s-t ≤ u₀ → ∀ (z : Phase) (y r' : ℝ), 0 < y → 0 < r' →
      CoulombCutoff.initialMeasure (f t)
        {z' | ‖z.1-z'.1‖ ≤ y ∧ ‖(φ s t z).1-(φ s t z').1‖ ≤ r'} ≤
        ENNReal.ofReal (B * min (min (y^3) (r'^3)) (y^3*r'^3/(s-t)^3)))
    (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) (hbM : b + M ∈ paddedWindow T pad)
    (hab : a ≤ b) (hls : 0 ≤ ls) (hsl : ls ≤ L) (hL : L ≤ M) (hLu : L + (b - a) ≤ u₀) (z : Phase) :
    ∫ z', (∫ u' in Ioc ls L, jInd φ b M ball r z z' u') *
        (∫ u in Icc a b, kerK φ ε a b b z z' u) ∂(markLaw f b) ≤
      ∫ u' in Ioc ls L, ∫ u in Icc a b, Ft B (ball*r) b (u', u) := by
  haveI : IsProbabilityMeasure (markLaw f b) := (markLaw_facts hf b hb).1
  have hρ : 0 < ball * r := mul_pos hball hr
  have hbM' : b ≤ b + M := by linarith
  have hM0 : 0 ≤ M := by linarith
  -- measurability and bounds
  have hK : Measurable (fun z' : Phase => ∫ u in Icc a b, kerK φ ε a b b z z' u) :=
    meas_slice_integral (Icc a b) (fun p => kerK φ ε a b b z p.2 p.1)
      (kerK_meas (ε := ε) hφ.1 ha hb hb hab z)
  have hKb : ∀ z' : Phase, 0 ≤ ∫ u in Icc a b, kerK φ ε a b b z z' u ∧
      ∫ u in Icc a b, kerK φ ε a b b z z' u ≤ (b-a) * ε^(-2:ℝ) := by
    intro z'
    refine ⟨setIntegral_nonneg measurableSet_Icc (fun u _ => kerK_nonneg hε z z' u), ?_⟩
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun u => kerK φ ε a b b z z' u)
      (s := Icc a b) (C := ε^(-2:ℝ)) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      (fun u _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (kerK_nonneg hε z z' u)]
        exact kerK_le hε z z' u)
    rw [Real.volume_real_Icc_of_le hab] at this
    exact le_trans (le_abs_self _) (by simpa [mul_comm] using this)
  have hKbound : ∀ z' : Phase, |∫ u in Icc a b, kerK φ ε a b b z z' u| ≤ (b-a) * ε^(-2:ℝ) :=
    fun z' => by rw [abs_of_nonneg (hKb z').1]; exact (hKb z').2
  set G : ℝ × Phase → ℝ := fun p => jInd φ b M ball r z p.2 p.1 *
    (∫ u in Icc a b, kerK φ ε a b b z p.2 u) with hGdef
  have hGm : Measurable G :=
    (jInd_meas (ball := ball) (r := r) hφ.1 hb hbM hbM' z).mul (hK.comp measurable_snd)
  have hGb : ∀ p, |G p| ≤ (b-a) * ε^(-2:ℝ) := fun p => by
    simp only [hGdef]
    rw [abs_mul]
    calc |jInd φ b M ball r z p.2 p.1| * |∫ u in Icc a b, kerK φ ε a b b z p.2 u|
        ≤ 1 * |∫ u in Icc a b, kerK φ ε a b b z p.2 u| :=
          mul_le_mul_of_nonneg_right (jInd_le_one _ _ _) (abs_nonneg _)
      _ ≤ 1 * ((b-a) * ε^(-2:ℝ)) := mul_le_mul_of_nonneg_left (hKbound p.2) zero_le_one
      _ = (b-a) * ε^(-2:ℝ) := one_mul _
  have hstep1 : ∀ z' : Phase, (∫ u' in Ioc ls L, jInd φ b M ball r z z' u') *
      (∫ u in Icc a b, kerK φ ε a b b z z' u) = ∫ u' in Ioc ls L, G (u', z') := fun z' => by
    simp only [hGdef]
    exact (integral_mul_const _ _).symm
  have hstep2 : ∫ z', (∫ u' in Ioc ls L, G (u', z')) ∂(markLaw f b) =
      ∫ u' in Ioc ls L, ∫ z', G (u', z') ∂(markLaw f b) :=
    integral_swap_set (Ioc ls L) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      (markLaw f b) G hGm _ hGb
  have hstep3 : ∀ u' ∈ Ioc ls L, ∫ z', G (u', z') ∂(markLaw f b) ≤
      ∫ u in Icc a b, Ft B (ball*r) b (u', u) := by
    intro u' hu'
    have hu0 : u' ∈ Icc 0 M := ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    have hu'pos : 0 < u' := by linarith [hu'.1]
    have hJz : Measurable (fun z' : Phase => jInd φ b M ball r z z' u') := by
      have hc1 : b ≤ max b (min (b+M) (b+u')) := le_max_left _ _
      have hc2 : max b (min (b+M) (b+u')) ≤ b+M := max_le hbM' (min_le_left _ _)
      have hc : max b (min (b+M) (b+u')) ∈ paddedWindow T pad :=
        ⟨lt_of_lt_of_le hb.1 hc1, lt_of_le_of_lt hc2 hbM.2⟩
      have hcont : Continuous (fun z' : Phase => (φ (max b (min (b+M) (b+u'))) b z').1) :=
        continuous_fst.comp (flow_slice_continuous hφ.1 hc hb)
      have hK0 : Continuous (fun z' : Phase => ‖(φ (max b (min (b+M) (b+u'))) b z).1 -
          (φ (max b (min (b+M) (b+u'))) b z').1‖) := (continuous_const.sub hcont).norm
      unfold jInd
      exact Measurable.ite (measurableSet_le hK0.measurable measurable_const)
        measurable_const measurable_const
    have hKm : Measurable (fun p : ℝ × Phase => kerK φ ε a b b z p.2 p.1) :=
      kerK_meas (ε := ε) hφ.1 ha hb hb hab z
    have hJm : Measurable (fun p : ℝ × Phase => jInd φ b M ball r z p.2 u') :=
      hJz.comp measurable_snd
    have hG2m : Measurable (fun p : ℝ × Phase => jInd φ b M ball r z p.2 u' * kerK φ ε a b b z p.2 p.1) :=
      Measurable.mul hJm hKm
    have hG2b : ∀ p : ℝ × Phase, |jInd φ b M ball r z p.2 u' * kerK φ ε a b b z p.2 p.1| ≤ 1 * ε^(-2:ℝ) := by
      intro p
      rw [abs_mul]
      exact mul_le_mul (jInd_le_one _ _ _) (by
        rw [abs_of_nonneg (kerK_nonneg hε _ _ _)]; exact kerK_le hε _ _ _)
        (abs_nonneg _) zero_le_one
    have hexp : ∀ z' : Phase, G (u', z') = ∫ u in Icc a b,
        jInd φ b M ball r z z' u' * kerK φ ε a b b z z' u := fun z' => by
      simp only [hGdef]
      exact (integral_const_mul _ _).symm
    have hconv : ∀ u ∈ Icc a b, ∀ z' : Phase, jInd φ b M ball r z z' u' * kerK φ ε a b b z z' u =
        if ‖(φ (b+u') b z).1-(φ (b+u') b z').1‖ ≤ ball*r then
          (ε+‖(φ u b z).1-(φ u b z').1‖)^(-2:ℝ) else 0 := by
      intro u hu z'
      rw [jInd_eq_of_mem hu0, kerK_eq_of_mem hu]
      split_ifs <;> simp
    have hstep4 : ∀ u ∈ Icc a b, ∫ z', jInd φ b M ball r z z' u' * kerK φ ε a b b z z' u
        ∂(markLaw f b) ≤ Ft B (ball*r) b (u', u) := by
      intro u hu
      have hu_w : u ∈ paddedWindow T pad :=
        ⟨lt_of_lt_of_le ha.1 hu.1, lt_of_le_of_lt hu.2 hb.2⟩
      have hbu'_w : b + u' ∈ paddedWindow T pad :=
        ⟨lt_of_lt_of_le hb.1 (by linarith [hu0.1]), lt_of_le_of_lt (by linarith [hu0.2]) hbM.2⟩
      have hg : 0 < b + u' - u := by linarith [hu.2]
      have hgu : b + u' - u ≤ u₀ := by linarith [hu.1, hu'.2, hLu]
      rw [Ft_eq_of_mem hρ hu'pos.le hu.2]
      calc ∫ z', jInd φ b M ball r z z' u' * kerK φ ε a b b z z' u ∂(markLaw f b)
          = ∫ z', (if ‖(φ (b+u') b z).1-(φ (b+u') b z').1‖ ≤ ball*r then
              (ε+‖(φ u b z).1-(φ u b z').1‖)^(-2:ℝ) else 0) ∂(markLaw f b) :=
            integral_congr_ae (ae_of_all _ fun z' => hconv u hu z')
        _ ≤ 12*B*(ball*r)^3/(ball*r+(b+u'-u))^2 :=
            past_future_inner hB hf hφ hTM hb hu_w hbu'_w hg hgu hε hρ z
    calc ∫ z', G (u', z') ∂(markLaw f b)
        = ∫ z', (∫ u in Icc a b, jInd φ b M ball r z z' u' * kerK φ ε a b b z z' u) ∂(markLaw f b) :=
          integral_congr_ae (ae_of_all _ hexp)
      _ = ∫ u in Icc a b, (∫ z', jInd φ b M ball r z z' u' * kerK φ ε a b b z z' u ∂(markLaw f b)) :=
          integral_swap_set (Icc a b) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
            (markLaw f b) (fun p : ℝ × Phase => jInd φ b M ball r z p.2 u' * kerK φ ε a b b z p.2 p.1)
            hG2m _ hG2b
      _ ≤ ∫ u in Icc a b, Ft B (ball*r) b (u', u) :=
          integral_mono_of_nonneg
            (ae_of_all _ fun u => integral_nonneg fun z' =>
              mul_nonneg (jInd_nonneg _ _ _) (kerK_nonneg hε _ _ _))
            (((Ft_continuous B (ball*r) b hρ).comp (continuous_const.prodMk continuous_id)).integrableOn_Icc)
            ((ae_restrict_mem measurableSet_Icc).mono fun u hu => hstep4 u hu)
  have hcont : Continuous (fun u' : ℝ => ∫ u in Icc a b, Ft B (ball*r) b (u', u)) :=
    continuous_parametric_integral_of_continuous (f := fun x y => Ft B (ball*r) b (x, y))
      (Ft_continuous B (ball*r) b hρ) isCompact_Icc
  rw [integral_congr_ae (ae_of_all _ hstep1), hstep2]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun u' => integral_nonneg fun z' => ?_)
    (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_mem measurableSet_Ioc).mono fun u' hu' => hstep3 u' hu')
  simp only [hGdef]
  exact mul_nonneg (jInd_nonneg _ _ _) (hKb z').1

/-- Calculus step: the double integral of the majorant is at most `12 B ρ³ log(1 + (b-a)/(ρ+ls))`. -/
lemma Ft_double_le {B ρ a b ls L : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ) (hls : 0 ≤ ls) (hsl : ls ≤ L)
    (hab : a ≤ b) :
    ∫ u' in Ioc ls L, ∫ u in Icc a b, Ft B ρ b (u', u) ≤
      12*B*ρ^3 * Real.log (1 + (b-a)/(ρ+ls)) := by
  have hcomm : ∫ u' in Ioc ls L, ∫ u in Icc a b, Ft B ρ b (u', u) =
      ∫ u' in Icc ls L, ∫ u in Icc a b, Ft B ρ b (u', u) := integral_Icc_eq_integral_Ioc.symm
  rw [hcomm, swap_det_Icc (fun x y => Ft B ρ b (x, y)) (Ft_continuous B ρ b hρ) ls L a b]
  set H : ℝ → ℝ := fun v => ∫ u' in Icc ls L, 12*B*ρ^3 * (ρ+u'+v)^(-2:ℝ) with hH
  have hpt : ∀ u ∈ Icc a b, ∫ x in Icc ls L, Ft B ρ b (x, u) = H (b-u) := by
    intro u hu
    simp only [hH]
    refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
    have hx0 : 0 ≤ x := le_trans hls hx.1
    have hu_le : u ≤ b := hu.2
    have hpos : 0 < ρ + x + (b - u) := by linarith
    have hdiv : ρ/2 ≤ ρ + x + (b - u) := by linarith
    unfold Ft
    simp only
    rw [max_eq_left hdiv, show ρ + x + (b - u) = ρ + x + (b - u) from rfl]
    rw [show (ρ + x + (b - u))^(-2:ℝ) = 1 / (ρ + x + (b - u))^2 by
      rw [show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast, one_div]]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Icc hpt]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left H b, sub_self]
  have hHeq : ∀ v, H v = 12*B*ρ^3 * ∫ u' in ls..L, (ρ+u'+v)^(-2:ℝ) := by
    intro v
    simp only [hH]
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsl]
  simp only [hHeq]
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (double_time_integral hρ hls hsl (by linarith)) (by positivity)

end RepulsiveChaos
