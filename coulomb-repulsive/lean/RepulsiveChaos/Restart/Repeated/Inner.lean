module
public import RepulsiveChaos.Restart.Repeated.JK

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- The past-kernel mean `z' ↦ ∫_{[a,b]} (ε+|rel_u|)^{-2}` is measurable and bounded. -/
lemma K_meas_bdd {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {ε a b t : ℝ} (hε : 0 < ε) (ha : a ∈ paddedWindow T pad)
    (hb : b ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad) (hab : a ≤ b) (z : Phase) :
    Measurable (fun z' : Phase => ∫ u in Icc a b, kerK φ ε a b t z z' u) ∧
    ∀ z', |∫ u in Icc a b, kerK φ ε a b t z z' u| ≤ (b-a) * ε^(-2:ℝ) := by
  refine ⟨meas_slice_integral (Icc a b) (fun p => kerK φ ε a b t z p.2 p.1)
    (kerK_meas (ε := ε) hφ ha hb ht hab z), fun z' => ?_⟩
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun u => kerK φ ε a b t z z' u)
    (s := Icc a b) (C := ε^(-2:ℝ)) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    (fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (kerK_nonneg hε z z' u)]
      exact kerK_le hε z z' u)
  rw [Real.volume_real_Icc_of_le hab] at this
  calc |∫ u in Icc a b, kerK φ ε a b t z z' u| = ‖∫ u in Icc a b, kerK φ ε a b t z z' u‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ε^(-2:ℝ) * (b-a) := this
    _ = (b-a) * ε^(-2:ℝ) := mul_comm _ _

/-- The lagged visit indicator mean `z' ↦ ∫_{[ls,L]} 1[…]` is measurable and bounded by the length. -/
lemma J_meas_bdd {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {b M ball r ls L : ℝ} (hb : b ∈ paddedWindow T pad)
    (hbM : b + M ∈ paddedWindow T pad) (hbM' : b ≤ b + M) (z : Phase) (hsl : ls ≤ L) :
    Measurable (fun z' : Phase => ∫ u' in Icc ls L, jInd φ b M ball r z z' u') ∧
    ∀ z', |∫ u' in Icc ls L, jInd φ b M ball r z z' u'| ≤ (L-ls) := by
  refine ⟨meas_slice_integral (Icc ls L) (fun p => jInd φ b M ball r z p.2 p.1)
    (jInd_meas (ball := ball) (r := r) hφ hb hbM hbM' z), fun z' => ?_⟩
  have := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun u' => jInd φ b M ball r z z' u') (s := Icc ls L) (C := 1)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    (fun u _ => by rw [Real.norm_eq_abs]; exact jInd_le_one z z' u)
  rw [Real.volume_real_Icc_of_le hsl] at this
  calc |∫ u' in Icc ls L, jInd φ b M ball r z z' u'| = ‖∫ u' in Icc ls L, jInd φ b M ball r z z' u'‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ 1 * (L-ls) := this
    _ = (L-ls) := one_mul _

/-- Bounded measurable functions of the second mark are integrable under a probability measure. -/
lemma integrable_bdd_meas {μ : Measure Phase} [IsFiniteMeasure μ] {g : Phase → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ z, |g z| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]; exact hC z)

/-- Pointwise-in-`z` inner bound of the weighted shell integrand, after RS1 and the visit bound. -/
lemma inner_bound {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    {B u₀ C1 c Q ε ball r ls L M a b : ℝ}
    (hf : RepulsiveData T pad Cd cd f) (hφ : TransportsReference T pad f φ) (hB : 0 < B)
    (hTM : ∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
      0 < s-t → s-t ≤ u₀ → ∀ (z : Phase) (y r' : ℝ), 0 < y → 0 < r' →
      CoulombCutoff.initialMeasure (f t)
        {z' | ‖z.1-z'.1‖ ≤ y ∧ ‖(φ s t z).1-(φ s t z').1‖ ≤ r'} ≤
        ENNReal.ofReal (B * min (min (y^3) (r'^3)) (y^3*r'^3/(s-t)^3)))
    (hball : 0 < ball) (hr : 0 < r) (hε : 0 < ε) (hc : 0 ≤ c) (hQ : 0 ≤ Q) (hC1 : 0 ≤ C1)
    (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) (hbM : b + M ∈ paddedWindow T pad)
    (hab : a ≤ b) (hls : 0 ≤ ls) (hsl : ls ≤ L) (hL : L ≤ M) (hLu : L + (b-a) ≤ u₀)
    {E : Type} [NormedAddCommGroup E] (A : Phase → Phase → E) (Iv : Phase → Phase → ℝ)
    (hA : ∀ z z', ‖A z z'‖ ≤ C1 * (c*(b-a) + c * ∫ u in Icc a b, kerK φ ε a b b z z' u))
    (hI0 : ∀ z z', 0 ≤ Iv z z')
    (hI : ∀ z z', Iv z z' ≤ L*r^2 + 2*r⁻¹ * ∫ u' in Icc ls L, jInd φ b M ball r z z' u')
    (z : Phase) :
    ∫ z', Q * Iv z z' * ‖A z z'‖ ∂(markLaw f b) ≤
      Q*C1*c*(L*r^2*(b-a)*(2*visitK Cd cd 1 + 2) +
        2*r⁻¹*((b-a)*(L*(visitK Cd cd ball*r^3)) +
          12*B*(ball*r)^3*Real.log (1 + (b-a)/(ball*r+ls)))) := by
  haveI : IsProbabilityMeasure (markLaw f b) := (markLaw_facts hf b hb).1
  have hbM' : b ≤ b + M := by linarith
  have hKm := K_meas_bdd (ε := ε) hφ.1 hε ha hb hb hab z
  have hJm := J_meas_bdd (ball := ball) (r := r) hφ.1 hb hbM hbM' z hsl
  set K : Phase → ℝ := fun z' => ∫ u in Icc a b, kerK φ ε a b b z z' u with hKdef
  set J : Phase → ℝ := fun z' => ∫ u' in Icc ls L, jInd φ b M ball r z z' u' with hJdef
  set Kb := (b-a) * ε^(-2:ℝ) with hKb
  have hKi : Integrable K (markLaw f b) := integrable_bdd_meas hKm.1 (fun z' => hKm.2 z')
  have hJi : Integrable J (markLaw f b) := integrable_bdd_meas hJm.1 (fun z' => hJm.2 z')
  have hJKm : Measurable (fun z' => J z' * K z') := hJm.1.mul hKm.1
  have hJKi : Integrable (fun z' => J z' * K z') (markLaw f b) :=
    integrable_bdd_meas hJKm (C := (L-ls) * Kb) (fun z' => by
      rw [abs_mul]
      exact mul_le_mul (hJm.2 z') (hKm.2 z') (abs_nonneg _) (by linarith))
  -- the pointwise majorant
  set A0 := Q*C1*c*(L*r^2*(b-a)) with hA0
  set A1 := Q*C1*c*(L*r^2) with hA1
  set A2 := Q*C1*c*(2*r⁻¹*(b-a)) with hA2
  set A3 := Q*C1*c*(2*r⁻¹) with hA3
  have hpt : ∀ z', Q * Iv z z' * ‖A z z'‖ ≤
      A0 + A1 * K z' + A2 * J z' + A3 * (J z' * K z') := by
    intro z'
    have hup : Iv z z' ≤ L*r^2 + 2*r⁻¹ * J z' := hI z z'
    have hnonneg : 0 ≤ L*r^2 + 2*r⁻¹ * J z' := le_trans (hI0 z z') hup
    have hA' := hA z z'
    calc Q * Iv z z' * ‖A z z'‖ ≤ Q * (L*r^2 + 2*r⁻¹ * J z') * (C1 * (c*(b-a) + c * K z')) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hup hQ) hA' (norm_nonneg _)
            (mul_nonneg hQ hnonneg)
      _ = A0 + A1 * K z' + A2 * J z' + A3 * (J z' * K z') := by
          simp only [hA0, hA1, hA2, hA3]; ring
  have hGint : Integrable (fun z' => A0 + A1 * K z' + A2 * J z' + A3 * (J z' * K z'))
      (markLaw f b) :=
    (((integrable_const A0).add (hKi.const_mul A1)).add (hJi.const_mul A2)).add
      (hJKi.const_mul A3)
  have hF0 : ∀ z', 0 ≤ Q * Iv z z' * ‖A z z'‖ := fun z' =>
    mul_nonneg (mul_nonneg hQ (hI0 z z')) (norm_nonneg _)
  have hLnn : 0 ≤ L := by linarith
  have hD0 : 0 ≤ b - a := by linarith
  have hri : 0 ≤ r⁻¹ := (inv_pos.2 hr).le
  have hA1nn : 0 ≤ A1 := by
    rw [hA1]; exact mul_nonneg (mul_nonneg (mul_nonneg hQ hC1) hc) (mul_nonneg hLnn (sq_nonneg r))
  have hA2nn : 0 ≤ A2 := by
    rw [hA2]; exact mul_nonneg (mul_nonneg (mul_nonneg hQ hC1) hc) (mul_nonneg (by positivity) hD0)
  have hA3nn : 0 ≤ A3 := by
    rw [hA3]; exact mul_nonneg (mul_nonneg (mul_nonneg hQ hC1) hc) (by positivity)
  have i1 : Integrable (fun z' => A1 * K z') (markLaw f b) := hKi.const_mul A1
  have i2 : Integrable (fun z' => A2 * J z') (markLaw f b) := hJi.const_mul A2
  have i3 : Integrable (fun z' => A3 * (J z' * K z')) (markLaw f b) := hJKi.const_mul A3
  have i0 : Integrable (fun _ : Phase => A0) (markLaw f b) := integrable_const A0
  have e1 : ∫ z', (A0 + A1 * K z') ∂(markLaw f b) = ∫ z', A0 ∂(markLaw f b) +
      ∫ z', A1 * K z' ∂(markLaw f b) := integral_add i0 i1
  have e2 : ∫ z', (A0 + A1 * K z' + A2 * J z') ∂(markLaw f b) =
      ∫ z', (A0 + A1 * K z') ∂(markLaw f b) + ∫ z', A2 * J z' ∂(markLaw f b) :=
    integral_add (i0.add i1) i2
  have e3 : ∫ z', (A0 + A1 * K z' + A2 * J z' + A3 * (J z' * K z')) ∂(markLaw f b) =
      ∫ z', (A0 + A1 * K z' + A2 * J z') ∂(markLaw f b) + ∫ z', A3 * (J z' * K z') ∂(markLaw f b) :=
    integral_add ((i0.add i1).add i2) i3
  have hint : ∫ z', (A0 + A1 * K z' + A2 * J z' + A3 * (J z' * K z')) ∂(markLaw f b) =
      A0 + A1 * ∫ z', K z' ∂(markLaw f b) + A2 * ∫ z', J z' ∂(markLaw f b) +
        A3 * ∫ z', J z' * K z' ∂(markLaw f b) := by
    rw [e3, e2, e1, integral_const, integral_const_mul, integral_const_mul, integral_const_mul]
    simp
  have hKbd : ∫ z', K z' ∂(markLaw f b) ≤ (b-a) * (2 * visitK Cd cd 1 + 1) :=
    K_slice_mean_le hf hφ hε ha hb hab z
  have hJbd : ∫ z', J z' ∂(markLaw f b) ≤ (L-ls) * (visitK Cd cd ball * r^3) :=
    J_slice_mean_le hf hφ hball hr hb hbM hls hL hsl z
  have hJKbd : ∫ z', J z' * K z' ∂(markLaw f b) ≤
      12*B*(ball*r)^3*Real.log (1 + (b-a)/(ball*r+ls)) := by
    have hcongr : ∫ z', J z' * K z' ∂(markLaw f b) =
        ∫ z', (∫ u' in Ioc ls L, jInd φ b M ball r z z' u') *
          (∫ u in Icc a b, kerK φ ε a b b z z' u) ∂(markLaw f b) :=
      integral_congr_ae (ae_of_all _ fun z' => by
        simp only [hJdef, hKdef, integral_Icc_eq_integral_Ioc])
    rw [hcongr]
    exact (JK_mean_le hf hφ hB hε hball hr hTM ha hb hbM hab hls hsl hL hLu z).trans
      (Ft_double_le hB.le (mul_pos hball hr) hls hsl hab)
  calc ∫ z', Q * Iv z z' * ‖A z z'‖ ∂(markLaw f b)
      ≤ ∫ z', (A0 + A1 * K z' + A2 * J z' + A3 * (J z' * K z')) ∂(markLaw f b) :=
        integral_mono_of_nonneg (ae_of_all _ hF0) hGint (ae_of_all _ hpt)
    _ = A0 + A1 * ∫ z', K z' ∂(markLaw f b) + A2 * ∫ z', J z' ∂(markLaw f b) +
        A3 * ∫ z', J z' * K z' ∂(markLaw f b) := hint
    _ ≤ A0 + A1 * ((b-a) * (2 * visitK Cd cd 1 + 1)) + A2 * ((L-ls) * (visitK Cd cd ball * r^3)) +
        A3 * (12*B*(ball*r)^3*Real.log (1 + (b-a)/(ball*r+ls))) := by
        have h1 := mul_le_mul_of_nonneg_left hKbd hA1nn
        have h2 := mul_le_mul_of_nonneg_left hJbd hA2nn
        have h3 := mul_le_mul_of_nonneg_left hJKbd hA3nn
        linarith
    _ ≤ A0 + A1 * ((b-a) * (2 * visitK Cd cd 1 + 1)) + A2 * (L * (visitK Cd cd ball * r^3)) +
        A3 * (12*B*(ball*r)^3*Real.log (1 + (b-a)/(ball*r+ls))) := by
        have hV0 : 0 ≤ visitK Cd cd ball * r^3 := mul_nonneg (visitK_nonneg Cd cd ball hball.le) (by positivity)
        have hLs : (L-ls) * (visitK Cd cd ball * r^3) ≤ L * (visitK Cd cd ball * r^3) :=
          mul_le_mul_of_nonneg_right (by linarith) hV0
        have h2 := mul_le_mul_of_nonneg_left hLs hA2nn
        linarith
    _ = Q*C1*c*(L*r^2*(b-a)*(2*visitK Cd cd 1 + 2) +
        2*r⁻¹*((b-a)*(L*(visitK Cd cd ball*r^3)) +
          12*B*(ball*r)^3*Real.log (1 + (b-a)/(ball*r+ls)))) := by
        simp only [hA0, hA1, hA2, hA3]; ring

end RepulsiveChaos
