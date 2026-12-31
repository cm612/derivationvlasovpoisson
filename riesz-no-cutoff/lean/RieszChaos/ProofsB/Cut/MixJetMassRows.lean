module

public import RieszChaos.ProofsB.Cut.MixJetVisit
public import RieszChaos.ProofsB.Cut.MixJetVelocityIntegral

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal

theorem cut_mix_grad_mass_row (D : CutTrial) {N : ℕ} (hN : 1 ≤ N)
    {d C M : ℝ} (had : d ≤ 2 - D.α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hvisit : ∀ s ∈ profileTimeInterval D.T, ∀ t ∈ profileTimeInterval D.T,
      ∀ (x : Pos) (b : ℝ), 0 < b →
        vlasovMeasure (D.F N) s {y : Phase | ‖position (D.flow.Φ t s y) - x‖ ≤ b} ≤
          ENNReal.ofReal (M * b ^ 3))
    {r h s u : ℝ} (hr : 0 < r) (hrh : r ≤ h) (hh1 : h ≤ 1)
    (hs : s ∈ Icc (0 : ℝ) D.T) (hu : u ∈ Ioc (0 : ℝ) h) (x : Phase) :
    (∫⁻ y, ENNReal.ofReal (varSupGradBound D.α C r D.flow.Φ s x y u) ∂vlasovMeasure (D.F N) s) ≤
      ENNReal.ofReal (2 * C * (8 * M + 1) * h * r ^ d) := by
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  have ht' : s + u ∈ profileTimeInterval D.T := ⟨by linarith [hs.1, hu.1],
    by linarith [hs.2, hu.2]⟩
  let μ := vlasovMeasure (D.F N) s
  let : IsProbabilityMeasure μ := D.prob N hN s hs'
  let E : Set Phase :=
    {y | ‖position (D.flow.Φ (s+u) s x) - position (D.flow.Φ (s+u) s y)‖ ≤ 2*r}
  have hm : MeasurableSet E := by
    have hc := flow_two_time_continuous D.frame hs' ht'
    exact ((continuous_const.sub (continuous_fst.comp hc)).norm.measurable measurableSet_Iic)
  have hE : μ E ≤ ENNReal.ofReal (M * (2 * r) ^ 3) := by
    simpa only [μ, E, norm_sub_rev (position (D.flow.Φ (s+u) s x))] using
      hvisit s hs' (s+u) ht' (position (D.flow.Φ (s+u) s x)) (2*r) (by positivity)
  have hu0 : 0 ≤ u := hu.1.le
  let a := C * (r+u) * r ^ (-1-D.α)
  let b := C * (r+u) * r ^ (2-D.α)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have heq (y : Phase) : ENNReal.ofReal (varSupGradBound D.α C r D.flow.Φ s x y u) =
      E.indicator (fun _ => ENNReal.ofReal a) y + ENNReal.ofReal b := by
    by_cases hy : y ∈ E
    · change ENNReal.ofReal (C * (r+u) * (r ^ (-1-D.α) *
        E.indicator (fun _ => (1 : ℝ)) y + r ^ (2-D.α))) = _
      rw [indicator_of_mem hy, indicator_of_mem hy, mul_one, mul_add, ENNReal.ofReal_add ha hb]
    · change ENNReal.ofReal (C * (r+u) * (r ^ (-1-D.α) *
        E.indicator (fun _ => (1 : ℝ)) y + r ^ (2-D.α))) = _
      rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero, zero_add, zero_add]
  change (∫⁻ y, ENNReal.ofReal (varSupGradBound D.α C r D.flow.Φ s x y u) ∂μ) ≤ _
  simp_rw [heq]
  rw [lintegral_add_right _ measurable_const, lintegral_indicator hm, setLIntegral_const,
    lintegral_const, measure_univ, mul_one]
  refine (show ENNReal.ofReal a * μ E + ENNReal.ofReal b ≤
    ENNReal.ofReal a * ENNReal.ofReal (M * (2 * r) ^ 3) + ENNReal.ofReal b by gcongr).trans ?_
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add (by positivity) hb]
  apply ENNReal.ofReal_le_ofReal
  have hp : r ^ (-1-D.α) * r ^ (3 : ℕ) = r ^ (2-D.α) := by
    rw [← Real.rpow_natCast r, ← Real.rpow_add hr]
    norm_num
    congr 1
    ring
  have he : a * (M * (2*r)^3) + b = C * (r+u) * (8*M+1) * r ^ (2-D.α) := by
    dsimp [a, b]
    linear_combination (8 * C * (r+u) * M) * hp
  rw [he]
  have hh0 : 0 ≤ h := hr.le.trans hrh
  have hru : r + u ≤ 2*h := by linarith [hu.2]
  have hdle : r ^ (2-D.α) ≤ r ^ d :=
    Real.rpow_le_rpow_of_exponent_ge hr (hrh.trans hh1) had
  calc
    _ ≤ C * (2*h) * (8*M+1) * r ^ d  := by gcongr
    _ = _ := by ring

/-- Integrate the gradient envelope against a nonnegative mark weight. -/
theorem cut_mix_grad_ton (D : CutTrial) {N : ℕ} (hN : 1 ≤ N)
    {r h s C : ℝ} (hr : 0 < r) (hh : 0 < h) (hs : s ∈ Icc (0:ℝ) D.T)
    (hC : 0 ≤ C) (x : Phase) {W : Phase → ℝ} (hW : Measurable W) (hW0 : ∀ y, 0 ≤ W y) :
    (∫⁻ y, ENNReal.ofReal ((∫ u in (0:ℝ)..h, varSupGradBound D.α C r D.flow.Φ s x y u) * W y)
        ∂vlasovMeasure (D.F N) s) ≤
      ∫⁻ u in Ioc (0:ℝ) h, ∫⁻ y, ENNReal.ofReal
        (varSupGradBound D.α C r D.flow.Φ s x y u * W y) ∂vlasovMeasure (D.F N) s ∂volume := by
  classical
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  let X := fun p : ℝ × Phase => (D.flow.Φ (s+p.1) s x).1
  let Y := fun p : ℝ × Phase => (D.flow.Φ (s+p.1) s p.2).1
  have harg : Measurable (fun p : ℝ × Phase => (s+p.1,s)) :=
    (measurable_const.add measurable_fst).prodMk measurable_const
  have hX : Measurable X := (D.flow.measurable.comp (harg.prodMk measurable_const)).fst
  have hY : Measurable Y := (D.flow.measurable.comp (harg.prodMk measurable_snd)).fst
  have hI : Measurable (fun p : ℝ × Phase => if ‖X p-Y p‖ ≤ 2*r then (1:ℝ) else 0) :=
    Measurable.piecewise (measurableSet_le (hX.sub hY).norm measurable_const)
      measurable_const measurable_const
  have hM : Measurable (fun p : ℝ × Phase =>
      ENNReal.ofReal (varSupGradBound D.α C r D.flow.Φ s x p.2 p.1 * W p.2)) := by
    have hMr : Measurable (fun p : ℝ × Phase =>
        C*(r+p.1)*(r^(-1-D.α)*(if ‖X p-Y p‖ ≤ 2*r then 1 else 0) + r^(2-D.α))*W p.2) :=
      (((measurable_const.mul (measurable_const.add measurable_fst)).mul
        ((measurable_const.mul hI).add measurable_const)).mul (hW.comp measurable_snd))
    simpa only [varSupGradBound,Set.indicator_apply,Set.mem_setOf_eq,position,X,Y] using
      hMr.ennreal_ofReal
  change _ ≤ ∫⁻ u in Ioc (0:ℝ) h, ∫⁻ y, _ ∂μ ∂volume
  rw [lintegral_lintegral_swap hM.aemeasurable]
  apply lintegral_mono
  intro y
  dsimp only
  rw [intervalIntegral.integral_of_le hh.le,← integral_mul_const]
  have hi := cut_mix_major_integrable D hC hr hh.le s x y 1
  rw [mthree_major_one hr] at hi
  rw [ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    hh.le).mp (hi.mul_const _)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact mul_nonneg (varSup_grad_nonneg hC hr D.flow.Φ s x y hu.1.le) (hW0 y))]

/-- The first envelope row retains its full gain for the mixture. -/
theorem cut_mix_grad_mass (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hpush : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, ∀ t ∈ profileTimeInterval D.T,
      MeasurePreserving (D.flow.Φ t s) (vlasovMeasure (D.F N) s) (vlasovMeasure (D.F N) t)) :
    ∃ K ≥ 0, ∀ N, 1 ≤ N → ∀ (C d r h s : ℝ), 0 ≤ C → d ≤ 2-D.α →
      0 < r → r ≤ h → h ≤ 1 → s ∈ Icc 0 D.T → ∀ i,
      (∫⁻ j, ENNReal.ofReal (mthree_moment_envelope D.α C r h D.flow.Φ s i j)
        ∂vlasovMeasure (D.F N) s) ≤ ENNReal.ofReal (K*C*h^2*r^d) := by
  obtain ⟨M,hM,H⟩ := cut_mix_one_radius D hm hpush
  refine ⟨2*(8*M+1),by positivity,?_⟩
  intro N hN C d r h s hC hd hr hrh hh hs i
  have hpos := hr.trans_le hrh
  have hton := cut_mix_grad_ton D hN hr hpos hs hC i
    (W := fun _ => 1) measurable_const (fun _ => zero_le_one)
  simp only [mul_one] at hton
  refine hton.trans ?_
  calc
    _ ≤ ∫⁻ _ in Ioc (0:ℝ) h, ENNReal.ofReal (2*C*(8*M+1)*h*r^d) ∂volume :=
      setLIntegral_mono' measurableSet_Ioc fun u hu =>
        cut_mix_grad_mass_row D hN hd hC hM (H N hN) hr hrh hh hs hu i
    _ = _ := by
      rw [setLIntegral_const,Real.volume_Ioc,sub_zero,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end RieszChaos.ProofsB
