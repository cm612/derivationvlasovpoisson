module

public import RieszChaos.ProofsB.Cut.MixJetSquareVisit
public import RieszChaos.ProofsB.M3.RowSquare

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory Topology RieszChaos
open scoped ENNReal

lemma cut_mix_visit_tonelli {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ)
    {μ : Measure Phase} [SFinite μ] {s r h : ℝ}
    (hs : s ∈ profileTimeInterval T) (z : Phase) :
    ∫⁻ w, (∫⁻ u in Ioc (0 : ℝ) h, (shgVis T Φ s r z u).indicator (fun _ => (1 : ℝ≥0∞)) w) ^ 2
        ∂μ
      = ∫⁻ q, μ (shgVis T Φ s r z q.1 ∩ shgVis T Φ s r z q.2)
        ∂((volume.restrict (Ioc (0 : ℝ) h)).prod (volume.restrict (Ioc (0 : ℝ) h))) := by
  set I : ℝ → Phase → ℝ≥0∞ := fun u w => (shgVis T Φ s r z u).indicator (fun _ => (1 : ℝ≥0∞)) w
    with hI
  have hmeasU : ∀ w : Phase, Measurable (fun u : ℝ => I u w) := fun w =>
    shg_visit_joint_comp (r := r) hT hframe hs z (fun u : ℝ => u) (fun _ => w) measurable_id
      measurable_const
  have hAEM : AEMeasurable (fun p : Phase × (ℝ × ℝ) => I p.2.1 p.1 * I p.2.2 p.1)
      (μ.prod ((volume.restrict (Ioc (0 : ℝ) h)).prod
        (volume.restrict (Ioc (0 : ℝ) h)))) := by
    have h1 := shg_visit_joint_comp (r := r) hT hframe hs z (fun p : Phase × (ℝ × ℝ) => p.2.1)
      (fun p : Phase × (ℝ × ℝ) => p.1) (measurable_fst.comp measurable_snd) measurable_fst
    have h2 := shg_visit_joint_comp (r := r) hT hframe hs z (fun p : Phase × (ℝ × ℝ) => p.2.2)
      (fun p : Phase × (ℝ × ℝ) => p.1) (measurable_snd.comp measurable_snd) measurable_fst
    exact (h1.mul h2).aemeasurable
  have step1 : ∀ w : Phase, (∫⁻ u in Ioc (0 : ℝ) h, I u w) ^ 2 =
      ∫⁻ q, I q.1 w * I q.2 w ∂((volume.restrict (Ioc (0 : ℝ) h)).prod
        (volume.restrict (Ioc (0 : ℝ) h))) := by
    intro w
    rw [sq]
    exact (lintegral_prod_mul (hmeasU w).aemeasurable (hmeasU w).aemeasurable).symm
  have step4 : ∀ q : ℝ × ℝ, ∫⁻ w, I q.1 w * I q.2 w ∂μ =
      μ (shgVis T Φ s r z q.1 ∩ shgVis T Φ s r z q.2) := by
    intro q
    have hpt : ∀ w : Phase, I q.1 w * I q.2 w =
        (shgVis T Φ s r z q.1 ∩ shgVis T Φ s r z q.2).indicator (fun _ => (1 : ℝ≥0∞)) w := by
      intro w
      by_cases h1 : w ∈ shgVis T Φ s r z q.1 <;> by_cases h2 : w ∈ shgVis T Φ s r z q.2 <;>
        simp [hI, Set.indicator, h1, h2]
    have hmeasI : MeasurableSet (shgVis T Φ s r z q.1 ∩ shgVis T Φ s r z q.2) :=
      (shgVis_measurable hT hframe hs z q.1).inter (shgVis_measurable hT hframe hs z q.2)
    rw [lintegral_congr hpt, lintegral_indicator_const hmeasI, one_mul]
  calc ∫⁻ w, (∫⁻ u in Ioc (0 : ℝ) h, I u w) ^ 2 ∂μ
      = ∫⁻ w, ∫⁻ q, I q.1 w * I q.2 w ∂((volume.restrict (Ioc (0 : ℝ) h)).prod
          (volume.restrict (Ioc (0 : ℝ) h))) ∂μ :=
        lintegral_congr fun w => step1 w
    _ = ∫⁻ q, ∫⁻ w, I q.1 w * I q.2 w ∂μ
          ∂((volume.restrict (Ioc (0 : ℝ) h)).prod (volume.restrict (Ioc (0 : ℝ) h))) :=
        lintegral_lintegral_swap hAEM
    _ = _ := lintegral_congr fun q => step4 q


set_option maxHeartbeats 690000 in
theorem cut_mix_square_core (D : CutTrial) {N : ℕ} (hN : 1 ≤ N)
    (hpush : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, ∀ t ∈ profileTimeInterval D.T,
      MeasurePreserving (D.flow.Φ t s) (vlasovMeasure (D.F N) s) (vlasovMeasure (D.F N) t))
    {d K C1 Cv u₀ : ℝ}
    (hK0 : 0 ≤ K) (hC10 : 0 ≤ C1) (hCv0 : 0 ≤ Cv)
    (hC1 : ∀ r ∈ profileTimeInterval D.T, ∀ r' ∈ profileTimeInterval D.T,
      ∀ (x : Pos) (b : ℝ), 0 < b →
        vlasovMeasure (D.F N) r {w : Phase | ‖position (D.flow.Φ r' r w) - x‖ ≤ b} ≤
          ENNReal.ofReal (C1 * b ^ 3))
    (hvis : ∀ s ∈ profileTimeInterval D.T, ∀ u : ℝ, 0 ≤ u → u ≤ u₀ → s + u ∈ profileTimeInterval D.T →
      ∀ a b : ℝ, 0 < a → 0 < b → ∀ ζ x₁ : Pos,
        vlasovMeasure (D.F N) s {w : Phase | ‖position w - ζ‖ ≤ a ∧
          ‖position (D.flow.Φ (s + u) s w) - x₁‖ ≤ b} ≤ ENNReal.ofReal (Cv * visitBound2 a b u))
    (hu₀ : u₀ ≤ 1) (hd0 : 0 ≤ d) (hdα : d ≤ 2 - D.α)
    {s r h : ℝ} (hs : s ∈ Icc (0 : ℝ) D.T) (hr : 0 < r) (hr1 : r ≤ 1) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) (hhu : h ≤ u₀)
    (F : ℝ → Phase → Phase → ℝ)
    (hF : ∀ u ∈ Ioc (0 : ℝ) h, ∀ x w : Phase,
      |F u x w| ≤ K * (2 : ℝ) ^ D.α * r ^ (-D.α) *
          (shgVis D.T D.flow.Φ s r x u).indicator (fun _ => (1 : ℝ)) w + K * r ^ (3 - D.α))
    (x : Phase) :
    ∫⁻ w, ENNReal.ofReal ((∫ u in (0 : ℝ)..h, F u x w) ^ 2) ∂(vlasovMeasure (D.F N) s)
      ≤ ENNReal.ofReal ((10 * (K * (2 : ℝ) ^ D.α + K) * (1 + (C1 + Cv))) ^ 2 * h * r ^ (2 * d)) := by
  let _ := D.prob N hN s (profileTimeInterval_subset hs)
  have hα := D.hα.one_lt
  have hsI : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  have hcA0 : 0 ≤ K * (2 : ℝ) ^ D.α * r ^ (-D.α) := by positivity
  have hcC0 : 0 ≤ K * r ^ (3 - D.α) := by positivity
  -- pointwise bound on the integral
  have hPb : ∀ w : Phase, |∫ u in (0 : ℝ)..h, F u x w| ≤
      K * (2 : ℝ) ^ D.α * r ^ (-D.α) * (∫ u in (0 : ℝ)..h,
        (shgVis D.T D.flow.Φ s r x u).indicator (fun _ => (1 : ℝ)) w) + K * r ^ (3 - D.α) * h := by
    intro w
    have hint : IntervalIntegrable (fun u : ℝ =>
        (shgVis D.T D.flow.Φ s r x u).indicator (fun _ => (1 : ℝ)) w) volume 0 h := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh0]
      exact (integrable_const (1 : ℝ)).indicator (shg_offset_set D.hT D.frame hsI x w)
    have hg : IntervalIntegrable (fun u : ℝ => K * (2 : ℝ) ^ D.α * r ^ (-D.α) *
        (shgVis D.T D.flow.Φ s r x u).indicator (fun _ => (1 : ℝ)) w + K * r ^ (3 - D.α)) volume 0 h :=
      (hint.const_mul _).add intervalIntegrable_const
    have hbound := intervalIntegral.norm_integral_le_of_norm_le (f := fun u => F u x w) hh0
      (Eventually.of_forall fun u (hu : u ∈ Ioc (0 : ℝ) h) => by
        rw [Real.norm_eq_abs]; exact hF u hu x w) hg
    rw [intervalIntegral.integral_add (hint.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hbound
    rw [Real.norm_eq_abs] at hbound
    simp only [smul_eq_mul] at hbound
    linarith [hbound, mul_comm h (K * r ^ (3 - D.α))]
  have hsq : ∀ w : Phase, ENNReal.ofReal ((∫ u in (0 : ℝ)..h, F u x w) ^ 2) ≤
      ENNReal.ofReal (2 * (K * (2 : ℝ) ^ D.α * r ^ (-D.α)) ^ 2) *
        (∫⁻ u in Ioc (0 : ℝ) h, (shgVis D.T D.flow.Φ s r x u).indicator (fun _ => (1 : ℝ≥0∞)) w) ^ 2 +
      ENNReal.ofReal (2 * (K * r ^ (3 - D.α)) ^ 2 * h ^ 2) := by
    intro w
    have hJ0 : 0 ≤ ∫ u in (0 : ℝ)..h, (shgVis D.T D.flow.Φ s r x u).indicator (fun _ => (1 : ℝ)) w :=
      intervalIntegral.integral_nonneg hh0
        (fun u _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    have hJE := shg_J_ofReal (r := r) D.hT D.frame hsI hh0 x w
    rw [← hJE]
    have hPb' := hPb w
    have hsum : (∫ u in (0 : ℝ)..h, F u x w) ^ 2 ≤
        (2 * (K * (2 : ℝ) ^ D.α * r ^ (-D.α)) ^ 2) *
          (∫ u in (0 : ℝ)..h, (shgVis D.T D.flow.Φ s r x u).indicator (fun _ => (1 : ℝ)) w) ^ 2 +
        2 * (K * r ^ (3 - D.α)) ^ 2 * h ^ 2 := by
      have hc := mul_nonneg hcA0 hJ0
      have hsq2 := sq_abs (∫ u in (0 : ℝ)..h, F u x w)
      have hab : |∫ u in (0 : ℝ)..h, F u x w| ^ 2 ≤
          (K * (2 : ℝ) ^ D.α * r ^ (-D.α) * (∫ u in (0 : ℝ)..h,
            (shgVis D.T D.flow.Φ s r x u).indicator (fun _ => (1 : ℝ)) w) + K * r ^ (3 - D.α) * h) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hPb' 2
      nlinarith [sq_nonneg ((K * (2 : ℝ) ^ D.α * r ^ (-D.α)) *
          (∫ u in (0 : ℝ)..h, (shgVis D.T D.flow.Φ s r x u).indicator (fun _ => (1 : ℝ)) w) -
          K * r ^ (3 - D.α) * h)]
    calc ENNReal.ofReal ((∫ u in (0 : ℝ)..h, F u x w) ^ 2)
        ≤ ENNReal.ofReal (2 * (K * (2 : ℝ) ^ D.α * r ^ (-D.α)) ^ 2 *
            (∫ u in (0 : ℝ)..h, (shgVis D.T D.flow.Φ s r x u).indicator (fun _ => (1 : ℝ)) w) ^ 2 +
            2 * (K * r ^ (3 - D.α)) ^ 2 * h ^ 2) := ENNReal.ofReal_le_ofReal hsum
      _ = ENNReal.ofReal (2 * (K * (2 : ℝ) ^ D.α * r ^ (-D.α)) ^ 2) *
            ENNReal.ofReal (∫ u in (0 : ℝ)..h, (shgVis D.T D.flow.Φ s r x u).indicator (fun _ => (1 : ℝ)) w) ^ 2 +
          ENNReal.ofReal (2 * (K * r ^ (3 - D.α)) ^ 2 * h ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow hJ0]
  have hI2m : Measurable (fun w : Phase =>
      (∫⁻ u in Ioc (0 : ℝ) h, (shgVis D.T D.flow.Φ s r x u).indicator (fun _ => (1 : ℝ≥0∞)) w) ^ 2) := by
    have hm : Measurable (fun p : Phase × ℝ =>
        (shgVis D.T D.flow.Φ s r x p.2).indicator (fun _ => (1 : ℝ≥0∞)) p.1) :=
      shg_visit_joint_comp D.hT D.frame hsI x (fun p : Phase × ℝ => p.2) (fun p : Phase × ℝ => p.1)
        measurable_snd measurable_fst
    exact (hm.lintegral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) h))).pow_const 2
  have hnum := shg_numeric (α := D.α) (d := d) (r := r) (h := h) (K := K) (a := (2 : ℝ) ^ D.α)
    (s1 := C1 + Cv) hK0 (by positivity) (by linarith) hr hr1 hh0 hh1 hdα hd0
  calc ∫⁻ w, ENNReal.ofReal ((∫ u in (0 : ℝ)..h, F u x w) ^ 2) ∂(vlasovMeasure (D.F N) s)
      ≤ ∫⁻ w, (ENNReal.ofReal (2 * (K * (2 : ℝ) ^ D.α * r ^ (-D.α)) ^ 2) *
          (∫⁻ u in Ioc (0 : ℝ) h, (shgVis D.T D.flow.Φ s r x u).indicator (fun _ => (1 : ℝ≥0∞)) w) ^ 2 +
          ENNReal.ofReal (2 * (K * r ^ (3 - D.α)) ^ 2 * h ^ 2)) ∂(vlasovMeasure (D.F N) s) :=
        lintegral_mono hsq
    _ = ENNReal.ofReal (2 * (K * (2 : ℝ) ^ D.α * r ^ (-D.α)) ^ 2) *
          ∫⁻ q, vlasovMeasure (D.F N) s (shgVis D.T D.flow.Φ s r x q.1 ∩ shgVis D.T D.flow.Φ s r x q.2)
            ∂((volume.restrict (Ioc (0 : ℝ) h)).prod (volume.restrict (Ioc (0 : ℝ) h))) +
        ENNReal.ofReal (2 * (K * r ^ (3 - D.α)) ^ 2 * h ^ 2) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hI2m,
          lintegral_const, cut_mix_visit_tonelli D.hT D.frame hsI x, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (2 * (K * (2 : ℝ) ^ D.α * r ^ (-D.α)) ^ 2) *
          ENNReal.ofReal (3 * (C1 + Cv) * h * (2 * r) ^ 4) +
        ENNReal.ofReal (2 * (K * r ^ (3 - D.α)) ^ 2 * h ^ 2) :=
        add_le_add (mul_le_mul' le_rfl (cut_mix_pair_integral D hN hpush hC10 hCv0 hC1 hvis hs hr hh0
          hh1 hhu hu₀ x)) le_rfl
    _ = ENNReal.ofReal (2 * (K * (2 : ℝ) ^ D.α * r ^ (-D.α)) ^ 2 * (3 * (C1 + Cv) * h * (2 * r) ^ 4) +
          2 * (K * r ^ (3 - D.α)) ^ 2 * h ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        exact (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [hnum])

end RieszChaos.ProofsB
