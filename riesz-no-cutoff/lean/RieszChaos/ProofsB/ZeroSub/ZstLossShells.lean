module

public import RieszChaos.ProofsB.ZeroSub.ZstLossVisits
public import RieszChaos.ProofsB.VarSup.LossDyadic
public import RieszChaos.ProofsB.VarSup.LossMinkowski
public import RieszChaos.ProofsB.VarSup.Physical

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 300000 in
private theorem zst_loss_clamped_continuous
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hf : FlatProfile α T f) (hΦ : IsVlasovFrame α T f Φ) (x : Phase) :
    Continuous (fun p : Phase × ℝ =>
      ‖varSupX T Φ p.2 p.1 - varSupX T Φ p.2 x‖) := by
  let clamp (s : ℝ) := max 0 (min s (T + 1))
  let S : Set (ℝ × Phase) := profileTimeInterval T ×ˢ univ
  have hclamp : Continuous (fun q : ℝ × Phase => (clamp q.1, q.2)) := by
    unfold clamp
    fun_prop
  have hinside (q : ℝ × Phase) : (clamp q.1, q.2) ∈ S :=
    ⟨⟨le_max_left _ _, max_le (by linarith [hf.hT]) (min_le_right _ _)⟩, mem_univ _⟩
  have hX : Continuous (fun q : ℝ × Phase => varSupX T Φ q.1 q.2) :=
    (hΦ.characteristics.contDiffOn.continuousOn.comp_continuous hclamp hinside).fst
  exact ((hX.comp (continuous_snd.prodMk continuous_fst)).sub
    (hX.comp (continuous_snd.prodMk continuous_const))).norm

set_option maxHeartbeats 500000 in
private theorem zst_loss_integrated_dyadic {α T : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (ha : 1 < α) (ν : Measure ℝ) (x y : Phase)
    (G : ℕ → ℝ → ℝ≥0∞) (hG : ∀ n, Measurable (G n))
    (hGe : ∀ n s, G n s =
      ENNReal.ofReal (if ‖varSupX T Φ s y - varSupX T Φ s x‖ ≤ (1 / 2 : ℝ)^n
        then (1 : ℝ) else 0)) :
    (∫⁻ s, varSupFrameKernel α T Φ s y x ∂ν) ≤
      (∫⁻ _s : ℝ, (2 : ℝ≥0∞) ∂ν) + ∑' n : ℕ,
        ENNReal.ofReal ((2 ^ α) ^ (n + 1)) * (∫⁻ s, G n s ∂ν) := by
  let w (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((2 ^ α) ^ (n + 1))
  have hm (n : ℕ) : Measurable (fun s => w n * G n s) := measurable_const.mul (hG n)
  calc
    _ ≤ ∫⁻ s, 2 + ∑' n, w n * G n s ∂ν := by
      apply lintegral_mono
      intro s
      simp_rw [hGe]
      exact varSup_loss_dyadic ha (varSupX T Φ s y) (varSupX T Φ s x)
    _ = _ := by
      rw [lintegral_add_left measurable_const, lintegral_tsum (fun n => (hm n).aemeasurable)]
      have he (n : ℕ) : (∫⁻ s, w n * G n s ∂ν) = w n * (∫⁻ s, G n s ∂ν) :=
        lintegral_const_mul (w n) (hG n)
      simp_rw [he]
      rfl

private theorem zst_loss_combine {μ : Measure Phase} [IsProbabilityMeasure μ]
    (P Q : Phase → ℝ≥0∞) (hQ : Measurable Q) (c B : ℝ≥0∞)
    (hP : ∀ y, P y ≤ c + Q y) (hB : (∫⁻ y, Q y ^ 2 ∂μ) ≤ B) :
    (∫⁻ y, P y ^ 2 ∂μ) ≤ 2 * (c ^ 2 + B) := by
  have hadd (p q : ℝ≥0∞) : (p + q)^2 ≤ 2 * (p^2 + q^2) := by
    by_cases hp : p = ⊤
    · simp [hp]
    by_cases hq : q = ⊤
    · simp [hq]
    lift p to NNReal using hp
    lift q to NNReal using hq
    exact_mod_cast (add_sq_le (a := p) (b := q))
  have hsum_meas : Measurable (fun y => Q y ^ 2) := hQ.pow_const 2
  calc
    _ ≤ ∫⁻ y, 2 * (c ^ 2 + Q y ^ 2) ∂μ :=
      lintegral_mono fun y => (pow_le_pow_left (hP y) 2).trans (hadd c _)
    _ = 2 * (c ^ 2 + ∫⁻ y, Q y ^ 2 ∂μ) := by
      have hm : Measurable (fun y => c ^ 2 + Q y ^ 2) := measurable_const.add hsum_meas
      rw [lintegral_const_mul 2 hm, lintegral_add_left
        (show Measurable (fun _ : Phase => c ^ 2) from measurable_const),
        lintegral_const, measure_univ, mul_one]
    _ ≤ 2 * (c ^ 2 + B) := mul_le_mul_right (add_le_add_right hB _) _


set_option maxHeartbeats 350000 in
private theorem zst_loss_occ_eq {T : ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {l r : ℝ} (hl : l ∈ profileTimeInterval T) (hr : r ∈ profileTimeInterval T)
    (δ : ℝ) (x y : Phase) :
    (∫⁻ s in Icc l r, ENNReal.ofReal
      (if ‖varSupX T Φ s y - varSupX T Φ s x‖ ≤ δ then (1 : ℝ) else 0)) =
    (∫⁻ s in Icc l r, ENNReal.ofReal
      (if ‖position (Φ s 0 y) - position (Φ s 0 x)‖ ≤ δ then (1 : ℝ) else 0)) := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hu : s ≤ T + 1 := hs.2.trans hr.2
  have hnonneg : 0 ≤ s := hl.1.trans hs.1
  simp only [varSupX, min_eq_left hu, max_eq_right hnonneg, position]
  by_cases h : ‖(Φ s 0 y).1 - (Φ s 0 x).1‖ ≤ δ <;> simp [h]

private theorem zst_loss_occ_section {G : ℝ → Phase → ℝ≥0∞}
    (hG : Measurable (fun p : Phase × ℝ => G p.2 p.1)) (y : Phase) :
    Measurable (fun s => G s y) :=
  hG.comp (show Measurable (fun s : ℝ => (y, s)) from measurable_const.prodMk measurable_id)

set_option maxHeartbeats 350000 in
/-- The time-integrated singular majorant has uniformly bounded squared
`L²` sections for subcritical exponents. -/
theorem zst_loss_shells
    {α β T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : FlatProfile α T f) (hΦ : IsVlasovFrame α T f Φ)
    (ha : 1 < β ∧ β < 2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ l ∈ profileTimeInterval T, ∀ r ∈ profileTimeInterval T,
      l ≤ r → ∀ x : Phase,
      (∫⁻ y, (∫⁻ s in Icc l r, varSupFrameKernel β T Φ s y x) ^ 2 ∂vlasovMeasure f 0)
        ≤ C * ENNReal.ofReal (r-l) := by
  classical
  let μ := vlasovMeasure f 0
  let : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure_zero
  obtain ⟨C, hC, hvisits⟩ := zst_loss_visits hα hf hΦ
  let a (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  let w (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((2 ^ β) ^ (n + 1))
  let b (n : ℕ) : ℝ≥0∞ := w n * ENNReal.ofReal (Real.sqrt C * a n ^ 2)
  have hbfin : (∑' n, b n) < ⊤ := varSup_loss_dyadic_sum ha.2 (Real.sqrt C)
  refine ⟨2 * (4 * ENNReal.ofReal (T+1) + (∑' n, b n)^2), ?_, ?_⟩
  · exact ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top, ENNReal.pow_lt_top hbfin⟩)
  intro l hl r hr hlr x
  let ν : Measure ℝ := volume.restrict (Icc l r)
  let q : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (r-l))
  have hlen : 0 ≤ r-l := sub_nonneg.mpr hlr
  have hql : q^2 = ENNReal.ofReal (r-l) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hlen]
  have hlen' : ENNReal.ofReal (r-l) ≤ ENNReal.ofReal (T+1) :=
    ENNReal.ofReal_le_ofReal (by linarith [hl.1, hr.2])
  let c : ℝ≥0∞ := ∫⁻ _s : ℝ, (2 : ℝ≥0∞) ∂ν
  have hc : c = 2 * ENNReal.ofReal (r-l) := by
    dsimp only [c, ν]
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
  let d (s : ℝ) (y : Phase) := ‖varSupX T Φ s y - varSupX T Φ s x‖
  have hd : Measurable (fun p : Phase × ℝ => d p.2 p.1) :=
    (zst_loss_clamped_continuous hf hΦ x).measurable
  let G (n : ℕ) (s : ℝ) (y : Phase) : ℝ≥0∞ :=
    ENNReal.ofReal (if d s y ≤ a n then (1 : ℝ) else 0)
  have hG (n : ℕ) : Measurable (fun p : Phase × ℝ => G n p.2 p.1) := by
    have hset : MeasurableSet {p : Phase × ℝ | d p.2 p.1 ≤ a n} :=
      hd measurableSet_Iic
    have hi : Measurable (fun p : Phase × ℝ =>
        if p ∈ {p : Phase × ℝ | d p.2 p.1 ≤ a n} then (1 : ℝ) else 0) :=
      Measurable.ite hset measurable_const measurable_const
    have he (p : Phase × ℝ) : G n p.2 p.1 =
        ENNReal.ofReal (if p ∈ {p : Phase × ℝ | d p.2 p.1 ≤ a n}
          then (1 : ℝ) else 0) := by
      by_cases hp : d p.2 p.1 ≤ a n <;> simp [G, hp]
    simp_rw [he]
    exact hi.ennreal_ofReal
  have hGsec (n : ℕ) (y : Phase) : Measurable (fun s => G n s y) :=
    zst_loss_occ_section (G := G n) (hG n) y
  let F (n : ℕ) (y : Phase) := w n * ∫⁻ s, G n s y ∂ν
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_const : Measurable (fun _ : Phase => w n)).mul
      ((hG n).lintegral_prod_right' (ν := ν))
  have hGbound (n : ℕ) :
      (∫⁻ y, (∫⁻ s, G n s y ∂ν) ^ 2 ∂μ) ≤ ENNReal.ofReal (C * (r-l) * a n ^ 4) := by
    have hap : 0 < a n := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _
    have hal : a n ≤ 1 := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have he (y : Phase) : (∫⁻ s, G n s y ∂ν) = ∫⁻ s in Icc l r, ENNReal.ofReal
        (if ‖position (Φ s 0 y) - position (Φ s 0 x)‖ ≤ a n then (1 : ℝ) else 0) :=
      zst_loss_occ_eq (Φ := Φ) hl hr (a n) x y
    simp_rw [he]
    exact hvisits l hl r hr hlr (a n) hap hal x
  have hbsq (n : ℕ) : (∫⁻ y, F n y ^ 2 ∂μ) ≤ (b n * q) ^ 2 := by
    have hpow : ENNReal.ofReal (C * (r-l) * a n ^ 4) =
        ENNReal.ofReal (Real.sqrt C * a n ^ 2) ^ 2 * q ^ 2 := by
      rw [hql, ← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt hC,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    simp only [F, b, mul_pow, mul_assoc]
    have hm : Measurable (fun y => (∫⁻ s, G n s y ∂ν)^2) :=
      ((hG n).lintegral_prod_right' (ν := ν)).pow_const 2
    rw [lintegral_const_mul (w n ^ 2) hm, ← hpow]
    exact mul_le_mul_right (hGbound n) _
  have hsum := varSup_loss_minkowski (μ := μ) F hF (fun n => b n * q) hbsq
  have htime (y : Phase) :
      (∫⁻ s, varSupFrameKernel β T Φ s y x ∂ν) ≤ c + ∑' n, F n y :=
    zst_loss_integrated_dyadic (Φ := Φ) (T := T) ha.1 ν x y (fun n s => G n s y)
      (fun n => hGsec n y) (fun _ _ => rfl)
  have hh := zst_loss_combine (μ := μ) (fun y => ∫⁻ s, varSupFrameKernel β T Φ s y x ∂ν)
    (fun y => ∑' n, F n y) (Measurable.tsum hF) c _ htime hsum
  refine hh.trans ?_
  rw [ENNReal.tsum_mul_right, mul_pow, hql, hc, mul_pow]
  calc
    _ = 2 * (4 * ENNReal.ofReal (r-l) + (∑' n, b n)^2) * ENNReal.ofReal (r-l) := by
      rw [pow_two (ENNReal.ofReal (r-l))]
      ring
    _ ≤ _ := by gcongr
#print axioms zst_loss_clamped_continuous
#print axioms zst_loss_integrated_dyadic
#print axioms zst_loss_combine
#print axioms zst_loss_occ_eq
#print axioms zst_loss_occ_section
#print axioms zst_loss_shells

end RieszChaos.ProofsB
