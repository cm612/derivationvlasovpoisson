module

public import RieszChaos.ProofsB.S5.Counterexample.GaussFieldDeriv

/-!
# Modulus of continuity of `gaussFieldDeriv`

The integral bound outside a ball and the `O(|h|^{2-α})` modulus estimate.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace NNReal

namespace S5Counterexample

open RieszChaos RieszChaos.ProofsB RieszChaos.Geometry

lemma setIntegral_gaussPos_mul_rpow_compl_ball_le (x0 : Pos) {q : ℝ}
    (hq : 0 < q) (hq3 : 3 < q) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 3) :
    (∫ y in (Metric.ball x0 (3 * r))ᶜ, gaussPos y * ‖x0 - y‖ ^ (-q)
        ∂(volume : Measure Pos)) ≤
      gaussPos 0 * (4 * Real.pi * ((3 / 2 : ℝ) ^ (3 - q) * r ^ (3 - q)) / (q - 3)) + 1 := by
  let A : Set Pos := Metric.ball x0 (3 * r)
  let F : Pos → ℝ := fun y => gaussPos y * ‖x0 - y‖ ^ (-q)
  let B : Set Pos := Metric.ball x0 1
  let T1 : Set Pos := Aᶜ ∩ B
  let T2 : Set Pos := Aᶜ ∩ Bᶜ
  have hAmeas : MeasurableSet A := measurableSet_ball
  have hBmeas : MeasurableSet B := measurableSet_ball
  have hFint : IntegrableOn F Aᶜ volume := by
    have hbase : IntegrableOn F {y : Pos | 3 * r ≤ ‖x0 - y‖} volume :=
      integrableOn_gaussPos_mul_rpow_ge x0 hq (by positivity)
    refine hbase.mono_set ?_
    intro y hy
    have hnot : ¬ dist y x0 < 3 * r := by simpa [A, Metric.mem_ball] using hy
    have hge : 3 * r ≤ dist y x0 := le_of_not_gt hnot
    show 3 * r ≤ ‖x0 - y‖
    simpa [dist_eq_norm, norm_sub_rev] using hge
  have hT1int : IntegrableOn F T1 volume := hFint.mono_set (by intro y hy; exact hy.1)
  have hT2int : IntegrableOn F T2 volume := hFint.mono_set (by intro y hy; exact hy.1)
  have hsplit : (∫ y in Aᶜ, F y ∂(volume : Measure Pos)) =
      (∫ y in T1, F y ∂(volume : Measure Pos)) +
        (∫ y in T2, F y ∂(volume : Measure Pos)) := by
    have hdisj : Disjoint T1 T2 := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      exact hy2.2 hy1.2
    have hT2meas : MeasurableSet T2 :=
      MeasurableSet.inter (MeasurableSet.compl hAmeas) (MeasurableSet.compl hBmeas)
    have h := setIntegral_union hdisj hT2meas hT1int hT2int
    have hset : T1 ∪ T2 = Aᶜ := by
      ext y
      by_cases hy : y ∈ B <;> simp [T1, T2, hy]
    rw [hset] at h
    exact h
  let U : Set Pos := {y : Pos | 3 * r / 2 < ‖x0 - y‖ ∧ ‖x0 - y‖ < 1}
  have hT1subU : T1 ⊆ U := by
    intro y hy
    have hyAc : y ∈ Aᶜ := hy.1
    have hyB : y ∈ B := hy.2
    have hge : 3 * r / 2 < ‖x0 - y‖ := by
      have hnot : ¬ dist y x0 < 3 * r := by simpa [A, Metric.mem_ball] using hyAc
      have hge' : 3 * r ≤ dist y x0 := le_of_not_gt hnot
      have hdist' : 3 * r ≤ ‖x0 - y‖ := by simpa [dist_eq_norm, norm_sub_rev] using hge'
      linarith
    have hlt : ‖x0 - y‖ < 1 := by
      have hlt' : dist y x0 < 1 := by simpa [B, Metric.mem_ball] using hyB
      simpa [dist_eq_norm, norm_sub_rev] using hlt'
    exact ⟨hge, hlt⟩
  have hUint : IntegrableOn F U volume := by
    have hbase : IntegrableOn F {y : Pos | 3 * r / 2 ≤ ‖x0 - y‖} volume :=
      integrableOn_gaussPos_mul_rpow_ge x0 hq (by positivity)
    refine hbase.mono_set ?_
    intro y hy
    exact le_of_lt hy.1
  have hmonoT1 : (∫ y in T1, F y ∂(volume : Measure Pos)) ≤
      ∫ y in U, F y ∂(volume : Measure Pos) := by
    refine setIntegral_mono_set hUint (Filter.Eventually.of_forall fun y =>
      mul_nonneg (gaussPos_nonneg y) (Real.rpow_nonneg (norm_nonneg _) _))
      (Filter.Eventually.of_forall fun y hy => hT1subU hy)
  have hann := setIntegral_gaussPos_mul_rpow_annulus_le x0 (q := q)
    (a := 3 * r / 2) (b := 1) hq hq3 (by positivity) (by linarith)
  have hann' : (∫ y in U, F y ∂(volume : Measure Pos)) ≤
      gaussPos 0 * (4 * Real.pi *
        ((3 / 2 : ℝ) ^ (3 - q) * r ^ (3 - q)) / (q - 3)) := by
    refine hann.trans ?_
    have h1pow : (1 : ℝ) ^ (3 - q) = 1 := Real.one_rpow _
    rw [h1pow]
    have hmul : (3 * r / 2) ^ (3 - q) =
        (3 / 2 : ℝ) ^ (3 - q) * r ^ (3 - q) := by
      have hrew : 3 * r / 2 = (3 / 2 : ℝ) * r := by ring
      rw [hrew, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) hr0.le]
    rw [hmul]
    have hqne : 3 - q ≠ 0 := by linarith
    have hqne2 : q - 3 ≠ 0 := by linarith
    have hfrac : (4 * Real.pi * (1 - (3 / 2 : ℝ) ^ (3 - q) * r ^ (3 - q))) / (3 - q) =
        (4 * Real.pi * ((3 / 2 : ℝ) ^ (3 - q) * r ^ (3 - q) - 1)) / (q - 3) := by
      field_simp [hqne, hqne2]
      ring
    rw [hfrac]
    have hnum_le : (4 * Real.pi * ((3 / 2 : ℝ) ^ (3 - q) * r ^ (3 - q) - 1)) / (q - 3) ≤
        (4 * Real.pi * ((3 / 2 : ℝ) ^ (3 - q) * r ^ (3 - q))) / (q - 3) := by
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have hpi := Real.pi_pos
      nlinarith
    exact mul_le_mul_of_nonneg_left hnum_le (gaussPos_nonneg 0)
  have hT2sub : T2 ⊆ {y : Pos | 1 ≤ ‖x0 - y‖} := by
    intro y hy
    have hyBc : y ∈ Bᶜ := hy.2
    have hnot : ¬ dist y x0 < 1 := by simpa [B, Metric.mem_ball] using hyBc
    have hge : 1 ≤ dist y x0 := le_of_not_gt hnot
    show 1 ≤ ‖x0 - y‖
    simpa [dist_eq_norm, norm_sub_rev] using hge
  have hSint : IntegrableOn F {y : Pos | 1 ≤ ‖x0 - y‖} volume :=
    integrableOn_gaussPos_mul_rpow_ge x0 hq zero_lt_one
  have hmonoT2 : (∫ y in T2, F y ∂(volume : Measure Pos)) ≤
      ∫ y in {y : Pos | 1 ≤ ‖x0 - y‖}, F y ∂(volume : Measure Pos) := by
    refine setIntegral_mono_set hSint (Filter.Eventually.of_forall fun y =>
      mul_nonneg (gaussPos_nonneg y) (Real.rpow_nonneg (norm_nonneg _) _))
      (Filter.Eventually.of_forall fun y hy => hT2sub hy)
  have htail : (∫ y in {y : Pos | 1 ≤ ‖x0 - y‖}, F y ∂(volume : Measure Pos)) ≤ 1 :=
    setIntegral_gaussPos_mul_rpow_compl_le_one x0 hq.le
  have hT1le : (∫ y in T1, F y ∂(volume : Measure Pos)) ≤
      gaussPos 0 * (4 * Real.pi *
        ((3 / 2 : ℝ) ^ (3 - q) * r ^ (3 - q)) / (q - 3)) := hmonoT1.trans hann'
  have hT2le : (∫ y in T2, F y ∂(volume : Measure Pos)) ≤ 1 := hmonoT2.trans htail
  rw [hsplit]
  exact add_le_add hT1le hT2le


/-- `gaussFieldDeriv` has modulus `O(|h|^{2-α})`. -/
lemma exists_gaussFieldDeriv_sub_bound {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x0 h : Pos), 0 < ‖h‖ → ‖h‖ ≤ 1 / 3 →
      ‖gaussFieldDeriv α (x0 + h) - gaussFieldDeriv α x0‖ ≤
        C * ‖h‖ ^ (2 - α) := by
  obtain ⟨Clip, hClip0, hClip⟩ := exists_norm_fderiv_rieszKernel_sub_le α hα1.le
  let M : ℝ := gaussPos 0
  let Cn1 : ℝ := M * ((2 + α) * (4 * Real.pi * (4 : ℝ) ^ (2 - α) / (2 - α)))
  let Cn2 : ℝ := M * ((2 + α) * (4 * Real.pi * (3 : ℝ) ^ (2 - α) / (2 - α)))
  let C1 : ℝ := M * (4 * Real.pi * (3 / 2 : ℝ) ^ (1 - α) / (α - 1))
  refine ⟨Cn1 + Cn2 + Clip * C1 + Clip, ?_, fun x0 h hr0 hr1 => ?_⟩
  · have hM0 : 0 ≤ M := (gaussPos_pos 0).le
    have h2 : 0 < 2 - α := by linarith
    have hαm1 : 0 < α - 1 := by linarith
    dsimp [Cn1, Cn2, C1]
    positivity
  · set r := ‖h‖
    set A : Set Pos := Metric.ball x0 (3 * r)
    let D : Pos → (Pos →L[ℝ] Pos) := fun y =>
      DKsmooth α (x0 + h - y) - DKsmooth α (x0 - y)
    let g : Pos → ℝ := fun y => gaussPos y * ‖D y‖
    let F : Pos → ℝ := fun y => gaussPos y * ‖x0 - y‖ ^ (-(α + 2))
    have hAmeas : MeasurableSet A := measurableSet_ball
    have hq_pos : 0 < α + 1 := by linarith
    have hq3 : α + 1 < 3 := by linarith
    have hq_pos2 : 0 < α + 2 := by linarith
    -- integral identity and norm bound
    have hL1 : Integrable (fun y : Pos => gaussPos y • DKsmooth α (x0 + h - y))
        volume := gaussFieldDeriv_integrand_integrable hα1 hα2 (x0 + h)
    have hL0 : Integrable (fun y : Pos => gaussPos y • DKsmooth α (x0 - y))
        volume := gaussFieldDeriv_integrand_integrable hα1 hα2 x0
    have hDint : Integrable (fun y : Pos => gaussPos y • D y) volume := by
      refine (hL1.sub hL0).congr (Filter.Eventually.of_forall fun y => ?_)
      change gaussPos y • DKsmooth α (x0 + h - y) - gaussPos y • DKsmooth α (x0 - y) =
        gaussPos y • D y
      simp only [D]
      rw [smul_sub]
    have hgint : Integrable g volume := by
      have h := hDint.norm
      refine h.congr (Filter.Eventually.of_forall fun y => ?_)
      change ‖gaussPos y • D y‖ = gaussPos y * ‖D y‖
      rw [norm_smul, Real.norm_of_nonneg (gaussPos_nonneg y)]
    have hId : gaussFieldDeriv α (x0 + h) - gaussFieldDeriv α x0 =
        ∫ y : Pos, gaussPos y • D y := by
      unfold gaussFieldDeriv
      rw [← integral_sub hL1 hL0]
      apply integral_congr_ae
      filter_upwards with y
      simp only [D]
      rw [smul_sub]
    -- near bound on A
    have hnear_g : ∀ y ∈ A, g y ≤
        gaussPos y * ‖DKsmooth α (x0 + h - y)‖ + gaussPos y * ‖DKsmooth α (x0 - y)‖ := by
      intro y hy
      dsimp [g, D]
      have hg := gaussPos_nonneg y
      have htri := norm_sub_le (DKsmooth α (x0 + h - y)) (DKsmooth α (x0 - y))
      calc gaussPos y * ‖DKsmooth α (x0 + h - y) - DKsmooth α (x0 - y)‖
          ≤ gaussPos y * (‖DKsmooth α (x0 + h - y)‖ + ‖DKsmooth α (x0 - y)‖) :=
            mul_le_mul_of_nonneg_left htri hg
        _ = gaussPos y * ‖DKsmooth α (x0 + h - y)‖ +
              gaussPos y * ‖DKsmooth α (x0 - y)‖ := by ring
    have hA_sub1 : A ⊆ Metric.ball (x0 + h) (4 * r) := by
      intro y hy
      have hyx : ‖y - x0‖ < 3 * r := by simpa [A, Metric.mem_ball, dist_eq_norm] using hy
      have hrew : y - (x0 + h) = (y - x0) - h := by abel
      rw [Metric.mem_ball, dist_eq_norm, hrew]
      have hle := norm_sub_le (y - x0) h
      have hh : ‖h‖ = r := rfl
      rw [hh] at hle
      linarith
    have hnear1 : (∫ y in A, gaussPos y * ‖DKsmooth α (x0 + h - y)‖
        ∂(volume : Measure Pos)) ≤
        M * ((2 + α) * (4 * Real.pi * (4 * r) ^ (2 - α) / (2 - α))) := by
      have hmono : (∫ y in A, gaussPos y * ‖DKsmooth α (x0 + h - y)‖
          ∂(volume : Measure Pos)) ≤
          ∫ y in Metric.ball (x0 + h) (4 * r),
            gaussPos y * ‖DKsmooth α ((x0 + h) - y)‖ ∂(volume : Measure Pos) := by
        refine setIntegral_mono_set
          (integrable_gaussPos_mul_normDK hα1 hα2 (x0 + h)).integrableOn
          (Filter.Eventually.of_forall fun y => mul_nonneg (gaussPos_nonneg y) (norm_nonneg _))
          (Filter.Eventually.of_forall fun y hy => hA_sub1 hy)
      exact hmono.trans (setIntegral_ball_gaussPos_normDK_le hα1 hα2 (x0 + h) (by positivity))
    have hnear2 : (∫ y in A, gaussPos y * ‖DKsmooth α (x0 - y)‖
        ∂(volume : Measure Pos)) ≤
        M * ((2 + α) * (4 * Real.pi * (3 * r) ^ (2 - α) / (2 - α))) := by
      have hsub : A = Metric.ball x0 (3 * r) := rfl
      rw [hsub]
      exact setIntegral_ball_gaussPos_normDK_le hα1 hα2 x0 (by positivity)
    have hnear : (∫ y in A, g y ∂(volume : Measure Pos)) ≤
        M * ((2 + α) * (4 * Real.pi * (4 * r) ^ (2 - α) / (2 - α))) +
          M * ((2 + α) * (4 * Real.pi * (3 * r) ^ (2 - α) / (2 - α))) := by
      have hmono : (∫ y in A, g y ∂(volume : Measure Pos)) ≤
          ∫ y in A, (gaussPos y * ‖DKsmooth α (x0 + h - y)‖ +
            gaussPos y * ‖DKsmooth α (x0 - y)‖) ∂(volume : Measure Pos) := by
        refine setIntegral_mono_on hgint.integrableOn ?_ hAmeas ?_
        · refine ((integrable_gaussPos_mul_normDK hα1 hα2 (x0 + h)).add
            (integrable_gaussPos_mul_normDK hα1 hα2 x0)).integrableOn
        · intro y hy
          exact hnear_g y hy
      have hsum : (∫ y in A, (gaussPos y * ‖DKsmooth α (x0 + h - y)‖ +
            gaussPos y * ‖DKsmooth α (x0 - y)‖) ∂(volume : Measure Pos)) =
          (∫ y in A, gaussPos y * ‖DKsmooth α (x0 + h - y)‖ ∂(volume : Measure Pos)) +
          (∫ y in A, gaussPos y * ‖DKsmooth α (x0 - y)‖ ∂(volume : Measure Pos)) := by
        have h1 : IntegrableOn (fun y : Pos => gaussPos y * ‖DKsmooth α (x0 + h - y)‖)
            A volume := (integrable_gaussPos_mul_normDK hα1 hα2 (x0 + h)).integrableOn
        have h2 : IntegrableOn (fun y : Pos => gaussPos y * ‖DKsmooth α (x0 - y)‖)
            A volume := (integrable_gaussPos_mul_normDK hα1 hα2 x0).integrableOn
        exact integral_add h1 h2
      calc (∫ y in A, g y ∂(volume : Measure Pos))
          ≤ ∫ y in A, (gaussPos y * ‖DKsmooth α (x0 + h - y)‖ +
              gaussPos y * ‖DKsmooth α (x0 - y)‖) ∂(volume : Measure Pos) := hmono
        _ = (∫ y in A, gaussPos y * ‖DKsmooth α (x0 + h - y)‖ ∂(volume : Measure Pos)) +
              (∫ y in A, gaussPos y * ‖DKsmooth α (x0 - y)‖ ∂(volume : Measure Pos)) := hsum
        _ ≤ _ := add_le_add hnear1 hnear2
    -- far bound on Aᶜ
    have hpoint_far : ∀ y ∈ Aᶜ, g y ≤ Clip * r * F y := by
      intro y hy
      have hdist : 3 * r ≤ ‖x0 - y‖ := by
        have hnot : ¬ dist y x0 < 3 * r := by simpa [A, Metric.mem_ball] using hy
        have hge : 3 * r ≤ dist y x0 := le_of_not_gt hnot
        simpa [dist_eq_norm, norm_sub_rev] using hge
      set a : Pos := x0 - y
      have ha_norm : ‖a‖ = ‖x0 - y‖ := rfl
      have ha_ne : a ≠ 0 := by
        intro h0
        have hnav : ‖a‖ = 0 := by rw [h0, norm_zero]
        linarith
      have hw3 : ‖h‖ ≤ ‖a‖ / 3 := by
        have hhr : ‖h‖ = r := rfl
        rw [ha_norm, hhr]
        linarith
      have hah_ne : a + h ≠ 0 := by
        intro h0
        have ha_neg : a = -h := by
          rw [eq_neg_iff_add_eq_zero]
          exact h0
        have hnorm_eq : ‖a‖ = ‖h‖ := by rw [ha_neg, norm_neg]
        have hdist_r : 3 * r ≤ r := by
          have hhr : ‖h‖ = r := rfl
          simpa [hnorm_eq, hhr] using hdist
        linarith
      have hsum_eq : a + h = x0 + h - y := by dsimp [a]; abel
      have hDK1 : DKsmooth α (x0 + h - y) = fderiv ℝ (rieszKernel α) (a + h) := by
        rw [← hsum_eq]
        exact DKsmooth_of_ne_zero hah_ne
      have hDK0 : DKsmooth α (x0 - y) = fderiv ℝ (rieszKernel α) a :=
        DKsmooth_of_ne_zero ha_ne
      have hlip := hClip (a := a) (w := h) ha_ne hw3
      have hDnorm : ‖D y‖ ≤ Clip * ‖a‖ ^ (-(α + 2)) * r := by
        dsimp [D]
        rw [hDK1, hDK0]
        exact hlip
      dsimp [g, F]
      have hg := gaussPos_nonneg y
      calc gaussPos y * ‖D y‖
          ≤ gaussPos y * (Clip * ‖a‖ ^ (-(α + 2)) * r) :=
            mul_le_mul_of_nonneg_left hDnorm hg
        _ = Clip * r * (gaussPos y * ‖x0 - y‖ ^ (-(α + 2))) := by
            have han : ‖a‖ = ‖x0 - y‖ := rfl
            rw [han]; ring
    have hFint : IntegrableOn F Aᶜ volume := by
      have hbase : IntegrableOn F {y : Pos | 3 * r ≤ ‖x0 - y‖} volume :=
        integrableOn_gaussPos_mul_rpow_ge x0 hq_pos2 (by positivity)
      refine hbase.mono_set ?_
      intro y hy
      have hnot : ¬ dist y x0 < 3 * r := by simpa [A, Metric.mem_ball] using hy
      have hge : 3 * r ≤ dist y x0 := le_of_not_gt hnot
      show 3 * r ≤ ‖x0 - y‖
      simpa [dist_eq_norm, norm_sub_rev] using hge
    have hfar_mono : (∫ y in Aᶜ, g y ∂(volume : Measure Pos)) ≤
        ∫ y in Aᶜ, Clip * r * F y ∂(volume : Measure Pos) := by
      refine setIntegral_mono_on hgint.integrableOn (hFint.const_mul (Clip * r))
        (MeasurableSet.compl hAmeas) ?_
      intro y hy
      have := hpoint_far y hy
      linarith
    have hconst : (∫ y in Aᶜ, Clip * r * F y ∂(volume : Measure Pos)) =
        Clip * r * (∫ y in Aᶜ, F y ∂(volume : Measure Pos)) := by
      rw [integral_const_mul]
    have hFbound := setIntegral_gaussPos_mul_rpow_compl_ball_le x0
      (q := α + 2) hq_pos2 (by linarith) hr0 hr1
    have hFbound' : (∫ y in Aᶜ, F y ∂(volume : Measure Pos)) ≤
        C1 * r ^ (1 - α) + 1 := by
      have hexp : 3 - (α + 2) = 1 - α := by ring
      have hden : α + 2 - 3 = α - 1 := by ring
      have h := hFbound
      rw [hexp, hden] at h
      calc (∫ y in Aᶜ, F y ∂(volume : Measure Pos))
          ≤ gaussPos 0 * (4 * Real.pi *
              ((3 / 2 : ℝ) ^ (1 - α) * r ^ (1 - α)) / (α - 1)) + 1 := by
            simpa [F, A] using h
        _ = C1 * r ^ (1 - α) + 1 := by
            dsimp [C1, M]
            ring
    -- combine
    have hsplit : (∫ y : Pos, gaussPos y * ‖D y‖ ∂(volume : Measure Pos)) =
        (∫ y in A, g y ∂(volume : Measure Pos)) +
          (∫ y in Aᶜ, g y ∂(volume : Measure Pos)) :=
      (integral_add_compl (μ := volume) (s := A) (f := g) hAmeas hgint).symm
    have hrpow4 : (4 * r) ^ (2 - α) = (4 : ℝ) ^ (2 - α) * r ^ (2 - α) :=
      Real.mul_rpow (by norm_num) (norm_nonneg h)
    have hrpow3 : (3 * r) ^ (2 - α) = (3 : ℝ) ^ (2 - α) * r ^ (2 - α) :=
      Real.mul_rpow (by norm_num) (norm_nonneg h)
    have hpowmul : r ^ (1 - α) * r = r ^ (2 - α) := by
      calc r ^ (1 - α) * r = r ^ (1 - α) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ (1 - α + 1) := (Real.rpow_add hr0 _ _).symm
        _ = r ^ (2 - α) := by congr 1; ring
    have hr_le_rpow : r ≤ r ^ (2 - α) := by
      have hle1 : r ≤ 1 := by linarith
      have hexp : 2 - α ≤ 1 := by linarith
      have h := Real.rpow_le_rpow_of_exponent_ge hr0 hle1 hexp
      simpa [Real.rpow_one] using h
    have hnear_eq : M * ((2 + α) * (4 * Real.pi * (4 * r) ^ (2 - α) / (2 - α))) +
          M * ((2 + α) * (4 * Real.pi * (3 * r) ^ (2 - α) / (2 - α))) =
        (Cn1 + Cn2) * r ^ (2 - α) := by
      rw [hrpow4, hrpow3]
      dsimp [Cn1, Cn2]
      ring
    have hfar_eq : Clip * r * (C1 * r ^ (1 - α) + 1) =
        Clip * C1 * r ^ (2 - α) + Clip * r := by
      calc Clip * r * (C1 * r ^ (1 - α) + 1)
          = Clip * C1 * (r ^ (1 - α) * r) + Clip * r := by ring
        _ = Clip * C1 * r ^ (2 - α) + Clip * r := by rw [hpowmul]
    have hfar_le : Clip * r * (C1 * r ^ (1 - α) + 1) ≤
        (Clip * C1 + Clip) * r ^ (2 - α) := by
      rw [hfar_eq]
      have h1 : Clip * r ≤ Clip * r ^ (2 - α) :=
        mul_le_mul_of_nonneg_left hr_le_rpow hClip0
      calc Clip * C1 * r ^ (2 - α) + Clip * r
          ≤ Clip * C1 * r ^ (2 - α) + Clip * r ^ (2 - α) :=
            add_le_add (le_refl _) h1
        _ = (Clip * C1 + Clip) * r ^ (2 - α) := by ring
    calc ‖gaussFieldDeriv α (x0 + h) - gaussFieldDeriv α x0‖
        = ‖∫ y : Pos, gaussPos y • D y ∂(volume : Measure Pos)‖ := by rw [hId]
      _ ≤ ∫ y : Pos, ‖gaussPos y • D y‖ ∂(volume : Measure Pos) :=
          norm_integral_le_integral_norm _
      _ = ∫ y : Pos, gaussPos y * ‖D y‖ ∂(volume : Measure Pos) := by
          apply integral_congr_ae
          filter_upwards with y
          rw [norm_smul, Real.norm_of_nonneg (gaussPos_nonneg y)]
      _ = (∫ y in A, g y ∂(volume : Measure Pos)) +
            (∫ y in Aᶜ, g y ∂(volume : Measure Pos)) := hsplit
      _ ≤ ((Cn1 + Cn2) * r ^ (2 - α)) +
            ((Clip * C1 + Clip) * r ^ (2 - α)) := by
          apply add_le_add
          · rw [← hnear_eq]
            exact hnear
          · calc (∫ y in Aᶜ, g y ∂(volume : Measure Pos))
                ≤ Clip * r * (∫ y in Aᶜ, F y ∂(volume : Measure Pos)) := by
                  rw [← hconst]
                  exact hfar_mono
              _ ≤ Clip * r * (C1 * r ^ (1 - α) + 1) := by
                  exact mul_le_mul_of_nonneg_left hFbound'
                    (mul_nonneg hClip0 (norm_nonneg h))
              _ ≤ (Clip * C1 + Clip) * r ^ (2 - α) := hfar_le
      _ = (Cn1 + Cn2 + Clip * C1 + Clip) * ‖h‖ ^ (2 - α) := by ring


end S5Counterexample
