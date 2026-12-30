module

public import RieszChaos.ProofsB.SoftReverse.SdfjMain

/-! # GOAL 1: `sdfj_diff`, the comparison of the two-time integrals of `sdyW` and `W0`

For `0 ≤ t ≤ u ≤ T`, `|∫ F_t F_u - ∫ G_t G_u| ≤ C₃ t (1 + √d (1 + log(1/d)))` with `C₃` depending only on
`C` and `C₁`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

theorem sdfj_diff (C C₁ : ℝ) : ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ)
    (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ W0 : ℝ → Phase → Phase → ℝ,
      Measurable (fun q : ℝ × (Phase × Phase) => W0 q.1 q.2.1 q.2.2) →
      (∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
        |sdyW χ d g Φ s z z' - W0 s z z'| ≤
          C₁ * (d * sdyE 3 d (sdyX Φ s z z') + Real.sqrt d * sdyE 2 d (sdyX Φ s z z')
            + Real.sqrt d)) →
      ∀ t u : ℝ, 0 ≤ t → t ≤ u → u ≤ T →
        |(∫ p, sdfj_F (sdyW χ d g Φ) t p * sdfj_F (sdyW χ d g Φ) u p
            ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0)))
          - ∫ p, sdfj_F W0 t p * sdfj_F W0 u p ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))|
        ≤ C₃ * t * (1 + Real.sqrt d * (1 + Real.log (1 / d))) := by
  obtain ⟨c0, hc0, hF⟩ := sdfj_F_bound C
  obtain ⟨Kc, hKc, hcr⟩ := sdfj_cross C
  obtain ⟨KA, hKA, hAi⟩ := sdfj_A_int C
  obtain ⟨KB, hKB, hBi⟩ := sdfj_B_int C
  have hC1 : 0 ≤ |C₁| := abs_nonneg C₁
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = c0 + 2 * |C₁| := ⟨_, rfl⟩
  have hc : 0 ≤ c := by rw [hc_def]; linarith
  have hcle : c0 ≤ c := by rw [hc_def]; linarith
  have hc2le : 2 * |C₁| ≤ c := by rw [hc_def]; linarith
  obtain ⟨K₀, hK₀_def⟩ : ∃ K₀ : ℝ, K₀ = Kc + KA + KB + 1 := ⟨_, rfl⟩
  have hK₀c : Kc ≤ K₀ := by rw [hK₀_def]; linarith
  have hK₀A : KA ≤ K₀ := by rw [hK₀_def]; linarith
  have hK₀B : KB ≤ K₀ := by rw [hK₀_def]; linarith
  have hK₀1 : 1 ≤ K₀ := by rw [hK₀_def]; linarith
  have hK₀0 : 0 ≤ K₀ := by linarith
  refine ⟨2 * c ^ 2 * (15 * K₀), mul_nonneg (by positivity) (by linarith), ?_⟩
  intro d T χ g Φ hD W0 hW0m hR t u ht htu huT
  have hd := hD.d_pos
  have hd1 := hD.d_le
  have hT1 : T ≤ 1 := sdt_T_le_one hD
  have htT : t ≤ T := htu.trans huT
  have hu0 : 0 ≤ u := ht.trans htu
  have hu1 : u ≤ 1 := huT.trans hT1
  have hμ : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  have hsq0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
  have hsq1 : Real.sqrt d ≤ 1 := Real.sqrt_le_one.mpr hd1
  have hR' : ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      |sdyW χ d g Φ s z z' - W0 s z z'| ≤
        |C₁| * (d * sdyE 3 d (sdyX Φ s z z') + Real.sqrt d * sdyE 2 d (sdyX Φ s z z')
          + Real.sqrt d) := by
    intro s hs z z'
    refine (hR s hs z z').trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) ?_)
    have h1 := mul_nonneg hd.le (sdfj_E_nonneg 3 d hd (sdyX Φ s z z'))
    have h2 := mul_nonneg hsq0 (sdfj_E_nonneg 2 d hd (sdyX Φ s z z'))
    linarith
  obtain ⟨x1, x2, x3, x4⟩ := hcr d T χ g Φ hD t u ht htu huT
  have y1 := hAi d T χ g Φ hD t ht htT
  have y2 := hAi d T χ g Φ hD u hu0 huT
  have y3 := hBi d T χ g Φ hD t ht htT
  have y4 := hBi d T χ g Φ hD u hu0 huT
  have hAt := sdfj_A_bdd hD.frame hd ht htT
  have hAu := sdfj_A_bdd hD.frame hd hu0 huT
  have hBt := sdfj_B_bdd hD.frame hd ht htT
  have hBu := sdfj_B_bdd hD.frame hd hu0 huT
  -- nonnegativity and comparison facts (pointwise)
  have hQnn : ∀ v : ℝ, 0 ≤ v → ∀ p : Phase × Phase, 0 ≤ sdfj_Q d Φ v p := fun v hv p =>
    add_nonneg (sdfj_A_nonneg Φ hd hv p) hv
  have hPnn : ∀ v : ℝ, 0 ≤ v → ∀ p : Phase × Phase, 0 ≤ sdfj_P d Φ v p := fun v hv p =>
    add_nonneg (sdfj_B_nonneg Φ hd hv p) (mul_nonneg hsq0 (hQnn v hv p))
  have hHnn : ∀ v : ℝ, 0 ≤ v → ∀ p : Phase × Phase, 0 ≤ sdfj_H d Φ v p := fun v hv p =>
    add_nonneg (add_nonneg (sdfj_B_nonneg Φ hd hv p) (sdfj_A_nonneg Φ hd hv p)) zero_le_one
  have hQH : ∀ p : Phase × Phase, sdfj_Q d Φ u p ≤ sdfj_H d Φ u p := fun p => by
    unfold sdfj_Q sdfj_H
    linarith [sdfj_B_nonneg Φ hd hu0 p]
  have hPH : ∀ p : Phase × Phase, sdfj_P d Φ u p ≤ sdfj_H d Φ u p := fun p => by
    unfold sdfj_P sdfj_H
    have h1 : Real.sqrt d * (sdfj_A d Φ u p + u) ≤ sdfj_A d Φ u p + u :=
      mul_le_of_le_one_left (add_nonneg (sdfj_A_nonneg Φ hd hu0 p) hu0) hsq1
    linarith
  -- pointwise F and G bounds
  have hFt : ∀ p, |sdfj_F (sdyW χ d g Φ) t p| ≤ c * sdfj_Q d Φ t p := fun p => by
    have h := hF d T χ g Φ hD t ht htT p
    have hQ := hQnn t ht p
    unfold sdfj_Q
    unfold sdfj_Q at hQ
    nlinarith [mul_le_mul_of_nonneg_right hcle hQ]
  have hFu : ∀ p, |sdfj_F (sdyW χ d g Φ) u p| ≤ c * sdfj_H d Φ u p := fun p => by
    have h := hF d T χ g Φ hD u hu0 huT p
    have h2 : sdfj_A d Φ u p + u ≤ sdfj_H d Φ u p := by
      have := hQH p
      unfold sdfj_Q at this
      exact this
    have h3 : c0 * (sdfj_A d Φ u p + u) ≤ c * sdfj_H d Φ u p :=
      (mul_le_mul_of_nonneg_left h2 hc0).trans
        (mul_le_mul_of_nonneg_right hcle (hHnn u hu0 p))
    linarith
  have hFGt : ∀ p, |sdfj_F (sdyW χ d g Φ) t p - sdfj_F W0 t p| ≤ c * sdfj_P d Φ t p := fun p => by
    have h := sdfj_FG_bound hD W0 hW0m hR' hC1 ht htT p
    unfold sdfj_P
    exact h.trans (mul_le_mul_of_nonneg_right hc2le (by
      have := hPnn t ht p; unfold sdfj_P at this; exact this))
  have hFGu : ∀ p, |sdfj_F (sdyW χ d g Φ) u p - sdfj_F W0 u p| ≤ c * sdfj_P d Φ u p := fun p => by
    have h := sdfj_FG_bound hD W0 hW0m hR' hC1 hu0 huT p
    unfold sdfj_P
    exact h.trans (mul_le_mul_of_nonneg_right hc2le (by
      have := hPnn u hu0 p; unfold sdfj_P at this; exact this))
  -- the pointwise product bound
  have hpt : ∀ p : Phase × Phase, |sdfj_F (sdyW χ d g Φ) t p * sdfj_F (sdyW χ d g Φ) u p
      - sdfj_F W0 t p * sdfj_F W0 u p|
      ≤ 2 * c ^ 2 * (sdfj_Q d Φ t p * sdfj_P d Φ u p + sdfj_P d Φ t p * sdfj_H d Φ u p) :=
    fun p => sdfj_alg _ _ _ _ _ _ _ (sdfj_H d Φ t p) (sdfj_H d Φ u p) c hc
      (hQnn t ht p) (hPnn t ht p) (hPnn u hu0 p) (hFt p) (hFu p) (hFGt p) (hFGu p) (hPH p)
  -- Bdd facts
  have hQb : sdfj_Bdd (sdfj_Q d Φ t) := sdfj_Bdd_add hAt (sdfj_Bdd_const t)
  have hQbu : sdfj_Bdd (sdfj_Q d Φ u) := sdfj_Bdd_add hAu (sdfj_Bdd_const u)
  have hPb_t : sdfj_Bdd (sdfj_P d Φ t) :=
    sdfj_Bdd_add hBt (sdfj_Bdd_smul _ (sdfj_Bdd_add hAt (sdfj_Bdd_const t)))
  have hPb_u : sdfj_Bdd (sdfj_P d Φ u) :=
    sdfj_Bdd_add hBu (sdfj_Bdd_smul _ (sdfj_Bdd_add hAu (sdfj_Bdd_const u)))
  have hHb_u : sdfj_Bdd (sdfj_H d Φ u) :=
    sdfj_Bdd_add (sdfj_Bdd_add hBu hAu) (sdfj_Bdd_const 1)
  have hFmt := sdfj_meas_F (sdyW χ d g Φ) (sdk_W_jointCont hD) ht htT
  have hFmu := sdfj_meas_F (sdyW χ d g Φ) (sdk_W_jointCont hD) hu0 huT
  have hGmt := sdfj_meas_F0 W0 hW0m ht
  have hGmu := sdfj_meas_F0 W0 hW0m hu0
  have bFt : sdfj_Bdd (sdfj_F (sdyW χ d g Φ) t) :=
    sdfj_Bdd_of_le hFmt (fun p => (hFt p).trans (le_abs_self _)) (sdfj_Bdd_smul c hQb)
  have bFu : sdfj_Bdd (sdfj_F (sdyW χ d g Φ) u) :=
    sdfj_Bdd_of_le hFmu (fun p => (hFu p).trans (le_abs_self _)) (sdfj_Bdd_smul c hHb_u)
  have bGt : sdfj_Bdd (sdfj_F W0 t) := by
    refine sdfj_Bdd_of_le hGmt (g := fun p => c * sdfj_Q d Φ t p + c * sdfj_P d Φ t p) ?_
      (sdfj_Bdd_add (sdfj_Bdd_smul c hQb) (sdfj_Bdd_smul c hPb_t))
    intro p
    have e := abs_sub (sdfj_F (sdyW χ d g Φ) t p) (sdfj_F (sdyW χ d g Φ) t p - sdfj_F W0 t p)
    rw [sub_sub_cancel] at e
    have := hFt p
    have := hFGt p
    exact (by linarith : |sdfj_F W0 t p| ≤ c * sdfj_Q d Φ t p + c * sdfj_P d Φ t p).trans
      (le_abs_self _)
  have bGu : sdfj_Bdd (sdfj_F W0 u) := by
    refine sdfj_Bdd_of_le hGmu (g := fun p => c * sdfj_H d Φ u p + c * sdfj_P d Φ u p) ?_
      (sdfj_Bdd_add (sdfj_Bdd_smul c hHb_u) (sdfj_Bdd_smul c hPb_u))
    intro p
    have e := abs_sub (sdfj_F (sdyW χ d g Φ) u p) (sdfj_F (sdyW χ d g Φ) u p - sdfj_F W0 u p)
    rw [sub_sub_cancel] at e
    have := hFu p
    have := hFGu p
    exact (by linarith : |sdfj_F W0 u p| ≤ c * sdfj_H d Φ u p + c * sdfj_P d Φ u p).trans
      (le_abs_self _)
  have bprod := sdfj_Bdd_mul bFt bFu
  have bGprod := sdfj_Bdd_mul bGt bGu
  have hsub := integral_sub (μ := (vlasovMeasure g 0).prod (vlasovMeasure g 0))
    (sdfj_integrable bprod) (sdfj_integrable bGprod)
  have hint2 : Integrable (fun p : Phase × Phase =>
      2 * c ^ 2 * (sdfj_Q d Φ t p * sdfj_P d Φ u p + sdfj_P d Φ t p * sdfj_H d Φ u p))
      ((vlasovMeasure g 0).prod (vlasovMeasure g 0)) :=
    sdfj_integrable (sdfj_Bdd_smul _ (sdfj_Bdd_add (sdfj_Bdd_mul hQb hPb_u)
      (sdfj_Bdd_mul hPb_t hHb_u)))
  have hnorm := norm_integral_le_of_norm_le hint2
    (ae_of_all _ (fun p => by rw [Real.norm_eq_abs]; exact hpt p))
  have hsplit : ∫ p, 2 * c ^ 2 * (sdfj_Q d Φ t p * sdfj_P d Φ u p
      + sdfj_P d Φ t p * sdfj_H d Φ u p) ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))
      = 2 * c ^ 2 * (∫ p, sdfj_Q d Φ t p * sdfj_P d Φ u p
          ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))
        + ∫ p, sdfj_P d Φ t p * sdfj_H d Φ u p
          ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))) := by
    rw [integral_const_mul, sdfj_int_add (sdfj_Bdd_mul hQb hPb_u) (sdfj_Bdd_mul hPb_t hHb_u)]
  obtain ⟨h6, h9⟩ := sdfj_QP_le hd hd1 ht htu hu1 hKc hKA hKB hK₀c hK₀A hK₀B hK₀1 hμ
    hAt hAu hBt hBu x1 x2 x3 x4 y1 y2 y3 y4
  rw [Real.norm_eq_abs] at hnorm
  calc |∫ p, sdfj_F (sdyW χ d g Φ) t p * sdfj_F (sdyW χ d g Φ) u p
            ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))
          - ∫ p, sdfj_F W0 t p * sdfj_F W0 u p ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))|
      = |∫ p, (sdfj_F (sdyW χ d g Φ) t p * sdfj_F (sdyW χ d g Φ) u p
          - sdfj_F W0 t p * sdfj_F W0 u p) ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))| := by
        rw [hsub]
    _ ≤ 2 * c ^ 2 * (6 * K₀ * t * (1 + Real.sqrt d * (1 + Real.log (1 / d)))
          + 9 * K₀ * t * (1 + Real.sqrt d * (1 + Real.log (1 / d)))) := by
        refine hnorm.trans ?_
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (add_le_add h6 h9) (by positivity)
    _ = 2 * c ^ 2 * (15 * K₀) * t * (1 + Real.sqrt d * (1 + Real.log (1 / d))) := by ring

end RieszChaos.ProofsB
