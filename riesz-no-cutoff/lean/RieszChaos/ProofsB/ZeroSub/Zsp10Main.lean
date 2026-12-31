module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.ProofsB.ZeroSub.Zsp9Ibp
public import RieszChaos.ProofsB.ZeroSub.Zsp9Aux
public import RieszChaos.ProofsB.ZeroSub.Zsp2RegA
public import RieszChaos.Proofs.BeApply
public import RieszChaos.Proofs.BeKernel

/-! # L10 `zsp_10_static_bdd`: static estimate for kernels bounded with their velocity gradient -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- Short-range row bound from the spatial weight bound of a one-particle measure. -/
theorem zsp10_Ks_row (hα : IsRieszExponent α) (hα2 : α ≤ 2) {μ : Measure Phase} {c : ℝ≥0∞}
    (hw : ∀ g : Pos → ℝ≥0∞, Measurable g → ∀ x : Pos,
      (∫⁻ w, g (x - w.1) ∂μ) ≤ c * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : Pos) :
    (∫⁻ w, ENNReal.ofReal ‖bkKs α δ (x - w.1)‖ ∂μ) ≤
      c * (∫⁻ x in Metric.ball (0 : Pos) 2, ENNReal.ofReal (‖x‖ ^ (-α))) * ENNReal.ofReal δ := by
  refine (hw _ (bk_Ks_measurable α δ) x).trans ?_
  have hpt : ∀ y : Pos, ENNReal.ofReal ‖bkKs α δ (x - y)‖ * ENNReal.ofReal (bkA y) ≤
      bkBall α δ (x - y) := by
    intro y
    calc ENNReal.ofReal ‖bkKs α δ (x - y)‖ * ENNReal.ofReal (bkA y)
        ≤ bkBall α δ (x - y) * 1 :=
          mul_le_mul' (bk_Ks_le_ball hα δ (x - y)) (ENNReal.ofReal_le_one.2 (bkA_le_one y))
      _ = bkBall α δ (x - y) := mul_one _
  calc c * ∫⁻ y, ENNReal.ofReal ‖bkKs α δ (x - y)‖ * ENNReal.ofReal (bkA y)
      ≤ c * ∫⁻ y, bkBall α δ (x - y) := mul_le_mul_of_nonneg_left (lintegral_mono hpt) zero_le
    _ = c * ∫⁻ u, bkBall α δ u := by
        rw [lintegral_sub_left_eq_self (μ := (volume : Measure Pos)) (bkBall α δ) x]
    _ ≤ c * (ENNReal.ofReal δ * ∫⁻ x in Metric.ball (0 : Pos) 2,
          ENNReal.ofReal (‖x‖ ^ (-α))) :=
        mul_le_mul_of_nonneg_left (bk_ball_lintegral hα hα2 hδ hδ1) zero_le
    _ = c * (∫⁻ x in Metric.ball (0 : Pos) 2, ENNReal.ofReal (‖x‖ ^ (-α))) * ENNReal.ofReal δ := by
        ring

/-- Long-range row bound from the spatial weight bound of a one-particle measure. -/
theorem zsp10_Kb_row (hα : IsRieszExponent α) (hα2 : α ≤ 2) {μ : Measure Phase} {c : ℝ≥0∞}
    (hw : ∀ g : Pos → ℝ≥0∞, Measurable g → ∀ x : Pos,
      (∫⁻ w, g (x - w.1) ∂μ) ≤ c * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : Pos) :
    (∫⁻ w, ENNReal.ofReal (‖bkKb α δ (x - w.1)‖ ^ 2) ∂μ) ≤
      c * ((∫⁻ x, bkOutW x) + ∫⁻ y, ENNReal.ofReal (bkA y)) * ENNReal.ofReal δ⁻¹ := by
  refine (hw _ (bk_Kb_measurable α δ) x).trans ?_
  have hpt : ∀ y : Pos, ENNReal.ofReal (‖bkKb α δ (x - y)‖ ^ 2) * ENNReal.ofReal (bkA y) ≤
      bkAnn δ (x - y) + ENNReal.ofReal (bkA y) := by
    intro y
    calc ENNReal.ofReal (‖bkKb α δ (x - y)‖ ^ 2) * ENNReal.ofReal (bkA y)
        ≤ (bkAnn δ (x - y) + bkOut (x - y)) * ENNReal.ofReal (bkA y) :=
          mul_le_mul' (bk_Kb_sq_le hα hα2 hδ (x - y)) le_rfl
      _ = bkAnn δ (x - y) * ENNReal.ofReal (bkA y) + bkOut (x - y) * ENNReal.ofReal (bkA y) :=
          add_mul _ _ _
      _ ≤ bkAnn δ (x - y) + ENNReal.ofReal (bkA y) :=
          add_le_add (mul_le_of_le_one_right zero_le
              (ENNReal.ofReal_le_one.2 (bkA_le_one y)))
            (mul_le_of_le_one_left zero_le (bkOut_le_one _))
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal δ⁻¹ := by
    have : 1 ≤ δ⁻¹ := by
      have := one_div_le_one_div_of_le hδ hδ1
      simpa using this
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal this
  have hmeasA : Measurable (fun y : Pos => bkAnn δ (x - y)) :=
    (bkAnn_measurable δ).comp (measurable_const.sub measurable_id)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((lintegral_mono hpt).trans ?_) zero_le
  rw [lintegral_add_left hmeasA,
    lintegral_sub_left_eq_self (μ := (volume : Measure Pos)) (bkAnn δ) x, add_mul]
  exact add_le_add ((bk_annulus_lintegral hδ hδ1).trans_eq (mul_comm _ _))
    (le_mul_of_one_le_right zero_le hone)

/-- L10. Model: `Proofs/BeApply` (`be_bsData`, `be_static`), `BeApplyKer`; `bs_error_L1`,
`bs_err_spec`, `bs_err_integrable` are reused as they are. -/
theorem zsp_10_static_bdd (hα1 : 1 < α) (hα2 : α ≤ maxSubcriticalAlpha) (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) (D : LinearisedData α T f) (hb : ZspBasic D F)
    (hi : ZspStaticIbp α T F) :
    ZspStaticBdd α T F := by
  have hα : IsRieszExponent α :=
    ⟨hα1, lt_of_le_of_lt hα2 (by unfold maxSubcriticalAlpha; norm_num)⟩
  have hα2' : α ≤ 2 := le_trans hα2 (by unfold maxSubcriticalAlpha; norm_num)
  obtain ⟨M, hM0, hI⟩ := hi
  obtain ⟨CE, hCE, hE⟩ := H.field
  obtain ⟨c, hc, hwt⟩ := hb.weight 0 le_rfl one_pos
  obtain ⟨CK, hCK, hKrow⟩ := zsp9_K_row hα
  set cs : ℝ≥0∞ := c * (∫⁻ x in Metric.ball (0 : Pos) 2, ENNReal.ofReal (‖x‖ ^ (-α))) with hcs
  set cb : ℝ≥0∞ := c * ((∫⁻ x, bkOutW x) + ∫⁻ y, ENNReal.ofReal (bkA y)) with hcb'
  have hcsT : cs ≠ ⊤ := (ENNReal.mul_lt_top hc (bk_ball_integral_lt_top hα)).ne
  have hcbT : cb ≠ ⊤ := (ENNReal.mul_lt_top hc (ENNReal.add_lt_top.2
    ⟨bk_outW_integral_lt_top, bkA_integral_lt_top⟩)).ne
  set A : ℝ := cs.toReal with hA
  set B : ℝ := cb.toReal with hB
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  set C' : ℝ := 2 * √(2 * (B + 4 * CE ^ 2)) + √(96 * B) + 12 * A + 5 * M with hC'
  have hC'0 : 0 ≤ C' := by
    have h1 := Real.sqrt_nonneg (2 * (B + 4 * CE ^ 2))
    have h2 := Real.sqrt_nonneg (96 * B)
    rw [hC']
    linarith
  refine ⟨C', hC'0, fun N hN s hsT Q W hW hsymm hQ hQb hcent n hn => ?_⟩
  have hs : s ∈ profileTimeInterval T := mem_profileTimeInterval_of_mem_processTimeInterval hsT
  have htr := H.trans N hN
  have hFpos : ∀ z, 0 < F N s z := htr.positive s hs
  have hFm : Measurable (F N s) := H.meas N s hs
  haveI hprob : IsProbabilityMeasure (vlasovMeasure (F N) s) := by
    have hZ := H.prob N s hs
    refine ⟨?_⟩
    unfold vlasovMeasure
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hZ.2.1 (Eventually.of_forall hZ.1), hZ.2.2,
      ENNReal.ofReal_one]
  have hw : ∀ g : Pos → ℝ≥0∞, Measurable g → ∀ x : Pos,
      (∫⁻ w, g (x - w.1) ∂(vlasovMeasure (F N) s)) ≤
        c * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) := by
    intro g hg x
    have h := (hwt N hN s hs).2 g hg x
    simpa only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] using h
  obtain ⟨_, _, hI1, hI2, hc1, hc2, hQTB, hP0B⟩ := hI N hN s hsT Q W hW hsymm hQ hQb hcent
  have hg0 := (hI N hN s hsT Q W hW hsymm hQ hQb hcent).1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  set δ : ℝ := (n : ℝ) ^ (-(3 / 4 : ℝ)) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hn0 _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have hKs : ∀ x : Pos, Integrable (fun w : Phase => ‖bkKs α δ (x - w.1)‖)
      (vlasovMeasure (F N) s) ∧
      ∫ w, ‖bkKs α δ (x - w.1)‖ ∂(vlasovMeasure (F N) s) ≤ A * δ := by
    intro x
    have h := be_integral_le_of_lintegral (μ := vlasovMeasure (F N) s)
      (G := fun w : Phase => ‖bkKs α δ (x - w.1)‖) (fun _ => norm_nonneg _)
      ((be_measurable_bkKs α δ).comp (measurable_const.sub measurable_fst)).norm.aestronglyMeasurable
      (ENNReal.mul_ne_top hcsT ENNReal.ofReal_ne_top)
      (zsp10_Ks_row hα hα2' hw hδ0 hδ1 x)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ0.le] at h
  have hKb : ∀ x : Pos, Integrable (fun w : Phase => ‖bkKb α δ (x - w.1)‖ ^ 2)
      (vlasovMeasure (F N) s) ∧
      ∫ w, ‖bkKb α δ (x - w.1)‖ ^ 2 ∂(vlasovMeasure (F N) s) ≤ B * δ⁻¹ := by
    intro x
    have h := be_integral_le_of_lintegral (μ := vlasovMeasure (F N) s)
      (G := fun w : Phase => ‖bkKb α δ (x - w.1)‖ ^ 2) (fun _ => by positivity)
      (((be_measurable_bkKb α δ).comp
        (measurable_const.sub measurable_fst)).norm.pow_const 2).aestronglyMeasurable
      (ENNReal.mul_ne_top hcbT ENNReal.ofReal_ne_top)
      (zsp10_Kb_row hα hα2' hw hδ0 hδ1 x)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hδ0.le)] at h
  have hKm : ∀ x : Pos, Measurable (fun w : Phase => rieszKernel α (x - w.1)) := fun x =>
    (pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)
  have hKl : ∀ x : Pos, (∫⁻ w, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖
      ∂(vlasovMeasure (F N) s)) ≤ c * CK := by
    intro x
    refine (hw (fun u => ENNReal.ofReal ‖rieszKernel α u‖)
      (pr_rieszKernel_measurable α).norm.ennreal_ofReal x).trans ?_
    exact mul_le_mul_of_nonneg_left (hKrow x) zero_le
  have hcCK : c * CK ≠ ⊤ := ENNReal.mul_ne_top hc.ne hCK
  have hKf_row : ∀ x : Pos, Integrable (fun w : Phase => rieszKernel α (x - w.1))
      (vlasovMeasure (F N) s) := fun x =>
    be_integrable_of_norm (hKm x).aestronglyMeasurable
      (be_integral_le_of_lintegral (μ := vlasovMeasure (F N) s)
        (G := fun w : Phase => ‖rieszKernel α (x - w.1)‖) (fun _ => norm_nonneg _)
        (hKm x).norm.aestronglyMeasurable hcCK (hKl x)).1
  have hKfm := be_meas_Kf α
  have hKsm := be_meas_Ks α δ
  have hKs_prod : Integrable (fun p : Phase × Phase => bkKs α δ (p.1.1 - p.2.1))
      ((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s)) := by
    refine be_integrable_prod_of_row (G := fun x y : Phase => bkKs α δ (x.1 - y.1)) hKsm
      (M := cs * ENNReal.ofReal δ) (ENNReal.mul_ne_top hcsT ENNReal.ofReal_ne_top) (fun x => ?_)
    exact zsp10_Ks_row hα hα2' hw hδ0 hδ1 x.1
  have hKf_prod : Integrable (fun p : Phase × Phase => rieszKernel α (p.1.1 - p.2.1))
      ((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s)) :=
    be_integrable_prod_of_row (G := fun x y : Phase => rieszKernel α (x.1 - y.1)) hKfm
      hcCK (fun x => hKl x.1)
  have hEm : Measurable (fun x : Pos => rieszField α (F N) s x) := H.field_meas N hN s hs
  have hψm : Measurable (fun z : Phase => velocityScore (F N) s z) := H.score_meas N hN s hs
  have hLm : Measurable (fun p : Phase × Phase => linearisedKernel α (F N) s p.1 p.2) := by
    unfold linearisedKernel linearisedForceKernel
    exact Measurable.inner (hψm.comp measurable_fst)
      (hKfm.sub (hEm.comp (measurable_fst.comp measurable_fst)))
  have hQTm : Measurable (fun p : Phase × Phase =>
      ∫ w, Q p.1 w * linearisedKernel α (F N) s w p.2 ∂(vlasovMeasure (F N) s)) := by
    have hq : Measurable (fun q : (Phase × Phase) × Phase => Q q.1.1 q.2) :=
      hQ.continuous.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hl : Measurable (fun q : (Phase × Phase) × Phase =>
        linearisedKernel α (F N) s q.2 q.1.2) :=
      Measurable.comp (g := fun p : Phase × Phase => linearisedKernel α (F N) s p.1 p.2)
        (f := fun q : (Phase × Phase) × Phase => ((q.2, q.1.2) : Phase × Phase))
        hLm (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    have hF : Measurable (fun q : (Phase × Phase) × Phase =>
        Q q.1.1 q.2 * linearisedKernel α (F N) s q.2 q.1.2) := be_mul_meas hq hl
    exact (hF.stronglyMeasurable.integral_prod_right' (ν := vlasovMeasure (F N) s)).measurable
  let S : BsData (vlasovMeasure (F N) s) δ :=
    { g := fun x z => beG Q x z
      Kf := fun x z => rieszKernel α (x.1 - z.1)
      Ks := fun x z => bkKs α δ (x.1 - z.1)
      E := fun x => rieszField α (F N) s x.1
      QT := fun x z => ∫ w, Q x w * linearisedKernel α (F N) s w z ∂(vlasovMeasure (F N) s)
      P0 := ∫ p : Phase × Phase, Q p.1 p.2 * linearisedKernel α (F N) s p.1 p.2
        ∂((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s))
      Cg := W
      Cq := M * W
      Ce := CE
      A := A
      B := B
      hδ0 := hδ0
      hδ1 := hδ1
      hCg0 := hW
      hCq0 := mul_nonneg hM0 hW
      hA0 := hA0
      hB0 := hB0
      hgB := fun x z => (hQb x z).2
      hQTB := hQTB
      hEB := fun x => (hE N hN s hs x.1).1
      hmeas_g := be_beG_measurable hQ
      hmeas_Kf := hKfm
      hmeas_Ks := hKsm
      hmeas_E := hEm.comp measurable_fst
      hmeas_QT := hQTm
      hg_cent := hg0
      hKf_row := fun x => hKf_row x.1
      hKs_row := fun x => be_integrable_of_norm ((be_measurable_bkKs α δ).comp
        (measurable_const.sub measurable_fst)).aestronglyMeasurable (hKs x.1).1
      hKs_col := fun z => be_Ks_col hKs z
      hKs_prod := hKs_prod
      hKb_row := fun x => be_Kb_row hKb x
      hKb_col := fun z => be_Kb_col hKb z
      hKb_prod := (be_prod_of_row (ν := vlasovMeasure (F N) s)
        (G := fun x z : Phase => ‖bkKb α δ (x.1 - z.1)‖ ^ 2)
        (((be_measurable_bkKb α δ).comp ((measurable_fst.comp measurable_fst).sub
          (measurable_fst.comp measurable_snd))).norm.pow_const 2)
        (fun p => by positivity) (fun x => hKb x.1)).congr
          (Eventually.of_forall fun p => (be_Kb_sq_eq α δ p.1 p.2).symm)
      hKbv_prod := hKf_prod.sub hKs_prod
      hE_def := fun x => (zsp9_E_eq (zsp2r_slice htr hs) hFpos hKf_row x.1).symm
      hrow_s := fun x => (hKs x.1).2
      hcol_s := fun z => be_Ks_col_bound hKs z
      hrow_b := fun x => be_Kb_row_bound hδ0 hKb x
      hcol_b := fun z => be_Kb_col_bound hKb z
      hP0B := hP0B
      hQT_c1 := hc1
      hQT_c2 := hc2
      hI1 := hI1
      hI2 := hI2 }
  have hL : productLaw (F N) s n = Measure.pi (fun _ : Fin n => vlasovMeasure (F N) s) := rfl
  have hEq : beErr α (F N) s Q n = bsErr S n := funext fun Z => (bs_err_spec S n Z).symm
  rw [hL, hEq]
  refine ⟨bs_err_integrable S n hn, (bs_rate n hn S).trans (le_of_eq ?_)⟩
  change (2 * √(2 * W ^ 2 * (B + 4 * CE ^ 2)) + √(96 * W ^ 2 * B) + 12 * W * A + 5 * (M * W))
      * (n : ℝ) ^ (-(1 / 8 : ℝ)) = C' * W * (n : ℝ) ^ (-(1 / 8 : ℝ))
  have e1 : √(2 * W ^ 2 * (B + 4 * CE ^ 2)) = W * √(2 * (B + 4 * CE ^ 2)) := by
    rw [show 2 * W ^ 2 * (B + 4 * CE ^ 2) = W ^ 2 * (2 * (B + 4 * CE ^ 2)) by ring,
      Real.sqrt_mul (sq_nonneg W), Real.sqrt_sq hW]
  have e2 : √(96 * W ^ 2 * B) = W * √(96 * B) := by
    rw [show 96 * W ^ 2 * B = W ^ 2 * (96 * B) by ring, Real.sqrt_mul (sq_nonneg W),
      Real.sqrt_sq hW]
  rw [e1, e2, hC']
  ring

end RieszChaos.ProofsB
