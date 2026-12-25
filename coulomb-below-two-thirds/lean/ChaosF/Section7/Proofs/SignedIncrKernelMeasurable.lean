module

public import ChaosF.Section7.Proofs.SignedIncrQMeasurable
public import ChaosF.Section7.Proofs.MarkerMeasurable
public import ChaosF.Section7.Proofs.SignedIncrWorkDensity
public import ChaosF.Section6.Proofs.PairCapKernel

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- A measurable representative of the exact charged time integrand,
with the selection and marker factors unchanged. -/
theorem signed_incr_kernel_measurable {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hP : F.P.Ok) {Λ : ℝ} (hL : L.Ok F Λ)
    (i j : Fin N) (hρ : F.E.ε N ≤ scRho N) :
    ∃ G : Config N × ℝ → ℝ, Measurable G ∧
      (∀ Z t, t∈Icc L.I.b L.T' →
        let Y := ypos F L false Z i j t
        let Q := Qhat F L χ Zh Z i j t
        let D := fineK F.E F.Kt N
        G (Z,t) = (charge N*(F.mult L.I.a Z i j*F.mark L.I.a Z L.Em i j)) *
          inner ℝ (D (Y+Q)-D Y) (F.coef L.I.a Z i j t)) ∧
      ∀ Z, incr F L χ Zh Z i j = ∫ t in Icc L.I.b L.T', G (Z,t) := by
  obtain ⟨Q,hQ,hQe⟩ := signed_incr_qhat_measurable L χ Zh P Bs T pad Cf cf h hL i j
  let s := L.I.a
  let Y : Config N × ℝ → Pos := fun p =>
    (xvPred (F := F) s i j p).1-(xvPred (F := F) s j i p).1
  have hY : Measurable Y := (xv_pred_meas s i j P Bs T pad Cf cf h).fst.sub
    (xv_pred_meas s j i P Bs T pad Cf cf h).fst
  have hp := h.env.data.pad_pos
  have hw (t : ℝ) (ht : t∈Icc 0 F.E.T) : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hW : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := fun t ht =>
    hw t ⟨h.ok.start.trans ht.1,ht.2.trans h.ok.stop⟩
  have hLi : Icc L.I.b L.T' ⊆ Icc s F.θ := Icc_subset_Icc hL.order hL.stop
  let c : ℝ × Phase → Pos := fun p => score F.E.f (RepulsiveChaos.tpClamp F.E.T p.1) p.2
  have hc : Continuous c := (RepulsiveChaos.tp_score_continuousOn h.env.data.toRepulsive).comp_continuous
    (((RepulsiveChaos.tpClamp_continuous _).comp continuous_fst).prodMk continuous_snd)
    (fun p => ⟨hw _ (RepulsiveChaos.tpClamp_mem h.env.data.T_pos.le p.1),mem_univ _⟩)
  let V : Config N × ℝ → Pos := fun p =>
    F.P.ω (‖(F.rel s p.1 i j F.α).2‖ / scBf N) •
      (c (p.2,xvPath (F := F) s i p)-c (p.2,xvPath (F := F) s j p))
  have hV : Measurable V :=
    (hP.ω.1.continuous.measurable.comp (((xv_speed_meas s i j P Bs T pad Cf cf h).comp measurable_fst).norm.div_const _)).smul
      ((hc.measurable.comp (measurable_snd.prodMk (xv_path_meas s i P Bs T pad Cf cf h))).sub
        (hc.measurable.comp (measurable_snd.prodMk (xv_path_meas s j P Bs T pad Cf cf h))))
  let w : Config N → ℝ := fun Z => charge N*(F.mult s Z i j*F.mark s Z L.Em i j)
  have hwM : Measurable w := measurable_const.mul
    ((xv_mult_meas s i j P Bs T pad Cf cf h hP).mul
    (marker_measurable F h.env hP (hW h.mem) hW L.Em hL.em_mem i j))
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by have := h.two; omega)
  let D := fineK F.E F.Kt N
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hn _
  have hDm : Measurable D := ((pi_core_continuous h.env.cut hε).sub
    h.ok.smoothed.smooth.continuous).measurable
  let G : Config N × ℝ → ℝ := fun p => w p.1 * inner ℝ (D (Y p+Q p)-D (Y p)) (V p)
  let J := Icc L.I.b L.T'
  have hρJ (t : ℝ) (ht : t∈J) : t∈Icc 0 F.E.T :=
    ⟨h.ok.start.trans (h.mem.1.trans (hLi ht).1),(hLi ht).2.trans h.ok.stop⟩
  have hye (Z : Config N) (t : ℝ) (ht : t∈J) : Y (Z,t)=ypos F L false Z i j t := by
    dsimp only [Y]
    rw [xv_pred_eq s i j (Z,t) P Bs T pad Cf cf h (hLi ht),
      xv_pred_eq s j i (Z,t) P Bs T pad Cf cf h (hLi ht)]
    rfl
  have hVe (Z : Config N) (t : ℝ) (ht : t∈J) : V (Z,t)=F.coef s Z i j t := by
    have ht' := hρJ t ht
    dsimp only [V,c]
    rw [xv_path_eq s i (Z,t) ht',xv_path_eq s j (Z,t) ht',RepulsiveChaos.tpClamp_of_mem ht']
    rfl
  have he (Z : Config N) (t : ℝ) (ht : t∈J) :
      G (Z,t) = w Z * inner ℝ (D (ypos F L false Z i j t+Qhat F L χ Zh Z i j t)-
        D (ypos F L false Z i j t)) (F.coef s Z i j t) := by
    dsimp only [G]
    rw [hye Z t ht,hQe Z t ht,hVe Z t ht]
  refine ⟨G,(hwM.comp measurable_fst).mul (((hDm.comp (hY.add hQ)).sub (hDm.comp hY)).inner hV),he,?_⟩
  have hVb (Z : Config N) (t : ℝ) (ht : t∈J) : ‖V (Z,t)‖ ≤ 2*Cf := by
    rw [hVe Z t ht]
    have hscore (k : Fin N) : ‖score F.E.f t (F.path s Z k t)‖ ≤ Cf := by
      have hh := h.env.data.field_score_derivatives t (hw t (hρJ t ht)) (F.path s Z k t) 0 (by norm_num)
      simp only [norm_iteratedFDeriv_zero] at hh
      linarith [norm_nonneg (E F.E.f t (F.path s Z k t).1)]
    have ho := hP.ω.2.1 (‖(F.rel s Z i j F.α).2‖/scBf N)
    unfold Pred.coef
    rw [norm_smul,Real.norm_of_nonneg ho.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ho.2).trans
      ((norm_sub_le _ _).trans (by linarith [hscore i,hscore j]))
  let M := (2+max 0 (Bs 0))/(F.E.ε N)^2
  have hD' (x : Pos) : ‖D x‖ ≤ M := by
    refine (cap_fine_bound h.env.cut h.ok.smoothed hε hρ x).trans ?_
    unfold M
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hε 2)
      (pow_le_pow_left₀ hε.le (le_max_left _ _) 2)
  intro Z
  have hWork (A : Config N × ℝ → Pos) (hA : Measurable A) :
      IntegrableOn (fun t => inner ℝ (D (A (Z,t))) (V (Z,t))) J volume := by
    have hinner : Measurable (fun p : Config N × ℝ => inner ℝ (D (A p)) (V p)) :=
      (hDm.comp hA).inner hV
    have hm := hinner.comp (measurable_const.prodMk measurable_id :
      Measurable (fun t : ℝ => (Z,t)))
    refine Measure.integrableOn_of_bounded (M := M*(2*Cf)) measure_Icc_lt_top.ne
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hD' _) (hVb Z t ht) (norm_nonneg _) (by unfold M; positivity))
  have h₀ : IntegrableOn (fun t => inner ℝ (D (ypos F L false Z i j t)) (F.coef s Z i j t)) J volume := by
    refine (hWork Y hY).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hye Z t ht,hVe Z t ht]
  have h₁ : IntegrableOn (fun t => inner ℝ (D (ypos F L false Z i j t+Qhat F L χ Zh Z i j t))
      (F.coef s Z i j t)) J volume := by
    refine (hWork (fun p => Y p+Q p) (hY.add hQ)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hye Z t ht,hQe Z t ht,hVe Z t ht]
  rw [signed_incr_work_density L χ Zh Z i j h₁ h₀]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht => (he Z t ht).symm

end ChaosF.S7
