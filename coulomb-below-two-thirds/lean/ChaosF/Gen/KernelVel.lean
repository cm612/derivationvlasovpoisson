module

public import ChaosF.Gen.KernelBasic
public import ChaosF.Section5.Proofs.SpatialIntegralC3
public import ChaosF.Section3.Proofs.VisitOne

/-! # Part F, general velocity field: `J_s = int f s dv`, the second projection term, and their derivatives

TeX L11615: the projection is `s . (K * rho) - int K(x-y) . J_s(y) dy`, and `J_s` has the same derivative bounds and
decay as `rho`.  For compactly supported pieces all derivatives are moved to `J_s` (and to `rho`): `gen_velMean_jets`,
`gen_forceMean_jets` (versions of `shellProjection_jets`), `gen_velMean_piece_bound` (of `piece_forceMean_bound`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter RepulsiveChaos ChaosF.Proofs
open scoped ENNReal

variable {T pad C c Cs : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ → Phase → Pos}

theorem gen_exp_integrable {c : ℝ} (hc : 0 < c) : Integrable (fun v : Pos => Real.exp (-(c * ‖v‖))) := by
  have h := CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  simpa only [neg_mul] using h

theorem gen_dens_le_slice (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (x v : Pos) :
    f t (x, v) ≤ C * Real.exp (-(c * ‖v‖)) := by
  refine (gen_dens_bounds hf ht (x, v)).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hf.C_pos.le)
  have := mul_nonneg hf.c_pos.le (norm_nonneg x)
  change -c * (‖x‖ + ‖v‖) ≤ -(c * ‖v‖)
  linarith

theorem gen_velJ_integrable (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x : Pos) : Integrable (fun v : Pos => f t (x, v) • s t (x, v)) volume := by
  have hfc : Continuous (fun v : Pos => f t (x, v)) :=
    (gen_dens_contDiff hf ht).continuous.comp (continuous_const.prodMk continuous_id)
  have hsc : Continuous (fun v : Pos => s t (x, v)) :=
    (hs.continuous_slice ht).comp (continuous_const.prodMk continuous_id)
  refine Integrable.mono' (((gen_exp_integrable hf.c_pos).const_mul C).mul_const Cs)
    (hfc.smul hsc).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hf.positive t ht (x, v)).le]
  exact mul_le_mul (gen_dens_le_slice hf ht x v) (hs.norm_le ht _) (norm_nonneg _)
    (by have := hf.C_pos; positivity)

theorem gen_velJ_score (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (x : Pos) :
    velJ (score f) f t x = 0 :=
  (score_velocity_cancel hf t ht x).2

/-! ## Bounds of the second projection term (no derivative) -/

theorem gen_velMean_norm_le (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (K : Pos → Pos) (hKm : Measurable K) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) (x : Pos) :
    ‖velMean s f K t x‖ ≤ Cs * ∫ a, ‖K (x - a.1)‖ ∂(markLaw f t) := by
  have := gen_markLaw_prob hf ht
  have hk : Measurable (fun a : Phase => K (x - a.1)) := hKm.comp (measurable_const.sub measurable_fst)
  have hKi : Integrable (fun a : Phase => ‖K (x - a.1)‖) (markLaw f t) :=
    Integrable.of_bound hk.norm.aestronglyMeasurable M
      (Eventually.of_forall fun a => by simpa using hM _)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hKi.const_mul Cs) (Eventually.of_forall fun a => ?_)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hs.norm_le ht a) (norm_nonneg _))

theorem gen_velMean_measurable (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (K : Pos → Pos) (hKm : Measurable K) : Measurable (velMean s f K t) := by
  have := gen_markLaw_prob hf ht
  have hF : Measurable (fun p : Pos × Phase => inner ℝ (s t p.2) (K (p.1 - p.2.1))) :=
    ((hs.measurable_slice ht).comp measurable_snd).inner
      (hKm.comp (measurable_fst.sub (measurable_fst.comp measurable_snd)))
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := markLaw f t)).measurable

/-- Sup bound for a compactly supported bounded piece (version of `piece_forceMean_bound`). -/
theorem gen_velMean_piece_bound (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (K : Pos → Pos) (hKm : Measurable K) (R B : ℝ)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hK : ∀ x, ‖K x‖ ≤ B) (hSupp : ∀ x, R < ‖x‖ → K x = 0) (x : Pos) :
    ‖velMean s f K t x‖ ≤ Cs * (B * (C * (∫ v : Pos, Real.exp (-(c * ‖v‖))) * sp_C0 * R ^ 3)) := by
  have := gen_markLaw_prob hf ht
  refine (gen_velMean_norm_le hf hs ht K hKm B hK x).trans (mul_le_mul_of_nonneg_left ?_ (hs.C_nonneg ht))
  have hk : Measurable (fun a : Phase => K (x - a.1)) := hKm.comp (measurable_const.sub measurable_fst)
  have hC := hf.C_pos.le
  have hsp := sp_C0_nonneg
  set I := ∫ v : Pos, Real.exp (-(c * ‖v‖)) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  let S := Metric.closedBall x R ×ˢ (univ : Set Pos)
  have hm : MeasurableSet S := measurableSet_closedBall.prod MeasurableSet.univ
  have hM : ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-c * ‖v‖)) ≤ ENNReal.ofReal I := by
    simp only [neg_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal (gen_exp_integrable hf.c_pos)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  have hmass : markLaw f t S ≤ ENNReal.ofReal (C * I * sp_C0 * R ^ 3) := by
    have hh := vp_marg C c I hC (f t) (fun z => ⟨(hf.positive t ht z).le, by rw [neg_mul]; exact gen_dens_le_slice hf ht z.1 z.2⟩)
      (Metric.closedBall x R) measurableSet_closedBall hM
    rw [vp_vol_ball x R hR, ← ENNReal.ofReal_mul (mul_nonneg hC hI0)] at hh
    exact hh.trans_eq (congrArg ENNReal.ofReal (by ring))
  have hKi : Integrable (fun a : Phase => ‖K (x - a.1)‖) (markLaw f t) :=
    Integrable.of_bound hk.norm.aestronglyMeasurable B (Eventually.of_forall fun a => by simpa using hK _)
  have hJ : Integrable (S.indicator fun _ => B) (markLaw f t) := (integrable_const B).indicator hm
  calc ∫ a, ‖K (x - a.1)‖ ∂(markLaw f t) ≤ ∫ a, S.indicator (fun _ => B) a ∂(markLaw f t) := by
        apply integral_mono hKi hJ
        intro a
        by_cases ha : a ∈ S
        · rw [Set.indicator_of_mem ha]
          exact hK _
        · rw [Set.indicator_of_notMem ha]
          have hh : R < ‖x - a.1‖ := by
            have hh : ¬ ‖a.1 - x‖ ≤ R := by simpa [S, Metric.mem_closedBall, dist_eq_norm] using ha
            rw [norm_sub_rev] at hh
            exact not_le.mp hh
          change ‖K (x - a.1)‖ ≤ 0
          rw [hSupp _ hh, norm_zero]
    _ = B * (markLaw f t S).toReal := by rw [integral_indicator hm, setIntegral_const, smul_eq_mul, Measure.real_def]; ring
    _ ≤ B * (C * I * sp_C0 * R ^ 3) := by
        have hh := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hmass
        rw [ENNReal.toReal_ofReal (by positivity)] at hh
        exact mul_le_mul_of_nonneg_left hh hB

/-! ## Fubini: the second projection term through `J_s` -/

/-- `velMean x = int J_s(x - y) . K(y) dy` for bounded measurable `K`. -/
theorem gen_velMean_eq_velJ (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (K : Pos → Pos) (hKm : Measurable K) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) (x : Pos) :
    velMean s f K t x = ∫ y : Pos, inner ℝ (velJ s f t (x - y)) (K y) := by
  have hfm : Integrable (f t) (volume : Measure Phase) := (hf.probability t ht).1
  have hk : Measurable (fun a : Phase => K (x - a.1)) := hKm.comp (measurable_const.sub measurable_fst)
  have hint : Integrable (fun a : Phase => f t a * inner ℝ (s t a) (K (x - a.1))) (volume : Measure Phase) := by
    refine Integrable.mono' (hfm.mul_const (Cs * M))
      ((gen_dens_contDiff hf ht).continuous.aestronglyMeasurable.mul
        ((hs.measurable_slice ht).inner hk).aestronglyMeasurable) (Eventually.of_forall fun a => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hf.positive t ht a).le]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul (hs.norm_le ht a) (hM _) (norm_nonneg _) (hs.C_nonneg ht))) (hf.positive t ht a).le
  have h1 : velMean s f K t x = ∫ y : Pos, inner ℝ (velJ s f t y) (K (x - y)) := by
    unfold velMean
    rw [gen_markLaw_integral_eq hf ht, Measure.volume_eq_prod,
      integral_prod _ (by rwa [Measure.volume_eq_prod] at hint)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have he : (fun v : Pos => f t (y, v) * inner ℝ (s t (y, v)) (K (x - y))) =
        fun v => inner ℝ (K (x - y)) (f t (y, v) • s t (y, v)) := by
      funext v
      rw [real_inner_smul_right, real_inner_comm]
    change (∫ v : Pos, f t (y, v) * inner ℝ (s t (y, v)) (K (x - y))) = _
    rw [he, integral_inner (gen_velJ_integrable hf hs ht y), real_inner_comm]
    rfl
  rw [h1, ← integral_sub_left_eq_self (fun y => inner ℝ (velJ s f t y) (K (x - y))) volume x]
  simp only [sub_sub_cancel]

/-! ## Derivatives of the velocity moments -/

/-- The slice `x -> g(x,v)` does not increase the norms of the derivatives. -/
theorem gen_slice_jet_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Phase → F} {r : ℕ∞}
    (hg : ContDiff ℝ r g) (v x : Pos) (n : ℕ) (hn : (n : ℕ∞) ≤ r) :
    ‖iteratedFDeriv ℝ n (fun y : Pos => g (y, v)) x‖ ≤ ‖iteratedFDeriv ℝ n g (x, v)‖ := by
  let L := ContinuousLinearMap.inl ℝ Pos Pos
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by simp [L, Prod.norm_def]
  have he : (fun y : Pos => g (y, v)) = (fun z : Phase => g (z + (0, v))) ∘ L := by
    funext y
    simp [L]
  have hn' : (n : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := by exact_mod_cast hn
  have hg' : ContDiff ℝ r (fun z : Phase => g (z + (0, v))) := hg.comp (contDiff_id.add contDiff_const)
  rw [he, L.iteratedFDeriv_comp_right hg' x hn']
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_right]
  have e : L x + (0, v) = (x, v) := by simp [L]
  rw [e]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) hL

/-- A velocity moment `int F(v,x) dv` with `F(v,.)` of class `C^3` and jets `<= A e^{-c|x|} e^{-c|v|}`. -/
theorem gen_moment_jets {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (F : Pos → Pos → Y)
    (hm : ∀ x, Measurable (fun v => F v x)) (hC : ∀ v, ContDiff ℝ 3 (F v))
    (hb : ∀ v n, n ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ n (F v) x‖ ≤ A * Real.exp (-(c * ‖x‖)) * Real.exp (-(c * ‖v‖))) :
    ContDiff ℝ 3 (fun x => ∫ v, F v x) ∧ ∀ n ≤ 3, ∀ x, ‖iteratedFDeriv ℝ n (fun x => ∫ v, F v x) x‖ ≤
      A * (∫ v : Pos, Real.exp (-(c * ‖v‖))) * Real.exp (-(c * ‖x‖)) := by
  let w : Pos → ℝ≥0∞ := fun v => ENNReal.ofReal (Real.exp (-(c * ‖v‖)))
  have hw : Measurable w := by
    exact ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
  let μ : Measure Pos := volume.withDensity w
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (gen_exp_integrable hc) (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  have hμ (φ : Pos → Y) : ∫ v, φ v ∂μ = ∫ v, Real.exp (-(c * ‖v‖)) • φ v := by
    rw [integral_withDensity_eq_integral_toReal_smul hw (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [w, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hμr (φ : Pos → ℝ) : ∫ v, φ v ∂μ = ∫ v, Real.exp (-(c * ‖v‖)) * φ v := by
    rw [integral_withDensity_eq_integral_toReal_smul hw (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [w, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  let G : Pos → Pos → Y := fun v x => Real.exp (c * ‖v‖) • F v x
  have hGm (x : Pos) : Measurable (fun v => G v x) :=
    (Continuous.measurable (by fun_prop : Continuous (fun v : Pos => Real.exp (c * ‖v‖)))).smul (hm x)
  have hGc (v : Pos) : ContDiff ℝ 3 (G v) := (hC v).const_smul _
  have hGb (v : Pos) (n : ℕ) (hn : n ≤ 3) (x : Pos) :
      ‖iteratedFDeriv ℝ n (G v) x‖ ≤ A * Real.exp (-(c * ‖x‖)) := by
    have hn' : (n : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hn
    change ‖iteratedFDeriv ℝ n (Real.exp (c * ‖v‖) • F v) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply ((hC v).of_le hn').contDiffAt, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (hb v n hn x) (Real.exp_pos _).le).trans_eq ?_
    have e : Real.exp (c * ‖v‖) * Real.exp (-(c * ‖v‖)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (A * Real.exp (-(c * ‖x‖))) * e
  have hGbA (v : Pos) (n : ℕ) (hn : n ≤ 3) (x : Pos) : ‖iteratedFDeriv ℝ n (G v) x‖ ≤ A := by
    refine (hGb v n hn x).trans (mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr ?_))
    have := mul_nonneg hc.le (norm_nonneg x)
    linarith
  have heq : (fun x => ∫ v, F v x) = fun x => ∫ v, G v x ∂μ := by
    funext x
    rw [hμ]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [G, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  obtain ⟨h1, h2⟩ := integral_spatial_C3 μ G hGm hGc A hGbA
  rw [heq]
  refine ⟨h1, fun n hn x => (h2 n hn x).trans ?_⟩
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _)
    (Eventually.of_forall fun v => hGb v n hn x)).trans_eq ?_
  rw [hμr (fun _ => A * Real.exp (-(c * ‖x‖))), integral_mul_const]
  ring

/-- Derivatives and decay of the spatial density (version of `clampedDensity_jets` for `DensData`). -/
theorem gen_density_jets (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    ContDiff ℝ 3 (fun x => ∫ v : Pos, f t (x, v)) ∧ ∀ n ≤ 3, ∀ x,
      ‖iteratedFDeriv ℝ n (fun x => ∫ v : Pos, f t (x, v)) x‖ ≤
        C * (∫ v : Pos, Real.exp (-(c * ‖v‖))) * Real.exp (-(c * ‖x‖)) := by
  have hfc := gen_dens_contDiff hf ht
  refine gen_moment_jets hf.c_pos hf.C_pos.le (fun v x => f t (x, v))
    (fun x => (hfc.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
    (fun v => (hfc.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)) (fun v n hn x => ?_)
  refine (gen_slice_jet_le (r := 3) (hfc.of_le (by norm_num)) v x n (by exact_mod_cast hn)).trans ?_
  refine (hf.density_derivatives t ht (x, v) n hn).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- `J_s` is `C^3` with exponential decay of all derivatives. -/
theorem gen_velJ_jets (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    ContDiff ℝ 3 (velJ s f t) ∧ ∀ n ≤ 3, ∀ x, ‖iteratedFDeriv ℝ n (velJ s f t) x‖ ≤
      8 * C * Cs * (∫ v : Pos, Real.exp (-(c * ‖v‖))) * Real.exp (-(c * ‖x‖)) := by
  have hfc : ContDiff ℝ 3 (f t) := (gen_dens_contDiff hf ht).of_le (by norm_num)
  have hsc : ContDiff ℝ 3 (s t) := hs.slice t ht
  have hCs := hs.C_nonneg ht
  have hC := hf.C_pos.le
  refine gen_moment_jets hf.c_pos (by positivity : 0 ≤ 8 * C * Cs) (fun v x => f t (x, v) • s t (x, v))
    (fun x => ((hfc.continuous.comp (continuous_const.prodMk continuous_id)).smul
      (hsc.continuous.comp (continuous_const.prodMk continuous_id))).measurable)
    (fun v => (hfc.comp (contDiff_id.prodMk contDiff_const)).smul (hsc.comp (contDiff_id.prodMk contDiff_const)))
    (fun v n hn x => ?_)
  have hn' : (n : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hn
  have h := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (f := fun y : Pos => f t (y, v)) (g := fun y : Pos => s t (y, v))
    (N := 3) (hfc.comp (contDiff_id.prodMk contDiff_const)) (hsc.comp (contDiff_id.prodMk contDiff_const)) x hn'
  refine h.trans ?_
  set E := Real.exp (-(c * ‖x‖)) * Real.exp (-(c * ‖v‖)) with hE
  have hterm : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y : Pos => f t (y, v)) x‖ *
      ‖iteratedFDeriv ℝ (n - i) (fun y : Pos => s t (y, v)) x‖ ≤ (n.choose i : ℝ) * (C * E * Cs) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : ‖iteratedFDeriv ℝ i (fun y : Pos => f t (y, v)) x‖ ≤ C * E := by
      refine (gen_slice_jet_le (r := 3) hfc v x i (by exact_mod_cast hin.trans hn)).trans ?_
      refine (hf.density_derivatives t ht (x, v) i (hin.trans hn)).trans_eq ?_
      rw [hE, ← Real.exp_add]
      congr 2
      ring
    have h2 : ‖iteratedFDeriv ℝ (n - i) (fun y : Pos => s t (y, v)) x‖ ≤ Cs := by
      refine (gen_slice_jet_le (r := 3) hsc v x (n - i) (by exact_mod_cast (Nat.sub_le n i).trans hn)).trans ?_
      exact hs.jets t ht (x, v) (n - i) ((Nat.sub_le n i).trans hn)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) ≤ 8 := by
    have h2 : ∑ i ∈ Finset.range (n + 1), n.choose i ≤ 8 := by
      rw [Nat.sum_range_choose]
      exact (Nat.pow_le_pow_right (by norm_num) hn).trans (by norm_num)
    exact_mod_cast h2
  refine (mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq ?_
  rw [hE]
  ring

/-! ## Derivatives of the projection terms of a compactly supported piece -/

/-- Jets of `x -> int_{B(0,R)} Phi_y(G(x-y)) dy`. -/
theorem gen_ball_conv_jets {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (G : Pos → V) (hG : ContDiff ℝ 3 G) (D : ℝ) (hD : ∀ n ≤ 3, ∀ x, ‖iteratedFDeriv ℝ n G x‖ ≤ D)
    (Φ : Pos → V →L[ℝ] W) (R B : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B) (hΦ : ∀ y, ‖Φ y‖ ≤ B)
    (hm : ∀ x, Measurable (fun y => Φ y (G (x - y)))) :
    ContDiff ℝ 3 (fun x => ∫ y in Metric.closedBall (0 : Pos) R, Φ y (G (x - y))) ∧ ∀ n ≤ 3, ∀ x,
      ‖iteratedFDeriv ℝ n (fun x => ∫ y in Metric.closedBall (0 : Pos) R, Φ y (G (x - y))) x‖ ≤
        D * B * sp_C0 * R ^ 3 := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (by norm_num) 0)
  set S := Metric.closedBall (0 : Pos) R with hS
  set μ : Measure Pos := volume.restrict S with hμ
  have : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hFc (y : Pos) : ContDiff ℝ 3 (fun x => Φ y (G (x - y))) :=
    (Φ y).contDiff.comp (hG.comp (contDiff_id.sub contDiff_const))
  have hFb (y : Pos) (n : ℕ) (hn : n ≤ 3) (x : Pos) :
      ‖iteratedFDeriv ℝ n (fun x => Φ y (G (x - y))) x‖ ≤ D * B := by
    have hρc : ContDiff ℝ 3 (fun x => G (x - y)) := hG.comp (contDiff_id.sub contDiff_const)
    have hbound : ‖iteratedFDeriv ℝ n (fun x => G (x - y)) x‖ ≤ D := by
      rw [show (fun x => G (x - y)) = (fun x => G (x + (-y))) from by simp only [sub_eq_add_neg]]
      rw [iteratedFDeriv_comp_add_right]
      exact hD n hn _
    change ‖iteratedFDeriv ℝ n ((Φ y) ∘ (fun x => G (x - y))) x‖ ≤ _
    exact ((Φ y).norm_iteratedFDeriv_comp_left hρc.contDiffAt (by exact_mod_cast hn)).trans
      ((mul_le_mul (hΦ y) hbound (norm_nonneg _) hB).trans_eq (mul_comm _ _))
  obtain ⟨h1, h2⟩ := integral_spatial_C3 μ (fun y x => Φ y (G (x - y))) hm hFc (D * B) hFb
  refine ⟨h1, fun n hn x => (h2 n hn x).trans ?_⟩
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const (D * B))
    (Eventually.of_forall fun y => hFb y n hn x)).trans_eq ?_
  rw [integral_const, smul_eq_mul, Measure.real_def, show μ univ = volume S by simp [hμ], hS, vp_vol_ball _ _ hR]
  rw [ENNReal.toReal_ofReal (by positivity [sp_C0_nonneg])]
  ring

theorem gen_integral_ball_of_supp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : Pos → F) (R : ℝ)
    (h : ∀ y, R < ‖y‖ → φ y = 0) : ∫ y, φ y = ∫ y in Metric.closedBall (0 : Pos) R, φ y := by
  rw [← integral_indicator measurableSet_closedBall]
  congr 1
  funext y
  by_cases hy : y ∈ Metric.closedBall (0 : Pos) R
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    exact h y (by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy)

/-- Version of `shellProjection_jets` for `DensData` (same constant). -/
theorem gen_forceMean_jets (hf : DensData T pad C c f) (t : ℝ) (ht : t ∈ Icc (-pad / 2) (T + pad / 2))
    (K : Pos → Pos) (hKm : Measurable K) (R B : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hK : ∀ y, ‖K y‖ ≤ B) (hSupp : ∀ y, R < ‖y‖ → K y = 0) :
    let D := C * (∫ v : Pos, Real.exp (-(c * ‖v‖)))
    ContDiff ℝ 3 (forceMean K f t) ∧ ∀ n ≤ 3, ∀ x,
      ‖iteratedFDeriv ℝ n (forceMean K f t) x‖ ≤ D * B * sp_C0 * R ^ 3 := by
  intro D
  have htp : t ∈ paddedWindow T pad := ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  obtain ⟨hρ, hρb⟩ := gen_density_jets hf htp
  set ρ := fun x => ∫ v : Pos, f t (x, v) with hρdef
  have hD : 0 ≤ D := mul_nonneg hf.C_pos.le (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hb (n : ℕ) (hn : n ≤ 3) (x : Pos) : ‖iteratedFDeriv ℝ n ρ x‖ ≤ D :=
    (hρb n hn x).trans (mul_le_of_le_one_right hD
      (Real.exp_le_one_iff.mpr (by nlinarith [hf.c_pos, norm_nonneg x])))
  let Φ : Pos → ℝ →L[ℝ] Pos := fun y => (ContinuousLinearMap.lsmul ℝ ℝ).flip (K y)
  have hΦ (y : Pos) : ‖Φ y‖ ≤ B := (Φ y).opNorm_le_bound hB fun a => by
    change ‖a • K y‖ ≤ B * ‖a‖
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK y) (norm_nonneg _)
  have h := gen_ball_conv_jets ρ hρ D hb Φ R B hR hB hΦ
    (fun x => ((hρ.continuous.comp (continuous_const.sub continuous_id)).measurable).smul hKm)
  have hEq : forceMean K f t = fun x => ∫ y in Metric.closedBall (0 : Pos) R, Φ y (ρ (x - y)) := by
    funext x
    have hfm : Integrable (f t) (volume : Measure Phase) := (hf.probability t htp).1
    have hk : Measurable (fun z : Phase => K (x - z.1)) := hKm.comp (measurable_const.sub measurable_fst)
    have hint : Integrable (fun z : Phase => f t z • K (x - z.1)) (volume : Measure Phase) := by
      refine Integrable.mono' (hfm.mul_const B)
        ((gen_dens_contDiff hf htp).continuous.aestronglyMeasurable.smul hk.aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_)
      rw [norm_smul, Real.norm_of_nonneg (hf.positive t htp z).le]
      exact mul_le_mul_of_nonneg_left (hK _) (hf.positive t htp z).le
    have h1 : forceMean K f t x = ∫ y : Pos, ρ y • K (x - y) := by
      unfold forceMean markLaw CoulombCutoff.initialMeasure
      have hmeas : Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
        ENNReal.measurable_ofReal.comp (gen_dens_contDiff hf htp).continuous.measurable
      rw [integral_withDensity_eq_integral_toReal_smul hmeas
        (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
      have e : (fun z : Phase => (ENNReal.ofReal (f t z)).toReal • K (x - z.1)) = fun z => f t z • K (x - z.1) := by
        funext z
        rw [ENNReal.toReal_ofReal (hf.positive t htp z).le]
      change (∫ z : Phase, (ENNReal.ofReal (f t z)).toReal • K (x - z.1)) = _
      rw [e, Measure.volume_eq_prod, integral_prod _ (by rwa [Measure.volume_eq_prod] at hint)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      exact integral_smul_const (fun v => f t (y, v)) (K (x - y))
    rw [h1, ← integral_sub_left_eq_self (fun y => ρ y • K (x - y)) volume x]
    simp only [sub_sub_cancel]
    exact gen_integral_ball_of_supp (fun y => ρ (x - y) • K y) R (fun y hy => by simp [hSupp y hy])
  rw [hEq]
  exact h

/-- Jets of the second projection term of a piece: the derivatives fall on `J_s`. -/
theorem gen_velMean_jets (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (K : Pos → Pos) (hKm : Measurable K) (R B : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hK : ∀ y, ‖K y‖ ≤ B) (hSupp : ∀ y, R < ‖y‖ → K y = 0) :
    let D := C * (∫ v : Pos, Real.exp (-(c * ‖v‖)))
    ContDiff ℝ 3 (velMean s f K t) ∧ ∀ n ≤ 3, ∀ x,
      ‖iteratedFDeriv ℝ n (velMean s f K t) x‖ ≤ 8 * Cs * D * B * sp_C0 * R ^ 3 := by
  intro D
  obtain ⟨hJ, hJb⟩ := gen_velJ_jets hf hs ht
  have hCs := hs.C_nonneg ht
  have hI : 0 ≤ ∫ v : Pos, Real.exp (-(c * ‖v‖)) := integral_nonneg fun _ => (Real.exp_pos _).le
  have hb (n : ℕ) (hn : n ≤ 3) (x : Pos) : ‖iteratedFDeriv ℝ n (velJ s f t) x‖ ≤ 8 * Cs * D := by
    refine (hJb n hn x).trans ?_
    have h := mul_le_of_le_one_right (a := 8 * C * Cs * ∫ v : Pos, Real.exp (-(c * ‖v‖)))
      (by have := hf.C_pos; positivity) (Real.exp_le_one_iff.mpr (show -(c * ‖x‖) ≤ 0 by
        nlinarith [hf.c_pos, norm_nonneg x]))
    exact h.trans_eq (by simp only [D]; ring)
  let Φ : Pos → Pos →L[ℝ] ℝ := fun y => innerSL ℝ (K y)
  have hΦ (y : Pos) : ‖Φ y‖ ≤ B := by
    simpa only [Φ, innerSL_apply_norm] using hK y
  have h := gen_ball_conv_jets (velJ s f t) hJ (8 * Cs * D) hb Φ R B hR hB hΦ
    (fun x => hKm.inner (hJ.continuous.comp (continuous_const.sub continuous_id)).measurable)
  have hEq : velMean s f K t = fun x => ∫ y in Metric.closedBall (0 : Pos) R, Φ y (velJ s f t (x - y)) := by
    funext x
    rw [gen_velMean_eq_velJ hf hs ht K hKm B hK x]
    have e : (fun y : Pos => inner ℝ (velJ s f t (x - y)) (K y)) = fun y => Φ y (velJ s f t (x - y)) := by
      funext y
      exact real_inner_comm _ _
    rw [e]
    exact gen_integral_ball_of_supp _ R (fun y hy => by simp [Φ, hSupp y hy])
  rw [hEq]
  exact h

end ChaosF
