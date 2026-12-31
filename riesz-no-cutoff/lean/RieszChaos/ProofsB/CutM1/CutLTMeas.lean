module

public import RieszChaos.ProofsB.CutM1.VarMeas
public import RieszChaos.ProofsB.CutM1.SymbolCont
public import RieszChaos.ProofsB.Cut.CutSwitchMeas

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutM1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

lemma m1_eval_continuous {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous (fun q : (E →L[ℝ] F) × E => q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  intro q0
  rw [Metric.continuousAt_iff]
  intro ε hε
  let T0 : E →L[ℝ] F := q0.1
  let v0 : E := q0.2
  have hv0 : 0 ≤ ‖v0‖ := norm_nonneg _
  have hT0 : 0 ≤ ‖T0‖ := norm_nonneg _
  refine ⟨min 1 (min (ε / (2 * (‖v0‖ + 1))) (ε / (2 * (‖T0‖ + 2)))),
    by positivity, fun q hq => ?_⟩
  have hq1 : dist q q0 < 1 := lt_of_lt_of_le hq (min_le_left _ _)
  have hq2 : dist q q0 < min (ε / (2 * (‖v0‖ + 1))) (ε / (2 * (‖T0‖ + 2))) :=
    lt_of_lt_of_le hq (min_le_right _ _)
  have hqL : dist q q0 < ε / (2 * (‖v0‖ + 1)) := lt_of_lt_of_le hq2 (min_le_left _ _)
  have hqR : dist q q0 < ε / (2 * (‖T0‖ + 2)) := lt_of_lt_of_le hq2 (min_le_right _ _)
  have hTle : dist q.1 T0 ≤ dist q q0 := by
    rw [dist_eq_norm, dist_eq_norm]
    have : q - q0 = (q.1 - T0, q.2 - v0) := rfl
    rw [this, Prod.norm_def]
    exact le_max_left _ _
  have hVle : dist q.2 v0 ≤ dist q q0 := by
    rw [dist_eq_norm, dist_eq_norm]
    have : q - q0 = (q.1 - T0, q.2 - v0) := rfl
    rw [this, Prod.norm_def]
    exact le_max_right _ _
  have hδ0 : 0 ≤ dist q q0 := dist_nonneg
  have hmul1 : dist q q0 * (2 * (‖v0‖ + 1)) < ε :=
    (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (‖v0‖ + 1))).mp hqL
  have hmul2 : dist q q0 * (2 * (‖T0‖ + 2)) < ε :=
    (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (‖T0‖ + 2))).mp hqR
  have hTnorm_le : ‖q.1‖ ≤ ‖T0‖ + 1 := by
    have h1 : q.1 = (q.1 - T0) + T0 := by abel
    have hnorm : ‖q.1 - T0‖ ≤ dist q q0 := by
      rw [← dist_eq_norm]; exact hTle
    calc ‖q.1‖ = ‖(q.1 - T0) + T0‖ :=
          congrArg (fun z : E →L[ℝ] F => ‖z‖) h1
      _ ≤ ‖q.1 - T0‖ + ‖T0‖ := norm_add_le _ _
      _ ≤ dist q q0 + ‖T0‖ := by linarith [hnorm]
      _ ≤ ‖T0‖ + 1 := by linarith [hq1]
  have hterm1 : ‖q.1 - T0‖ * ‖v0‖ < ε / 2 := by
    have h1 : ‖q.1 - T0‖ ≤ dist q q0 := by rw [← dist_eq_norm]; exact hTle
    have h2 : ‖q.1 - T0‖ * ‖v0‖ ≤ dist q q0 * (‖v0‖ + 1) := by
      calc ‖q.1 - T0‖ * ‖v0‖ ≤ dist q q0 * ‖v0‖ :=
            mul_le_mul_of_nonneg_right h1 hv0
        _ ≤ dist q q0 * (‖v0‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hδ0
    nlinarith
  have hterm2 : ‖q.1‖ * ‖q.2 - v0‖ < ε / 2 := by
    have h1 : ‖q.2 - v0‖ ≤ dist q q0 := by rw [← dist_eq_norm]; exact hVle
    have h2 : ‖q.1‖ * ‖q.2 - v0‖ ≤ (‖T0‖ + 2) * dist q q0 := by
      calc ‖q.1‖ * ‖q.2 - v0‖ ≤ (‖T0‖ + 1) * dist q q0 :=
            mul_le_mul hTnorm_le h1 (norm_nonneg _) (by linarith)
        _ ≤ (‖T0‖ + 2) * dist q q0 :=
            mul_le_mul_of_nonneg_right (by linarith) hδ0
    nlinarith
  calc dist (q.1 q.2) (T0 v0) = ‖q.1 q.2 - T0 v0‖ := dist_eq_norm ..
    _ = ‖(q.1 - T0) v0 + q.1 (q.2 - v0)‖ := by
        congr 1
        have h1 : (q.1 - T0) v0 = q.1 v0 - T0 v0 := rfl
        rw [h1, map_sub]
        abel
    _ ≤ ‖(q.1 - T0) v0‖ + ‖q.1 (q.2 - v0)‖ := norm_add_le _ _
    _ ≤ ‖q.1 - T0‖ * ‖v0‖ + ‖q.1‖ * ‖q.2 - v0‖ := by
        gcongr
        · exact ContinuousLinearMap.le_opNorm _ _
        · exact ContinuousLinearMap.le_opNorm _ _
    _ < ε := by linarith

lemma m1_measurable_symbol_clamped (D : CutTrial) (N : ℕ) (hN : 1 ≤ N) :
    Measurable (fun q : ℝ × Phase => D.a N (flowClamp D.T q.1) q.2) :=
  (m1_cut_triple_symbol_continuous D N hN).measurable

lemma m1_measurable_fderiv_symbol_clamped (D : CutTrial) (N : ℕ) (hN : 1 ≤ N) :
    Measurable (fun q : ℝ × Phase =>
      fderiv ℝ (fun z : Phase => D.a N (flowClamp D.T q.1) z) q.2) :=
  measurable_fderiv_with_param (𝕜 := ℝ)
    (f := fun (t : ℝ) (z : Phase) => D.a N (flowClamp D.T t) z)
    (m1_cut_triple_symbol_continuous D N hN)

lemma m1_measurable_predictedPath_swap (D : CutTrial) (s : ℝ) (n : ℕ) {N : ℕ}
    (i j k : Fin N) :
    Measurable (fun p : Config N × ℝ =>
      predictedPath D.α D.χ D.row D.flow.Φ n s N i j k p.2 p.1) := by
  have h := cut_meas_predictedPath (α := D.α) (χ := D.χ) D.hχ D.row
    D.flow.measurable n N i j k
  have hm : Measurable (fun p : Config N × ℝ => (p.2, (s, p.1))) :=
    measurable_snd.prodMk (measurable_const.prodMk measurable_fst)
  exact h.comp hm

set_option maxHeartbeats 700000 in
lemma m1_measurable_cutLT_indicator (D : CutTrial) (n : ℕ) {N : ℕ}
    (hN : 1 ≤ N) (hN2 : 2 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) D.T)
    (i j : Fin N) (hij : i ≠ j) :
    Measurable (fun p : Config N × ℝ =>
      if p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) then
        cut_LT D.flow (D.a N) D.χ D.row n s i j p.2 p.1
      else 0) := by
  obtain ⟨exp, Ca, Ka, hCa0, hDiff, hSymEv⟩ := symbolGrowth_trial D
  let H : ℝ := signH D.row N
  have hHpos : 0 < H := signH_pos'' D.row hN
  have hHle : H ≤ 1 := signH_le_one'' D.row D.hrow hN
  let p1 : Config N × ℝ → Phase := fun p =>
    predictedPath D.α D.χ D.row D.flow.Φ n s N i j i p.2 p.1
  let p2 : Config N × ℝ → Phase := fun p =>
    predictedPath D.α D.χ D.row D.flow.Φ n s N i j j p.2 p.1
  let d1 : Config N × ℝ → Phase := fun p =>
    if p.2 ∈ Set.Icc (0 : ℝ) H then
      S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j i n p.2 p.1
    else 0
  let d2 : Config N × ℝ → Phase := fun p =>
    if p.2 ∈ Set.Icc (0 : ℝ) H then
      S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j j n p.2 p.1
    else 0
  have hp1 : Measurable p1 := m1_measurable_predictedPath_swap D s n i j i
  have hp2 : Measurable p2 := m1_measurable_predictedPath_swap D s n i j j
  have hd1 : Measurable d1 :=
    m1_measurable_testedVariationTs_indicator D n hN hN2 hs i j hij i
  have hd2 : Measurable d2 :=
    m1_measurable_testedVariationTs_indicator D n hN hN2 hs i j hij j
  have hset : MeasurableSet {p : Config N × ℝ | p.2 ∈ Set.Icc (0 : ℝ) H} :=
    (measurableSet_Icc (a := (0 : ℝ)) (b := H)).preimage measurable_snd
  let w : Config N × ℝ → ℝ := fun p => s + p.2
  have hw : Measurable w := measurable_const.add measurable_snd
  have ha1 : Measurable (fun p => D.a N (flowClamp D.T (w p)) (p1 p)) :=
    (m1_measurable_symbol_clamped D N hN).comp (hw.prodMk hp1)
  have ha2 : Measurable (fun p => D.a N (flowClamp D.T (w p)) (p2 p)) :=
    (m1_measurable_symbol_clamped D N hN).comp (hw.prodMk hp2)
  have hda1 : Measurable (fun p =>
      fderiv ℝ (fun z : Phase => D.a N (flowClamp D.T (w p)) z) (p1 p)) :=
    (m1_measurable_fderiv_symbol_clamped D N hN).comp (hw.prodMk hp1)
  have hda2 : Measurable (fun p =>
      fderiv ℝ (fun z : Phase => D.a N (flowClamp D.T (w p)) z) (p2 p)) :=
    (m1_measurable_fderiv_symbol_clamped D N hN).comp (hw.prodMk hp2)
  have hpos1 : Measurable (fun p => position (p1 p)) :=
    continuous_fst.measurable.comp hp1
  have hpos2 : Measurable (fun p => position (p2 p)) :=
    continuous_fst.measurable.comp hp2
  have hvel1 : Measurable (fun p => velocity (p1 p)) :=
    continuous_snd.measurable.comp hp1
  have hvel2 : Measurable (fun p => velocity (p2 p)) :=
    continuous_snd.measurable.comp hp2
  let Y : Config N × ℝ → Pos := fun p => position (p1 p) - position (p2 p)
  have hY : Measurable Y := hpos1.sub hpos2
  have hFcont : Continuous (predictionForce D.α D.χ D.row N) :=
    continuous_iff_continuousAt.mpr fun Y' =>
      (differentiableAt_predictionForce D.hχ D.hrow hN Y').continuousAt
  have hFe : Measurable (fun p => predictionForce D.α D.χ D.row N (Y p)) :=
    hFcont.measurable.comp hY
  have hDF : Measurable (fun p =>
      fderiv ℝ (predictionForce D.α D.χ D.row N) (Y p)) :=
    (measurable_fderiv ℝ (predictionForce D.α D.χ D.row N)).comp hY
  have hAe : Measurable (fun p =>
      D.a N (flowClamp D.T (w p)) (p1 p) - D.a N (flowClamp D.T (w p)) (p2 p)) :=
    ha1.sub ha2
  have hZv : Measurable (fun p => position (d1 p) - position (d2 p)) :=
    (continuous_fst.measurable.comp hd1).sub (continuous_fst.measurable.comp hd2)
  have hDFd : Measurable (fun p =>
      fderiv ℝ (predictionForce D.α D.χ D.row N) (Y p)
        (position (d1 p) - position (d2 p))) := by
    have hpair : Measurable (fun p : Config N × ℝ =>
        (fderiv ℝ (predictionForce D.α D.χ D.row N) (Y p),
          position (d1 p) - position (d2 p))) := hDF.prod hZv
    exact (m1_eval_continuous (E := Pos) (F := Pos)).measurable.comp hpair
  have hBd1 : Measurable (fun p =>
      fderiv ℝ (fun z : Phase => D.a N (flowClamp D.T (w p)) z) (p1 p) (d1 p)) := by
    have hpair : Measurable (fun p : Config N × ℝ =>
        (fderiv ℝ (fun z : Phase => D.a N (flowClamp D.T (w p)) z) (p1 p), d1 p)) :=
      hda1.prod hd1
    exact (m1_eval_continuous (E := Phase) (F := Pos)).measurable.comp hpair
  have hBd2 : Measurable (fun p =>
      fderiv ℝ (fun z : Phase => D.a N (flowClamp D.T (w p)) z) (p2 p) (d2 p)) := by
    have hpair : Measurable (fun p : Config N × ℝ =>
        (fderiv ℝ (fun z : Phase => D.a N (flowClamp D.T (w p)) z) (p2 p), d2 p)) :=
      hda2.prod hd2
    exact (m1_eval_continuous (E := Phase) (F := Pos)).measurable.comp hpair
  have hBe : Measurable (fun p =>
      fderiv ℝ (fun z : Phase => D.a N (flowClamp D.T (w p)) z) (p1 p) (d1 p) -
        fderiv ℝ (fun z : Phase => D.a N (flowClamp D.T (w p)) z) (p2 p) (d2 p)) :=
    hBd1.sub hBd2
  have hinner : ∀ {u v : Config N × ℝ → Pos},
      Measurable u → Measurable v → Measurable (fun x => ⟪u x, v x⟫_ℝ) := by
    intro u v hu hv
    have hpair : Measurable (fun x : Config N × ℝ => (u x, v x)) := hu.prod hv
    exact (continuous_inner (E := Pos)).measurable.comp hpair
  have hI1 : Measurable (fun p => ⟪D.a N (flowClamp D.T (w p)) (p1 p) -
      D.a N (flowClamp D.T (w p)) (p2 p),
      fderiv ℝ (predictionForce D.α D.χ D.row N) (Y p)
        (position (d1 p) - position (d2 p))⟫_ℝ) := hinner hAe hDFd
  have hI2 : Measurable (fun p =>
      ⟪fderiv ℝ (fun z : Phase => D.a N (flowClamp D.T (w p)) z) (p1 p) (d1 p) -
        fderiv ℝ (fun z : Phase => D.a N (flowClamp D.T (w p)) z) (p2 p) (d2 p),
      predictionForce D.α D.χ D.row N (Y p)⟫_ℝ) := hinner hBe hFe
  have hI3 : Measurable (fun p =>
      ⟪D.a N (flowClamp D.T (w p)) (p1 p) -
        D.a N (flowClamp D.T (w p)) (p2 p),
      predictionForce D.α D.χ D.row N (Y p)⟫_ℝ) := hinner hAe hFe
  have hWpos : 0 < signW D.row N := lengthScale_pos (D.row.w : ℝ) hN
  have hGp : Measurable (fun p =>
      1 - smoothExtend D.χ (‖velocity (p1 p) - velocity (p2 p)‖ / signW D.row N)) := by
    have hveldiff : Measurable (fun p => velocity (p1 p) - velocity (p2 p)) := hvel1.sub hvel2
    have hcont : Continuous (fun Y' : Pos => smoothExtend D.χ (‖Y'‖ / signW D.row N)) :=
      (contDiff_smoothExtend D.hχ).continuous.comp
        ((continuous_norm).div_const (signW D.row N))
    exact measurable_const.sub (hcont.measurable.comp hveldiff)
  let Gfun : Pos → ℝ := fun W => 1 - smoothExtend D.χ (‖W‖ / signW D.row N)
  have hGd : Measurable (fun p =>
      fderiv ℝ (fun W : Pos => 1 - D.χ (‖W‖ / signW D.row N))
        (velocity (p1 p) - velocity (p2 p)) (velocity (d1 p) - velocity (d2 p))) := by
    have hGfd : Measurable (fun Y' : Pos => fderiv ℝ Gfun Y') :=
      measurable_fderiv ℝ Gfun
    have hveldiff : Measurable (fun p => velocity (p1 p) - velocity (p2 p)) := hvel1.sub hvel2
    have hCLM : Measurable (fun p => fderiv ℝ Gfun (velocity (p1 p) - velocity (p2 p))) :=
      hGfd.comp hveldiff
    have hvd : Measurable (fun p => velocity (d1 p) - velocity (d2 p)) :=
      (continuous_snd.measurable.comp hd1).sub (continuous_snd.measurable.comp hd2)
    have hpair : Measurable (fun p : Config N × ℝ =>
        (fderiv ℝ Gfun (velocity (p1 p) - velocity (p2 p)),
          velocity (d1 p) - velocity (d2 p))) := hCLM.prod hvd
    have hev := (m1_eval_continuous (E := Pos) (F := ℝ)).measurable.comp hpair
    have hfun : (fun p : Config N × ℝ => fderiv ℝ Gfun
        (velocity (p1 p) - velocity (p2 p)) (velocity (d1 p) - velocity (d2 p))) =
        fun p : Config N × ℝ => fderiv ℝ (fun W : Pos => 1 - D.χ (‖W‖ / signW D.row N))
          (velocity (p1 p) - velocity (p2 p)) (velocity (d1 p) - velocity (d2 p)) := by
      funext p
      congr 2
      funext W
      simp only [Gfun, smoothExtend_eq_chi_of_nonneg D.hχ
        (div_nonneg (norm_nonneg W) hWpos.le)]
    rw [← hfun]
    exact hev
  let Texpr : Config N × ℝ → ℝ := fun p =>
    (⟪D.a N (flowClamp D.T (w p)) (p1 p) - D.a N (flowClamp D.T (w p)) (p2 p),
        fderiv ℝ (predictionForce D.α D.χ D.row N) (Y p)
          (position (d1 p) - position (d2 p))⟫_ℝ +
      ⟪fderiv ℝ (fun z : Phase => D.a N (flowClamp D.T (w p)) z) (p1 p) (d1 p) -
          fderiv ℝ (fun z : Phase => D.a N (flowClamp D.T (w p)) z) (p2 p) (d2 p),
        predictionForce D.α D.χ D.row N (Y p)⟫_ℝ) *
      (1 - smoothExtend D.χ (‖velocity (p1 p) - velocity (p2 p)‖ / signW D.row N)) +
    ⟪D.a N (flowClamp D.T (w p)) (p1 p) - D.a N (flowClamp D.T (w p)) (p2 p),
        predictionForce D.α D.χ D.row N (Y p)⟫_ℝ *
      fderiv ℝ (fun W : Pos => 1 - D.χ (‖W‖ / signW D.row N))
        (velocity (p1 p) - velocity (p2 p)) (velocity (d1 p) - velocity (d2 p))
  have hTmeas : Measurable Texpr :=
    ((hI1.add hI2).mul hGp).add (hI3.mul hGd)
  have hEq : (fun p : Config N × ℝ =>
      if p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) then
        cut_LT D.flow (D.a N) D.χ D.row n s i j p.2 p.1
      else 0) =
      fun p : Config N × ℝ =>
        if p.2 ∈ Set.Icc (0 : ℝ) H then Texpr p else 0 := by
    funext p
    by_cases hp : p.2 ∈ Set.Icc (0 : ℝ) H
    · have hpH : p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) := by simpa [H] using hp
      rw [if_pos hpH, if_pos hp]
      have htime : s + p.2 ∈ profileTimeInterval D.T := by
        refine ⟨by linarith [hs.1, hp.1], by linarith [hs.2, hp.2, hHle]⟩
      have hclamp : flowClamp D.T (s + p.2) = s + p.2 := flowClamp_eq_of_mem htime
      have hcut := cut_LT_eq_fderiv_cutPhi D.flow (D.a N) D.χ D.row n s i j p.2 p.1
      rw [hcut]
      change fderiv ℝ (cutPhi D.α (fun t z => D.a N t z) D.χ D.row N s p.2)
        (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i p.2 p.1,
          predictedPath D.α D.χ D.row D.flow.Φ n s N i j j p.2 p.1)
        (S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j i n p.2 p.1,
          S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j j n p.2 p.1) = Texpr p
      have hdiff1 : DifferentiableAt ℝ (D.a N (s + p.2))
          (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i p.2 p.1) :=
        (hDiff N hN (s + p.2) htime).differentiableAt
      have hdiff2 : DifferentiableAt ℝ (D.a N (s + p.2))
          (predictedPath D.α D.χ D.row D.flow.Φ n s N i j j p.2 p.1) :=
        (hDiff N hN (s + p.2) htime).differentiableAt
      have hscalar := fderiv_cutPhi_apply_eq (α := D.α) (χ := D.χ) (row := D.row)
        D.hχ hN D.hrow (a := fun t z => D.a N t z) (s := s) (u := p.2)
        (p := (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i p.2 p.1,
          predictedPath D.α D.χ D.row D.flow.Φ n s N i j j p.2 p.1))
        (d := (S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j i n p.2 p.1,
          S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j j n p.2 p.1))
        hdiff1 hdiff2
      rw [hscalar]
      have hη : (fun z : Phase => D.a N (s + p.2) z) = D.a N (s + p.2) := rfl
      simp only [Texpr, d1, d2, w, p1, p2, Y, hp, if_pos, hclamp, hη]
      rw [smoothExtend_eq_chi_of_nonneg D.hχ
        (div_nonneg (norm_nonneg _) hWpos.le)]
    · have hpH : p.2 ∉ Set.Icc (0 : ℝ) (signH D.row N) := by simpa [H] using hp
      simp [hp, hpH]
  rw [hEq]
  exact Measurable.ite hset hTmeas measurable_const

end RieszChaos.ProofsB.CutM1
