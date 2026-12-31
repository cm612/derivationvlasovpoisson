module

public import RieszChaos.ProofsB.CutTransport.FinA1
public import RieszChaos.ProofsB.CutM1.CutLTMeas

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.FinA

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.CutM1

/-- Measurability of the cut LT indicator for a general symbol family `a` (port of
`m1_measurable_cutLT_indicator`). -/
theorem fia_measurable_cutLT_indicator (D : CutTrial) (a : ℕ → ℝ → Phase → Pos)
    (hDiffA : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, Differentiable ℝ (a N t))
    (hcontA : ∀ N : ℕ, 1 ≤ N → Continuous (Function.uncurry fun t : ℝ => a N (flowClamp D.T t)))
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (hN2 : 2 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) D.T)
    (i j : Fin N) (hij : i ≠ j) :
    Measurable (fun p : Config N × ℝ =>
      if p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) then
        cut_LT D.flow (a N) D.χ D.row n s i j p.2 p.1
      else 0) := by
  have hDiff := hDiffA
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
  have ha1 : Measurable (fun p => a N (flowClamp D.T (w p)) (p1 p)) :=
    ((hcontA N hN).measurable).comp (hw.prodMk hp1)
  have ha2 : Measurable (fun p => a N (flowClamp D.T (w p)) (p2 p)) :=
    ((hcontA N hN).measurable).comp (hw.prodMk hp2)
  have hda1 : Measurable (fun p =>
      fderiv ℝ (fun z : Phase => a N (flowClamp D.T (w p)) z) (p1 p)) :=
    (measurable_fderiv_with_param (𝕜 := ℝ) (f := fun (t : ℝ) (z : Phase) => a N (flowClamp D.T t) z) (hcontA N hN)).comp (hw.prodMk hp1)
  have hda2 : Measurable (fun p =>
      fderiv ℝ (fun z : Phase => a N (flowClamp D.T (w p)) z) (p2 p)) :=
    (measurable_fderiv_with_param (𝕜 := ℝ) (f := fun (t : ℝ) (z : Phase) => a N (flowClamp D.T t) z) (hcontA N hN)).comp (hw.prodMk hp2)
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
      a N (flowClamp D.T (w p)) (p1 p) - a N (flowClamp D.T (w p)) (p2 p)) :=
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
      fderiv ℝ (fun z : Phase => a N (flowClamp D.T (w p)) z) (p1 p) (d1 p)) := by
    have hpair : Measurable (fun p : Config N × ℝ =>
        (fderiv ℝ (fun z : Phase => a N (flowClamp D.T (w p)) z) (p1 p), d1 p)) :=
      hda1.prod hd1
    exact (m1_eval_continuous (E := Phase) (F := Pos)).measurable.comp hpair
  have hBd2 : Measurable (fun p =>
      fderiv ℝ (fun z : Phase => a N (flowClamp D.T (w p)) z) (p2 p) (d2 p)) := by
    have hpair : Measurable (fun p : Config N × ℝ =>
        (fderiv ℝ (fun z : Phase => a N (flowClamp D.T (w p)) z) (p2 p), d2 p)) :=
      hda2.prod hd2
    exact (m1_eval_continuous (E := Phase) (F := Pos)).measurable.comp hpair
  have hBe : Measurable (fun p =>
      fderiv ℝ (fun z : Phase => a N (flowClamp D.T (w p)) z) (p1 p) (d1 p) -
        fderiv ℝ (fun z : Phase => a N (flowClamp D.T (w p)) z) (p2 p) (d2 p)) :=
    hBd1.sub hBd2
  have hinner : ∀ {u v : Config N × ℝ → Pos},
      Measurable u → Measurable v → Measurable (fun x => ⟪u x, v x⟫_ℝ) := by
    intro u v hu hv
    have hpair : Measurable (fun x : Config N × ℝ => (u x, v x)) := hu.prod hv
    exact (continuous_inner (E := Pos)).measurable.comp hpair
  have hI1 : Measurable (fun p => ⟪a N (flowClamp D.T (w p)) (p1 p) -
      a N (flowClamp D.T (w p)) (p2 p),
      fderiv ℝ (predictionForce D.α D.χ D.row N) (Y p)
        (position (d1 p) - position (d2 p))⟫_ℝ) := hinner hAe hDFd
  have hI2 : Measurable (fun p =>
      ⟪fderiv ℝ (fun z : Phase => a N (flowClamp D.T (w p)) z) (p1 p) (d1 p) -
        fderiv ℝ (fun z : Phase => a N (flowClamp D.T (w p)) z) (p2 p) (d2 p),
      predictionForce D.α D.χ D.row N (Y p)⟫_ℝ) := hinner hBe hFe
  have hI3 : Measurable (fun p =>
      ⟪a N (flowClamp D.T (w p)) (p1 p) -
        a N (flowClamp D.T (w p)) (p2 p),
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
    (⟪a N (flowClamp D.T (w p)) (p1 p) - a N (flowClamp D.T (w p)) (p2 p),
        fderiv ℝ (predictionForce D.α D.χ D.row N) (Y p)
          (position (d1 p) - position (d2 p))⟫_ℝ +
      ⟪fderiv ℝ (fun z : Phase => a N (flowClamp D.T (w p)) z) (p1 p) (d1 p) -
          fderiv ℝ (fun z : Phase => a N (flowClamp D.T (w p)) z) (p2 p) (d2 p),
        predictionForce D.α D.χ D.row N (Y p)⟫_ℝ) *
      (1 - smoothExtend D.χ (‖velocity (p1 p) - velocity (p2 p)‖ / signW D.row N)) +
    ⟪a N (flowClamp D.T (w p)) (p1 p) - a N (flowClamp D.T (w p)) (p2 p),
        predictionForce D.α D.χ D.row N (Y p)⟫_ℝ *
      fderiv ℝ (fun W : Pos => 1 - D.χ (‖W‖ / signW D.row N))
        (velocity (p1 p) - velocity (p2 p)) (velocity (d1 p) - velocity (d2 p))
  have hTmeas : Measurable Texpr :=
    ((hI1.add hI2).mul hGp).add (hI3.mul hGd)
  have hEq : (fun p : Config N × ℝ =>
      if p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) then
        cut_LT D.flow (a N) D.χ D.row n s i j p.2 p.1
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
      have hcut := cut_LT_eq_fderiv_cutPhi D.flow (a N) D.χ D.row n s i j p.2 p.1
      rw [hcut]
      change fderiv ℝ (cutPhi D.α (fun t z => a N t z) D.χ D.row N s p.2)
        (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i p.2 p.1,
          predictedPath D.α D.χ D.row D.flow.Φ n s N i j j p.2 p.1)
        (S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j i n p.2 p.1,
          S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j j n p.2 p.1) = Texpr p
      have hdiff1 : DifferentiableAt ℝ (a N (s + p.2))
          (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i p.2 p.1) :=
        (hDiff N hN (s + p.2) htime).differentiableAt
      have hdiff2 : DifferentiableAt ℝ (a N (s + p.2))
          (predictedPath D.α D.χ D.row D.flow.Φ n s N i j j p.2 p.1) :=
        (hDiff N hN (s + p.2) htime).differentiableAt
      have hscalar := fderiv_cutPhi_apply_eq (α := D.α) (χ := D.χ) (row := D.row)
        D.hχ hN D.hrow (a := fun t z => a N t z) (s := s) (u := p.2)
        (p := (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i p.2 p.1,
          predictedPath D.α D.χ D.row D.flow.Φ n s N i j j p.2 p.1))
        (d := (S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j i n p.2 p.1,
          S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j j n p.2 p.1))
        hdiff1 hdiff2
      rw [hscalar]
      have hη : (fun z : Phase => a N (s + p.2) z) = a N (s + p.2) := rfl
      simp only [Texpr, d1, d2, w, p1, p2, Y, hp, if_pos, hclamp, hη]
      rw [smoothExtend_eq_chi_of_nonneg D.hχ
        (div_nonneg (norm_nonneg _) hWpos.le)]
    · have hpH : p.2 ∉ Set.Icc (0 : ℝ) (signH D.row N) := by simpa [H] using hp
      simp [hp, hpH]
  rw [hEq]
  exact Measurable.ite hset hTmeas measurable_const


end RieszChaos.ProofsB.FinA
