module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7RowFibre.S11.Weighted.WeightedMain
public import RieszChaos.ProofsB.TwoLaw.ProofsBeApplyCent
public import RieszChaos.ProofsB.TwoLaw.M7RowFibreS11WeightedWeightedAux
public import RieszChaos.ProofsB.TwoLaw.M7RowFibreS11WeightedWeightedIntegral
public import RieszChaos.ProofsB.TwoLaw.M7RowFibreS7S7Main

/-! Version for two laws of
`RieszChaos.ProofsB.M7RowFibre.S11.Weighted.WeightedMain`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7

theorem m7rf_fiber_weighted_expect_bound_subcritical_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hαd : α ≤ 2 - (row.d : ℝ)) (hdpos : 0 < (row.d : ℝ)) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (flow : IndependentVlasovFlow α T f) {n : ℕ} {s : ℝ} {i j : Fin N},
        i ≠ j → 1 ≤ N → s ∈ Set.Icc (0 : ℝ) T →
        ∀ {u : ℝ}, 0 < u → u ≤ signH row N →
        ∀ (Z : Config N), m7rf_S5FiberInput α T f χ row flow n s N i j u Z →
        ∀ ζ : Pos,
          Integrable (fun z : Phase => m7rf_fiberGoodK α χ row flow n s N i j u Z z *
              ‖rieszKernel α (position z - ζ)‖) (oneParticleMeasure (lawD s)) ∧
          (∫ z : Phase, m7rf_fiberGoodK α χ row flow n s N i j u Z z *
              ‖rieszKernel α (position z - ζ)‖ ∂(oneParticleMeasure (lawD s))) ≤
            C * (N : ℝ) ^ η *
              ((signRstar row N) ^ (row.d : ℝ) *
                (signA row N + u) ^ (-1 + (row.d : ℝ))) := by
  intro η hη
  obtain ⟨Ctp, hCtp_nonneg, hCtp_all⟩ := m7rf_twopred_fiber_bound_uniform_gen hα hf hχ hrow
  obtain ⟨Cdec, hCdec0, hCdec⟩ := exists_profile_velocity_majorant_law hf
  have hη2 : 0 < η / 2 := by linarith
  obtain ⟨Clog, hClog0, hClog⟩ := exists_log_ratio_bound row hrow hη2
  have hd0 : 0 ≤ (row.d : ℝ) := hdpos.le
  have hd1 : (row.d : ℝ) < 1 / 2 := predictionRow_d_lt_half hrow
  have hα0 : 0 < α := hα.pos
  let Kint : ℝ := 8 * (20 * Cdec * dirichletI2)
  let Cint2 : ℝ := Kint * ((2 : ℝ) ^ (1 + (row.d : ℝ)) /
      (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) + 8 / 7)
  let Cint3 : ℝ := Kint * ((2 : ℝ) ^ (row.d : ℝ) /
      (1 - (1 / 2 : ℝ) ^ (row.d : ℝ)) + 8 / 7)
  let C2L : ℝ := spatialShellConstant (row.d : ℝ) *
      (shiftCutConst (2 - (row.d : ℝ)) + shiftTailConst (row.d : ℝ) (2 - (row.d : ℝ))) *
      (2 : ℝ) ^ (row.d : ℝ)
  let C2G : ℝ := spatialShellConstant (row.d : ℝ) * shiftCutConst (2 - (row.d : ℝ)) *
      (2 : ℝ) ^ (row.d : ℝ)
  let C2 : ℝ := max C2L C2G
  let C3L : ℝ := spatialShellConstant (row.d : ℝ) *
      (shiftCutConst (3 - (row.d : ℝ)) + shiftTailConst (row.d : ℝ) (3 - (row.d : ℝ))) *
      (2 : ℝ) ^ (row.d : ℝ)
  let C3G : ℝ := spatialShellConstant (row.d : ℝ) * shiftCutConst (3 - (row.d : ℝ)) *
      (2 : ℝ) ^ (row.d : ℝ)
  let C3 : ℝ := max C3L C3G
  let Cfin : ℝ := Cint2 + Cint3 + Ctp * (C2 + C3) * (2 : ℝ) ^ (1 - (row.d : ℝ))
  have hCspnn : 0 ≤ spatialShellConstant (row.d : ℝ) :=
    spatialShellConstant_nonneg hd0 hd1
  have hsc2 : 0 ≤ shiftCutConst (2 - (row.d : ℝ)) :=
    shiftCutConst_nonneg (by linarith) (by linarith)
  have hst2 : 0 ≤ shiftTailConst (row.d : ℝ) (2 - (row.d : ℝ)) :=
    shiftTailConst_nonneg (by linarith) (by linarith)
  have hsc3 : 0 ≤ shiftCutConst (3 - (row.d : ℝ)) :=
    shiftCutConst_nonneg (by linarith) (by linarith)
  have hst3 : 0 ≤ shiftTailConst (row.d : ℝ) (3 - (row.d : ℝ)) :=
    shiftTailConst_nonneg (by linarith) (by linarith)
  have hC2Lnn : 0 ≤ C2L := by dsimp only [C2L]; positivity
  have hC2Gnn : 0 ≤ C2G := by dsimp only [C2G]; positivity
  have hC3Lnn : 0 ≤ C3L := by dsimp only [C3L]; positivity
  have hC3Gnn : 0 ≤ C3G := by dsimp only [C3G]; positivity
  have hC2nn : 0 ≤ C2 := le_trans hC2Lnn (le_max_left _ _)
  have hC3nn : 0 ≤ C3 := le_trans hC3Lnn (le_max_left _ _)
  have hKintnn : 0 ≤ Kint := by
    dsimp only [Kint]
    have h : 0 ≤ 20 * Cdec * dirichletI2 :=
      mul_nonneg (mul_nonneg (by norm_num) hCdec0) dirichletI2_nonneg
    positivity
  have hden2 : 0 < 1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ)) :=
    one_sub_half_rpow_pos (by linarith)
  have hden3 : 0 < 1 - (1 / 2 : ℝ) ^ (row.d : ℝ) := by
    have h := one_sub_half_rpow_pos hdpos; exact h
  have hCint2nn : 0 ≤ Cint2 := by
    dsimp only [Cint2]
    exact mul_nonneg hKintnn (by positivity)
  have hCint3nn : 0 ≤ Cint3 := by
    dsimp only [Cint3]
    exact mul_nonneg hKintnn (by positivity)
  have hCfin_nn : 0 ≤ Cfin := by
    dsimp only [Cfin]
    have h2pow : 0 ≤ (2 : ℝ) ^ (1 - (row.d : ℝ)) := Real.rpow_nonneg (by norm_num) _
    positivity
  refine ⟨Cfin, hCfin_nn, ?_⟩
  filter_upwards [eventually_signRstar_lt_half row hrow, eventually_signH_lt_half row hrow,
    hClog, eventually_ge_atTop 1] with N hRlt hHlt hClogN hNge
  intro flow n s i j hij hN hs u hu0 huh Z hS5 ζ
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hCdec_s : ∀ z : Phase, lawD s z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ) :=
    hCdec s hsprof
  have hRpos : 0 < signRstar row N := signRstar_pos row hN
  have hapos : 0 < signA row N := signA_pos row hN
  have haR : signA row N ≤ signRstar row N := signA_le_signRstar hrow hN
  have hLpos : 0 < 2 * signRstar row N := by positivity
  have hL1 : 2 * signRstar row N < 1 := by linarith [hRlt]
  have hu1 : u < 1 := by linarith [huh, hHlt]
  have hsum1 : signA row N + u < 1 := by
    have haH : signA row N ≤ signH row N := signA_le_signH hrow hN
    linarith
  have htarget_ge1 : 1 ≤ (signA row N + u) ^ (-1 + (row.d : ℝ)) :=
    one_le_rpow_target hapos hu0 hsum1 hd1
  have hNη1 : 1 ≤ (N : ℝ) ^ η := one_le_natCast_rpow hN hη
  
  obtain ⟨Kn, hKn0, hKbound⟩ := RieszChaos.Proofs.be_K_norm_bound_gen hf hα
  have hKint : Integrable (fun z : Phase => ‖rieszKernel α (position z - ζ)‖)
      (oneParticleMeasure (lawD s)) := by
    have h := (hKbound s hsprof ζ).1
    simpa [oneParticleMeasure, vlasovMeasure, position] using h
  have hKbdd : ∀ z : Phase,
      ‖m7rf_fiberGoodK α χ row flow n s N i j u Z z‖ ≤
        u * (signA row N) ^ (-3 + (row.d : ℝ)) +
          (signA row N) ^ (-2 + (row.d : ℝ)) := by
    intro z
    have hnn := m7rf_fiberGoodK_nonneg (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j) (u := u) (Z := Z)
      (z := z) hN hu0.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, m7rf_fiberGoodK_eq_combination]
    have h3 := m7rf_fiberGoodSingle_le_const 3 α χ row flow n s N i j u Z z hN (by linarith)
    have h2 := m7rf_fiberGoodSingle_le_const 2 α χ row flow n s N i j u Z z hN (by linarith)
    exact add_le_add (mul_le_mul_of_nonneg_left h3 hu0.le) h2
  have hint_weighted : Integrable (fun z : Phase =>
        m7rf_fiberGoodK α χ row flow n s N i j u Z z *
          ‖rieszKernel α (position z - ζ)‖) (oneParticleMeasure (lawD s)) :=
    hKint.bdd_mul (m7rf_measurable_fiberGoodK α χ row flow n s N i j u Z hS5 hN).aestronglyMeasurable
      (Filter.Eventually.of_forall hKbdd)
  
  set D2 : ℝ := ∑' m : ℕ,
      (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
          (-(2 - (row.d : ℝ))) *
        (∑' q : ℕ, spatialSummand (row.d : ℝ)
          ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q) with hD2def
  set D3 : ℝ := ∑' m : ℕ,
      (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
          (-(3 - (row.d : ℝ))) *
        (∑' q : ℕ, spatialSummand (row.d : ℝ)
          ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q) with hD3def
  set Mscale : ℝ := max (signA row N) u with hMscale
  have hD2 : D2 ≤ C2 * (signRstar row N) ^ (row.d : ℝ) *
      Mscale ^ (-1 + (row.d : ℝ)) := by
    have hAnnn : 0 ≤ (signRstar row N) ^ (row.d : ℝ) := Real.rpow_nonneg hRpos.le _
    have hMnn : 0 ≤ Mscale ^ (-1 + (row.d : ℝ)) :=
      Real.rpow_nonneg (le_of_lt (lt_max_of_lt_left hapos)) _
    by_cases huL : u ≤ 2 * signRstar row N
    · have h := weighted_double_sum_two_le_L (d := (row.d : ℝ)) (a := signA row N)
        (L := 2 * signRstar row N) (u := u) (R := signRstar row N)
        hd0 hd1 hapos haR hRpos rfl hL1 hu0 hu1 huL
      have h' : D2 ≤ C2L * (signRstar row N) ^ (row.d : ℝ) *
          Mscale ^ (-1 + (row.d : ℝ)) := by simpa [D2, C2L, Mscale] using h
      refine h'.trans ?_
      have hCL : C2L ≤ C2 := le_max_left _ _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCL hAnnn) hMnn
    · have hLu : 2 * signRstar row N ≤ u := le_of_not_ge huL
      have h := weighted_double_sum_two_le_of_L_le (d := (row.d : ℝ)) (a := signA row N)
        (L := 2 * signRstar row N) (u := u) (R := signRstar row N)
        hd0 hd1 hapos haR hRpos rfl hL1 hu0 hu1 hLu
      have h' : D2 ≤ C2G * (signRstar row N) ^ (row.d : ℝ) *
          Mscale ^ (-1 + (row.d : ℝ)) := by simpa [D2, C2G, Mscale] using h
      refine h'.trans ?_
      have hCG : C2G ≤ C2 := le_max_right _ _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCG hAnnn) hMnn
  have hD3 : u * D3 ≤ C3 * (signRstar row N) ^ (row.d : ℝ) *
      Mscale ^ (-1 + (row.d : ℝ)) := by
    have hAnnn : 0 ≤ (signRstar row N) ^ (row.d : ℝ) := Real.rpow_nonneg hRpos.le _
    have hMnn : 0 ≤ Mscale ^ (-1 + (row.d : ℝ)) :=
      Real.rpow_nonneg (le_of_lt (lt_max_of_lt_left hapos)) _
    by_cases huL : u ≤ 2 * signRstar row N
    · have h := weighted_double_sum_three_le_L (d := (row.d : ℝ)) (a := signA row N)
        (L := 2 * signRstar row N) (u := u) (R := signRstar row N)
        hd0 hd1 hdpos hapos haR hRpos rfl hL1 hu0 hu1 huL
      have h' : u * D3 ≤ C3L * (signRstar row N) ^ (row.d : ℝ) *
          Mscale ^ (-1 + (row.d : ℝ)) := by simpa [D3, C3L, Mscale] using h
      refine h'.trans ?_
      have hCL : C3L ≤ C3 := le_max_left _ _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCL hAnnn) hMnn
    · have hLu : 2 * signRstar row N ≤ u := le_of_not_ge huL
      have h := weighted_double_sum_three_le_of_L_le (d := (row.d : ℝ)) (a := signA row N)
        (L := 2 * signRstar row N) (u := u) (R := signRstar row N)
        hd0 hd1 hdpos hapos haR hRpos rfl hL1 hu0 hu1 hLu
      have h' : u * D3 ≤ C3G * (signRstar row N) ^ (row.d : ℝ) *
          Mscale ^ (-1 + (row.d : ℝ)) := by simpa [D3, C3G, Mscale] using h
      refine h'.trans ?_
      have hCG : C3G ≤ C3 := le_max_right _ _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCG hAnnn) hMnn
  
  have hCtp : ∀ {r c : ℝ}, 0 ≤ r → 0 ≤ c →
      oneParticleMeasure (lawD s)
        {z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z ∧
          fiberRel α χ row flow n s N i j u Z z ≤ r ∧
          ‖position z - ζ‖ ≤ c} ≤
        ENNReal.ofReal (Ctp * min (r ^ 3) (min (c ^ 3) (r ^ 3 * c ^ 3 / u ^ 3))) := by
    intro r c hr hc
    have h := hCtp_all flow hij hN hs hu0 huh Z hS5 hr hc ζ
    simpa [fiberRel] using h
  
  set I2 : ℝ := ∫ z : Phase,
      m7rf_fiberGoodSingle 2 α χ row flow n s N i j u Z z ∂(oneParticleMeasure (lawD s))
    with hI2def
  set I3 : ℝ := ∫ z : Phase,
      m7rf_fiberGoodSingle 3 α χ row flow n s N i j u Z z ∂(oneParticleMeasure (lawD s))
    with hI3def
  have hlin2 := m7rf_lintegral_fiberGoodSingle_kernel_le_ofReal_gen (hf := hf) (row := row)
    (flow := flow) (χ := χ) (n := n) (s := s) (N := N) (i := i) (j := j)
    hN hs (u := u) (Z := Z) hS5 (l := (2 : ℝ)) (by linarith) ζ
    hα0 hαd hd0 hd1 hu0 hu1 hL1 hCtp_nonneg hCtp
  have hlin2' : (∫⁻ z : Phase, ENNReal.ofReal
        (m7rf_fiberGoodSingle 2 α χ row flow n s N i j u Z z) *
        ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
        ∂(oneParticleMeasure (lawD s))) ≤
      ENNReal.ofReal (I2 + Ctp * D2) := by
    simpa [I2, D2] using hlin2
  have hlin3 := m7rf_lintegral_fiberGoodSingle_kernel_le_ofReal_gen (hf := hf) (row := row)
    (flow := flow) (χ := χ) (n := n) (s := s) (N := N) (i := i) (j := j)
    hN hs (u := u) (Z := Z) hS5 (l := (3 : ℝ)) (by linarith) ζ
    hα0 hαd hd0 hd1 hu0 hu1 hL1 hCtp_nonneg hCtp
  have hlin3' : (∫⁻ z : Phase, ENNReal.ofReal
        (m7rf_fiberGoodSingle 3 α χ row flow n s N i j u Z z) *
        ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
        ∂(oneParticleMeasure (lawD s))) ≤
      ENNReal.ofReal (I3 + Ctp * D3) := by
    simpa [I3, D3] using hlin3
  have hI2 : I2 ≤ Cint2 * (signRstar row N) ^ (1 + (row.d : ℝ)) := by
    have h := m7rf_integral_fiberGoodSingle_le_pos_gen (hf := hf) (row := row) (hrow := hrow)
      (flow := flow) (χ := χ) (n := n) (s := s) (N := N) (i := i) (j := j)
      hN hs (u := u) (Z := Z) hS5 hCdec0 hCdec_s (l := (2 : ℝ))
      (by linarith) (by linarith)
    have hEq : (3 : ℝ) - ((2 : ℝ) - (row.d : ℝ)) = 1 + (row.d : ℝ) := by ring
    rw [hEq] at h
    simpa [I2, Cint2, Kint] using h
  have hI3 : I3 ≤ Cint3 * (signRstar row N) ^ (row.d : ℝ) := by
    have h := m7rf_integral_fiberGoodSingle_le_pos_gen (hf := hf) (row := row) (hrow := hrow)
      (flow := flow) (χ := χ) (n := n) (s := s) (N := N) (i := i) (j := j)
      hN hs (u := u) (Z := Z) hS5 hCdec0 hCdec_s (l := (3 : ℝ))
      (by linarith) (by linarith)
    simpa [I3, Cint3, Kint] using h
  have hI2nn : 0 ≤ I2 := by
    dsimp only [I2]
    exact integral_nonneg fun z =>
      m7rf_fiberGoodSingle_nonneg 2 α χ row flow n s N i j u Z z hN
  have hI3nn : 0 ≤ I3 := by
    dsimp only [I3]
    exact integral_nonneg fun z =>
      m7rf_fiberGoodSingle_nonneg 3 α χ row flow n s N i j u Z z hN
  let B2 : ℝ := Cint2 * (signRstar row N) ^ (1 + (row.d : ℝ)) +
      Ctp * (C2 * (signRstar row N) ^ (row.d : ℝ) * Mscale ^ (-1 + (row.d : ℝ)))
  let B3 : ℝ := Cint3 * (signRstar row N) ^ (row.d : ℝ) +
      Ctp * (C3 * (signRstar row N) ^ (row.d : ℝ) * Mscale ^ (-1 + (row.d : ℝ)))
  have hR_pow_nn : 0 ≤ (signRstar row N) ^ (row.d : ℝ) := Real.rpow_nonneg hRpos.le _
  have hM_pow_nn : 0 ≤ Mscale ^ (-1 + (row.d : ℝ)) :=
    Real.rpow_nonneg (le_of_lt (lt_max_of_lt_left hapos)) _
  have hB2nn : 0 ≤ B2 := by
    dsimp only [B2]
    have hR1d : 0 ≤ (signRstar row N) ^ (1 + (row.d : ℝ)) := Real.rpow_nonneg hRpos.le _
    positivity
  have hB3nn : 0 ≤ B3 := by
    dsimp only [B3]
    positivity
  have hA2_le : (∫⁻ z : Phase, ENNReal.ofReal
        (m7rf_fiberGoodSingle 2 α χ row flow n s N i j u Z z) *
        ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
        ∂(oneParticleMeasure (lawD s))) ≤ ENNReal.ofReal B2 := by
    refine hlin2'.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [B2]
    exact add_le_add hI2 (mul_le_mul_of_nonneg_left hD2 hCtp_nonneg)
  have hA3_le : ENNReal.ofReal u *
      (∫⁻ z : Phase, ENNReal.ofReal
        (m7rf_fiberGoodSingle 3 α χ row flow n s N i j u Z z) *
        ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
        ∂(oneParticleMeasure (lawD s))) ≤ ENNReal.ofReal B3 := by
    have hmul := mul_le_mul_right hlin3' (ENNReal.ofReal u)
    have hmul_eq : ENNReal.ofReal u * ENNReal.ofReal (I3 + Ctp * D3) =
        ENNReal.ofReal (u * (I3 + Ctp * D3)) := by
      rw [ENNReal.ofReal_mul hu0.le]
    rw [hmul_eq] at hmul
    have hb : u * (I3 + Ctp * D3) ≤ B3 := by
      dsimp only [B3]
      have huI3 : u * I3 ≤ Cint3 * (signRstar row N) ^ (row.d : ℝ) := by
        calc u * I3 ≤ 1 * I3 := by
              exact mul_le_mul_of_nonneg_right hu1.le hI3nn
          _ = I3 := one_mul I3
          _ ≤ Cint3 * (signRstar row N) ^ (row.d : ℝ) := hI3
      have huD3 : Ctp * (u * D3) ≤
          Ctp * (C3 * (signRstar row N) ^ (row.d : ℝ) * Mscale ^ (-1 + (row.d : ℝ))) :=
        mul_le_mul_of_nonneg_left hD3 hCtp_nonneg
      calc u * (I3 + Ctp * D3) = u * I3 + Ctp * (u * D3) := by ring
        _ ≤ Cint3 * (signRstar row N) ^ (row.d : ℝ) +
              Ctp * (C3 * (signRstar row N) ^ (row.d : ℝ) *
                Mscale ^ (-1 + (row.d : ℝ))) := add_le_add huI3 huD3
    exact hmul.trans (ENNReal.ofReal_le_ofReal hb)
  
  have hFnn : ∀ z : Phase, 0 ≤ m7rf_fiberGoodK α χ row flow n s N i j u Z z *
      ‖rieszKernel α (position z - ζ)‖ := fun z =>
    mul_nonneg (m7rf_fiberGoodK_nonneg (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j) (u := u)
      (Z := Z) (z := z) hN hu0.le) (norm_nonneg _)
  have hofF : ENNReal.ofReal (∫ z : Phase,
        m7rf_fiberGoodK α χ row flow n s N i j u Z z *
          ‖rieszKernel α (position z - ζ)‖ ∂(oneParticleMeasure (lawD s))) =
      ∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodK α χ row flow n s N i j u Z z *
          ‖rieszKernel α (position z - ζ)‖) ∂(oneParticleMeasure (lawD s)) :=
    ofReal_integral_eq_lintegral_ofReal hint_weighted (Filter.Eventually.of_forall hFnn)
  have hlintF_eq : (∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodK α χ row flow n s N i j u Z z *
          ‖rieszKernel α (position z - ζ)‖) ∂(oneParticleMeasure (lawD s))) =
      ∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodK α χ row flow n s N i j u Z z) *
        ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
        ∂(oneParticleMeasure (lawD s)) := by
    apply lintegral_congr; intro z
    exact ENNReal.ofReal_mul (m7rf_fiberGoodK_nonneg (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
      (u := u) (Z := Z) (z := z) hN hu0.le)
  have hsplit := m7rf_lintegral_fiberGoodK_mul_kernel_eq_gen (lawD := lawD) (u := u) (Z := Z) (ζ := ζ)
    hN hu0.le hS5
  have hlint_bound : ENNReal.ofReal (∫ z : Phase,
        m7rf_fiberGoodK α χ row flow n s N i j u Z z *
          ‖rieszKernel α (position z - ζ)‖ ∂(oneParticleMeasure (lawD s))) ≤
      ENNReal.ofReal B3 + ENNReal.ofReal B2 := by
    rw [hofF]
    calc (∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodK α χ row flow n s N i j u Z z *
          ‖rieszKernel α (position z - ζ)‖) ∂(oneParticleMeasure (lawD s)))
        = ∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodK α χ row flow n s N i j u Z z) *
            ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
            ∂(oneParticleMeasure (lawD s)) := hlintF_eq
      _ = ENNReal.ofReal u *
            (∫⁻ z : Phase, ENNReal.ofReal
              (m7rf_fiberGoodSingle 3 α χ row flow n s N i j u Z z) *
              ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
              ∂(oneParticleMeasure (lawD s))) +
          (∫⁻ z : Phase, ENNReal.ofReal
              (m7rf_fiberGoodSingle 2 α χ row flow n s N i j u Z z) *
              ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
              ∂(oneParticleMeasure (lawD s))) := hsplit
      _ ≤ ENNReal.ofReal B3 + ENNReal.ofReal B2 := add_le_add hA3_le hA2_le
  
  have hR1d_le : (signRstar row N) ^ (1 + (row.d : ℝ)) ≤
      (signRstar row N) ^ (row.d : ℝ) := by
    have h : (signRstar row N) ^ (1 + (row.d : ℝ)) =
        (signRstar row N) ^ (row.d : ℝ) * signRstar row N := by
      rw [add_comm, Real.rpow_add hRpos, Real.rpow_one]
    rw [h]
    have := mul_le_mul_of_nonneg_left (by linarith : signRstar row N ≤ 1) hR_pow_nn
    simpa using this
  have hR_le_factor : (signRstar row N) ^ (row.d : ℝ) ≤
      (signRstar row N) ^ (row.d : ℝ) * (signA row N + u) ^ (-1 + (row.d : ℝ)) := by
    have := mul_le_mul_of_nonneg_left htarget_ge1 hR_pow_nn
    simpa using this
  have hM_le_factor : Mscale ^ (-1 + (row.d : ℝ)) ≤
      (2 : ℝ) ^ (1 - (row.d : ℝ)) * (signA row N + u) ^ (-1 + (row.d : ℝ)) :=
    max_rpow_le_target hapos hu0 hd1
  have hBsum_le : B3 + B2 ≤
      Cfin * (signRstar row N) ^ (row.d : ℝ) * (signA row N + u) ^ (-1 + (row.d : ℝ)) := by
    have hpow_nn : 0 ≤ (signA row N + u) ^ (-1 + (row.d : ℝ)) :=
      Real.rpow_nonneg (by linarith) _
    have hfac4nn : 0 ≤ (2 : ℝ) ^ (1 - (row.d : ℝ)) := Real.rpow_nonneg (by norm_num) _
    have h1 : Cint2 * (signRstar row N) ^ (1 + (row.d : ℝ)) ≤
        Cint2 * ((signRstar row N) ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ))) := by
      refine mul_le_mul_of_nonneg_left ?_ hCint2nn
      exact hR1d_le.trans hR_le_factor
    have h2 : Cint3 * (signRstar row N) ^ (row.d : ℝ) ≤
        Cint3 * ((signRstar row N) ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ))) :=
      mul_le_mul_of_nonneg_left hR_le_factor hCint3nn
    have h3 : Ctp * (C2 * (signRstar row N) ^ (row.d : ℝ) * Mscale ^ (-1 + (row.d : ℝ))) ≤
        Ctp * (C2 * (signRstar row N) ^ (row.d : ℝ) *
          ((2 : ℝ) ^ (1 - (row.d : ℝ)) * (signA row N + u) ^ (-1 + (row.d : ℝ)))) := by
      refine mul_le_mul_of_nonneg_left ?_ hCtp_nonneg
      exact mul_le_mul_of_nonneg_left hM_le_factor (mul_nonneg hC2nn hR_pow_nn)
    have h4 : Ctp * (C3 * (signRstar row N) ^ (row.d : ℝ) * Mscale ^ (-1 + (row.d : ℝ))) ≤
        Ctp * (C3 * (signRstar row N) ^ (row.d : ℝ) *
          ((2 : ℝ) ^ (1 - (row.d : ℝ)) * (signA row N + u) ^ (-1 + (row.d : ℝ)))) := by
      refine mul_le_mul_of_nonneg_left ?_ hCtp_nonneg
      exact mul_le_mul_of_nonneg_left hM_le_factor (mul_nonneg hC3nn hR_pow_nn)
    dsimp only [B2, B3, Cfin]
    linarith [h1, h2, h3, h4]
  have hRHSnn : 0 ≤ Cfin * (N : ℝ) ^ η *
      ((signRstar row N) ^ (row.d : ℝ) *
        (signA row N + u) ^ (-1 + (row.d : ℝ))) := by
    positivity
  have hmain_le : ENNReal.ofReal (∫ z : Phase,
        m7rf_fiberGoodK α χ row flow n s N i j u Z z *
          ‖rieszKernel α (position z - ζ)‖ ∂(oneParticleMeasure (lawD s))) ≤
      ENNReal.ofReal (Cfin * (N : ℝ) ^ η *
        ((signRstar row N) ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ)))) := by
    refine hlint_bound.trans ?_
    rw [← ENNReal.ofReal_add hB3nn hB2nn]
    apply ENNReal.ofReal_le_ofReal
    have hpow_factor_nn : 0 ≤ (signA row N + u) ^ (-1 + (row.d : ℝ)) :=
      Real.rpow_nonneg (by linarith) _
    have hCfin_le : Cfin ≤ Cfin * (N : ℝ) ^ η := by
      have h := mul_le_mul_of_nonneg_left hNη1 hCfin_nn
      simpa using h
    have hBsum_le' : B3 + B2 ≤ (Cfin * (N : ℝ) ^ η) *
        ((signRstar row N) ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ))) := by
      refine hBsum_le.trans ?_
      calc Cfin * (signRstar row N) ^ (row.d : ℝ) *
            (signA row N + u) ^ (-1 + (row.d : ℝ))
          = Cfin * ((signRstar row N) ^ (row.d : ℝ) *
              (signA row N + u) ^ (-1 + (row.d : ℝ))) := by ring
        _ ≤ (Cfin * (N : ℝ) ^ η) *
              ((signRstar row N) ^ (row.d : ℝ) *
                (signA row N + u) ^ (-1 + (row.d : ℝ))) :=
            mul_le_mul_of_nonneg_right hCfin_le (mul_nonneg hR_pow_nn hpow_factor_nn)
    exact hBsum_le'
  refine ⟨hint_weighted, ?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff hRHSnn).mp hmain_le

end RieszChaos.ProofsB.S11
