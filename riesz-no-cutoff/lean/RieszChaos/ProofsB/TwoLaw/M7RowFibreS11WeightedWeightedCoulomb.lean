module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7RowFibre.S11.Weighted.WeightedCoulomb
public import RieszChaos.ProofsB.TwoLaw.ProofsBeApplyCent
public import RieszChaos.ProofsB.TwoLaw.M7RowFibreS11WeightedWeightedAux
public import RieszChaos.ProofsB.TwoLaw.M7RowFibreS11WeightedWeightedIntegral
public import RieszChaos.ProofsB.TwoLaw.M7RowFibreS7S7Main

/-! Version for two laws of
`RieszChaos.ProofsB.M7RowFibre.S11.Weighted.WeightedCoulomb`:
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

theorem m7rf_fiber_weighted_expect_bound_coulomb_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hαd : α ≤ 2 - (row.d : ℝ)) (hd : (row.d : ℝ) = 0) :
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
            C * (N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ) := by
  intro η hη
  obtain ⟨Ctp, hCtp_nonneg, hCtp_all⟩ := m7rf_twopred_fiber_bound_uniform_gen hα hf hχ hrow
  obtain ⟨Cdec, hCdec0, hCdec⟩ := exists_profile_velocity_majorant_law hf
  have hη2 : 0 < η / 2 := by linarith
  obtain ⟨Clog, hClog0, hClog⟩ := exists_log_ratio_bound row hrow hη2
  have hd0 : 0 ≤ (row.d : ℝ) := by rw [hd]
  have hd1 : (row.d : ℝ) < 1 / 2 := by rw [hd]; norm_num
  have hα0 : 0 < α := hα.pos
  let Kint : ℝ := 8 * (20 * Cdec * dirichletI2)
  let Cint2 : ℝ := Kint * ((2 : ℝ) ^ (1 + (row.d : ℝ)) /
      (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) + 8 / 7)
  let Cint3 : ℝ := Kint * 4 * Clog
  let K0 : ℝ := spatialShellConstant (0 : ℝ) *
      (2 * ((64 / 7 : ℝ) + 32 + 2 * shiftTailConst 0 3))
  let C3eff : ℝ := K0 * Clog
  let C2L : ℝ := spatialShellConstant (row.d : ℝ) *
      (shiftCutConst (2 - (row.d : ℝ)) + shiftTailConst (row.d : ℝ) (2 - (row.d : ℝ))) *
      (2 : ℝ) ^ (row.d : ℝ)
  let C2G : ℝ := spatialShellConstant (row.d : ℝ) * shiftCutConst (2 - (row.d : ℝ)) *
      (2 : ℝ) ^ (row.d : ℝ)
  let C2 : ℝ := max C2L C2G
  let C2eff : ℝ := 2 * C2
  let Cfin : ℝ := Cint2 + Cint3 + Ctp * (C2eff + C3eff)
  have hCspnn : 0 ≤ spatialShellConstant (row.d : ℝ) :=
    spatialShellConstant_nonneg hd0 hd1
  have hsc2 : 0 ≤ shiftCutConst (2 - (row.d : ℝ)) :=
    shiftCutConst_nonneg (by linarith) (by linarith)
  have hst2 : 0 ≤ shiftTailConst (row.d : ℝ) (2 - (row.d : ℝ)) :=
    shiftTailConst_nonneg (by linarith) (by linarith)
  have hst03 : 0 ≤ shiftTailConst 0 3 :=
    shiftTailConst_nonneg (by norm_num) (by norm_num)
  have hK0nn : 0 ≤ K0 := by
    dsimp only [K0]
    have hinner : 0 ≤ (64 / 7 : ℝ) + 32 + 2 * shiftTailConst 0 3 := by linarith [hst03]
    exact mul_nonneg (spatialShellConstant_nonneg (by norm_num) (by norm_num))
      (by positivity)
  have hC2Lnn : 0 ≤ C2L := by dsimp only [C2L]; positivity
  have hC2Gnn : 0 ≤ C2G := by dsimp only [C2G]; positivity
  have hC2nn : 0 ≤ C2 := le_trans hC2Lnn (le_max_left _ _)
  have hC2effnn : 0 ≤ C2eff := by dsimp only [C2eff]; positivity
  have hKintnn : 0 ≤ Kint := by
    dsimp only [Kint]
    have h : 0 ≤ 20 * Cdec * dirichletI2 :=
      mul_nonneg (mul_nonneg (by norm_num) hCdec0) dirichletI2_nonneg
    positivity
  have hden2 : 0 < 1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ)) :=
    one_sub_half_rpow_pos (by linarith)
  have hCint2nn : 0 ≤ Cint2 := by
    dsimp only [Cint2]
    exact mul_nonneg hKintnn (by positivity)
  have hCint3nn : 0 ≤ Cint3 := by
    dsimp only [Cint3]
    have hK4 : 0 ≤ Kint * 4 := mul_nonneg hKintnn (by norm_num)
    positivity
  have hC3effnn : 0 ≤ C3eff := by dsimp only [C3eff]; positivity
  have hCfin_nn : 0 ≤ Cfin := by dsimp only [Cfin]; positivity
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
  have hsumpos : 0 < signA row N + u := by linarith [hapos, hu0]
  have hNpos : 0 < (N : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNη_half_le : (N : ℝ) ^ (η / 2) ≤ (N : ℝ) ^ η := rpow_half_le hN hη
  have hlog_le : 1 + Real.log ((2 * signRstar row N) / signA row N) ≤
      Clog * (N : ℝ) ^ η :=
    hClogN.trans (mul_le_mul_of_nonneg_left hNη_half_le hClog0)
  have htarget_ge1 : 1 ≤ (signA row N + u) ^ (-1 : ℝ) := by
    have h := one_le_rpow_target hapos hu0 hsum1 hd1
    rw [hd] at h
    simpa using h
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
  have hRpowd : (signRstar row N) ^ (row.d : ℝ) = 1 := by rw [hd]; simp
  have hMle : Mscale ^ (-1 + (row.d : ℝ)) ≤
      (2 : ℝ) * (signA row N + u) ^ (-1 : ℝ) := by
    have h := max_rpow_le_target (a := signA row N) (u := u) (d := (row.d : ℝ))
      hapos hu0 hd1
    rw [hd] at h
    simpa [Mscale, hd] using h
  have hD2' : D2 ≤ C2eff * (signA row N + u) ^ (-1 : ℝ) := by
    have hD2a : D2 ≤ C2 * Mscale ^ (-1 + (row.d : ℝ)) := by
      simpa [hRpowd] using hD2
    calc D2 ≤ C2 * Mscale ^ (-1 + (row.d : ℝ)) := hD2a
      _ ≤ C2 * ((2 : ℝ) * (signA row N + u) ^ (-1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hMle hC2nn
      _ = C2eff * (signA row N + u) ^ (-1 : ℝ) := by
          dsimp only [C2eff]; ring
  have hLa : signA row N < 2 * signRstar row N := by linarith [haR, hRpos]
  have hD3raw : u * D3 ≤
      K0 * (1 + Real.log ((2 * signRstar row N) / signA row N)) *
        (signA row N + u) ^ (-1 : ℝ) := by
    have h := weighted_double_sum_three_zero_le (d := (row.d : ℝ)) hd
      hapos hLpos hL1 hLa hu0 hu1
    simpa [D3, K0, hd] using h
  have hD3' : u * D3 ≤ C3eff * (N : ℝ) ^ η *
      (signA row N + u) ^ (-1 : ℝ) := by
    have hpow_nn : 0 ≤ (signA row N + u) ^ (-1 : ℝ) :=
      Real.rpow_nonneg hsumpos.le _
    calc u * D3 ≤ K0 * (1 + Real.log ((2 * signRstar row N) / signA row N)) *
          (signA row N + u) ^ (-1 : ℝ) := hD3raw
      _ ≤ K0 * (Clog * (N : ℝ) ^ η) * (signA row N + u) ^ (-1 : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_le hK0nn) hpow_nn
      _ = C3eff * (N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ) := by
          dsimp only [C3eff]; ring
  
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
  have hI2raw : I2 ≤ Cint2 * (signRstar row N) ^ (1 + (row.d : ℝ)) := by
    have h := m7rf_integral_fiberGoodSingle_le_pos_gen (hf := hf) (row := row) (hrow := hrow)
      (flow := flow) (χ := χ) (n := n) (s := s) (N := N) (i := i) (j := j)
      hN hs (u := u) (Z := Z) hS5 hCdec0 hCdec_s (l := (2 : ℝ))
      (by linarith) (by linarith)
    have hEq : (3 : ℝ) - ((2 : ℝ) - (row.d : ℝ)) = 1 + (row.d : ℝ) := by ring
    rw [hEq] at h
    simpa [I2, Cint2, Kint] using h
  have hI2 : I2 ≤ Cint2 * signRstar row N := by
    have hRpow1 : (signRstar row N) ^ (1 + (row.d : ℝ)) = signRstar row N := by
      rw [hd]; simp
    simpa [hRpow1] using hI2raw
  have hI3raw : I3 ≤ Kint * 4 *
      (1 + Real.log ((2 * signRstar row N) / signA row N)) := by
    have h := m7rf_integral_fiberGoodSingle_three_zero_le_gen (hf := hf) (row := row) (hrow := hrow)
      (flow := flow) (χ := χ) (n := n) (s := s) (N := N) (i := i) (j := j)
      hN hs (u := u) (Z := Z) hS5 hCdec0 hCdec_s hd
    simpa [I3, Kint] using h
  have hI3 : I3 ≤ Cint3 * (N : ℝ) ^ η := by
    have hK4nn : 0 ≤ Kint * 4 := mul_nonneg hKintnn (by norm_num)
    calc I3 ≤ Kint * 4 *
          (1 + Real.log ((2 * signRstar row N) / signA row N)) := hI3raw
      _ ≤ Kint * 4 * (Clog * (N : ℝ) ^ η) :=
          mul_le_mul_of_nonneg_left hlog_le hK4nn
      _ = Cint3 * (N : ℝ) ^ η := by dsimp only [Cint3]; ring
  have hI2nn : 0 ≤ I2 := by
    dsimp only [I2]
    exact integral_nonneg fun z =>
      m7rf_fiberGoodSingle_nonneg 2 α χ row flow n s N i j u Z z hN
  have hI3nn : 0 ≤ I3 := by
    dsimp only [I3]
    exact integral_nonneg fun z =>
      m7rf_fiberGoodSingle_nonneg 3 α χ row flow n s N i j u Z z hN
  let B2 : ℝ := Cint2 * signRstar row N +
      Ctp * (C2eff * (signA row N + u) ^ (-1 : ℝ))
  let B3 : ℝ := Cint3 * (N : ℝ) ^ η +
      Ctp * (C3eff * (N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ))
  have hSinv_nn : 0 ≤ (signA row N + u) ^ (-1 : ℝ) :=
    Real.rpow_nonneg hsumpos.le _
  have hNη_nn : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hNpos.le _
  have hB2nn : 0 ≤ B2 := by
    dsimp only [B2]
    exact add_nonneg (mul_nonneg hCint2nn hRpos.le)
      (mul_nonneg hCtp_nonneg (mul_nonneg hC2effnn hSinv_nn))
  have hB3nn : 0 ≤ B3 := by
    dsimp only [B3]
    exact add_nonneg (mul_nonneg hCint3nn hNη_nn)
      (mul_nonneg hCtp_nonneg (mul_nonneg (mul_nonneg hC3effnn hNη_nn) hSinv_nn))
  have hA2_le : (∫⁻ z : Phase, ENNReal.ofReal
        (m7rf_fiberGoodSingle 2 α χ row flow n s N i j u Z z) *
        ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
        ∂(oneParticleMeasure (lawD s))) ≤ ENNReal.ofReal B2 := by
    refine hlin2'.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [B2]
    exact add_le_add hI2 (mul_le_mul_of_nonneg_left hD2' hCtp_nonneg)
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
      have huI3 : u * I3 ≤ Cint3 * (N : ℝ) ^ η := by
        calc u * I3 ≤ 1 * I3 := by
              exact mul_le_mul_of_nonneg_right hu1.le hI3nn
          _ = I3 := one_mul I3
          _ ≤ Cint3 * (N : ℝ) ^ η := hI3
      have huD3 : Ctp * (u * D3) ≤
          Ctp * (C3eff * (N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hD3' hCtp_nonneg
      calc u * (I3 + Ctp * D3) = u * I3 + Ctp * (u * D3) := by ring
        _ ≤ Cint3 * (N : ℝ) ^ η +
              Ctp * (C3eff * (N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ)) :=
            add_le_add huI3 huD3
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
  
  have hR_le : (signRstar row N) ≤ (N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ) := by
    have hRle1 : (signRstar row N) ≤ 1 := by linarith [hRlt]
    calc (signRstar row N) ≤ 1 := hRle1
      _ = 1 * 1 := by norm_num
      _ ≤ (N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ) :=
          mul_le_mul hNη1 htarget_ge1 (by norm_num) hNη_nn
  have hB2le : B2 ≤ (Cint2 + Ctp * C2eff) * (N : ℝ) ^ η *
      (signA row N + u) ^ (-1 : ℝ) := by
    have hSinv_le : (signA row N + u) ^ (-1 : ℝ) ≤
        (N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hNη1 hSinv_nn
      simpa using h
    have hC2S_le : C2eff * (signA row N + u) ^ (-1 : ℝ) ≤
        C2eff * ((N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ)) :=
      mul_le_mul_of_nonneg_left hSinv_le hC2effnn
    have h2 : Ctp * (C2eff * (signA row N + u) ^ (-1 : ℝ)) ≤
        Ctp * (C2eff * ((N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ))) :=
      mul_le_mul_of_nonneg_left hC2S_le hCtp_nonneg
    dsimp only [B2]
    calc Cint2 * (signRstar row N) +
          Ctp * (C2eff * (signA row N + u) ^ (-1 : ℝ))
        ≤ Cint2 * ((N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ)) +
            Ctp * (C2eff * ((N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left hR_le hCint2nn) h2
      _ = (Cint2 + Ctp * C2eff) * (N : ℝ) ^ η *
            (signA row N + u) ^ (-1 : ℝ) := by ring
  have hB3le : B3 ≤ (Cint3 + Ctp * C3eff) * (N : ℝ) ^ η *
      (signA row N + u) ^ (-1 : ℝ) := by
    have hNη_le : (N : ℝ) ^ η ≤ (N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left htarget_ge1 hNη_nn
      simpa using h
    have h1 : Cint3 * (N : ℝ) ^ η ≤
        Cint3 * ((N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ)) :=
      mul_le_mul_of_nonneg_left hNη_le hCint3nn
    dsimp only [B3]
    calc Cint3 * (N : ℝ) ^ η +
          Ctp * (C3eff * (N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ))
        ≤ Cint3 * ((N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ)) +
            Ctp * (C3eff * (N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ)) :=
          add_le_add h1 le_rfl
      _ = (Cint3 + Ctp * C3eff) * (N : ℝ) ^ η *
            (signA row N + u) ^ (-1 : ℝ) := by ring
  have hBsum_le : B3 + B2 ≤
      Cfin * (N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ) := by
    calc B3 + B2
        ≤ (Cint3 + Ctp * C3eff) * (N : ℝ) ^ η *
              (signA row N + u) ^ (-1 : ℝ) +
            (Cint2 + Ctp * C2eff) * (N : ℝ) ^ η *
              (signA row N + u) ^ (-1 : ℝ) := add_le_add hB3le hB2le
      _ = Cfin * (N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ) := by
          dsimp only [Cfin]; ring
  have hRHSnn : 0 ≤ Cfin * (N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ) :=
    mul_nonneg (mul_nonneg hCfin_nn hNη_nn) hSinv_nn
  have hmain_le : ENNReal.ofReal (∫ z : Phase,
        m7rf_fiberGoodK α χ row flow n s N i j u Z z *
          ‖rieszKernel α (position z - ζ)‖ ∂(oneParticleMeasure (lawD s))) ≤
      ENNReal.ofReal (Cfin * (N : ℝ) ^ η * (signA row N + u) ^ (-1 : ℝ)) := by
    refine hlint_bound.trans ?_
    rw [← ENNReal.ofReal_add hB3nn hB2nn]
    exact ENNReal.ofReal_le_ofReal hBsum_le
  refine ⟨hint_weighted, ?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff hRHSnn).mp hmain_le

end RieszChaos.ProofsB.S11
