module

public import VPFPChaos.Tracking.A4.A4WeightAdj
public import VPFPChaos.Tracking.A4.A4UWeightBound
public import VPFPChaos.Tracking.A4.EnergyMeasurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A4 energy reduction: from the weak-backward energy inequality to `eq:back`

The scalar energy input `trkA4_EnergyL2Bound` of block A4 follows from one integrated
weak-backward energy inequality: for the backward test function `u` and `G = ∇_v u`,
`2ν ∫∫ |G|² w ≤ M(t) + ∫∫ u² |L^* w|`, where `M(t) = ∫ u(t,·)² w` and `L^* w` is
the adjoint weight coefficient `trkA4_LstarW`.

This file states that residual inequality as `trkA4_WeakBackwardEnergyInequality`
and proves it implies the exact production `trkA4_EnergyL2Bound` and TeX-shaped
`trkA4_EnergyL2TeXBound`, using the unconditional Jensen bound
`trkA4_lintegral_u_weighted_sq_le` and the pointwise adjoint bound
`trkA4_abs_LstarW_le`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2

/-- The integrated weak-backward energy inequality (`D(u²) = 2ν |G|²` integrated
against `w`, with the adjoint coefficient `L^* w` bounded in absolute value). -/
def trkA4_WeakBackwardEnergyInequality : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkA4_Mollifier φ →
  ∀ (lam : ℝ), 0 < lam → lam ≤ κ / 2 → lam ≤ 1 / 2 →
  ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
  ∀ (E : ℝ → Pos → Pos),
    Measurable (fun p : ℝ × Pos => E p.1 p.2) →
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
  ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
  ∀ (N : ℕ), 2 ≤ N →
  ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
    trkA4_Flow ν T E W Φ →
    ∀ (y : Pos) (k : Fin 3) (t : ℝ), 0 ≤ t → t ≤ T →
      ENNReal.ofReal (2 * ν) *
        (∫⁻ s in Set.Ioc (0 : ℝ) t,
          ∫⁻ z : Phase,
            ENNReal.ofReal (trkA4_w m lam z) *
              ENNReal.ofReal
                (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ 2) ∂volume)
        ≤ (∫⁻ z : Phase,
              ENNReal.ofReal (trkA4_w m lam z) *
                ENNReal.ofReal
                  (trkA4_u φ (trkA4_a N) W Φ t t y k z ^ 2) ∂volume)
          + ∫⁻ s in Set.Ioc (0 : ℝ) t,
              ∫⁻ z : Phase,
                ENNReal.ofReal
                  (trkA4_u φ (trkA4_a N) W Φ s t y k z ^ 2 *
                    |trkA4_LstarW m lam ν E s z|) ∂volume

/-- **Energy reduction.** The weak-backward energy inequality implies the exact
scalar bound `trkA4_EnergyL2Bound` isolated by `EnergyMeasurable.lean`. -/
theorem trkA4_energyL2Bound_of_weakBackwardEnergy
    (hWeak : trkA4_WeakBackwardEnergyInequality) : trkA4_EnergyL2Bound := by
  intro T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
  obtain ⟨Cu, hCuPos, hCuBound⟩ :=
    trkA4_lintegral_u_weighted_sq_le hφ T C₀ m κ lam hT hm hκ hlam
  let CL : ℝ := m / 2 + lam * max C₀ 0 + 4 * lam ^ 2 + 6 * lam
  have hCL_nn : 0 ≤ CL := by
    have hm0 : 0 ≤ m := by linarith
    have hm2 : 0 ≤ m / 2 := by linarith
    have h1 : 0 ≤ lam * max C₀ 0 := mul_nonneg hlam.le (le_max_right _ _)
    have h2 : 0 ≤ 4 * lam ^ 2 := by positivity
    have h3 : 0 ≤ 6 * lam := by positivity
    dsimp [CL]
    linarith
  let C : ℝ := (Cu + CL * Cu * T) / 2 + 1
  have hCpos : 0 < C := by
    have hprod : 0 ≤ CL * Cu * T := mul_nonneg (mul_nonneg hCL_nn hCuPos.le) hT.le
    have h1 : 0 ≤ (Cu + CL * Cu * T) / 2 := by linarith
    dsimp [C]
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT
  have hC0 : 0 ≤ C₀ :=
    (norm_nonneg (E 0 0)).trans (hE_bdd 0 ⟨le_rfl, hT.le⟩ 0)
  have hC0max : max C₀ 0 = C₀ := max_eq_left hC0
  have hCL_eq : CL = m / 2 + lam * C₀ + 4 * lam ^ 2 + 6 * lam := by
    dsimp [CL]
    rw [hC0max]
  let a : ℝ := trkA4_a N
  have ha : 0 < a := trkA4_a_pos hN
  have hainv_nn : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  let F : Phase → ℝ := fun z => (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z
  have hF_nn : ∀ z : Phase, 0 ≤ F z := by
    intro z
    have hw : 0 ≤ trkA4_w m lam z := trkA4_w_nonneg m lam z
    exact mul_nonneg (by positivity) hw
  have hF_meas : Measurable F := by
    simpa [F, trkA4_w_eq_trkS2_weight] using trkS2_weighted_measurable m lam
  -- the proved weighted Jensen bound at every `s ∈ [0,t]`
  have hu_bound : ∀ s : ℝ, 0 ≤ s → s ≤ t →
      (∫⁻ z : Phase, ENNReal.ofReal (F z) *
        ENNReal.ofReal (trkA4_u φ a W Φ s t y k z ^ 2) ∂volume) ≤
        ENNReal.ofReal (Cu * a⁻¹) := by
    intro s hs hst
    exact hCuBound ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ s t hs hst htT y k
  -- boundary term `M(t)`
  have hMbound :
      (∫⁻ z : Phase, ENNReal.ofReal (trkA4_w m lam z) *
        ENNReal.ofReal (trkA4_u φ a W Φ t t y k z ^ 2) ∂volume) ≤
        ENNReal.ofReal (Cu * a⁻¹) := by
    calc (∫⁻ z : Phase, ENNReal.ofReal (trkA4_w m lam z) *
          ENNReal.ofReal (trkA4_u φ a W Φ t t y k z ^ 2) ∂volume)
        ≤ ∫⁻ z : Phase, ENNReal.ofReal (F z) *
            ENNReal.ofReal (trkA4_u φ a W Φ t t y k z ^ 2) ∂volume := by
          refine lintegral_mono fun z => ?_
          have hw_nn : 0 ≤ trkA4_w m lam z := trkA4_w_nonneg m lam z
          have hle : trkA4_w m lam z ≤ F z := by
            dsimp [F]
            nlinarith [sq_nonneg ‖z.2‖, hw_nn]
          have h1 : ENNReal.ofReal (trkA4_w m lam z) ≤ ENNReal.ofReal (F z) :=
            ENNReal.ofReal_le_ofReal hle
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ ENNReal.ofReal (Cu * a⁻¹) := hu_bound t ht0 le_rfl
  -- pointwise bound on the potential term at each `s ∈ (0,t]`
  have hP_slice : ∀ s ∈ Set.Ioc (0 : ℝ) t,
      (∫⁻ z : Phase, ENNReal.ofReal
        (trkA4_u φ a W Φ s t y k z ^ 2 * |trkA4_LstarW m lam ν E s z|) ∂volume) ≤
        ENNReal.ofReal (CL * Cu * a⁻¹) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1.le
    have hst : s ≤ t := hs.2
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs0, hst.trans htT⟩
    have hEb : ∀ x : Pos, ‖E s x‖ ≤ max C₀ 0 := fun x =>
      (hE_bdd s hsT x).trans (le_max_left _ _)
    have hLW := trkA4_abs_LstarW_le (m := m) (lam := lam) (ν := ν)
      (C₀ := max C₀ 0) (by linarith) hlam.le hν.le hν1 (le_max_right _ _)
      (E := E) s hEb
    have hu_cont : Continuous (fun z : Phase => trkA4_u φ a W Φ s t y k z) :=
      trkA4_u_continuous hφ ha hT.le hν.le hE_meas hE_bdd hE_lip hW hΦ hs0 hst htT y k
    have hintegrand_meas : Measurable (fun z : Phase =>
        ENNReal.ofReal (F z) *
          ENNReal.ofReal (trkA4_u φ a W Φ s t y k z ^ 2)) :=
      (ENNReal.measurable_ofReal.comp hF_meas).mul
        (ENNReal.measurable_ofReal.comp (hu_cont.pow 2).measurable)
    have hpt : ∀ z : Phase,
        ENNReal.ofReal (trkA4_u φ a W Φ s t y k z ^ 2 *
            |trkA4_LstarW m lam ν E s z|) ≤
          ENNReal.ofReal CL *
            (ENNReal.ofReal (F z) *
              ENNReal.ofReal (trkA4_u φ a W Φ s t y k z ^ 2)) := by
      intro z
      have hu2_nn : 0 ≤ trkA4_u φ a W Φ s t y k z ^ 2 := sq_nonneg _
      have h1 : trkA4_u φ a W Φ s t y k z ^ 2 *
            |trkA4_LstarW m lam ν E s z| ≤
          trkA4_u φ a W Φ s t y k z ^ 2 * (CL * F z) := by
        apply mul_le_mul_of_nonneg_left _ hu2_nn
        have h := hLW z
        dsimp [F] at h ⊢
        rw [hC0max] at h
        rw [hCL_eq]
        exact h
      have h2 := ENNReal.ofReal_le_ofReal h1
      have hleft : ENNReal.ofReal (trkA4_u φ a W Φ s t y k z ^ 2 *
            |trkA4_LstarW m lam ν E s z|) =
          ENNReal.ofReal (trkA4_u φ a W Φ s t y k z ^ 2) *
            ENNReal.ofReal |trkA4_LstarW m lam ν E s z| :=
        ENNReal.ofReal_mul hu2_nn
      have hright : ENNReal.ofReal (trkA4_u φ a W Φ s t y k z ^ 2 * (CL * F z)) =
          ENNReal.ofReal (trkA4_u φ a W Φ s t y k z ^ 2) *
            (ENNReal.ofReal CL * ENNReal.ofReal (F z)) := by
        rw [ENNReal.ofReal_mul hu2_nn, ENNReal.ofReal_mul hCL_nn]
      rw [hleft, hright] at h2
      calc ENNReal.ofReal (trkA4_u φ a W Φ s t y k z ^ 2 *
              |trkA4_LstarW m lam ν E s z|)
          = ENNReal.ofReal (trkA4_u φ a W Φ s t y k z ^ 2) *
              ENNReal.ofReal |trkA4_LstarW m lam ν E s z| := hleft
        _ ≤ ENNReal.ofReal (trkA4_u φ a W Φ s t y k z ^ 2) *
              (ENNReal.ofReal CL * ENNReal.ofReal (F z)) := h2
        _ = ENNReal.ofReal CL *
              (ENNReal.ofReal (F z) *
                ENNReal.ofReal (trkA4_u φ a W Φ s t y k z ^ 2)) := by ring
    calc (∫⁻ z : Phase, ENNReal.ofReal
          (trkA4_u φ a W Φ s t y k z ^ 2 * |trkA4_LstarW m lam ν E s z|) ∂volume)
        ≤ ∫⁻ z : Phase, ENNReal.ofReal CL *
            (ENNReal.ofReal (F z) *
              ENNReal.ofReal (trkA4_u φ a W Φ s t y k z ^ 2)) ∂volume :=
          lintegral_mono hpt
      _ = ENNReal.ofReal CL *
            (∫⁻ z : Phase, ENNReal.ofReal (F z) *
              ENNReal.ofReal (trkA4_u φ a W Φ s t y k z ^ 2) ∂volume) :=
          lintegral_const_mul _ hintegrand_meas
      _ ≤ ENNReal.ofReal CL * ENNReal.ofReal (Cu * a⁻¹) :=
          mul_le_mul_of_nonneg_left (hu_bound s hs0 hst) (by positivity)
      _ = ENNReal.ofReal (CL * (Cu * a⁻¹)) := by
          rw [← ENNReal.ofReal_mul hCL_nn]
      _ = ENNReal.ofReal (CL * Cu * a⁻¹) := by ring_nf
  -- integrated potential term
  have hPtot :
      (∫⁻ s in Set.Ioc (0 : ℝ) t,
        ∫⁻ z : Phase, ENNReal.ofReal
          (trkA4_u φ a W Φ s t y k z ^ 2 * |trkA4_LstarW m lam ν E s z|) ∂volume)
        ≤ ENNReal.ofReal (CL * Cu * a⁻¹ * T) := by
    have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) t)),
        (∫⁻ z : Phase, ENNReal.ofReal
          (trkA4_u φ a W Φ s t y k z ^ 2 * |trkA4_LstarW m lam ν E s z|) ∂volume)
          ≤ ENNReal.ofReal (CL * Cu * a⁻¹) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hP_slice s hs
    calc (∫⁻ s in Set.Ioc (0 : ℝ) t,
          ∫⁻ z : Phase, ENNReal.ofReal
            (trkA4_u φ a W Φ s t y k z ^ 2 * |trkA4_LstarW m lam ν E s z|) ∂volume)
        ≤ ∫⁻ _s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (CL * Cu * a⁻¹) :=
          lintegral_mono_ae hae
      _ = ENNReal.ofReal (CL * Cu * a⁻¹) *
            (volume.restrict (Set.Ioc (0 : ℝ) t)) Set.univ := by
          rw [lintegral_const]
      _ = ENNReal.ofReal (CL * Cu * a⁻¹ * t) := by
          rw [Measure.restrict_apply_univ, Real.volume_Ioc]
          simp only [sub_zero]
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (CL * Cu * a⁻¹ * T) := by
          apply ENNReal.ofReal_le_ofReal
          have hcoef : 0 ≤ CL * Cu * a⁻¹ :=
            mul_nonneg (mul_nonneg hCL_nn hCuPos.le) hainv_nn
          have := mul_le_mul_of_nonneg_left htT hcoef
          simpa [mul_assoc] using this
  -- combine the weak inequality with the two proved bounds
  have hB_nn : 0 ≤ (Cu + CL * Cu * T) * a⁻¹ := by
    have hprod : 0 ≤ CL * Cu * T := mul_nonneg (mul_nonneg hCL_nn hCuPos.le) hT.le
    exact mul_nonneg (by linarith) hainv_nn
  have hmain :
      ENNReal.ofReal (2 * ν) *
        (∫⁻ s in Set.Ioc (0 : ℝ) t,
          ∫⁻ z : Phase, ENNReal.ofReal (trkA4_w m lam z) *
            ENNReal.ofReal
              (‖trkA4_G φ a W Φ s t y k z‖ ^ 2) ∂volume)
        ≤ ENNReal.ofReal ((Cu + CL * Cu * T) * a⁻¹) := by
    calc ENNReal.ofReal (2 * ν) *
          (∫⁻ s in Set.Ioc (0 : ℝ) t,
            ∫⁻ z : Phase, ENNReal.ofReal (trkA4_w m lam z) *
              ENNReal.ofReal
                (‖trkA4_G φ a W Φ s t y k z‖ ^ 2) ∂volume)
        ≤ (∫⁻ z : Phase, ENNReal.ofReal (trkA4_w m lam z) *
              ENNReal.ofReal (trkA4_u φ a W Φ t t y k z ^ 2) ∂volume)
            + ∫⁻ s in Set.Ioc (0 : ℝ) t,
                ∫⁻ z : Phase, ENNReal.ofReal
                  (trkA4_u φ a W Φ s t y k z ^ 2 *
                    |trkA4_LstarW m lam ν E s z|) ∂volume :=
          hWeak T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1 ν hν hν1
            E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT
      _ ≤ ENNReal.ofReal (Cu * a⁻¹) + ENNReal.ofReal (CL * Cu * a⁻¹ * T) :=
          add_le_add hMbound hPtot
      _ = ENNReal.ofReal (Cu * a⁻¹ + CL * Cu * a⁻¹ * T) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = ENNReal.ofReal ((Cu + CL * Cu * T) * a⁻¹) := by
          congr 1
          ring
  -- divide the factor `2` and absorb `T`
  calc ENNReal.ofReal ν *
        (∫⁻ s in Set.Ioc (0 : ℝ) t,
          ∫⁻ z : Phase, ENNReal.ofReal (trkA4_w m lam z) *
            ENNReal.ofReal
              (‖trkA4_G φ a W Φ s t y k z‖ ^ 2) ∂volume)
      = (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * ν)) *
          (∫⁻ s in Set.Ioc (0 : ℝ) t,
            ∫⁻ z : Phase, ENNReal.ofReal (trkA4_w m lam z) *
              ENNReal.ofReal
                (‖trkA4_G φ a W Φ s t y k z‖ ^ 2) ∂volume) := by
          congr 1
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          congr 1
          ring
    _ = ENNReal.ofReal (1 / 2) *
          (ENNReal.ofReal (2 * ν) *
            (∫⁻ s in Set.Ioc (0 : ℝ) t,
              ∫⁻ z : Phase, ENNReal.ofReal (trkA4_w m lam z) *
                ENNReal.ofReal
                  (‖trkA4_G φ a W Φ s t y k z‖ ^ 2) ∂volume)) := by
          rw [mul_assoc]
    _ ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((Cu + CL * Cu * T) * a⁻¹) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = ENNReal.ofReal (((Cu + CL * Cu * T) / 2) * a⁻¹) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          congr 1
          ring
    _ ≤ ENNReal.ofReal (C * a⁻¹) := by
          apply ENNReal.ofReal_le_ofReal
          have hcoef : (Cu + CL * Cu * T) / 2 ≤ C := by
            dsimp [C]
            linarith
          exact mul_le_mul_of_nonneg_right hcoef hainv_nn

/-- **TeX-shaped energy reduction.** The weak-backward energy inequality implies the
TeX-shaped bound `trkA4_EnergyL2TeXBound` isolated by `EnergyMeasurable.lean`. -/
theorem trkA4_energyL2TeXBound_of_weakBackwardEnergy
    (hWeak : trkA4_WeakBackwardEnergyInequality) : trkA4_EnergyL2TeXBound := by
  intro T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
  obtain ⟨C, hCpos, hC⟩ :=
    trkA4_energyL2Bound_of_weakBackwardEnergy hWeak T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
  refine ⟨C, hCpos, ?_⟩
  intro ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT
  have hinner : ∀ s : ℝ,
      (∫⁻ z : Phase,
        ENNReal.ofReal
          (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ 2 *
            trkA4_w m lam z) ∂volume) =
      ∫⁻ z : Phase, ENNReal.ofReal (trkA4_w m lam z) *
        ENNReal.ofReal
          (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ 2) ∂volume := by
    intro s
    apply lintegral_congr
    intro z
    have hw_nn : 0 ≤ trkA4_w m lam z := trkA4_w_nonneg m lam z
    rw [mul_comm (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ 2) (trkA4_w m lam z)]
    exact ENNReal.ofReal_mul hw_nn
  have hEq :
      (∫⁻ s in Set.Ioc (0 : ℝ) t,
        ∫⁻ z : Phase,
          ENNReal.ofReal
            (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ 2 *
              trkA4_w m lam z) ∂volume)
        = ∫⁻ s in Set.Ioc (0 : ℝ) t,
            ∫⁻ z : Phase, ENNReal.ofReal (trkA4_w m lam z) *
              ENNReal.ofReal
                (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ 2) ∂volume := by
    apply lintegral_congr
    intro s
    exact hinner s
  calc ENNReal.ofReal ν *
        (∫⁻ s in Set.Ioc (0 : ℝ) t,
          ∫⁻ z : Phase,
            ENNReal.ofReal
              (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ 2 *
                trkA4_w m lam z) ∂volume)
      = ENNReal.ofReal ν *
          (∫⁻ s in Set.Ioc (0 : ℝ) t,
            ∫⁻ z : Phase, ENNReal.ofReal (trkA4_w m lam z) *
              ENNReal.ofReal
                (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ 2) ∂volume) := by
        rw [hEq]
    _ ≤ ENNReal.ofReal (C * (trkA4_a N)⁻¹) :=
        hC ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT

end VPFPChaos.Tracking.A4
