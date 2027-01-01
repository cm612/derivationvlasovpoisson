module

public import VPFPChaos.Tracking.X2.KernelMajorant
public import VPFPChaos.Tracking.X2.ZTail
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# X2 Z_* support: leaf integral bound
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- Factor a lower integral over three measurable coordinate families. -/
lemma trkX2_lintegral_pi3 {f : Fin 3 → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin 3 → ℝ, ∏ i : Fin 3, f i (x i) ∂volume
      = ∏ i : Fin 3, ∫⁻ t : ℝ, f i t ∂volume := by
  let F : (Fin 3 → ℝ) → ℝ≥0∞ := fun x => ∏ i : Fin 3, f i (x i)
  have hF : Measurable F :=
    Finset.measurable_prod Finset.univ (fun i _ => (hf i).comp (measurable_pi_apply i))
  let e3 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving e3 volume volume := volume_preserving_piFinSuccAbove _ 0
  have h1 : ∫⁻ x : Fin 3 → ℝ, F x ∂volume =
      ∫⁻ y : ℝ × (Fin 2 → ℝ), F (e3.symm y) ∂volume :=
    MeasurePreserving.lintegral_map_equiv F e3.symm h3.symm
  rw [h1]
  let g : (Fin 2 → ℝ) → ℝ≥0∞ := fun z => ∏ j : Fin 2, f ((0 : Fin 3).succAbove j) (z j)
  have hg : Measurable g :=
    Finset.measurable_prod Finset.univ
      (fun j _ => (hf ((0 : Fin 3).succAbove j)).comp (measurable_pi_apply j))
  have hFy : ∀ y : ℝ × (Fin 2 → ℝ), F (e3.symm y) = f 0 y.1 * g y.2 := by
    intro y
    simp only [F, g]
    rw [Fin.prod_univ_succAbove _ 0]
    have h0 : (e3.symm y) 0 = y.1 := by
      simp [e3, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [h0]
    rfl
  have hstep : ∫⁻ y : ℝ × (Fin 2 → ℝ), F (e3.symm y) ∂volume =
      ∫⁻ y : ℝ × (Fin 2 → ℝ), f 0 y.1 * g y.2 ∂volume := by
    apply lintegral_congr; intro y; exact hFy y
  rw [hstep]
  rw [Measure.volume_eq_prod,
    lintegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin 2 → ℝ)))
      (hf 0).aemeasurable hg.aemeasurable]
  let e2 := MeasurableEquiv.finTwoArrow (α := ℝ)
  have h2 : MeasurePreserving e2 volume volume := volume_preserving_finTwoArrow ℝ
  have hg2 : ∫⁻ z : Fin 2 → ℝ, g z ∂volume =
      ∫⁻ y : ℝ × ℝ, g (e2.symm y) ∂volume :=
    MeasurePreserving.lintegral_map_equiv g e2.symm h2.symm
  have hgy : ∀ y : ℝ × ℝ, g (e2.symm y) =
      f ((0 : Fin 3).succAbove 0) y.1 * f ((0 : Fin 3).succAbove 1) y.2 := by
    intro y
    simp only [g]
    rw [Fin.prod_univ_two]
    have h0 : (e2.symm y) 0 = y.1 := by simp [e2]
    have h1 : (e2.symm y) 1 = y.2 := by simp [e2]
    rw [h0, h1]
  have hstep2 : ∫⁻ y : ℝ × ℝ, g (e2.symm y) ∂volume =
      ∫⁻ y : ℝ × ℝ,
        f ((0 : Fin 3).succAbove 0) y.1 * f ((0 : Fin 3).succAbove 1) y.2 ∂volume := by
    apply lintegral_congr; intro y; exact hgy y
  rw [hg2, hstep2]
  rw [Measure.volume_eq_prod,
    lintegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (hf _).aemeasurable (hf _).aemeasurable]
  rw [Fin.prod_univ_succAbove (fun i => ∫⁻ t : ℝ, f i t ∂volume) 0]
  congr 1
  rw [Fin.prod_univ_two]

/-- Factor a lower integral over the three Euclidean position coordinates. -/
lemma trkX2_lintegral_pos3 {f : Fin 3 → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Pos, ∏ i : Fin 3, f i (x i) ∂volume
      = ∏ i : Fin 3, ∫⁻ t : ℝ, f i t ∂volume := by
  let F : (Fin 3 → ℝ) → ℝ≥0∞ := fun x => ∏ i : Fin 3, f i (x i)
  have h := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hFmeas : Measurable fun y : Fin 3 → ℝ => ∏ i : Fin 3, f i (y i) :=
    Finset.measurable_prod Finset.univ (fun i _ => (hf i).comp (measurable_pi_apply i))
  have h1 : ∫⁻ x : Pos, ∏ i : Fin 3, f i (x i) ∂volume =
      ∫⁻ y : Fin 3 → ℝ, ∏ i : Fin 3, f i (y i) ∂volume := by
    change ∫⁻ x : Pos, (fun y : Fin 3 → ℝ => ∏ i : Fin 3, f i (y i))
      ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm x) ∂volume =
      ∫⁻ y : Fin 3 → ℝ, ∏ i : Fin 3, f i (y i) ∂volume
    exact h.lintegral_comp hFmeas
  rw [h1]
  exact trkX2_lintegral_pi3 hf

/-- The real power of a cube of a nonnegative number. -/
lemma trkX2_cube_rpow {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    (x ^ a) ^ 3 = x ^ (a * 3) := by
  rw [← Real.rpow_natCast]
  exact (Real.rpow_mul hx a 3).symm

/-- Bound the spatial Lebesgue integral of the close-pair majorant. -/
lemma trkX2_pos_wpos_integral_le {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 2 ≤ N) (y : Pos) :
    ∫⁻ x : Pos, trkX2_wpos c N x y ∂volume
      ≤ ENNReal.ofReal (216 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (trkX2_R c N) ^ (3 / 2 : ℝ)) := by
  have hN0 : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hR : 0 < trkX2_R c N := by
    unfold trkX2_R trkX2_ell
    exact mul_pos hc (Real.rpow_pos_of_pos hNpos _)
  have hpt : ∀ x : Pos, trkX2_wpos c N x y ≤
      ∏ i : Fin 3, trkX2_phi c N (x i - y i) := by
    intro x
    simpa using trkX2_wpos_le_prod (c := c) (N := N) hN0 x y
  have hf : ∀ i : Fin 3, Measurable fun t : ℝ => trkX2_phi c N (t - y i) := by
    intro i
    exact (trkX2_measurable_phi c hN0).comp (measurable_id.sub measurable_const)
  have hshift : ∀ i : Fin 3, ∫⁻ t : ℝ, trkX2_phi c N (t - y i) ∂volume
      = ∫⁻ t : ℝ, trkX2_phi c N t ∂volume := by
    intro i
    exact lintegral_sub_right_eq_self (fun t : ℝ => trkX2_phi c N t) (y i)
  have hprod : ∫⁻ x : Pos, ∏ i : Fin 3, trkX2_phi c N (x i - y i) ∂volume
      = (∫⁻ t : ℝ, trkX2_phi c N t ∂volume) ^ 3 := by
    rw [trkX2_lintegral_pos3 hf]
    have hcongr : ∀ i : Fin 3, ∫⁻ t : ℝ, trkX2_phi c N (t - y i) ∂volume
        = ∫⁻ t : ℝ, trkX2_phi c N t ∂volume := hshift
    simp_rw [hcongr]
    rw [Fin.prod_univ_three]
    ring
  have hcube := trkX2_phi_lintegral_le (c := c) hc hN
  have hpow_le : (∫⁻ t : ℝ, trkX2_phi c N t ∂volume) ^ 3
      ≤ (ENNReal.ofReal (6 * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          (trkX2_R c N) ^ (1 / 2 : ℝ))) ^ 3 := by
    exact pow_le_pow_left₀ (by positivity : (0 : ℝ≥0∞) ≤
      ∫⁻ t : ℝ, trkX2_phi c N t ∂volume) hcube 3
  have hcubeEq : (ENNReal.ofReal (6 * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
        (trkX2_R c N) ^ (1 / 2 : ℝ))) ^ 3
      = ENNReal.ofReal (216 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (trkX2_R c N) ^ (3 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_pow (by positivity) 3]
    congr 1
    have hNhalf : ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 = (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [trkX2_cube_rpow hNpos.le (-(1 / 2 : ℝ))]
      norm_num
    have hRhalf : ((trkX2_R c N) ^ (1 / 2 : ℝ)) ^ 3 = (trkX2_R c N) ^ (3 / 2 : ℝ) := by
      rw [trkX2_cube_rpow hR.le (1 / 2 : ℝ)]
      norm_num
    calc (6 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (trkX2_R c N) ^ (1 / 2 : ℝ)) ^ 3
        = 6 ^ 3 * ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 *
            ((trkX2_R c N) ^ (1 / 2 : ℝ)) ^ 3 := by ring
      _ = 6 ^ 3 * (N : ℝ) ^ (-(3 / 2 : ℝ)) *
            (trkX2_R c N) ^ (3 / 2 : ℝ) := by rw [hNhalf, hRhalf]
      _ = 216 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (trkX2_R c N) ^ (3 / 2 : ℝ) := by norm_num
  calc ∫⁻ x : Pos, trkX2_wpos c N x y ∂volume
      ≤ ∫⁻ x : Pos, ∏ i : Fin 3, trkX2_phi c N (x i - y i) ∂volume := lintegral_mono hpt
    _ = (∫⁻ t : ℝ, trkX2_phi c N t ∂volume) ^ 3 := hprod
    _ ≤ (ENNReal.ofReal (6 * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          (trkX2_R c N) ^ (1 / 2 : ℝ))) ^ 3 := hpow_le
    _ = ENNReal.ofReal (216 * (N : ℝ) ^ (-(3 / 2 : ℝ)) *
          (trkX2_R c N) ^ (3 / 2 : ℝ)) := hcubeEq

end VPFPChaos.Tracking.X2
