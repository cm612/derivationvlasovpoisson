module

public import VPFPChaos.Tracking.A4.WeakEnergyIBP
public import VPFPChaos.Tracking.A4.WeakEnergyLaplacian

/-!
# A4 support: the position-gradient term of the backward energy identity

This file evaluates the position-gradient pairing in the weak-backward energy identity
using the first-order weighted integration-by-parts lemma.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The position-gradient energy term equals minus one half of the weighted
derivative of `W` paired with `z.2`. -/
lemma trkA4_term_x_eq {m lam : ℝ} {f : Phase → ℝ} (hf : ContDiff ℝ 2 f)
    (hInt : trkA4_WeightedIBPIntegrable m lam f) :
    Integrable (fun z : Phase =>
      f z * inner ℝ z.2 (gradient (fun x : Pos => f (x, z.2)) z.1) *
        trkA4_w m lam z) volume ∧
    Integrable (fun z : Phase =>
      f z ^ 2 * inner ℝ z.2 (gradient (fun x : Pos => trkA4_w m lam (x, z.2)) z.1)) volume ∧
    ∫ z, f z * inner ℝ z.2 (gradient (fun x : Pos => f (x, z.2)) z.1) *
          trkA4_w m lam z
      = -(1 / 2 : ℝ) * ∫ z, f z ^ 2 *
          inner ℝ z.2 (gradient (fun x : Pos => trkA4_w m lam (x, z.2)) z.1) := by
  classical
  have hW := trkA4_w_contDiff m lam
  let W : Phase → ℝ := fun z => trkA4_w m lam z
  let g : Fin 3 → Phase → ℝ := fun j z =>
    f z * z.2 j * fderiv ℝ f z (trkA4_dirX j) * W z
  let h : Fin 3 → Phase → ℝ := fun j z =>
    f z ^ 2 * z.2 j * fderiv ℝ W z (trkA4_dirX j)
  have hcoord_meas : ∀ j : Fin 3, Measurable (fun z : Phase => z.2 j) := by
    intro j
    have hcont : Continuous (fun z : Phase => z.2 j) :=
      (PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin 3 => ℝ) j).comp continuous_snd
    exact hcont.measurable
  have hRes : ∀ j : Fin 3,
      Integrable (g j) volume ∧ Integrable (h j) volume ∧
        ∫ z, g j z = -(1 / 2 : ℝ) * ∫ z, h j z := by
    intro j
    have hmain := trkA4_ibp_first_order (m := m) (lam := lam) (C₀ := 1) (by norm_num)
      (f := f) (c := fun z : Phase => z.2 j) (v := trkA4_dirX j) hf hInt
      (hcoord_meas j)
      (fun z => trkA4_hasLineDerivAt_coord_snd_dirX j z j)
      (fun z => by
        have h1 : |z.2 j| ≤ ‖z.2‖ := trkA4_abs_coord_le_norm z.2 j
        have h2 : 0 ≤ ‖z.2‖ := norm_nonneg _
        linarith)
      (trkA4_norm_dirX_le j)
    simpa [g, h, W] using hmain
  have hsum_int : Integrable (fun z : Phase => ∑ j : Fin 3, g j z) volume :=
    integrable_finsetSum Finset.univ (fun j _ => (hRes j).1)
  have hleft_eq : (fun z : Phase =>
      f z * inner ℝ z.2 (gradient (fun x : Pos => f (x, z.2)) z.1) * W z) =
      fun z => ∑ j : Fin 3, g j z := by
    funext z
    have hdiff : DifferentiableAt ℝ f z := (hf.differentiable (by norm_num)) z
    rw [trkA4_inner_gradient_fst_eq_sum f z hdiff]
    calc f z * (∑ j : Fin 3, z.2 j * fderiv ℝ f z (trkA4_dirX j)) * W z
        = ∑ j : Fin 3, f z * (z.2 j * fderiv ℝ f z (trkA4_dirX j)) * W z := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ j : Fin 3, g j z := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [g]
          ring
  have hLHS_int : Integrable (fun z : Phase =>
      f z * inner ℝ z.2 (gradient (fun x : Pos => f (x, z.2)) z.1) * W z) volume := by
    refine hsum_int.congr (Filter.Eventually.of_forall fun z => ?_)
    exact (congrFun hleft_eq z).symm
  have hsum_eq : ∀ z : Phase,
      ∑ j : Fin 3, h j z = f z ^ 2 *
        inner ℝ z.2 (gradient (fun x : Pos => W (x, z.2)) z.1) := by
    intro z
    have hdiff : DifferentiableAt ℝ W z := (hW.differentiable (by norm_num)) z
    rw [trkA4_inner_gradient_fst_eq_sum W z hdiff]
    calc ∑ j : Fin 3, f z ^ 2 * z.2 j * fderiv ℝ W z (trkA4_dirX j)
        = ∑ j : Fin 3, f z ^ 2 * (z.2 j * fderiv ℝ W z (trkA4_dirX j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = f z ^ 2 * ∑ j : Fin 3, z.2 j * fderiv ℝ W z (trkA4_dirX j) := by
          rw [Finset.mul_sum]
  have hright_eq : ∫ z, f z ^ 2 *
        inner ℝ z.2 (gradient (fun x : Pos => W (x, z.2)) z.1) =
      ∫ z, ∑ j : Fin 3, h j z := by
    apply integral_congr_ae
    filter_upwards with z
    exact (hsum_eq z).symm
  have hsum_h_int : Integrable (fun z : Phase => ∑ j : Fin 3, h j z) volume :=
    integrable_finsetSum Finset.univ (fun j _ => (hRes j).2.1)
  have hRHS_int : Integrable (fun z : Phase => f z ^ 2 *
      inner ℝ z.2 (gradient (fun x : Pos => W (x, z.2)) z.1)) volume := by
    refine hsum_h_int.congr (Filter.Eventually.of_forall fun z => ?_)
    exact hsum_eq z
  refine ⟨?_, ?_, ?_⟩
  · simpa [W] using hLHS_int
  · simpa [W] using hRHS_int
  · have hstep1 : ∫ z, f z * inner ℝ z.2
          (gradient (fun x : Pos => f (x, z.2)) z.1) * W z
        = ∑ j : Fin 3, ∫ z, g j z := by
      rw [show (∫ z, f z * inner ℝ z.2
          (gradient (fun x : Pos => f (x, z.2)) z.1) * W z) =
          ∫ z, ∑ j : Fin 3, g j z from by
            apply integral_congr_ae; filter_upwards with z; exact congrFun hleft_eq z]
      exact integral_finsetSum _ (fun j _ => (hRes j).1)
    calc ∫ z, f z * inner ℝ z.2
          (gradient (fun x : Pos => f (x, z.2)) z.1) * W z
        = ∑ j : Fin 3, ∫ z, g j z := hstep1
      _ = ∑ j : Fin 3, -(1 / 2 : ℝ) * ∫ z, h j z := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact (hRes j).2.2
      _ = -(1 / 2 : ℝ) * ∑ j : Fin 3, ∫ z, h j z := by
          rw [Finset.mul_sum]
      _ = -(1 / 2 : ℝ) * ∫ z, ∑ j : Fin 3, h j z := by
          rw [integral_finsetSum _ (fun j _ => (hRes j).2.1)]
      _ = -(1 / 2 : ℝ) * ∫ z, f z ^ 2 *
          inner ℝ z.2 (gradient (fun x : Pos => W (x, z.2)) z.1) := by
          rw [← hright_eq]

/-- The velocity-field term equals minus one half of the weighted velocity
derivative of `W` paired with `E`. -/
lemma trkA4_term_v_eq {m lam C₀ : ℝ} (hC₀ : 0 ≤ C₀) {f : Phase → ℝ}
    (hf : ContDiff ℝ 2 f) (hInt : trkA4_WeightedIBPIntegrable m lam f)
    {E : Pos → Pos} (hE_meas : Measurable E) (hEb : ∀ x : Pos, ‖E x‖ ≤ C₀) :
    Integrable (fun z : Phase =>
      f z * inner ℝ (E z.1) (gradient (fun v : Pos => f (z.1, v)) z.2) *
        trkA4_w m lam z) volume ∧
    Integrable (fun z : Phase =>
      f z ^ 2 * inner ℝ (E z.1) (gradient (fun v : Pos => trkA4_w m lam (z.1, v)) z.2)) volume ∧
    ∫ z, f z * inner ℝ (E z.1) (gradient (fun v : Pos => f (z.1, v)) z.2) *
          trkA4_w m lam z
      = -(1 / 2 : ℝ) * ∫ z, f z ^ 2 *
          inner ℝ (E z.1) (gradient (fun v : Pos => trkA4_w m lam (z.1, v)) z.2) := by
  classical
  have hW := trkA4_w_contDiff m lam
  let W : Phase → ℝ := fun z => trkA4_w m lam z
  let g : Fin 3 → Phase → ℝ := fun j z =>
    f z * (E z.1 j) * fderiv ℝ f z (trkA4_dirV j) * W z
  let h : Fin 3 → Phase → ℝ := fun j z =>
    f z ^ 2 * (E z.1 j) * fderiv ℝ W z (trkA4_dirV j)
  have hcoord_meas : Measurable (fun x : Pos => x) := measurable_id
  have hEm : ∀ j : Fin 3, Measurable (fun z : Phase => E z.1 j) := by
    intro j
    have hcont : Continuous (fun x : Pos => x j) :=
      PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin 3 => ℝ) j
    exact (hcont.measurable.comp hE_meas).comp measurable_fst
  have hRes : ∀ j : Fin 3,
      Integrable (g j) volume ∧ Integrable (h j) volume ∧
        ∫ z, g j z = -(1 / 2 : ℝ) * ∫ z, h j z := by
    intro j
    have hmain := trkA4_ibp_first_order (m := m) (lam := lam) (C₀ := C₀) hC₀
      (f := f) (c := fun z : Phase => E z.1 j) (v := trkA4_dirV j) hf hInt
      (hEm j)
      (fun z => trkA4_hasLineDerivAt_field_dirV E j z j)
      (fun z => by
        have h1 : |E z.1 j| ≤ ‖E z.1‖ := trkA4_abs_coord_le_norm (E z.1) j
        have h2 : ‖E z.1‖ ≤ C₀ := hEb z.1
        have h3 : 0 ≤ 1 + ‖z.2‖ := by positivity
        have h4 : C₀ ≤ C₀ * (1 + ‖z.2‖) := by
          simpa using mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + ‖z.2‖ by linarith [norm_nonneg z.2]) hC₀
        linarith)
      (trkA4_norm_dirV_le j)
    simpa [g, h, W] using hmain
  have hsum_int : Integrable (fun z : Phase => ∑ j : Fin 3, g j z) volume :=
    integrable_finsetSum Finset.univ (fun j _ => (hRes j).1)
  have hleft_eq : (fun z : Phase =>
      f z * inner ℝ (E z.1) (gradient (fun v : Pos => f (z.1, v)) z.2) * W z) =
      fun z => ∑ j : Fin 3, g j z := by
    funext z
    have hdiff : DifferentiableAt ℝ f z := (hf.differentiable (by norm_num)) z
    rw [trkA4_inner_gradient_snd_eq_sum f E z hdiff]
    calc f z * (∑ j : Fin 3, (E z.1 j) * fderiv ℝ f z (trkA4_dirV j)) * W z
        = ∑ j : Fin 3, f z * ((E z.1 j) * fderiv ℝ f z (trkA4_dirV j)) * W z := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ j : Fin 3, g j z := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [g]
          ring
  have hLHS_int : Integrable (fun z : Phase =>
      f z * inner ℝ (E z.1) (gradient (fun v : Pos => f (z.1, v)) z.2) * W z) volume := by
    refine hsum_int.congr (Filter.Eventually.of_forall fun z => ?_)
    exact (congrFun hleft_eq z).symm
  have hsum_eq : ∀ z : Phase,
      ∑ j : Fin 3, h j z = f z ^ 2 *
        inner ℝ (E z.1) (gradient (fun v : Pos => W (z.1, v)) z.2) := by
    intro z
    have hdiff : DifferentiableAt ℝ W z := (hW.differentiable (by norm_num)) z
    rw [trkA4_inner_gradient_snd_eq_sum W E z hdiff]
    calc ∑ j : Fin 3, f z ^ 2 * (E z.1 j) * fderiv ℝ W z (trkA4_dirV j)
        = ∑ j : Fin 3, f z ^ 2 * ((E z.1 j) * fderiv ℝ W z (trkA4_dirV j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = f z ^ 2 * ∑ j : Fin 3, (E z.1 j) * fderiv ℝ W z (trkA4_dirV j) := by
          rw [Finset.mul_sum]
  have hright_eq : ∫ z, f z ^ 2 *
        inner ℝ (E z.1) (gradient (fun v : Pos => W (z.1, v)) z.2) =
      ∫ z, ∑ j : Fin 3, h j z := by
    apply integral_congr_ae
    filter_upwards with z
    exact (hsum_eq z).symm
  have hsum_h_int : Integrable (fun z : Phase => ∑ j : Fin 3, h j z) volume :=
    integrable_finsetSum Finset.univ (fun j _ => (hRes j).2.1)
  have hRHS_int : Integrable (fun z : Phase => f z ^ 2 *
      inner ℝ (E z.1) (gradient (fun v : Pos => W (z.1, v)) z.2)) volume := by
    refine hsum_h_int.congr (Filter.Eventually.of_forall fun z => ?_)
    exact hsum_eq z
  refine ⟨?_, ?_, ?_⟩
  · simpa [W] using hLHS_int
  · simpa [W] using hRHS_int
  · have hstep1 : ∫ z, f z * inner ℝ (E z.1)
          (gradient (fun v : Pos => f (z.1, v)) z.2) * W z
        = ∑ j : Fin 3, ∫ z, g j z := by
      rw [show (∫ z, f z * inner ℝ (E z.1)
          (gradient (fun v : Pos => f (z.1, v)) z.2) * W z) =
          ∫ z, ∑ j : Fin 3, g j z from by
            apply integral_congr_ae; filter_upwards with z; exact congrFun hleft_eq z]
      exact integral_finsetSum _ (fun j _ => (hRes j).1)
    calc ∫ z, f z * inner ℝ (E z.1)
          (gradient (fun v : Pos => f (z.1, v)) z.2) * W z
        = ∑ j : Fin 3, ∫ z, g j z := hstep1
      _ = ∑ j : Fin 3, -(1 / 2 : ℝ) * ∫ z, h j z := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact (hRes j).2.2
      _ = -(1 / 2 : ℝ) * ∑ j : Fin 3, ∫ z, h j z := by
          rw [Finset.mul_sum]
      _ = -(1 / 2 : ℝ) * ∫ z, ∑ j : Fin 3, h j z := by
          rw [integral_finsetSum _ (fun j _ => (hRes j).2.1)]
      _ = -(1 / 2 : ℝ) * ∫ z, f z ^ 2 *
          inner ℝ (E z.1) (gradient (fun v : Pos => W (z.1, v)) z.2) := by
          rw [← hright_eq]

/-- The squared norm of the velocity gradient of a phase slice is the sum of the
squares of its velocity directional derivatives. -/
lemma trkA4_norm_sq_gradient_slice_eq (f : Phase → ℝ) (hf : ContDiff ℝ 2 f) (z : Phase) :
    ‖gradient (fun v : Pos => f (z.1, v)) z.2‖ ^ 2 =
      ∑ j : Fin 3, (fderiv ℝ f z (trkA4_dirV j)) ^ 2 := by
  have hdiff : DifferentiableAt ℝ f z := (hf.differentiable (by norm_num)) z
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner
    (gradient (fun v : Pos => f (z.1, v)) z.2)
    (gradient (fun v : Pos => f (z.1, v)) z.2)
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ j)
      (gradient (fun v : Pos => f (z.1, v)) z.2) =
      fderiv ℝ f z (trkA4_dirV j) := by
    rw [real_inner_comm, inner_gradient_left,
      trkA4_fderiv_snd_apply f z hdiff (EuclideanSpace.basisFun (Fin 3) ℝ j)]
    rfl
  have h2 : inner ℝ (gradient (fun v : Pos => f (z.1, v)) z.2)
      (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      fderiv ℝ f z (trkA4_dirV j) := by
    rw [real_inner_comm]
    exact h1
  rw [h2, h1]
  ring

/-- The velocity-Laplacian energy term equals the negative squared velocity-gradient
term plus one half of the weighted velocity Laplacian of `W`. -/
lemma trkA4_term_lap_eq {m lam : ℝ} {f : Phase → ℝ} (hf : ContDiff ℝ 2 f)
    (hInt : trkA4_WeightedIBPIntegrable m lam f) :
    Integrable (fun z : Phase =>
      f z * Laplacian.laplacian (fun v : Pos => f (z.1, v)) z.2 *
        trkA4_w m lam z) volume ∧
    Integrable (fun z : Phase =>
      ‖gradient (fun v : Pos => f (z.1, v)) z.2‖ ^ 2 * trkA4_w m lam z) volume ∧
    Integrable (fun z : Phase =>
      f z ^ 2 * Laplacian.laplacian (fun v : Pos => trkA4_w m lam (z.1, v)) z.2) volume ∧
    ∫ z, f z * Laplacian.laplacian (fun v : Pos => f (z.1, v)) z.2 *
          trkA4_w m lam z
      = -(∫ z, ‖gradient (fun v : Pos => f (z.1, v)) z.2‖ ^ 2 * trkA4_w m lam z) +
        (1 / 2 : ℝ) * ∫ z, f z ^ 2 *
          Laplacian.laplacian (fun v : Pos => trkA4_w m lam (z.1, v)) z.2 := by
  classical
  have hW := trkA4_w_contDiff m lam
  let W : Phase → ℝ := fun z => trkA4_w m lam z
  let Lf : Fin 3 → Phase → ℝ := fun j z =>
    fderiv ℝ (fderiv ℝ f) z (trkA4_dirV j) (trkA4_dirV j)
  let LfW : Fin 3 → Phase → ℝ := fun j z =>
    fderiv ℝ (fderiv ℝ W) z (trkA4_dirV j) (trkA4_dirV j)
  let Sf : Fin 3 → Phase → ℝ := fun j z =>
    (fderiv ℝ f z (trkA4_dirV j)) ^ 2
  have hRes : ∀ j : Fin 3,
      Integrable (fun z => f z * Lf j z * W z) volume ∧
      Integrable (fun z => Sf j z * W z) volume ∧
      Integrable (fun z => f z ^ 2 * LfW j z) volume ∧
      ∫ z, f z * Lf j z * W z
        = -(∫ z, Sf j z * W z) + (1 / 2 : ℝ) * ∫ z, f z ^ 2 * LfW j z := by
    intro j
    have hmain := trkA4_ibp_second_order_dir (m := m) (lam := lam) (f := f) hf hInt j
    simpa [Lf, LfW, Sf, W] using hmain
  have hLap_eq : ∀ z : Phase,
      Laplacian.laplacian (fun v : Pos => f (z.1, v)) z.2 = ∑ j : Fin 3, Lf j z := by
    intro z
    simpa [Lf] using trkA4_laplacian_slice_eq f hf z
  have hLapW_eq : ∀ z : Phase,
      Laplacian.laplacian (fun v : Pos => W (z.1, v)) z.2 = ∑ j : Fin 3, LfW j z := by
    intro z
    simpa [LfW, W] using trkA4_laplacian_slice_eq W hW z
  have hGrad_eq : ∀ z : Phase,
      ‖gradient (fun v : Pos => f (z.1, v)) z.2‖ ^ 2 = ∑ j : Fin 3, Sf j z := by
    intro z
    simpa [Sf] using trkA4_norm_sq_gradient_slice_eq f hf z
  have hFint : ∀ j : Fin 3, Integrable (fun z : Phase => f z * Lf j z * W z) volume :=
    fun j => (hRes j).1
  have hSint : ∀ j : Fin 3, Integrable (fun z : Phase => Sf j z * W z) volume :=
    fun j => (hRes j).2.1
  have hLWint : ∀ j : Fin 3, Integrable (fun z : Phase => f z ^ 2 * LfW j z) volume :=
    fun j => (hRes j).2.2.1
  have hIntLHS : Integrable (fun z : Phase =>
      f z * Laplacian.laplacian (fun v : Pos => f (z.1, v)) z.2 * W z) volume := by
    have hsum := integrable_finsetSum Finset.univ (fun j _ => hFint j)
    refine hsum.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hLap_eq z, Finset.mul_sum, Finset.sum_mul]
  have hIntS : Integrable (fun z : Phase =>
      ‖gradient (fun v : Pos => f (z.1, v)) z.2‖ ^ 2 * W z) volume := by
    have hsum := integrable_finsetSum Finset.univ (fun j _ => hSint j)
    refine hsum.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hGrad_eq z, Finset.sum_mul]
  have hIntLW : Integrable (fun z : Phase =>
      f z ^ 2 * Laplacian.laplacian (fun v : Pos => W (z.1, v)) z.2) volume := by
    have hsum := integrable_finsetSum Finset.univ (fun j _ => hLWint j)
    refine hsum.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hLapW_eq z, Finset.mul_sum]
  have hLHS_int_eq : (∫ z, f z * Laplacian.laplacian (fun v : Pos => f (z.1, v)) z.2 * W z)
      = ∑ j : Fin 3, ∫ z, f z * Lf j z * W z := by
    rw [show (∫ z, f z * Laplacian.laplacian (fun v : Pos => f (z.1, v)) z.2 * W z)
        = ∫ z, ∑ j : Fin 3, f z * Lf j z * W z from by
          apply integral_congr_ae
          filter_upwards with z
          rw [hLap_eq z, Finset.mul_sum, Finset.sum_mul]]
    exact integral_finsetSum _ (fun j _ => hFint j)
  have hS_int_eq : (∫ z, ‖gradient (fun v : Pos => f (z.1, v)) z.2‖ ^ 2 * W z)
      = ∑ j : Fin 3, ∫ z, Sf j z * W z := by
    rw [show (∫ z, ‖gradient (fun v : Pos => f (z.1, v)) z.2‖ ^ 2 * W z)
        = ∫ z, ∑ j : Fin 3, Sf j z * W z from by
          apply integral_congr_ae
          filter_upwards with z
          rw [hGrad_eq z, Finset.sum_mul]]
    exact integral_finsetSum _ (fun j _ => hSint j)
  have hLW_int_eq : (∫ z, f z ^ 2 * Laplacian.laplacian (fun v : Pos => W (z.1, v)) z.2)
      = ∑ j : Fin 3, ∫ z, f z ^ 2 * LfW j z := by
    rw [show (∫ z, f z ^ 2 * Laplacian.laplacian (fun v : Pos => W (z.1, v)) z.2)
        = ∫ z, ∑ j : Fin 3, f z ^ 2 * LfW j z from by
          apply integral_congr_ae
          filter_upwards with z
          rw [hLapW_eq z, Finset.mul_sum]]
    exact integral_finsetSum _ (fun j _ => hLWint j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [W] using hIntLHS
  · simpa [W] using hIntS
  · simpa [W] using hIntLW
  · rw [hLHS_int_eq, hS_int_eq, hLW_int_eq]
    have hsum : (∑ j : Fin 3, ∫ z, f z * Lf j z * W z) =
        ∑ j : Fin 3, (-(∫ z, Sf j z * W z) + (1 / 2 : ℝ) * ∫ z, f z ^ 2 * LfW j z) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (hRes j).2.2.2
    rw [hsum, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]

end VPFPChaos.Tracking.A4
