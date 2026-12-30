module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoKernelA
public import CoulombCutoff.Infra.VP.BoundsParts.FieldTools

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace RepulsiveChaos.ExampleSplit

open MeasureTheory Set Filter Topology RieszChaos
open scoped ContDiff

/-- `K ∗ ρ ∈ C^{m+1}` when `ρ ∈ C^m` and `D^m ρ` is `1/2`-Hölder. -/
theorem kc_Q (o : ℝ) (m : ℕ) : ∀ (ρ : Pos → ℝ) (R H : ℝ), ContDiff ℝ m ρ →
    (∀ j ≤ m, Integrable (fun x : Pos => iteratedFDeriv ℝ j ρ x)) →
    (∀ j ≤ m, ∀ x : Pos, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R) →
    (∀ x y : Pos, ‖iteratedFDeriv ℝ m ρ x - iteratedFDeriv ℝ m ρ y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ)) →
    ContDiff ℝ (m + 1) (CoulombCutoff.kernelConv o ρ) := by
  induction m with
  | zero =>
    intro ρ R H hρ hint hbd hH
    obtain ⟨C, hC0, hC⟩ := CoulombCutoff.kernelConv_C1_holder (α := 1 / 2) (by norm_num) (by norm_num)
    have hRabs : ∀ x, |ρ x| ≤ R := fun x => by
      have := hbd 0 le_rfl x
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    have hint0 : Integrable ρ :=
      (integrable_norm_iff (hρ.continuous.aestronglyMeasurable)).1
        (by simpa only [norm_iteratedFDeriv_zero] using (hint 0 le_rfl).norm)
    have hHρ : ∀ x y : Pos, |ρ x - ρ y| ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ) := fun x y => by
      have h1 := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ 0 ρ x - iteratedFDeriv ℝ 0 ρ y) (fun i => Fin.elim0 i)
      have h2 : (iteratedFDeriv ℝ 0 ρ x - iteratedFDeriv ℝ 0 ρ y) (fun i => Fin.elim0 i) =
          ρ x - ρ y := by
        simp [iteratedFDeriv_zero_apply]
      rw [h2] at h1
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h1
      rw [← Real.norm_eq_abs]
      exact h1.trans (hH x y)
    simpa using (hC o ρ R H hint0 hRabs hHρ).1
  | succ m ih =>
    intro ρ R H hρ hint hbd hH
    have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_cast; omega)
    have hRabs : ∀ x, |ρ x| ≤ R := fun x => by
      have := hbd 0 (Nat.zero_le _) x
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    have hfd : ∀ x, ‖fderiv ℝ ρ x‖ ≤ R := fun x => by
      have := hbd 1 (by omega) x
      rwa [norm_iteratedFDeriv_one] at this
    have hint0 : Integrable ρ :=
      (integrable_norm_iff (hρ.continuous.aestronglyMeasurable)).1
        (by simpa only [norm_iteratedFDeriv_zero] using (hint 0 (Nat.zero_le _)).norm)
    have hint1 : Integrable (fun x => fderiv ℝ ρ x) := by
      refine (integrable_norm_iff (hρ1.continuous_fderiv one_ne_zero).aestronglyMeasurable).1 ?_
      simpa only [norm_iteratedFDeriv_one] using (hint 1 (by omega)).norm
    have hdiff : ∀ x, DifferentiableAt ℝ (CoulombCutoff.kernelConv o ρ) x := fun x =>
      CoulombCutoff.differentiableAt_kernelConv o hρ1 hint0 hint1 hRabs hfd x
    have hfder : ∀ x v, fderiv ℝ (CoulombCutoff.kernelConv o ρ) x v =
        CoulombCutoff.kernelConv o (fun y => fderiv ℝ ρ y v) x := fun x v =>
      CoulombCutoff.fderiv_kernelConv_apply o hρ1 hint0 hint1 hRabs hfd x v
    have hcd : ContDiff ℝ (m + 1) (fun x => fderiv ℝ (CoulombCutoff.kernelConv o ρ) x) := by
      rw [contDiff_clm_apply_iff]
      intro v
      have hfun : (fun x => fderiv ℝ (CoulombCutoff.kernelConv o ρ) x v) =
          CoulombCutoff.kernelConv o (fun y => fderiv ℝ ρ y v) := funext fun x => hfder x v
      rw [hfun]
      obtain ⟨h1, h2, h3⟩ := kc_slice hρ hint hbd v
      have hHv : ∀ x y : Pos, ‖iteratedFDeriv ℝ m (fun z => fderiv ℝ ρ z v) x -
          iteratedFDeriv ℝ m (fun z => fderiv ℝ ρ z v) y‖ ≤ (H * ‖v‖) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
        intro x y
        calc _ ≤ _ := kc_norm_slice_sub_le hρ x y v
          _ ≤ (H * ‖x - y‖ ^ (1 / 2 : ℝ)) * ‖v‖ := mul_le_mul_of_nonneg_right (hH x y) (norm_nonneg _)
          _ = (H * ‖v‖) * ‖x - y‖ ^ (1 / 2 : ℝ) := by ring
      exact ih (fun y => fderiv ℝ ρ y v) (R * ‖v‖) (H * ‖v‖) h1 h2 h3 hHv
    have hK : ContDiff ℝ (m + 1 + 1) (CoulombCutoff.kernelConv o ρ) :=
      contDiff_succ_iff_hasFDerivAt.2 ⟨fun x => fderiv ℝ (CoulombCutoff.kernelConv o ρ) x, hcd,
        fun x => (hdiff x).hasFDerivAt⟩
    exact hK

/-! ## Sup bound at a given order -/

theorem kc_sup_order {ρ : Pos → ℝ} {j : ℕ} {R : ℝ} (hρ : ContDiff ℝ j ρ)
    (hint : Integrable (fun x : Pos => iteratedFDeriv ℝ j ρ x))
    (hR : ∀ x : Pos, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R) (hI : ∫ x : Pos, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R)
    (hF : ∀ (x : Pos) (m : Fin j → Pos), iteratedFDeriv ℝ j (CoulombCutoff.kernelConv 1 ρ) x m =
        CoulombCutoff.kernelConv 1 (fun y => iteratedFDeriv ℝ j ρ y m) x) (x : Pos) :
    ‖iteratedFDeriv ℝ j (CoulombCutoff.kernelConv 1 ρ) x‖ ≤ (4 * Real.pi + 1) * R := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  refine kc_opNorm_le_of_unit (mul_nonneg (by positivity) hR0) fun m hm => ?_
  obtain ⟨hg, hgR, hgI⟩ := kc_value_unit hρ hint hR hI m hm
  rw [hF x m]
  have h : ‖CoulombCutoff.kernelConv 1 (fun y => iteratedFDeriv ℝ j ρ y m) x‖ ≤
      4 * Real.pi * R + ∫ y : Pos, |iteratedFDeriv ℝ j ρ y m| := by
    have := CoulombCutoff.norm_kernelConv_le_one 1 hg hgR x
    simpa only [abs_one, one_mul] using this
  calc _ ≤ 4 * Real.pi * R + ∫ y : Pos, |iteratedFDeriv ℝ j ρ y m| := h
    _ ≤ 4 * Real.pi * R + R := by linarith
    _ = (4 * Real.pi + 1) * R := by ring

/-! ## V3 -/

/-- (V3) Kernel convolution, derivatives and log-Lipschitz gain (plan statement). -/
theorem kernelConv_holder_top (m : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (ρ : Pos → ℝ) (R : ℝ), ContDiff ℝ m ρ →
      (∀ j ≤ m, Integrable (fun x : Pos => iteratedFDeriv ℝ j ρ x)) →
      (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R) →
      (∀ j ≤ m, ∫ x : Pos, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R) →
      ContDiff ℝ m (CoulombCutoff.kernelConv 1 ρ) ∧
      (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j (CoulombCutoff.kernelConv 1 ρ) x‖ ≤ C₀ * R) ∧
      ∀ x y : Pos, ‖x - y‖ ≤ 1 →
        ‖iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ) x - iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ) y‖
          ≤ C₀ * R * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := CoulombCutoff.kernelConv_logLipschitz
  refine ⟨(4 * Real.pi + 1) + 6 * |C₁|, by positivity, fun ρ R hρ hint hR hI => ?_⟩
  obtain ⟨hKc, hF⟩ := kc_formula 1 m ρ R hρ hint hR
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 (Nat.zero_le _) 0)
  have hC1 : 0 ≤ |C₁| := abs_nonneg _
  refine ⟨hKc, fun j hj x => ?_, fun x y hxy => ?_⟩
  · refine (kc_sup_order (hρ.of_le (by exact_mod_cast hj)) (hint j hj) (hR j hj) (hI j hj)
      (fun x m => hF j hj x m) x).trans ?_
    nlinarith [mul_nonneg hC1 hR0]
  · refine kc_opNorm_le_of_unit (mul_nonneg (mul_nonneg
      (by positivity) hR0) (Real.rpow_nonneg (norm_nonneg _) _)) fun m' hm' => ?_
    rw [sub_apply, hF m le_rfl x m', hF m le_rfl y m']
    obtain ⟨hg, hgR, hgI⟩ := kc_value_unit hρ (hint m le_rfl) (hR m le_rfl) (hI m le_rfl) m' hm'
    have hk := kc_kernel_holder hC₁ 1 hg hgR x y hxy
    simp only [abs_one, mul_one] at hk
    have hr : 0 ≤ ‖x - y‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have hA : 3 * |C₁| * (R + ∫ z, |iteratedFDeriv ℝ m ρ z m'|) ≤ 6 * |C₁| * R := by
      nlinarith [hgI]
    calc _ ≤ 3 * |C₁| * (R + ∫ z, |iteratedFDeriv ℝ m ρ z m'|) * ‖x - y‖ ^ (1 / 2 : ℝ) := hk
      _ ≤ 6 * |C₁| * R * ‖x - y‖ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hA hr
      _ ≤ ((4 * Real.pi + 1) + 6 * |C₁|) * R * ‖x - y‖ ^ (1 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hr
          nlinarith [Real.pi_pos]

/-! ## V4 -/

/-- Top derivative of `K ∗ ρ` as the derivative of the convolution of `D^m ρ` along the first slot. -/
theorem kc_top_eq {ρ : Pos → ℝ} {m : ℕ} (hK : ContDiff ℝ (m + 1) (CoulombCutoff.kernelConv 1 ρ))
    (hF : ∀ (x : Pos) (m' : Fin m → Pos), iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ) x m' =
      CoulombCutoff.kernelConv 1 (fun y => iteratedFDeriv ℝ m ρ y m') x) (x : Pos)
    (m'' : Fin (m + 1) → Pos) :
    iteratedFDeriv ℝ (m + 1) (CoulombCutoff.kernelConv 1 ρ) x m'' =
      fderiv ℝ (CoulombCutoff.kernelConv 1 (fun y => iteratedFDeriv ℝ m ρ y (Fin.tail m''))) x (m'' 0) := by
  have hD : Differentiable ℝ (iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ)) :=
    hK.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m)
  have hfun : (fun y => iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ) y (Fin.tail m'')) =
      CoulombCutoff.kernelConv 1 (fun y => iteratedFDeriv ℝ m ρ y (Fin.tail m'')) :=
    funext fun y => hF y _
  have hcomp : fderiv ℝ (fun y => iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ) y (Fin.tail m'')) x
      (m'' 0) = (fderiv ℝ (iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ)) x (m'' 0)) (Fin.tail m'') := by
    have h1 : HasFDerivAt (fun y => iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ) y (Fin.tail m''))
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Pos) Pos (Fin.tail m'')).comp
          (fderiv ℝ (iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ)) x)) x :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Pos) Pos (Fin.tail m'')).hasFDerivAt.comp x
        (hD x).hasFDerivAt
    rw [h1.fderiv]
    rfl
  rw [iteratedFDeriv_succ_apply_left, ← hfun, hcomp]

/-- (V4) One more derivative: `E = K ∗ ρ ∈ C^{m+1}` with bounds and `1/2`-Hölder top derivative (plan statement). -/
theorem kernelConv_next (m : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (ρ : Pos → ℝ) (R H : ℝ), ContDiff ℝ m ρ →
      (∀ j ≤ m, Integrable (fun x : Pos => iteratedFDeriv ℝ j ρ x)) →
      (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R) →
      (∀ j ≤ m, ∫ x : Pos, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R) →
      (∀ x y : Pos, ‖iteratedFDeriv ℝ m ρ x - iteratedFDeriv ℝ m ρ y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ)) →
      ContDiff ℝ (m + 1) (CoulombCutoff.kernelConv 1 ρ) ∧
      (∀ j ≤ m + 1, ∀ x, ‖iteratedFDeriv ℝ j (CoulombCutoff.kernelConv 1 ρ) x‖ ≤ C₀ * (R + H)) ∧
      ∀ x y : Pos, ‖x - y‖ ≤ 1 →
        ‖iteratedFDeriv ℝ (m + 1) (CoulombCutoff.kernelConv 1 ρ) x -
            iteratedFDeriv ℝ (m + 1) (CoulombCutoff.kernelConv 1 ρ) y‖ ≤
          C₀ * (R + H) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := CoulombCutoff.kernelConv_C1_holder (α := 1 / 2) (by norm_num) (by norm_num)
  have hpi : 0 ≤ 4 * Real.pi + 1 := by positivity
  refine ⟨4 * Real.pi + 1 + 2 * C, by linarith, fun ρ R H hρ hint hbd hI hH => ?_⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hbd 0 (Nat.zero_le _) 0)
  have hH0 : 0 ≤ H := by
    have he : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Pos)‖ = 1 := by simp
    have h := hH 0 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    rw [zero_sub, norm_neg, he, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  obtain ⟨hKc, hF⟩ := kc_formula 1 m ρ R hρ hint hbd
  have hFm : ∀ (x : Pos) (m' : Fin m → Pos), iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ) x m' =
      CoulombCutoff.kernelConv 1 (fun y => iteratedFDeriv ℝ m ρ y m') x := fun x m' => hF m le_rfl x m'
  have hK : ContDiff ℝ (m + 1) (CoulombCutoff.kernelConv 1 ρ) := kc_Q 1 m ρ R H hρ hint hbd hH
  have hgest : ∀ m'' : Fin (m + 1) → Pos, (∀ i, ‖m'' i‖ ≤ 1) →
      (∀ x, ‖fderiv ℝ (CoulombCutoff.kernelConv 1 (fun y => iteratedFDeriv ℝ m ρ y (Fin.tail m''))) x‖ ≤
          2 * C * (R + H)) ∧
      ∀ x y : Pos, ‖fderiv ℝ (CoulombCutoff.kernelConv 1 (fun y => iteratedFDeriv ℝ m ρ y (Fin.tail m''))) x -
          fderiv ℝ (CoulombCutoff.kernelConv 1 (fun y => iteratedFDeriv ℝ m ρ y (Fin.tail m''))) y‖ ≤
        2 * C * (R + H) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
    intro m'' hm''
    obtain ⟨hg, hgR, hgI⟩ := kc_value_unit (hρ.of_le (by norm_cast) : ContDiff ℝ m ρ) (hint m le_rfl)
      (hbd m le_rfl) (hI m le_rfl) (Fin.tail m'') (fun i => hm'' i.succ)
    have hgH : ∀ x y : Pos, |iteratedFDeriv ℝ m ρ x (Fin.tail m'') - iteratedFDeriv ℝ m ρ y (Fin.tail m'')| ≤
        H * ‖x - y‖ ^ (1 / 2 : ℝ) := fun x y => by
      have h := kc_slice_sub_unit (F := fun z => iteratedFDeriv ℝ m ρ z) (Fin.tail m'')
        (fun i => hm'' i.succ) x y
      rw [← Real.norm_eq_abs]
      exact h.trans (hH x y)
    obtain ⟨-, hsup, hHold⟩ := hC 1 _ R H hg hgR hgH
    have hI' : ∫ z : Pos, |iteratedFDeriv ℝ m ρ z (Fin.tail m'')| ≤ R := hgI
    have hconst : C * |(1 : ℝ)| * (R + H + ∫ z : Pos, |iteratedFDeriv ℝ m ρ z (Fin.tail m'')|) ≤
        2 * C * (R + H) := by
      rw [abs_one, mul_one]
      calc C * (R + H + ∫ z : Pos, |iteratedFDeriv ℝ m ρ z (Fin.tail m'')|)
          ≤ C * (2 * (R + H)) := mul_le_mul_of_nonneg_left (by linarith) hC0
        _ = 2 * C * (R + H) := by ring
    refine ⟨fun x => (hsup x).trans hconst, fun x y => ?_⟩
    calc _ ≤ C * |(1 : ℝ)| * (R + H + ∫ z : Pos, |iteratedFDeriv ℝ m ρ z (Fin.tail m'')|) * ‖x - y‖ ^ (1 / 2 : ℝ) :=
          hHold x y
      _ ≤ 2 * C * (R + H) * ‖x - y‖ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg (norm_nonneg _) _)
  have htop : ∀ x, ‖iteratedFDeriv ℝ (m + 1) (CoulombCutoff.kernelConv 1 ρ) x‖ ≤
      (4 * Real.pi + 1 + 2 * C) * (R + H) := by
    intro x
    refine kc_opNorm_le_of_unit (mul_nonneg (by linarith) (add_nonneg hR0 hH0)) fun m'' hm'' => ?_
    rw [kc_top_eq hK hFm x m'']
    have hb := (hgest m'' hm'').1 x
    refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (hm'' 0))).trans ?_
    nlinarith [mul_nonneg hC0 (add_nonneg hR0 hH0), mul_nonneg hpi hH0]
  refine ⟨hK, fun j hj x => ?_, fun x y hxy => ?_⟩
  · rcases Nat.lt_or_ge m j with hjm | hjm
    · obtain rfl : j = m + 1 := by omega
      exact htop x
    · refine (kc_sup_order (hρ.of_le (by exact_mod_cast hjm)) (hint j hjm) (hbd j hjm) (hI j hjm)
        (fun x m' => hF j hjm x m') x).trans ?_
      nlinarith [mul_nonneg hC0 (add_nonneg hR0 hH0), mul_nonneg hpi hH0]
  · have hr : 0 ≤ ‖x - y‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    refine kc_opNorm_le_of_unit (mul_nonneg (by linarith) (add_nonneg hR0 hH0) |> fun h =>
      mul_nonneg h hr) fun m'' hm'' => ?_
    rw [sub_apply, kc_top_eq hK hFm x m'', kc_top_eq hK hFm y m'']
    obtain ⟨-, hgx⟩ := hgest m'' hm''
    have hd := (ContinuousLinearMap.le_opNorm
      (fderiv ℝ (CoulombCutoff.kernelConv 1 (fun z => iteratedFDeriv ℝ m ρ z (Fin.tail m''))) x -
        fderiv ℝ (CoulombCutoff.kernelConv 1 (fun z => iteratedFDeriv ℝ m ρ z (Fin.tail m''))) y) (m'' 0))
    rw [sub_apply] at hd
    calc _ ≤ _ := hd
      _ ≤ ‖fderiv ℝ (CoulombCutoff.kernelConv 1 (fun z => iteratedFDeriv ℝ m ρ z (Fin.tail m''))) x -
          fderiv ℝ (CoulombCutoff.kernelConv 1 (fun z => iteratedFDeriv ℝ m ρ z (Fin.tail m''))) y‖ :=
          mul_le_of_le_one_right (norm_nonneg _) (hm'' 0)
      _ ≤ 2 * C * (R + H) * ‖x - y‖ ^ (1 / 2 : ℝ) := hgx x y
      _ ≤ (4 * Real.pi + 1 + 2 * C) * (R + H) * ‖x - y‖ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hpi hH0, mul_nonneg hC0 (add_nonneg hR0 hH0)]) hr

end RepulsiveChaos.ExampleSplit
