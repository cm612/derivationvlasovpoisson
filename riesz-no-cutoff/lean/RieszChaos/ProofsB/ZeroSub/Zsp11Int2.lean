module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Int
public import RieszChaos.ProofsB.ZeroSub.Zsp11Kern

/-!
# zsp_11: `X · linK` integrable on `μ ⊗ μ` and on rows
-/

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

variable {α : ℝ}

theorem zsp11_mul_lin_int {F : ℕ → ℝ → Phase → ℝ} {I : Set ℝ} (hS : Zsp11Setting α F I)
    (hα0 : 0 < α) (hα3 : α < 3) {q1 q2 M : ℝ} (h10 : 0 ≤ q1) (h11 : q1 + 1 / 512 < 1)
    (h20 : 0 ≤ q2) (h21 : q2 < 1) (hM : 0 ≤ M) (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ I)
    (X : Phase → Phase → ℝ) (hXm : Measurable (fun p : Phase × Phase => X p.1 p.2))
    (hX : ∀ z z', |X z z'| ≤ M * (F N s z ^ (-q1) * F N s z' ^ (-q2))) :
    Integrable (fun p : Phase × Phase => X p.1 p.2 * linearisedKernel α (F N) s p.1 p.2)
      ((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s)) := by
  haveI := hS.prob N hN s hs
  obtain ⟨C, hC0, CE, hCE0, hL⟩ := zsp11_lin_bound hS
  have hpos : ∀ z, 0 < F N s z := fun z => hS.pos N hN s hs z
  have hpow : ∀ z, F N s z ^ (-(q1 + 1 / 512)) = F N s z ^ (-q1) * F N s z ^ (-(1 / 512 : ℝ)) :=
    fun z => by rw [← Real.rpow_add (hpos z)]; congr 1; ring
  have hI1 := zsp11_pair_int hS hα0 hα3 (q1 := q1 + 1 / 512) (q2 := q2) (by linarith)
    h11 h20 h21 N hN s hs
  obtain ⟨_, _, hw1⟩ := zsp11_weight_int hS (q := q1 + 1 / 512) (by linarith) h11
  obtain ⟨_, _, hw2⟩ := zsp11_weight_int hS h20 h21
  have hI2 : Integrable (fun p : Phase × Phase => F N s p.1 ^ (-(q1 + 1 / 512)) *
      F N s p.2 ^ (-q2)) ((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s)) :=
    Integrable.mul_prod (hw1 N hN s hs).1 (hw2 N hN s hs).1
  have hY : Integrable (fun p : Phase × Phase =>
      (M * C) * (F N s p.1 ^ (-(q1 + 1 / 512)) * (F N s p.2 ^ (-q2) *
        ‖RieszChaos.rieszKernel α (p.1.1 - p.2.1)‖)) +
      (M * C * CE) * (F N s p.1 ^ (-(q1 + 1 / 512)) * F N s p.2 ^ (-q2)))
      ((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s)) :=
    (hI1.const_mul _).add (hI2.const_mul _)
  have hLm := zsp11_lin_meas hS N hN s hs
  refine Integrable.mono' hY (hXm.mul hLm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  have hXb := hX p.1 p.2
  have hLb := hL N hN s hs p.1 p.2
  calc |X p.1 p.2| * ‖linearisedKernel α (F N) s p.1 p.2‖
      ≤ (M * (F N s p.1 ^ (-q1) * F N s p.2 ^ (-q2))) *
          (C * F N s p.1 ^ (-(1 / 512 : ℝ)) *
            (‖RieszChaos.rieszKernel α (p.1.1 - p.2.1)‖ + CE)) :=
        mul_le_mul hXb hLb (norm_nonneg _)
          (mul_nonneg hM (mul_nonneg (Real.rpow_nonneg (hpos _).le _)
            (Real.rpow_nonneg (hpos _).le _)))
    _ = (M * C) * (F N s p.1 ^ (-(q1 + 1 / 512)) * (F N s p.2 ^ (-q2) *
        ‖RieszChaos.rieszKernel α (p.1.1 - p.2.1)‖)) +
        (M * C * CE) * (F N s p.1 ^ (-(q1 + 1 / 512)) * F N s p.2 ^ (-q2)) := by
      rw [hpow]; ring

/-- Slice of a measurable function on the product: abstract, no kernel unfolding. -/
theorem zsp11_slice_meas {f : Phase × Phase → ℝ} (hf : Measurable f) (z' : Phase) :
    Measurable (fun w : Phase => f (w, z')) :=
  hf.comp (measurable_id.prodMk measurable_const)

/-- Generic domination step: no kernel unfolding. -/
theorem zsp11_dom_int {μ : Measure Phase} {X L g : Phase → ℝ} (hXm : Measurable X)
    (hLm : Measurable L) (hg : Integrable g μ) (hb : ∀ w, |X w * L w| ≤ g w) :
    Integrable (fun w => X w * L w) μ :=
  Integrable.mono' hg (hXm.mul hLm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hb w)

theorem zsp11_row_dom_int {F : ℕ → ℝ → Phase → ℝ} {I : Set ℝ} (hS : Zsp11Setting α F I)
    (hα0 : 0 < α) (hα3 : α < 3) {q M : ℝ} (h0 : 0 ≤ q) (h1 : q + 1 / 512 < 1) (hM : 0 ≤ M)
    (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ I) (z' : Phase) (C CE : ℝ) :
    Integrable (fun w : Phase =>
      (M * C) * (F N s w ^ (-(q + 1 / 512)) * ‖RieszChaos.rieszKernel α (z'.1 - w.1)‖) +
      (M * C * CE) * F N s w ^ (-(q + 1 / 512))) (vlasovMeasure (F N) s) := by
  haveI := hS.prob N hN s hs
  obtain ⟨_, _, hr⟩ := zsp11_row_int hS hα0 hα3 (q := q + 1 / 512) (by linarith) h1
  obtain ⟨_, _, hw⟩ := zsp11_weight_int hS (q := q + 1 / 512) (by linarith) h1
  exact ((hr N hN s hs z'.1).1.const_mul _).add ((hw N hN s hs).1.const_mul _)

theorem zsp11_row_lin_int {F : ℕ → ℝ → Phase → ℝ} {I : Set ℝ} (hS : Zsp11Setting α F I)
    (hα0 : 0 < α) (hα3 : α < 3) {q M : ℝ} (h0 : 0 ≤ q) (h1 : q + 1 / 512 < 1) (hM : 0 ≤ M)
    (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ I) (z' : Phase) (X : Phase → ℝ)
    (hXm : Measurable X) (hX : ∀ w, |X w| ≤ M * F N s w ^ (-q)) :
    Integrable (fun w : Phase => X w * linearisedKernel α (F N) s w z')
      (vlasovMeasure (F N) s) := by
  haveI := hS.prob N hN s hs
  obtain ⟨C, hC0, CE, hCE0, hL⟩ := zsp11_lin_bound hS
  have hY := zsp11_row_dom_int hS hα0 hα3 h0 h1 hM N hN s hs z' C CE
  have hpos : ∀ z, 0 < F N s z := fun z => hS.pos N hN s hs z
  have hpow : ∀ w, F N s w ^ (-(q + 1 / 512)) = F N s w ^ (-q) * F N s w ^ (-(1 / 512 : ℝ)) :=
    fun w => by rw [← Real.rpow_add (hpos w)]; congr 1; ring
  have hLm : Measurable (fun w : Phase => linearisedKernel α (F N) s w z') :=
    zsp11_slice_meas (f := fun p : Phase × Phase => linearisedKernel α (F N) s p.1 p.2)
      (zsp11_lin_meas hS N hN s hs) z'
  have hb : ∀ w : Phase, |X w * linearisedKernel α (F N) s w z'| ≤
      (M * C) * (F N s w ^ (-(q + 1 / 512)) * ‖RieszChaos.rieszKernel α (z'.1 - w.1)‖) +
      (M * C * CE) * F N s w ^ (-(q + 1 / 512)) := by
    intro w
    have hKrev : ‖RieszChaos.rieszKernel α (w.1 - z'.1)‖ =
        ‖RieszChaos.rieszKernel α (z'.1 - w.1)‖ := by
      rw [zsp11_norm_rieszKernel hα0.ne', zsp11_norm_rieszKernel hα0.ne', norm_sub_rev]
    have hLb : ‖linearisedKernel α (F N) s w z'‖ ≤
        C * F N s w ^ (-(1 / 512 : ℝ)) * (‖RieszChaos.rieszKernel α (z'.1 - w.1)‖ + CE) := by
      have := hL N hN s hs w z'
      rwa [hKrev] at this
    have hXb := hX w
    rw [abs_mul, ← Real.norm_eq_abs (linearisedKernel α (F N) s w z')]
    calc |X w| * ‖linearisedKernel α (F N) s w z'‖
      _ ≤ (M * F N s w ^ (-q)) * (C * F N s w ^ (-(1 / 512 : ℝ)) *
            (‖RieszChaos.rieszKernel α (z'.1 - w.1)‖ + CE)) :=
          mul_le_mul hXb hLb (norm_nonneg _)
            (mul_nonneg hM (Real.rpow_nonneg (hpos w).le _))
      _ = (M * C) * (F N s w ^ (-(q + 1 / 512)) * ‖RieszChaos.rieszKernel α (z'.1 - w.1)‖) +
          (M * C * CE) * F N s w ^ (-(q + 1 / 512)) := by
        rw [hpow]; ring
  exact zsp11_dom_int hXm hLm hY hb

end RieszChaos.ProofsB
