module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Small

/-! # zsp_11_err, part A: uniform ENNReal weight, row and small-set bounds

For a `Zsp11Setting` on `I`, the weighted marginals `∫⁻ F^(-q)` and their kernel row bounds
`∫⁻ F^(-q)(w) (‖K(x-w)‖ + c0)`, are uniform in `N ≥ 1`, `s ∈ I`.
On the small set `{F < β}` the weight gains the factor `β^(1/4)`. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {α : ℝ} {F : ℕ → ℝ → Phase → ℝ} {I : Set ℝ}

/-- The row constant: `∫ ‖K(x-·)‖ (1+‖·‖)^(-4)` is at most `zsp11e_RowC α` (uniform in `x`). -/
noncomputable def zsp11e_RowC (α : ℝ) : ℝ :=
  (∫ u : Pos, zsp11_k α u) + ∫ y : Pos, (1 + ‖y‖) ^ (-(4 : ℝ))

theorem zsp11e_RowC_nonneg (α : ℝ) : 0 ≤ zsp11e_RowC α := by
  unfold zsp11e_RowC
  have h1 : 0 ≤ ∫ u : Pos, zsp11_k α u := integral_nonneg fun u => zsp11_k_nonneg α u
  have h2 : 0 ≤ ∫ y : Pos, (1 + ‖y‖) ^ (-(4 : ℝ)) :=
    integral_nonneg fun y => Real.rpow_nonneg (by positivity) _
  linarith

theorem zsp11e_row_lintegral (hα0 : 0 < α) (hα3 : α < 3) (x : Pos) :
    ∫⁻ y : Pos, ENNReal.ofReal ‖RieszChaos.rieszKernel α (x - y)‖ *
      ENNReal.ofReal (RieszChaos.Proofs.bkA y) ≤ ENNReal.ofReal (zsp11e_RowC α) := by
  obtain ⟨hI, _⟩ := zsp11_row hα0 hα3 x
  have hfun : (fun y : Pos => ENNReal.ofReal ‖RieszChaos.rieszKernel α (x - y)‖ *
      ENNReal.ofReal (RieszChaos.Proofs.bkA y)) =
      fun y => ENNReal.ofReal (‖RieszChaos.rieszKernel α (x - y)‖ * (1 + ‖y‖) ^ (-(4 : ℝ))) := by
    funext y
    rw [← ENNReal.ofReal_mul (norm_nonneg _)]
    rfl
  rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hI]
  · refine ENNReal.ofReal_le_ofReal ?_
    exact (zsp11_row hα0 hα3 x).2
  · exact Eventually.of_forall fun y => mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (by positivity) _)

/-- Weighted marginal and kernel row bounds, with the kernel shifted by `c0 ≥ 0`. -/
theorem zsp11e_weight (hS : Zsp11Setting α F I) (hα0 : 0 < α) (hα3 : α < 3) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ c0 : ℝ, 0 ≤ c0 → ∀ N : ℕ, 1 ≤ N → ∀ s ∈ I,
      (∫⁻ w, ENNReal.ofReal (F N s w ^ (-q)) ∂vlasovMeasure (F N) s) ≤ ENNReal.ofReal c ∧
      ∀ x : Pos, (∫⁻ w, ENNReal.ofReal (F N s w ^ (-q)) *
        ENNReal.ofReal (‖RieszChaos.rieszKernel α (x - w.1)‖ + c0)
          ∂vlasovMeasure (F N) s)
        ≤ ENNReal.ofReal c * ENNReal.ofReal (zsp11e_RowC α + c0) := by
  obtain ⟨c', hc', hw⟩ := hS.weight q hq0 hq1
  refine ⟨c'.toReal, ENNReal.toReal_nonneg, fun c0 hc0 N hN s hs => ?_⟩
  rw [ENNReal.ofReal_toReal hc'.ne]
  obtain ⟨h1, h2⟩ := hw N hN s hs
  have hmeasF : Measurable (fun w : Phase => F N s w) :=
    (hS.smooth N hN s hs).continuous.measurable
  have hA : Measurable (fun w : Phase => ENNReal.ofReal (F N s w ^ (-q))) :=
    ENNReal.measurable_ofReal.comp (hmeasF.pow_const _)
  have hKm : Measurable (fun u : Pos => ENNReal.ofReal ‖RieszChaos.rieszKernel α u‖) :=
    ENNReal.measurable_ofReal.comp (RieszChaos.Proofs.pr_rieszKernel_measurable α).norm
  refine ⟨h1, fun x => ?_⟩
  have hKx : Measurable (fun w : Phase => ENNReal.ofReal ‖RieszChaos.rieszKernel α (x - w.1)‖) :=
    ENNReal.measurable_ofReal.comp
      ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp
        (measurable_const.sub measurable_fst)).norm
  have hK : ∫⁻ w, ENNReal.ofReal (F N s w ^ (-q)) *
      ENNReal.ofReal ‖RieszChaos.rieszKernel α (x - w.1)‖ ∂vlasovMeasure (F N) s
      ≤ c' * ENNReal.ofReal (zsp11e_RowC α) := by
    refine (h2 _ hKm x).trans ?_
    exact mul_le_mul' le_rfl (zsp11e_row_lintegral hα0 hα3 x)
  have hsplit : ∀ w : Phase, ENNReal.ofReal (F N s w ^ (-q)) *
      ENNReal.ofReal (‖RieszChaos.rieszKernel α (x - w.1)‖ + c0)
      = ENNReal.ofReal (F N s w ^ (-q)) * ENNReal.ofReal ‖RieszChaos.rieszKernel α (x - w.1)‖
        + ENNReal.ofReal (F N s w ^ (-q)) * ENNReal.ofReal c0 := by
    intro w
    rw [ENNReal.ofReal_add (norm_nonneg _) hc0, mul_add]
  simp_rw [hsplit]
  have hm1 : Measurable (fun w : Phase => ENNReal.ofReal (F N s w ^ (-q)) *
      ENNReal.ofReal ‖RieszChaos.rieszKernel α (x - w.1)‖) := hA.mul hKx
  rw [lintegral_add_left hm1, lintegral_mul_const _ hA]
  calc (∫⁻ w, ENNReal.ofReal (F N s w ^ (-q)) *
        ENNReal.ofReal ‖RieszChaos.rieszKernel α (x - w.1)‖ ∂vlasovMeasure (F N) s)
        + (∫⁻ w, ENNReal.ofReal (F N s w ^ (-q)) ∂vlasovMeasure (F N) s) * ENNReal.ofReal c0
      ≤ c' * ENNReal.ofReal (zsp11e_RowC α) + c' * ENNReal.ofReal c0 :=
        add_le_add hK (mul_le_mul' h1 le_rfl)
    _ = c' * ENNReal.ofReal (zsp11e_RowC α + c0) := by
        rw [ENNReal.ofReal_add (zsp11e_RowC_nonneg α) hc0, mul_add]

/-- Small-set bound: on `{F < β}`, `F^(-p) ≤ β^(1/4) F^(-(p+1/4))`, so the weighted marginal and
its kernel row bound gain the factor `β^(1/4)`. -/
theorem zsp11e_small (hS : Zsp11Setting α F I) (hα0 : 0 < α) (hα3 : α < 3) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p + 1 / 4 < 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ c0 : ℝ, 0 ≤ c0 → ∀ N : ℕ, 1 ≤ N → ∀ s ∈ I, ∀ β : ℝ, 0 ≤ β →
      (∫⁻ w, ENNReal.ofReal (if F N s w < β then F N s w ^ (-p) else 0)
          ∂vlasovMeasure (F N) s) ≤ ENNReal.ofReal c * ENNReal.ofReal (β ^ (1 / 4 : ℝ)) ∧
      ∀ x : Pos, (∫⁻ w, ENNReal.ofReal (if F N s w < β then F N s w ^ (-p) else 0) *
        ENNReal.ofReal (‖RieszChaos.rieszKernel α (x - w.1)‖ + c0)
          ∂vlasovMeasure (F N) s)
        ≤ ENNReal.ofReal c * ENNReal.ofReal (β ^ (1 / 4 : ℝ)) *
          ENNReal.ofReal (zsp11e_RowC α + c0) := by
  obtain ⟨c, hc, hw⟩ := zsp11e_weight hS hα0 hα3 (q := p + 1 / 4) (by linarith) hp1
  refine ⟨c, hc, fun c0 hc0 N hN s hs β hβ => ?_⟩
  have hpt : ∀ w : Phase, ENNReal.ofReal (if F N s w < β then F N s w ^ (-p) else 0) ≤
      ENNReal.ofReal (β ^ (1 / 4 : ℝ)) * ENNReal.ofReal (F N s w ^ (-(p + 1 / 4))) := by
    intro w
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hβ _)]
    exact ENNReal.ofReal_le_ofReal (zsp11_small_pt (hS.pos N hN s hs w) hβ hp0)
  obtain ⟨h1, h2⟩ := (hw c0 hc0 N hN s hs)
  constructor
  · calc (∫⁻ w, ENNReal.ofReal (if F N s w < β then F N s w ^ (-p) else 0)
          ∂vlasovMeasure (F N) s)
        ≤ ∫⁻ w, ENNReal.ofReal (β ^ (1 / 4 : ℝ)) * ENNReal.ofReal (F N s w ^ (-(p + 1 / 4)))
            ∂vlasovMeasure (F N) s := lintegral_mono hpt
      _ = ENNReal.ofReal (β ^ (1 / 4 : ℝ)) *
            ∫⁻ w, ENNReal.ofReal (F N s w ^ (-(p + 1 / 4))) ∂vlasovMeasure (F N) s :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (β ^ (1 / 4 : ℝ)) * ENNReal.ofReal c :=
          mul_le_mul' le_rfl h1
      _ = ENNReal.ofReal c * ENNReal.ofReal (β ^ (1 / 4 : ℝ)) := mul_comm _ _
  · intro x
    calc (∫⁻ w, ENNReal.ofReal (if F N s w < β then F N s w ^ (-p) else 0) *
          ENNReal.ofReal (‖RieszChaos.rieszKernel α (x - w.1)‖ + c0) ∂vlasovMeasure (F N) s)
        ≤ ∫⁻ w, ENNReal.ofReal (β ^ (1 / 4 : ℝ)) *
            (ENNReal.ofReal (F N s w ^ (-(p + 1 / 4))) *
              ENNReal.ofReal (‖RieszChaos.rieszKernel α (x - w.1)‖ + c0))
            ∂vlasovMeasure (F N) s :=
          lintegral_mono fun w => by
            rw [← mul_assoc]
            exact mul_le_mul' (hpt w) le_rfl
      _ = ENNReal.ofReal (β ^ (1 / 4 : ℝ)) * ∫⁻ w, ENNReal.ofReal (F N s w ^ (-(p + 1 / 4))) *
            ENNReal.ofReal (‖RieszChaos.rieszKernel α (x - w.1)‖ + c0)
            ∂vlasovMeasure (F N) s :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (β ^ (1 / 4 : ℝ)) *
            (ENNReal.ofReal c * ENNReal.ofReal (zsp11e_RowC α + c0)) :=
          mul_le_mul' le_rfl (h2 x)
      _ = ENNReal.ofReal c * ENNReal.ofReal (β ^ (1 / 4 : ℝ)) *
            ENNReal.ofReal (zsp11e_RowC α + c0) := by ring

end RieszChaos.ProofsB
