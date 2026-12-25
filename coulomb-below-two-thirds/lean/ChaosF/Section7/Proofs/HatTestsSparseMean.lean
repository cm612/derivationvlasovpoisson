module

public import ChaosF.Section7.Proofs.HatTestsCoarseCylinder
public import ChaosF.Section7.Proofs.ArrSparseSections
public import ChaosF.Section7.Proofs.ArrTubeMass

/-! # The three-mark coarse mean after conditioning translated fine visits -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7 Classical
open scoped ENNReal

/-- The two edges are integrated through their common receiver.
The third mark is restricted only by its independent launch law. -/
theorem hat_tests_sparse_coarse_mean {F : Pred} {N : ℕ} (s : ℝ) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hpad : scTau N ≤ pad/2) (hsmall : Cf*scTau N^2 ≤ 1/4)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (A : ℝ) (hA : 0 ≤ A)
    (hμ : μ ≤ ENNReal.ofReal A • RepulsiveChaos.markLaw F.E.f s)
    (U y u : ℝ) (hU : 0 < U) (hdrop : 2*Cf*scTau N ≤ U)
    (hsize : 20*scRf N ≤ scTau N*(5*U))
    (hy : 0 < y) (hu : y/scTau N ≤ u) (hu' : u ≤ 16*logScale N^2)
    (V : Set Phase) (hV : MeasurableSet V) :
    let C := 216*A*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)
    (Measure.pi fun _ : Fin 3 => μ)
      {w | hatCoarsePair F N s U (w 0) (w 1) ∧
        (∃ t ∈ Icc F.α F.θ, ‖(F.E.φ t s (w 0) - F.E.φ t s (w 2)).1‖ ≤ 5*y ∧
          ‖(F.E.φ t s (w 0) - F.E.φ t s (w 2)).2‖ ≤ 5*u) ∧ w 2 ∈ V} ≤
      ENNReal.ofReal ((C^2*20^2*5^4*50000*logScale N^2) *
        (scTau N*scRf N^2*U^4)*(scTau N*y^2*min 1 (u^4))) * μ V := by
  intro C
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) h.two)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hu0 : 0 < u := (div_pos hy hτ).trans_le hu
  have hY : 5*y ≤ (F.α+scTau N-F.α)*(5*u) := by
    rw [add_sub_cancel_left]
    have H := (div_le_iff₀ hτ).mp hu
    nlinarith
  have hw (j : ℝ) (hj : j ∈ Icc F.α (F.α+scTau N)) : j ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start,hj.1,h.env.data.pad_pos],
      by linarith [h.ok.order,h.ok.stop,hj.2,hpad,h.env.data.pad_pos]⟩
  have hwin : Icc F.α F.θ ⊆ Icc F.α (F.α+scTau N) :=
    fun _ ht => ⟨ht.1,by linarith [ht.2,h.ok.length]⟩
  have hs := hw s (hwin h.mem)
  let E₁ := {q : Phase × Phase | hatCoarsePair F N s U q.1 q.2}
  let E₂ := {q : Phase × Phase | ∃ t ∈ Icc F.α (F.α+scTau N),
    ‖(F.E.φ t s q.1).1-(F.E.φ t s q.2).1‖ ≤ 5*y ∧
    ‖(F.E.φ t s q.1).2-(F.E.φ t s q.2).2‖ ≤ 5*u}
  have hE₁ : MeasurableSet E₁ := hat_tests_coarse_cylinder_meas s P Bs T pad Cf cf h U
  have hE₂ : MeasurableSet E₂ := arr_tube_hit_meas h.env.flow hs (fun _ ht => hw _ ht)
  have hC : 0 ≤ C := by
    unfold C
    positivity [coarseMassK_nonneg Cf cf h.env.data.C_pos.le,h.env.data.C_pos.le]
  let c₁ := (C*20^2*5^4)*(scTau N*scRf N^2*U^4)
  let c₂ := (C*50000*logScale N^2)*(scTau N*y^2*min 1 (u^4))
  have hc₁ : 0 ≤ c₁ := by unfold c₁; positivity
  have hc₂ : 0 ≤ c₂ := by
    have hmin : 0 ≤ min 1 (u^4) := le_min zero_le_one (by positivity)
    unfold c₂
    positivity
  have h₁ (w : Phase) : μ (Prod.mk w ⁻¹' E₁) ≤ ENNReal.ofReal c₁ :=
    hat_tests_pair_coarse_mean s P Bs T pad Cf cf h hpad hsmall μ A hA hμ U hU hdrop hsize w
  have h₂ (w : Phase) : μ (Prod.mk w ⁻¹' E₂) ≤ ENNReal.ofReal c₂ := by
    refine (signed_tube_mass h.env.data h.env.flow hs (fun _ ht => hw _ ht)
      (by rwa [add_sub_cancel_left]) (by positivity) (by positivity) hY μ A hA hμ w).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [add_sub_cancel_left]
    have hl := st_logScale_one h.two
    have hl' : 1 ≤ logScale N^2 := one_le_pow₀ hl
    have hmin : (5*u)*min 1 ((5*u)^3) ≤ 2000*logScale N^2*min 1 (u^4) := by
      by_cases hu'' : u ≤ 1
      · rw [min_eq_right (pow_le_one₀ hu0.le hu'')]
        calc
          _ ≤ (5*u)*((5*u)^3) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = 625*u^4 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      · rw [min_eq_left (one_le_pow₀ (le_of_not_ge hu''))]
        exact (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans (by nlinarith)
    calc
      _ = C*(scTau N*(5*y)^2*((5*u)*min 1 ((5*u)^3))) := by unfold C; ring
      _ ≤ C*(scTau N*(5*y)^2*(2000*logScale N^2*min 1 (u^4))) := by gcongr
      _ = c₂ := by unfold c₂; ring
  refine (measure_mono ?_).trans
    ((arr_sparse_sections μ E₁ E₂ hE₁ hE₂ V hV _ _ h₁ h₂).trans_eq ?_)
  · rintro w ⟨hpair,⟨t,ht,hd,hv⟩,hw'⟩
    refine ⟨hpair,⟨t,hwin ht,?_ ,?_⟩,hw'⟩
    · simpa only [Prod.fst_sub,norm_sub_rev] using hd
    · simpa only [Prod.snd_sub,norm_sub_rev] using hv
  · rw [← ENNReal.ofReal_mul hc₁]
    congr 2
    unfold c₁ c₂
    ring

end ChaosF.Proofs
