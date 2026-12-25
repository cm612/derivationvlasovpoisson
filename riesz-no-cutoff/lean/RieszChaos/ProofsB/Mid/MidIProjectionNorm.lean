module

public import RieszChaos.ProofsB.Mid.MidRetainedT
public import RieszChaos.ProofsB.Mid.MidWeightedProjection

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The i-projection after the exact velocity integration by parts:
the transferred coefficient sees i,k only. Its first row, not its
supremum, multiplies the p second row. Works for both N4 and T. -/
theorem mid_i_projection_of_ibp {μ : Measure Phase} [IsProbabilityMeasure μ]
    (p W : Phase → Phase → ℝ) (V : Phase → Phase → Phase → ℝ)
    (hpm : Measurable (Function.uncurry p)) (hWm : Measurable (Function.uncurry W))
    (hVm : Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2))
    {B D E P C : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hpb : ∀ i j,|p i j| ≤ B) (hWb : ∀ i k,|W i k| ≤ D)
    (hVb : ∀ i j k,|V i j k| ≤ E)
    (hp : ∀ i,∫ j,p i j^2 ∂μ ≤ P^2)
    (hW : ∀ k,∫ i,|W i k| ∂μ ≤ C)
    (hIBP : ∀ j k,midProjI μ V j k=∫ i,W i k*p i j ∂μ) :
    ∫ q : Phase×Phase,midProjI μ V q.1 q.2^2 ∂(μ.prod μ) ≤ (C*P)^2 := by
  have hbounded {Y : Type} [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
      (F : Y→ℝ) (hm : Measurable F) (D : ℝ) (hb : ∀ y,|F y| ≤ D) : Integrable F ρ :=
    (integrable_const D).mono' hm.aestronglyMeasurable (ae_of_all _ fun y=>by simpa [Real.norm_eq_abs] using hb y)
  have hrow (k : Phase) : (∫ j,midProjI μ V j k^2 ∂μ) ≤ (C*P)^2 := by
    let a (i : Phase) := |W i k|
    let D' (i j : Phase) := |p i j|
    let F (i j : Phase) := W i k*p i j
    have ham : Measurable a := (hWm.comp (measurable_id.prodMk measurable_const)).abs
    have hDm : Measurable (Function.uncurry D') := hpm.abs
    have hFm : Measurable (Function.uncurry F) :=
      ((hWm.comp (measurable_id.prodMk measurable_const)).comp measurable_fst).mul hpm
    have H := mid_dominated_projection_l2 a D' F ham hDm hFm hD hB hC hP
      (fun _=>abs_nonneg _) (fun i=>hWb i k) (fun _ _=>abs_nonneg _) hpb
      (fun i j=>by unfold F a D'; rw [abs_mul]) (hW k) (fun i=>by simp only [D',sq_abs]; exact hp i)
    simp_rw [hIBP]
    exact H
  have hIm : Measurable (fun q : Phase×Phase=>midProjI μ V q.1 q.2) := by
    have hswap : Measurable (fun p : (Phase×Phase)×Phase=>(p.2,p.1.1,p.1.2)) :=
      measurable_snd.prodMk measurable_fst
    exact (hVm.comp hswap).stronglyMeasurable.integral_prod_right'.measurable
  have hIb (j k : Phase) : |midProjI μ V j k| ≤ E := by
    have hI : Integrable (fun i=>V i j k) μ :=
      hbounded _ _ (hVm.comp (measurable_id.prodMk (measurable_const (a := (j,k))))) E (fun i=>hVb i j k)
    exact abs_integral_le_integral_abs.trans ((integral_mono hI.abs (integrable_const E) (fun i=>hVb i j k)).trans_eq (by simp))
  have hI2 : Integrable (fun q : Phase×Phase=>midProjI μ V q.1 q.2^2) (μ.prod μ) :=
    hbounded _ _ (hIm.pow_const 2) (E^2) (fun q=>by rw [abs_of_nonneg (sq_nonneg _),←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hIb q.1 q.2) 2)
  rw [integral_prod_symm _ hI2]
  exact (integral_mono hI2.integral_prod_right (integrable_const _) hrow).trans_eq (by simp)

end RieszChaos.ProofsB
