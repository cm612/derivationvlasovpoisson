module

public import RieszChaos.ProofsB.Dense.AffinityGoodSets
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Fixed-time decay implies all finite neighbourhood tests -/

@[expose] public section
namespace RieszChaos
open Filter Set MeasureTheory
open scoped Topology

/-- The Baire density argument needs no uniform decay as t approaches
zero. Pointwise decay at the listed times and almost everywhere decay
of the scaled affinity suffice for all good-set tests by clipping the
time integrand and applying dominated convergence. -/
theorem dense_good_sets_from_scaled_decay_ae
    (A T : ℝ) (r : ℕ→ℝ) (τ : ℕ→ℝ)
    (a : CbSmoothProfile → ℕ → FixedQChoice → ℝ → ℝ)
    (u : CbSmoothProfile) (hu : u∈profileOA A) (s : ℕ→ℕ)
    (hr : ∀ᶠ q in atTop, 0≤r (s q))
    (hn : ∀ N choice t, 0≤a u N choice t)
    (hm : ∀ q choice, AEMeasurable (fun t=>a u (s q) choice t)
      (volume.restrict (Ioc (0:ℝ) T)))
    (hpoint : ∀ i choice, Tendsto (fun q : ℕ=>Real.exp (q*r (s q))*a u (s q) choice (τ i))
      atTop (𝓝 0))
    (htime : ∀ choice, ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) T)),
      Tendsto (fun q : ℕ=>Real.exp (q*r (s q))*a u (s q) choice t) atTop (𝓝 0)) :
    ∀ j, ∀ᶠ q in atTop, u∈dense_affinity_good A T r τ a j (s q) := by
  intro j
  have hf : ∀ᶠ q in atTop, ∀ (i : Fin (j+1)) (choice : FixedQChoice),
      a u (s q) choice (τ i) < Real.exp (-(2*j*r (s q))) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro choice
    have hh := (hpoint (i:ℕ) choice).eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
    filter_upwards [hr,eventually_ge_atTop (2*j),hh] with q hq hj hlt
    have hj' : (2:ℝ)*j≤q := by exact_mod_cast hj
    have hcmp : Real.exp (2*j*r (s q))≤Real.exp (q*r (s q)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj' hq)
    rw [Real.exp_neg,← one_div]
    exact (lt_div_iff₀ (Real.exp_pos _)).2
      ((mul_comm _ _).le.trans_lt ((mul_le_mul_of_nonneg_right hcmp (hn _ _ _)).trans_lt hlt))
  let μ := volume.restrict (Ioc (0:ℝ) T)
  let F (choice : FixedQChoice) (q : ℕ) (t : ℝ) := min 1 (Real.exp (j*r (s q))*a u (s q) choice t)
  have hF0 (choice q t) : 0≤F choice q t :=
    le_min zero_le_one (mul_nonneg (Real.exp_pos _).le (hn _ _ _))
  have hLim (choice : FixedQChoice) : Tendsto (fun q=>∫ t,F choice q t ∂μ) atTop (𝓝 0) := by
    have B : ∀ q, AEStronglyMeasurable (F choice q) μ :=
      fun q=>(aemeasurable_const.min ((hm q choice).const_mul _)).aestronglyMeasurable
    suffices H : Tendsto (fun q=>∫ t,F choice q t ∂μ) atTop (𝓝 (∫ _t : ℝ, (0:ℝ) ∂μ)) by
      simpa only [integral_zero] using H
    refine tendsto_integral_of_dominated_convergence (fun _=>1) B (integrable_const _) ?_ ?_
    · intro q
      exact ae_of_all _ fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (hF0 choice q t)]; exact min_le_left _ _
    · filter_upwards [htime choice] with t ht
      refine squeeze_zero' (Eventually.of_forall (fun q=>hF0 choice q t)) ?_ ht
      filter_upwards [hr,eventually_ge_atTop j] with q hq hj
      have hj' : (j:ℝ)≤q := by exact_mod_cast hj
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj' hq)) (hn _ _ _))
  have hI : ∀ᶠ q in atTop, ∀ choice : FixedQChoice,
      (∫ t, F choice q t ∂μ) < ((1:ℝ)/2)^j := by
    rw [Filter.eventually_all]
    exact fun choice=>(hLim choice).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hf,hI] with q hq hb
  refine ⟨mem_iInter.mpr (fun i=> mem_iInter.mpr (fun choice=>⟨hu,hq i choice⟩)),?_⟩
  exact mem_iInter.mpr (fun choice=>⟨hu,hb choice⟩)

theorem dense_good_sets_from_scaled_decay
    (A T : ℝ) (r : ℕ→ℝ) (τ : ℕ→ℝ)
    (a : CbSmoothProfile → ℕ → FixedQChoice → ℝ → ℝ)
    (u : CbSmoothProfile) (hu : u∈profileOA A) (s : ℕ→ℕ)
    (hr : ∀ᶠ q in atTop, 0≤r (s q))
    (hn : ∀ N choice t, 0≤a u N choice t)
    (hm : ∀ q choice, Measurable (fun t=>a u (s q) choice t))
    (hpoint : ∀ i choice, Tendsto (fun q : ℕ=>Real.exp (q*r (s q))*a u (s q) choice (τ i))
      atTop (𝓝 0))
    (htime : ∀ choice, ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) T)),
      Tendsto (fun q : ℕ=>Real.exp (q*r (s q))*a u (s q) choice t) atTop (𝓝 0)) :
    ∀ j, ∀ᶠ q in atTop, u∈dense_affinity_good A T r τ a j (s q) :=
  dense_good_sets_from_scaled_decay_ae A T r τ a u hu s hr hn
    (fun q c=>(hm q c).aemeasurable) hpoint htime

end RieszChaos
