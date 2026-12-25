module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Relative visit duration estimate

Adapted from the finished repulsive-case estimate
`RepulsiveChaos.Likelihood.VisitProof.visit_curve_bound`, with a new name and
no import of the repulsive library.

For curves `X, V, A` on `[0, τ]` with `X' = V`, `V' = A` and `‖A u‖ ≤ L ‖X u‖`,
the time-weighted visit integral of the pair at distance `≤ ρ` is at most
`r + 9 ρ`.  This is the duration estimate used in TeX 1823–1839.
-/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set

theorem s2_relative_visit_curve_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X V A : ℝ → E} {τ L ρ r : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hL : 0 ≤ L)
    (hLτ : L * τ ≤ 1 / 8) (hLτ2 : L * τ ^ 2 ≤ 1 / 8) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hX : ∀ u ∈ Icc 0 τ, HasDerivWithinAt X (V u) (Icc 0 τ) u)
    (hV : ∀ u ∈ Icc 0 τ, HasDerivWithinAt V (A u) (Icc 0 τ) u)
    (hA : ∀ u ∈ Icc 0 τ, ‖A u‖ ≤ L * ‖X u‖) :
    ∫ u in Icc 0 τ, (if ‖X u‖ ≤ ρ then min 1 (r + ‖V u‖) else 0) ≤ r + 9 * ρ := by
  set g : ℝ → ℝ := fun u => if ‖X u‖ ≤ ρ then min 1 (r + ‖V u‖) else 0 with hg
  have hK0 : 0 ≤ r + 9 * ρ := by linarith
  by_cases hint : IntegrableOn g (Icc 0 τ)
  swap
  · rw [integral_undef hint]; exact hK0
  by_cases hS : ∃ u0 ∈ Icc 0 τ, ‖X u0‖ ≤ ρ
  swap
  · push_neg at hS
    have h0 : ∀ u ∈ Icc 0 τ, g u = 0 := fun u hu => by
      simp only [hg]; rw [if_neg (not_le.2 (hS u hu))]
    rw [setIntegral_congr_fun measurableSet_Icc h0]
    simpa using hK0
  obtain ⟨u0, hu0, hXu0⟩ := hS
  -- the maximal speed on the interval
  have hVc : ContinuousOn V (Icc 0 τ) := fun u hu => (hV u hu).continuousWithinAt
  have hVb : BddAbove ((fun u => ‖V u‖) '' Icc 0 τ) :=
    (isCompact_Icc.image_of_continuousOn hVc.norm).bddAbove
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = sSup ((fun u => ‖V u‖) '' Icc 0 τ) := ⟨_, rfl⟩
  have hne : ((fun u => ‖V u‖) '' Icc 0 τ).Nonempty := ⟨‖V 0‖, 0, ⟨le_refl 0, hτ.le⟩, rfl⟩
  have hVM : ∀ u ∈ Icc 0 τ, ‖V u‖ ≤ M := fun u hu => by
    rw [hMdef]; exact le_csSup hVb ⟨u, hu, rfl⟩
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hVM 0 ⟨le_refl 0, hτ.le⟩)
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = ‖V u0‖ := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hWdef]; exact norm_nonneg _
  have hdu : ∀ u ∈ Icc 0 τ, ∀ v ∈ Icc 0 τ, ‖u - v‖ ≤ τ := by
    intro u hu v hv
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  -- displacement and velocity increments
  have hXmv : ∀ u ∈ Icc 0 τ, ‖X u - X u0‖ ≤ M * τ := by
    intro u hu
    have := (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hX) (fun x hx => hVM x hx) hu0 hu
    calc _ ≤ M * ‖u - u0‖ := this
      _ ≤ M * τ := mul_le_mul_of_nonneg_left (hdu u hu u0 hu0) hM0
  have hXb : ∀ u ∈ Icc 0 τ, ‖X u‖ ≤ ρ + τ * M := by
    intro u hu
    have h1 := norm_sub_norm_le (X u) (X u0)
    have h2 := hXmv u hu
    linarith
  have hAb : ∀ u ∈ Icc 0 τ, ‖A u‖ ≤ L * (ρ + τ * M) := fun u hu =>
    (hA u hu).trans (mul_le_mul_of_nonneg_left (hXb u hu) hL)
  have hVmv : ∀ u ∈ Icc 0 τ, ‖V u - V u0‖ ≤ L * (ρ + τ * M) * τ := by
    intro u hu
    have := (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hV) (fun x hx => hAb x hx) hu0 hu
    calc _ ≤ L * (ρ + τ * M) * ‖u - u0‖ := this
      _ ≤ L * (ρ + τ * M) * τ :=
        mul_le_mul_of_nonneg_left (hdu u hu u0 hu0)
          (mul_nonneg hL (add_nonneg hρ (mul_nonneg hτ.le hM0)))
  have hkey : L * (ρ + τ * M) * τ ≤ ρ / 8 + M / 8 := by
    have e : L * (ρ + τ * M) * τ = (L * τ) * ρ + (L * τ ^ 2) * M := by ring
    rw [e]
    have h1 : (L * τ) * ρ ≤ (1 / 8) * ρ := mul_le_mul_of_nonneg_right hLτ hρ
    have h2 : (L * τ ^ 2) * M ≤ (1 / 8) * M := mul_le_mul_of_nonneg_right hLτ2 hM0
    linarith
  have hMle' : M ≤ W + ρ / 8 + M / 8 := by
    rw [hMdef]
    apply csSup_le hne
    rintro _ ⟨v, hv, rfl⟩
    have h1 := hVmv v hv
    have h2 := norm_sub_norm_le (V v) (V u0)
    rw [← hWdef] at h2
    linarith [hkey]
  have hMle : M ≤ 2 * W + ρ := by linarith [hMle']
  have hVle : ∀ u ∈ Icc 0 τ, ‖V u‖ ≤ 2 * W + ρ := fun u hu => (hVM u hu).trans hMle
  have hVdiff : ∀ u ∈ Icc 0 τ, ‖V u - V u0‖ ≤ W / 4 + ρ / 4 := by
    intro u hu
    have := hVmv u hu
    linarith [hkey, hMle]
  rcases le_or_gt W (4 * ρ) with hWle | hWgt
  · -- small speed at the visit time: the integrand is at most r + 9ρ on an interval of length ≤ 1
    have hpt : ∀ u ∈ Icc 0 τ, g u ≤ r + 9 * ρ := by
      intro u hu
      by_cases hc : ‖X u‖ ≤ ρ
      · simp only [hg, if_pos hc]
        have := min_le_right 1 (r + ‖V u‖)
        linarith [hVle u hu]
      · simp only [hg, if_neg hc]; exact hK0
    have hvol : volume.real (Icc (0:ℝ) τ) = τ := by
      rw [Real.volume_real_Icc, sub_zero, max_eq_left hτ.le]
    calc ∫ u in Icc 0 τ, g u ≤ ∫ _ in Icc 0 τ, (r + 9 * ρ) :=
          setIntegral_mono_on hint integrableOn_const
            measurableSet_Icc hpt
      _ = τ * (r + 9 * ρ) := by rw [setIntegral_const, hvol, smul_eq_mul]
      _ ≤ r + 9 * ρ := mul_le_of_le_one_left hK0 (by linarith)
  · -- large speed: the visit set has diameter at most 4ρ / W
    have hWpos : 0 < W := by linarith
    have hh : ∀ x ∈ Icc 0 τ,
        HasDerivWithinAt (fun s => inner ℝ (X s) (V u0)) (inner ℝ (V x) (V u0)) (Icc 0 τ) x := by
      intro x hx
      have hc : HasDerivWithinAt (fun _ : ℝ => (V u0 : E)) (0 : E) (Icc 0 τ) x :=
        hasDerivWithinAt_const x (Icc 0 τ) (V u0)
      have := HasDerivWithinAt.inner ℝ (hX x hx) hc
      simpa using this
    have hlow : ∀ x ∈ Icc 0 τ, W ^ 2 / 2 ≤ inner ℝ (V x) (V u0) := by
      intro x hx
      have e : inner ℝ (V x) (V u0) = inner ℝ (V x - V u0) (V u0) + W ^ 2 := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, hWdef]; ring
      have h1 : |inner ℝ (V x - V u0) (V u0)| ≤ ‖V x - V u0‖ * W := by
        rw [hWdef]; exact abs_real_inner_le_norm _ _
      have h3 := neg_abs_le (inner ℝ (V x - V u0) (V u0))
      have h2 := hVdiff x hx
      have hp : ‖V x - V u0‖ * W ≤ (W / 4 + ρ / 4) * W := mul_le_mul_of_nonneg_right h2 hW0
      have hρW : ρ * W ≤ W ^ 2 := by nlinarith
      nlinarith
    have hmono : ∀ u ∈ Icc 0 τ, ∀ v ∈ Icc 0 τ, u ≤ v →
        W ^ 2 / 2 * (v - u) ≤ inner ℝ (X v) (V u0) - inner ℝ (X u) (V u0) := by
      intro u hu v hv huv
      have hcont : ContinuousOn (fun s => inner ℝ (X s) (V u0)) (Icc 0 τ) :=
        fun x hx => (hh x hx).continuousWithinAt
      have hdiff : DifferentiableOn ℝ (fun s => inner ℝ (X s) (V u0)) (interior (Icc 0 τ)) := by
        intro x hx
        have hmem : Icc 0 τ ∈ nhds x :=
          Filter.mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
        exact ((hh x (interior_subset hx)).hasDerivAt hmem).differentiableAt.differentiableWithinAt
      have hge : ∀ x ∈ interior (Icc 0 τ), W ^ 2 / 2 ≤ deriv (fun s => inner ℝ (X s) (V u0)) x := by
        intro x hx
        have hmem : Icc 0 τ ∈ nhds x :=
          Filter.mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
        rw [((hh x (interior_subset hx)).hasDerivAt hmem).deriv]
        exact hlow x (interior_subset hx)
      have := (convex_Icc 0 τ).mul_sub_le_image_sub_of_le_deriv hcont hdiff hge u hu v hv huv
      simpa using this
    have hdiam : ∀ u ∈ Icc 0 τ, ∀ v ∈ Icc 0 τ, ‖X u‖ ≤ ρ → ‖X v‖ ≤ ρ → u ≤ v →
        (v - u) * W ≤ 4 * ρ := by
      intro u hu v hv hXu hXv huv
      have hm := hmono u hu v hv huv
      have hbv : |inner ℝ (X v) (V u0)| ≤ ρ * W := by
        rw [hWdef]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hXv (norm_nonneg _))
      have hbu : |inner ℝ (X u) (V u0)| ≤ ρ * W := by
        rw [hWdef]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hXu (norm_nonneg _))
      have hv1 := (abs_le.1 hbv).2
      have hu1 := (abs_le.1 hbu).1
      have hk : W * ((v - u) * W) ≤ W * (4 * ρ) := by nlinarith
      exact le_of_mul_le_mul_left hk hWpos
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 4 * ρ / W := ⟨_, rfl⟩
    have hd0 : 0 ≤ d := by rw [hd]; exact div_nonneg (by linarith) hWpos.le
    have hdle1 : d ≤ 1 := by rw [hd]; exact (div_le_one hWpos).2 (by linarith)
    obtain ⟨Sset, hSdef⟩ : ∃ S : Set ℝ, S = {u | u ∈ Icc 0 τ ∧ ‖X u‖ ≤ ρ} := ⟨_, rfl⟩
    have hmemS : ∀ u, u ∈ Sset ↔ (u ∈ Icc 0 τ ∧ ‖X u‖ ≤ ρ) := by
      intro u; rw [hSdef]; rfl
    have hSne : Sset.Nonempty := ⟨u0, (hmemS u0).2 ⟨hu0, hXu0⟩⟩
    have hbdd : BddBelow Sset := ⟨0, fun u hu => ((hmemS u).1 hu).1.1⟩
    obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = sInf Sset := ⟨_, rfl⟩
    have ha_le : ∀ u ∈ Sset, a ≤ u := fun u hu => by rw [hadef]; exact csInf_le hbdd hu
    have hu_le : ∀ u ∈ Sset, u ≤ a + d := by
      intro u hu
      have hu' := (hmemS u).1 hu
      have : u - d ≤ a := by
        rw [hadef]
        refine le_csInf hSne (fun v hv => ?_)
        have hv' := (hmemS v).1 hv
        by_cases hvu : v ≤ u
        · have hk := hdiam v hv'.1 u hu'.1 hv'.2 hu'.2 hvu
          have : u - v ≤ d := by rw [hd]; exact (le_div_iff₀ hWpos).2 hk
          linarith
        · push_neg at hvu
          linarith
      linarith
    have hK0' : (0:ℝ) ≤ r + 2 * W + ρ := by linarith
    have hpt : ∀ u ∈ Icc 0 τ, g u ≤ (Icc a (a + d)).indicator (fun _ => r + 2 * W + ρ) u := by
      intro u hu
      by_cases hc : ‖X u‖ ≤ ρ
      · have hmem : u ∈ Sset := (hmemS u).2 ⟨hu, hc⟩
        have hin : u ∈ Icc a (a + d) := ⟨ha_le u hmem, hu_le u hmem⟩
        rw [indicator_of_mem hin]
        simp only [hg, if_pos hc]
        have := min_le_right 1 (r + ‖V u‖)
        linarith [hVle u hu]
      · simp only [hg, if_neg hc]
        exact Set.indicator_nonneg (fun _ _ => hK0') u
    have hindInt : Integrable ((Icc a (a + d)).indicator (fun _ : ℝ => r + 2 * W + ρ)) :=
      (integrable_indicator_iff measurableSet_Icc).2
        integrableOn_const
    have hstep1 : ∫ u in Icc 0 τ, g u ≤
        ∫ u in Icc 0 τ, (Icc a (a + d)).indicator (fun _ => r + 2 * W + ρ) u :=
      setIntegral_mono_on hint hindInt.integrableOn measurableSet_Icc hpt
    have hstep2 : ∫ u in Icc 0 τ, (Icc a (a + d)).indicator (fun _ => r + 2 * W + ρ) u ≤
        ∫ u, (Icc a (a + d)).indicator (fun _ => r + 2 * W + ρ) u :=
      setIntegral_le_integral hindInt (ae_of_all _ fun u => Set.indicator_nonneg (fun _ _ => hK0') u)
    have hval : ∫ u, (Icc a (a + d)).indicator (fun _ => r + 2 * W + ρ) u =
        d * (r + 2 * W + ρ) := by
      rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, Real.volume_real_Icc]
      rw [show a + d - a = d by ring, max_eq_left hd0]
    have e2 : d * (2 * W) = 8 * ρ := by
      rw [hd, div_mul_eq_mul_div, div_eq_iff hWpos.ne']; ring
    have e : d * (r + 2 * W + ρ) = d * r + d * (2 * W) + d * ρ := by ring
    have h1 : d * r ≤ r := mul_le_of_le_one_left hr hdle1
    have h2 : d * ρ ≤ ρ := mul_le_of_le_one_left hρ hdle1
    linarith [hstep1, hstep2, hval, e, e2, h1, h2]

end RieszChaos
