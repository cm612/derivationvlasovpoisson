module

public import RepulsiveChaos.Infra.Product.P3
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
Visit-time bound for two characteristics (node A02).

For the relative position `X` and relative velocity `V` on `[0, τ]` with `X' = V` and
`‖V'‖ ≤ L ‖X‖`, the time-weighted visit integral over the set where `‖X‖ ≤ ρ` is at most
`r + 9 ρ`. The proof is the maximal-speed argument: a bound on `sup ‖V‖` from the mean value
inequality, then a case split on the speed `W = ‖V u0‖` at a visit time `u0`.
-/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set

/-- Curve form of the visit bound. -/
theorem visit_curve_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X V A : ℝ → E} {τ L ρ r : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hL : 0 ≤ L)
    (hLτ : L * τ ≤ 1 / 8) (hLτ2 : L * τ ^ 2 ≤ 1 / 8) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hX : ∀ u ∈ Icc 0 τ, HasDerivAt X (V u) u)
    (hV : ∀ u ∈ Icc 0 τ, HasDerivAt V (A u) u)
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
  have hVc : ContinuousOn V (Icc 0 τ) := fun u hu => (hV u hu).continuousAt.continuousWithinAt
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
      (fun x hx => (hX x hx).hasDerivWithinAt) (fun x hx => hVM x hx) hu0 hu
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
      (fun x hx => (hV x hx).hasDerivWithinAt) (fun x hx => hAb x hx) hu0 hu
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
    have hh : ∀ x ∈ Icc 0 τ, HasDerivAt (fun s => inner ℝ (X s) (V u0)) (inner ℝ (V x) (V u0)) x := by
      intro x hx
      have := HasDerivAt.inner ℝ (hX x hx) (hasDerivAt_const x (V u0))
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
        fun x hx => (hh x hx).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ (fun s => inner ℝ (X s) (V u0)) (interior (Icc 0 τ)) :=
        fun x hx => (hh x (interior_subset hx)).differentiableAt.differentiableWithinAt
      have hge : ∀ x ∈ interior (Icc 0 τ), W ^ 2 / 2 ≤ deriv (fun s => inner ℝ (X s) (V u0)) x := by
        intro x hx
        rw [(hh x (interior_subset hx)).deriv]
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

/-- A02 (characteristic visit): a uniform constant `Cvis` and a uniform time `τ₀` such that
the time-weighted visit integral of two characteristics is at most `Cvis * r`. -/
theorem visit_bound_exists (T pad C c Cball : ℝ) (hb : 0 < Cball) :
    ∃ Cvis τ₀ : ℝ, 0 < Cvis ∧ 0 < τ₀ ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ t τ r : ℝ, t ∈ Icc 0 T → Icc t (t + τ) ⊆ paddedWindow T pad → 0 < τ → τ ≤ τ₀ →
      0 < r → r ≤ τ → ∀ z z' : Phase,
        (∫ u in Icc 0 τ, (if ‖(φ (t+u) t z).1-(φ (t+u) t z').1‖ ≤ Cball*r then
          min 1 (r+‖(φ (t+u) t z).2-(φ (t+u) t z').2‖) else 0)) ≤ Cvis * r := by
  refine ⟨1 + 9 * Cball, min 1 (1 / (8 * (|C| + 1))), by linarith, lt_min one_pos (by positivity), ?_⟩
  intro f hf φ hflow t τ r ht hcov hτpos hτ0 hr hrτ z z'
  have hτ1 : τ ≤ 1 := hτ0.trans (min_le_left _ _)
  have hτC : τ * (8 * (|C| + 1)) ≤ 1 := by
    have h := hτ0.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h
  have hCpos : 0 < C := hf.C_pos
  have hpad : 0 < pad := hf.pad_pos
  have hLτ : C * τ ≤ 1 / 8 := by
    have h1 : C * τ ≤ |C| * τ := mul_le_mul_of_nonneg_right (le_abs_self C) hτpos.le
    linarith [abs_nonneg C]
  have hLτ2 : C * τ ^ 2 ≤ 1 / 8 := by
    calc C * τ ^ 2 = (C * τ) * τ := by ring
      _ ≤ (1 / 8) * 1 := mul_le_mul hLτ hτ1 hτpos.le (by norm_num)
      _ = 1 / 8 := by norm_num
  have hsW : ∀ u ∈ Icc (0:ℝ) τ, t + u ∈ paddedWindow T pad := fun u hu =>
    hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have htW : t ∈ paddedWindow T pad := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcomp : ∀ w : Phase, ∀ u ∈ Icc (0:ℝ) τ,
      HasDerivAt (fun a => φ (t + a) t w) ((φ (t+u) t w).2, E f (t+u) (φ (t+u) t w).1) u := by
    intro w u hu
    have := (hflow.deriv t htW (t+u) (hsW u hu) w).scomp u ((hasDerivAt_id' u).const_add t)
    simp only [one_smul] at this
    exact this
  have hfst : ∀ w : Phase, ∀ u ∈ Icc (0:ℝ) τ,
      HasDerivAt (fun a => (φ (t + a) t w).1) ((φ (t+u) t w).2) u := by
    intro w u hu
    have := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u (hcomp w u hu)
    exact this
  have hsnd : ∀ w : Phase, ∀ u ∈ Icc (0:ℝ) τ,
      HasDerivAt (fun a => (φ (t + a) t w).2) (E f (t+u) (φ (t+u) t w).1) u := by
    intro w u hu
    have := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u (hcomp w u hu)
    exact this
  have key := visit_curve_bound (X := fun u => (φ (t+u) t z).1 - (φ (t+u) t z').1)
    (V := fun u => (φ (t+u) t z).2 - (φ (t+u) t z').2)
    (A := fun u => E f (t+u) (φ (t+u) t z).1 - E f (t+u) (φ (t+u) t z').1)
    (τ := τ) (L := C) (ρ := Cball * r) (r := r) hτpos hτ1 hCpos.le hLτ hLτ2
    (mul_nonneg hb.le hr.le) hr.le
    (fun u hu => ((hfst z u hu).sub (hfst z' u hu)))
    (fun u hu => ((hsnd z u hu).sub (hsnd z' u hu)))
    (fun u hu => repulsive_field_lipschitz hf (hsW u hu) _ _)
  exact le_trans key (le_of_eq (by ring))

end RepulsiveChaos
