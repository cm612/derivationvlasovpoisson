module

public import VPFPChaos.Tracking.H1.Bounds

/-!
# H1: weak inequality to the mollified pointwise power increment

From the weak formulation (with source `S` and time-dependent killing `Wf`) we obtain,
for a test kernel `φ_δ`, the pointwise-in-`z` bound on `φ_δ ⋆ g` with integrand
`F_δ + φ_δ ⋆ S`, and the chain-rule inequality for its `q`-th power weighted by `w`.

The corrected `trkH1Weak` has the source integral parenthesized separately from the
flux sum, so the mollified and pointwise power inequalities use the paper's intended
weak formulation.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Filter Topology Metric Set Function VPFPChaos.Dynkin
open scoped NNReal ENNReal

namespace VPFPChaos.Tracking.H1

open VPFPChaos.Hierarchy VPFPChaos.Tracking.Interface

/-- Testing the polar weak formulation against `y ↦ φ_δ(z - y)` yields the mollified
inequality with the time-sliced `F_δ` and the mollified source. -/
theorem trkH1_mollConv_le_int {k : ℕ} (σ : ℝ)
    (b : (Fin k → Phase) → Fin k → Pos) (Wf S : ℝ → (Fin k → Phase) → ℝ) {T : ℝ}
    (g : ℝ → (Fin k → Phase) → ℝ) (J : ℝ → Fin k → (Fin k → Phase) → Pos)
    (HI : trkH1Weak k σ T b Wf S J g)
    (δ : ℝ) (hδ : 0 < δ) (z : Fin k → Phase) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    mollConv (mollifier δ hδ) (g t) z
      ≤ mollConv (mollifier δ hδ) (g s) z
        + ∫ u in s..t, (Fdel σ b (Wf u) δ hδ (g u) (J u) z
            + mollConv (mollifier (E := Fin k → Phase) δ hδ) (S u) z) := by
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin k → Phase => mollifier δ hδ (z - y)) :=
    (mollifier_contDiff (E := Fin k → Phase) (⊤ : ℕ∞) δ hδ).comp (contDiff_const.sub contDiff_id)
  have hψs : HasCompactSupport (fun y : Fin k → Phase => mollifier δ hδ (z - y)) :=
    (mollifier_hasCompactSupport (E := Fin k → Phase) δ hδ).comp_homeomorph (Homeomorph.subLeft z)
  have hψ0 : ∀ y : Fin k → Phase, 0 ≤ mollifier δ hδ (z - y) := fun y => mollifier_nonneg δ hδ _
  have h := HI (fun y => mollifier δ hδ (z - y)) hψ hψs hψ0 s t hs hst htT
  unfold mollConv
  simp only [smul_eq_mul]
  refine le_of_le_of_eq h ?_
  congr 1
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u _ => ?_)
  unfold Fdel
  have hD : (∫ y : Fin k → Phase, S u y * mollifier (E := Fin k → Phase) δ hδ (z - y))
      = ∫ y : Fin k → Phase, mollifier (E := Fin k → Phase) δ hδ (z - y) * S u y :=
    integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  rw [hD]
  ring

/-- Pointwise (in the centre `z`) chain-rule inequality for `(φ_δ ⋆ g)^q w` from the weak
formulation with source `S` and time-dependent killing `Wf`. -/
theorem trkH1_pow_pointwise {k : ℕ} (q : ℕ) (hq : 1 ≤ q) (σ : ℝ)
    (b : (Fin k → Phase) → Fin k → Pos) {Lb : ℝ≥0} (hb : LipschitzWith Lb b)
    (Wf S : ℝ → (Fin k → Phase) → ℝ)
    (hWm : Measurable fun p : ℝ × (Fin k → Phase) => Wf p.1 p.2)
    (hSm : Measurable fun p : ℝ × (Fin k → Phase) => S p.1 p.2)
    (hS0 : ∀ u z, 0 ≤ S u z) (δ : ℝ) (hδ : 0 < δ)
    {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) {Cg CS : ℝ}
    {T : ℝ} (hT : 0 ≤ T) (g : ℝ → (Fin k → Phase) → ℝ)
    (hgm : Measurable fun q : ℝ × (Fin k → Phase) => g q.1 q.2)
    (hg0 : ∀ t z, 0 ≤ g t z) (hgb : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, g t z ≤ Cg)
    (hSb : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, S t z ≤ CS)
    (J : ℝ → Fin k → (Fin k → Phase) → Pos)
    (hJm : ∀ i, Measurable fun q : ℝ × (Fin k → Phase) => J q.1 i q.2)
    {CF : ℝ} (hCFb : ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      |Fdel σ b (Wf t) δ hδ (g t) (J t) z
        + mollConv (mollifier (E := Fin k → Phase) δ hδ) (S t) z| ≤ CF)
    (w : ℝ → (Fin k → Phase) → ℝ)
    (hw : ContDiff ℝ 2 fun q : ℝ × (Fin k → Phase) => w q.1 q.2)
    (hw0 : ∀ t z, 0 < w t z) (HI : trkH1Weak k σ T b Wf S J g) (z : Fin k → Phase)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    (mollConv (mollifier δ hδ) (g t) z) ^ q * w t z
        - (mollConv (mollifier δ hδ) (g s) z) ^ q * w s z
      ≤ ∫ u in s..t, ((q : ℝ) * (mollConv (mollifier δ hδ) (g u) z) ^ (q - 1)
            * (Fdel σ b (Wf u) δ hδ (g u) (J u) z
                + mollConv (mollifier (E := Fin k → Phase) δ hδ) (S u) z) * w u z
          + (mollConv (mollifier δ hδ) (g u) z) ^ q * fderiv ℝ (fun r => w r z) u 1) := by
  have hpair : Measurable (fun u : ℝ => (u, z)) := measurable_id.prodMk measurable_const
  have hFjoint := trkH1_measurable_Fdel_param (k := k) σ b hb Wf hWm δ hδ hJm hgm
  have hcompF := hFjoint.comp hpair
  have hcompM := (measurable_mollConv_joint (α := ℝ) δ hδ hSm).comp hpair
  have hFdm := hcompF.add hcompM
  have hπ : Measurable (clampT T) := by
    unfold clampT
    exact Measurable.max (measurable_const (a := (0:ℝ))) (measurable_id.min (measurable_const (a := T)))
  have hpz : Measurable (fun u : ℝ => (clampT T u, z)) := hπ.prodMk measurable_const
  have hcompA := (measurable_mollConv_joint (α := ℝ) δ hδ hgm).comp hpz
  have ha : Measurable (fun u => mollConv (mollifier δ hδ) (g (clampT T u)) z) := hcompA
  have hCF0 : 0 ≤ CF := le_trans (abs_nonneg _) (hCFb 0 (left_mem_Icc.mpr hT) z)
  have hFbd : ∀ u, |(Ioc 0 T).indicator (fun u => Fdel σ b (Wf u) δ hδ (g u) (J u) z
      + mollConv (mollifier (E := Fin k → Phase) δ hδ) (S u) z) u| ≤ CF := by
    intro u
    by_cases hu : u ∈ Ioc 0 T
    · rw [indicator_of_mem hu]; exact hCFb u (Ioc_subset_Icc_self hu) z
    · rw [indicator_of_notMem hu, abs_zero]; exact hCF0
  have hFm : Measurable ((Ioc 0 T).indicator (fun u => Fdel σ b (Wf u) δ hδ (g u) (J u) z
      + mollConv (mollifier (E := Fin k → Phase) δ hδ) (S u) z)) :=
    hFdm.indicator measurableSet_Ioc
  have hab : ∀ t, mollConv (mollifier δ hδ) (g (clampT T t)) z ≤ Cg := fun t =>
    mollConv_le_real δ hδ (hgm.comp (measurable_const.prodMk measurable_id)) (hg0 _)
      (hgb _ (clampT_mem hT t)) z
  have ha0 : ∀ t, 0 ≤ mollConv (mollifier δ hδ) (g (clampT T t)) z := fun t =>
    mollConv_nonneg_real δ hδ (hg0 _) z
  have hϖ : ContDiff ℝ 1 (fun r => w r z) :=
    (hw.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num)
  have hinc : ∀ s' t' : ℝ, s' ≤ t' →
      mollConv (mollifier δ hδ) (g (clampT T t')) z
          - mollConv (mollifier δ hδ) (g (clampT T s')) z
        ≤ ∫ u in s'..t', (Ioc 0 T).indicator (fun u => Fdel σ b (Wf u) δ hδ (g u) (J u) z
            + mollConv (mollifier (E := Fin k → Phase) δ hδ) (S u) z) u := by
    intro s' t' hst'
    have h1 : mollConv (mollifier δ hδ) (g (clampT T t')) z
        ≤ mollConv (mollifier δ hδ) (g (clampT T s')) z
          + ∫ u in clampT T s'..clampT T t', (Fdel σ b (Wf u) δ hδ (g u) (J u) z
              + mollConv (mollifier (E := Fin k → Phase) δ hδ) (S u) z) :=
      trkH1_mollConv_le_int σ b Wf S g J HI δ hδ z (clampT_mem hT s').1
        (clampT_mono hst') (clampT_mem hT t').2
    have h2 : ∫ u in s'..t', (Ioc 0 T).indicator (fun u => Fdel σ b (Wf u) δ hδ (g u) (J u) z
          + mollConv (mollifier (E := Fin k → Phase) δ hδ) (S u) z) u
        = ∫ u in clampT T s'..clampT T t', (Fdel σ b (Wf u) δ hδ (g u) (J u) z
            + mollConv (mollifier (E := Fin k → Phase) δ hδ) (S u) z) :=
      intervalIntegral_indicator_clamp hT hFdm (fun u hu => hCFb u hu z) hst'
    rw [h2]
    linarith
  have hϖ0 : ∀ r, 0 < (fun r => w r z) r := fun r => hw0 r z
  have key := pow_increment_le (q : ℝ) (by exact_mod_cast hq)
    (a := fun u => mollConv (mollifier δ hδ) (g (clampT T u)) z)
    (F := (Ioc 0 T).indicator (fun u => Fdel σ b (Wf u) δ hδ (g u) (J u) z
      + mollConv (mollifier (E := Fin k → Phase) δ hδ) (S u) z))
    (ϖ := fun r => w r z) ha0 ha hab hFm hFbd hinc hϖ hϖ0 s t hst
  simp only [trkH1_rpow_q q, trkH1_rpow_qm1 hq, ← fderiv_apply_one_eq_deriv] at key
  have hat : clampT T t = t := clampT_of_mem hT ⟨hs.trans hst, htT⟩
  have has : clampT T s = s := clampT_of_mem hT ⟨hs, hst.trans htT⟩
  have hint : (∫ u in s..t, ((q : ℝ) * (mollConv (mollifier δ hδ) (g (clampT T u)) z) ^ (q - 1)
            * (Ioc 0 T).indicator (fun u => Fdel σ b (Wf u) δ hδ (g u) (J u) z
              + mollConv (mollifier (E := Fin k → Phase) δ hδ) (S u) z) u * w u z
          + (mollConv (mollifier δ hδ) (g (clampT T u)) z) ^ q * fderiv ℝ (fun r => w r z) u 1))
      = ∫ u in s..t, ((q : ℝ) * (mollConv (mollifier δ hδ) (g u) z) ^ (q - 1)
            * (Fdel σ b (Wf u) δ hδ (g u) (J u) z
              + mollConv (mollifier (E := Fin k → Phase) δ hδ) (S u) z) * w u z
          + (mollConv (mollifier δ hδ) (g u) z) ^ q * fderiv ℝ (fun r => w r z) u 1) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
    rw [uIoc_of_le hst] at hu
    have hu0 : 0 < u := lt_of_le_of_lt hs hu.1
    have huT : u ≤ T := hu.2.trans htT
    have hcl : clampT T u = u := clampT_of_mem hT ⟨hu0.le, huT⟩
    simp only [hcl]
    rw [indicator_of_mem (show u ∈ Ioc 0 T from ⟨hu0, huT⟩)]
  rw [hat, has] at key
  exact le_of_le_of_eq key hint

end VPFPChaos.Tracking.H1
