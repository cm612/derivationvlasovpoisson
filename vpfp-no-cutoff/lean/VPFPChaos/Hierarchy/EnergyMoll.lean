module

public import VPFPChaos.Hierarchy.EnergyMollAux
public import VPFPChaos.Hierarchy.PowIncrement

@[expose] public section

open CoulombCutoff MeasureTheory Filter Topology Metric Set Function VPFPChaos.Dynkin
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

/-!
# Energy inequality for the mollified density

The weighted energy inequality `energy_moll` for the mollified density, assembled from
`Fdel_eq`, the bounds of `EnergyMollAux`, the one-time bound `perU_bound` and the
pointwise increment `pow_pointwise`.
-/

namespace VPFPChaos.Hierarchy

section HIcons

variable {k : ℕ}

/-- The hypothesis `HI`: the weak inequality tested against smooth compactly supported `ψ ≥ 0`. -/
abbrev HIHyp (σ : ℝ) (b : (Fin k → Phase) → Fin k → Pos) (Wf : (Fin k → Phase) → ℝ) (T : ℝ)
    (g : ℝ → (Fin k → Phase) → ℝ) (J : ℝ → Fin k → (Fin k → Phase) → Pos) : Prop :=
  ∀ ψ : (Fin k → Phase) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∫ z, ψ z * g t z ≤ (∫ z, ψ z * g s z)
        + ∫ u in s..t, ((∫ z, (genK σ ψ z (b z) - Wf z * ψ z) * g u z)
          + ∑ i : Fin k, ∫ z, inner ℝ (J u i z)
              (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2))

/-- The pointwise consequence of `HI` with the test function `y ↦ φ_δ(z - y)`. -/
theorem mollConv_le_Fdel_int (σ : ℝ) (b : (Fin k → Phase) → Fin k → Pos)
    (Wf : (Fin k → Phase) → ℝ) {T : ℝ} (g : ℝ → (Fin k → Phase) → ℝ)
    (J : ℝ → Fin k → (Fin k → Phase) → Pos) (HI : HIHyp σ b Wf T g J)
    (δ : ℝ) (hδ : 0 < δ) (z : Fin k → Phase) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    mollConv (mollifier δ hδ) (g t) z
      ≤ mollConv (mollifier δ hδ) (g s) z
        + ∫ u in s..t, Fdel σ b Wf δ hδ (g u) (J u) z := by
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin k → Phase => mollifier δ hδ (z - y)) :=
    (mollifier_contDiff (E := Fin k → Phase) (⊤ : ℕ∞) δ hδ).comp (contDiff_const.sub contDiff_id)
  have hψs : HasCompactSupport (fun y : Fin k → Phase => mollifier δ hδ (z - y)) :=
    (mollifier_hasCompactSupport (E := Fin k → Phase) δ hδ).comp_homeomorph (Homeomorph.subLeft z)
  have hψ0 : ∀ y : Fin k → Phase, 0 ≤ mollifier δ hδ (z - y) := fun y => mollifier_nonneg δ hδ _
  have h := HI (fun y => mollifier δ hδ (z - y)) hψ hψs hψ0 s t hs hst htT
  unfold mollConv
  simp only [smul_eq_mul]
  unfold Fdel
  exact h

end HIcons

section pointwisePow

variable {k : ℕ}

/-- The pointwise (in the centre `z`) power-weighted increment inequality for `G_t(z)^256 w_t(z)`. -/
theorem pow_pointwise {Lb : ℝ≥0} (σ : ℝ) (b : (Fin k → Phase) → Fin k → Pos)
    (hb : LipschitzWith Lb b) (Wf : (Fin k → Phase) → ℝ) (hWm : Measurable Wf)
    (δ : ℝ) (hδ : 0 < δ) {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) {Cg : ℝ}
    {T : ℝ} (hT : 0 ≤ T) (g : ℝ → (Fin k → Phase) → ℝ)
    (hgm : Measurable fun q : ℝ × (Fin k → Phase) => g q.1 q.2)
    (hg0 : ∀ t z, 0 ≤ g t z) (hgb : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, g t z ≤ Cg)
    (J : ℝ → Fin k → (Fin k → Phase) → Pos)
    (hJm : ∀ i, Measurable fun q : ℝ × (Fin k → Phase) => J q.1 i q.2)
    {CF : ℝ} (hCFb : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, |Fdel σ b Wf δ hδ (g t) (J t) z| ≤ CF)
    (w : ℝ → (Fin k → Phase) → ℝ) (hw : ContDiff ℝ 2 fun q : ℝ × (Fin k → Phase) => w q.1 q.2)
    (hw0 : ∀ t z, 0 < w t z) (HI : HIHyp σ b Wf T g J) (z : Fin k → Phase)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    (mollConv (mollifier δ hδ) (g t) z) ^ (256 : ℝ) * w t z
        - (mollConv (mollifier δ hδ) (g s) z) ^ (256 : ℝ) * w s z
      ≤ ∫ u in s..t, ((256 : ℝ) * (mollConv (mollifier δ hδ) (g u) z) ^ ((256 : ℝ) - 1)
            * Fdel σ b Wf δ hδ (g u) (J u) z * w u z
          + (mollConv (mollifier δ hδ) (g u) z) ^ (256 : ℝ) * fderiv ℝ (fun r => w r z) u 1) := by
  have hpair : Measurable (fun u : ℝ => (u, z)) := measurable_id.prodMk measurable_const
  have hFjoint := measurable_Fdel_param σ b hb Wf hWm δ hδ hJm hgm
  have hcomp := hFjoint.comp hpair
  have hFdm : Measurable (fun u => Fdel σ b Wf δ hδ (g u) (J u) z) := hcomp
  have hπ : Measurable (clampT T) := by
    unfold clampT
    exact Measurable.max (measurable_const (a := (0:ℝ))) (measurable_id.min (measurable_const (a := T)))
  have hpz : Measurable (fun u : ℝ => (clampT T u, z)) := hπ.prodMk measurable_const
  have hcompA := (measurable_mollConv_joint δ hδ hgm).comp hpz
  have ha : Measurable (fun u => mollConv (mollifier δ hδ) (g (clampT T u)) z) := hcompA
  have hCF0 : 0 ≤ CF := le_trans (abs_nonneg _) (hCFb 0 (left_mem_Icc.mpr hT) z)
  have hFbd : ∀ u, |(Ioc 0 T).indicator (fun u => Fdel σ b Wf δ hδ (g u) (J u) z) u| ≤ CF := by
    intro u
    by_cases hu : u ∈ Ioc 0 T
    · rw [indicator_of_mem hu]; exact hCFb u (Ioc_subset_Icc_self hu) z
    · rw [indicator_of_notMem hu, abs_zero]; exact hCF0
  have hFm : Measurable ((Ioc 0 T).indicator (fun u => Fdel σ b Wf δ hδ (g u) (J u) z)) :=
    hFdm.indicator measurableSet_Ioc
  have hab : ∀ t, mollConv (mollifier δ hδ) (g (clampT T t)) z ≤ Cg := fun t =>
    mollConv_le_real δ hδ (hgm.comp (measurable_const.prodMk measurable_id)) (hg0 _)
      (hgb _ (clampT_mem hT t)) z
  have ha0 : ∀ t, 0 ≤ mollConv (mollifier δ hδ) (g (clampT T t)) z := fun t =>
    mollConv_nonneg_real δ hδ (hg0 _) z
  have hϖ : ContDiff ℝ 1 (fun r => w r z) :=
    (hw.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num)
  have hinc : ∀ s' t' : ℝ, s' ≤ t' →
      mollConv (mollifier δ hδ) (g (clampT T t')) z - mollConv (mollifier δ hδ) (g (clampT T s')) z
        ≤ ∫ u in s'..t', (Ioc 0 T).indicator (fun u => Fdel σ b Wf δ hδ (g u) (J u) z) u := by
    intro s' t' hst'
    have h1 : mollConv (mollifier δ hδ) (g (clampT T t')) z
        ≤ mollConv (mollifier δ hδ) (g (clampT T s')) z
          + ∫ u in clampT T s'..clampT T t', Fdel σ b Wf δ hδ (g u) (J u) z :=
      mollConv_le_Fdel_int σ b Wf g J HI δ hδ z (clampT_mem hT s').1
        (clampT_mono hst') (clampT_mem hT t').2
    have h2 : ∫ u in s'..t', (Ioc 0 T).indicator (fun u => Fdel σ b Wf δ hδ (g u) (J u) z) u
        = ∫ u in clampT T s'..clampT T t', Fdel σ b Wf δ hδ (g u) (J u) z :=
      intervalIntegral_indicator_clamp hT hFdm (fun u hu => hCFb u hu z) hst'
    rw [h2]
    linarith
  have hϖ0 : ∀ r, 0 < (fun r => w r z) r := fun r => hw0 r z
  have key := pow_increment_le (a := fun u => mollConv (mollifier δ hδ) (g (clampT T u)) z)
    (F := (Ioc 0 T).indicator (fun u => Fdel σ b Wf δ hδ (g u) (J u) z))
    (ϖ := fun r => w r z) 256 (by norm_num) ha0 ha hab hFm hFbd hinc hϖ hϖ0 s t hst
  simp only [← fderiv_apply_one_eq_deriv] at key
  have hat : clampT T t = t := clampT_of_mem hT ⟨hs.trans hst, htT⟩
  have has : clampT T s = s := clampT_of_mem hT ⟨hs, hst.trans htT⟩
  have hint : (∫ u in s..t, ((256 : ℝ) * (mollConv (mollifier δ hδ) (g (clampT T u)) z) ^ ((256 : ℝ) - 1)
            * (Ioc 0 T).indicator (fun u => Fdel σ b Wf δ hδ (g u) (J u) z) u * w u z
          + (mollConv (mollifier δ hδ) (g (clampT T u)) z) ^ (256 : ℝ) * fderiv ℝ (fun r => w r z) u 1))
      = ∫ u in s..t, ((256 : ℝ) * (mollConv (mollifier δ hδ) (g u) z) ^ ((256 : ℝ) - 1)
            * Fdel σ b Wf δ hδ (g u) (J u) z * w u z
          + (mollConv (mollifier δ hδ) (g u) z) ^ (256 : ℝ) * fderiv ℝ (fun r => w r z) u 1) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
    rw [uIoc_of_le hst] at hu
    have hu0 : 0 < u := lt_of_le_of_lt hs hu.1
    have huT : u ≤ T := hu.2.trans htT
    have hcl : clampT T u = u := clampT_of_mem hT ⟨hu0.le, huT⟩
    simp only [hcl]
    rw [indicator_of_mem (show u ∈ Ioc 0 T from ⟨hu0, huT⟩)]
  rw [hat, has] at key
  exact le_of_le_of_eq key hint

end pointwisePow

section tools

/-- Auxiliary result `rpow_256_nat` for the energy inequality. -/
theorem rpow_256_nat (x : ℝ) : x ^ (256 : ℝ) = x ^ (256 : ℕ) := by
  rw [← Real.rpow_natCast]; norm_num

/-- Auxiliary result `rpow_255_nat` for the energy inequality. -/
theorem rpow_255_nat (x : ℝ) : x ^ ((256 : ℝ) - 1) = x ^ (255 : ℕ) := by
  rw [← Real.rpow_natCast]; norm_num

/-- Interval integrability in the time variable of a parametric integral over a compact `K`. -/
theorem intervalIntegrable_param_integral {k : ℕ} {F : ℝ → (Fin k → Phase) → ℝ}
    (hF : Measurable fun q : ℝ × (Fin k → Phase) => F q.1 q.2) {s t : ℝ} (hst : s ≤ t)
    {K : Set (Fin k → Phase)} (hK : IsCompact K) {M : ℝ}
    (hbd : ∀ u ∈ Icc s t, ∀ z, |F u z| ≤ M) (hsupp : ∀ u ∈ Icc s t, ∀ z, z ∉ K → F u z = 0) :
    IntervalIntegrable (fun u => ∫ z, F u z) volume s t := by
  have hmeas : Measurable (fun u => ∫ z, F u z) :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hbound : ∀ u ∈ Icc s t, ‖∫ z, F u z‖ ≤ |M| * (volume K).toReal := by
    intro u hu
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hsupp u hu z hz)]
    have hM : ∀ z ∈ K, ‖F u z‖ ≤ |M| := fun z _ => by
      rw [Real.norm_eq_abs]; exact (hbd u hu z).trans (le_abs_self M)
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := K) hK.measure_lt_top hM
    exact this
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  refine Measure.integrableOn_of_bounded (M := |M| * (volume K).toReal) ?_ hmeas.aestronglyMeasurable ?_
  · exact measure_Icc_lt_top.ne
  · exact (ae_restrict_mem measurableSet_Icc).mono fun u hu => hbound u hu

end tools

section commTools

/-- Uniform bound of the commutator kernel `Dφ(z-y)(T y - T z)`. -/
theorem norm_commKernel_le {k : ℕ} (δ : ℝ) (hδ : 0 < δ) {T : (Fin k → Phase) → (Fin k → Phase)}
    {L : ℝ} (hL : 0 ≤ L) (hTL : ∀ y z, ‖T y - T z‖ ≤ L * ‖y - z‖) {Mφ : ℝ}
    (hMφ : ∀ w, ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) w‖ ≤ Mφ) (z y : Fin k → Phase) :
    ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y) (T y - T z)‖ ≤ Mφ * L * δ := by
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
  have hnn : 0 ≤ Mφ * L * δ := by positivity
  by_cases hfar : δ < ‖z - y‖
  · rw [fderiv_mollifier_eq_zero δ hδ hfar]; simpa using hnn
  · push Not at hfar
    have h1 := (fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y)).le_opNorm (T y - T z)
    have h2 : ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y)‖ ≤ Mφ := hMφ _
    have h3 : ‖T y - T z‖ ≤ L * δ := by
      refine (hTL y z).trans ?_
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left hfar hL
    calc ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y) (T y - T z)‖
        ≤ ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y)‖ * ‖T y - T z‖ := h1
      _ ≤ Mφ * (L * δ) := mul_le_mul h2 h3 (norm_nonneg _) hMφ0
      _ = Mφ * L * δ := by ring

/-- The commutator `∫ f(y) Dφ(z-y)(T y - T z) dy` is continuous in `z` with compact support when `f`
is bounded, measurable and supported in a compact `𝒦`. -/
theorem commK_continuous_cs {k : ℕ} (δ : ℝ) (hδ : 0 < δ) {T : (Fin k → Phase) → (Fin k → Phase)}
    (hTc : Continuous T) {L : ℝ} (hL : 0 ≤ L) (hTL : ∀ y z, ‖T y - T z‖ ≤ L * ‖y - z‖)
    {f : (Fin k → Phase) → ℝ} {Cg : ℝ} {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦)
    (hfm : Measurable f) (hfb : ∀ y, |f y| ≤ Cg) (hfs : ∀ y, y ∉ 𝒦 → f y = 0) :
    Continuous (fun z => commK δ hδ T f z) ∧ HasCompactSupport (fun z => commK δ hδ T f z) := by
  obtain ⟨Mφ, hMφ⟩ : ∃ Mφ : ℝ, ∀ w, ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) w‖ ≤ Mφ := by
    obtain ⟨C, hC⟩ := ((mollifier_contDiff (E := Fin k → Phase) 1 δ hδ).continuous_fderiv (by norm_num)).bounded_above_of_compact_support ((mollifier_hasCompactSupport (E := Fin k → Phase) δ hδ).fderiv ℝ)
    exact ⟨C, fun w => hC w⟩
  have hK := norm_commKernel_le δ hδ hL hTL hMφ
  have hcont : Continuous (fun z => commK δ hδ T f z) := by
    unfold commK
    refine continuous_of_dominated (bound := fun y => 𝒦.indicator (fun _ => Cg * (Mφ * L * δ)) y)
      (fun z => ((hfm.mul (commK_kernel_continuous hTc δ hδ z).measurable)).aestronglyMeasurable)
      (fun z => ?_) ?_ ?_
    · refine Filter.Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ 𝒦
      · rw [Set.indicator_of_mem hy, norm_mul]
        have hc : Cg * (Mφ * L * δ) = Cg * (Mφ * L * δ) := rfl
        calc ‖f y‖ * ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y) (T y - T z)‖
            ≤ Cg * (Mφ * L * δ) := by
              rw [Real.norm_eq_abs]
              exact mul_le_mul (hfb y) (hK z y) (norm_nonneg _) (le_trans (abs_nonneg _) (hfb y))
          _ = _ := hc
      · rw [hfs y hy, Set.indicator_of_notMem hy]; simp
    · exact (integrableOn_const h𝒦.measure_lt_top.ne).integrable_indicator h𝒦.measurableSet
    · refine Filter.Eventually.of_forall fun y => ?_
      have hD : Continuous (fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ)) :=
        (mollifier_contDiff (E := Fin k → Phase) 1 δ hδ).continuous_fderiv (by norm_num)
      exact continuous_const.mul ((hD.comp (continuous_id.sub continuous_const)).clm_apply (continuous_const.sub hTc))
  refine ⟨hcont, HasCompactSupport.intro (h𝒦.cthickening (r := δ)) fun z hz => ?_⟩
  unfold commK
  have hzero : ∀ y, f y * fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y) (T y - T z) = 0 := by
    intro y
    by_cases hy : y ∈ 𝒦
    · have hfar : δ < ‖z - y‖ := by
        by_contra hcon
        push Not at hcon
        apply hz
        rw [← dist_eq_norm] at hcon
        exact mem_cthickening_of_dist_le z y δ 𝒦 hy hcon
      rw [fderiv_mollifier_eq_zero δ hδ hfar]; simp
    · rw [hfs y hy]; simp
  simp only [hzero, integral_zero]

end commTools

section lpTools

/-- Auxiliary result `le_one_add_pow256` for the energy inequality. -/
theorem le_one_add_pow256 (x : ℝ) (hx : 0 ≤ x) : x ≤ 1 + x ^ (256 : ℕ) := by
  by_cases h1 : x ≤ 1
  · have : (0:ℝ) ≤ x ^ (256:ℕ) := by positivity
    linarith
  · push Not at h1
    have : x ≤ x ^ (256:ℕ) := le_self_pow₀ h1.le (by norm_num)
    have : (0:ℝ) ≤ x ^ (256:ℕ) := by positivity
    linarith

/-- An `L^256` bound (as lintegral) gives integrability of `‖f‖^256` and the real bound. -/
theorem integrable_pow256_of_lint {k : ℕ} {f : (Fin k → Phase) → Pos}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ y, (‖f y‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal C) :
    Integrable (fun y => ‖f y‖ ^ (256 : ℕ)) volume ∧ ∫ y, ‖f y‖ ^ (256 : ℕ) ≤ C := by
  have hm : Measurable fun y => ‖f y‖ ^ (256 : ℕ) := hf.norm.pow_const 256
  have hnn : ∀ y, 0 ≤ ‖f y‖ ^ (256 : ℕ) := fun y => by positivity
  have hl : ∀ y, ENNReal.ofReal (‖f y‖ ^ (256 : ℕ)) = (‖f y‖₊ : ℝ≥0∞) ^ (256 : ℝ) := by
    intro y
    rw [ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast]
    congr 1
    rw [ofReal_norm]; rfl
  have heq : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ (256 : ℕ)) = ∫⁻ y, (‖f y‖₊ : ℝ≥0∞) ^ (256 : ℝ) :=
    lintegral_congr fun y => hl y
  have hlt : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ (256 : ℕ)) < ⊤ :=
    lt_of_le_of_lt (heq ▸ h) ENNReal.ofReal_lt_top
  have hint : Integrable (fun y => ‖f y‖ ^ (256 : ℕ)) volume :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).2 hlt⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC (heq ▸ h)

/-- Uniform bound on a mollified `L^256` function (no translation invariance needed). -/
theorem exists_norm_mollConv_le {k : ℕ} (δ : ℝ) (hδ : 0 < δ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, ∀ (f : (Fin k → Phase) → Pos), Measurable f →
      (∫⁻ y, (‖f y‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal C) →
      ∀ z, ‖mollConv (mollifier (E := Fin k → Phase) δ hδ) f z‖ ≤ K := by
  obtain ⟨Mφ, hMφ⟩ : ∃ Mφ : ℝ, ∀ x, mollifier (E := Fin k → Phase) δ hδ x ≤ Mφ := by
    obtain ⟨C0, hC0⟩ := (((mollifier_contDiff (E := Fin k → Phase) 0 δ hδ).continuous).bounded_above_of_compact_support
      (mollifier_hasCompactSupport (E := Fin k → Phase) δ hδ))
    exact ⟨C0, fun x => (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hC0 x : ‖mollifier (E := Fin k → Phase) δ hδ x‖ ≤ C0))⟩
  have hφ0 := mollifier_nonneg (E := Fin k → Phase) δ hδ
  have hφc : Continuous (mollifier (E := Fin k → Phase) δ hδ) :=
    (mollifier_contDiff (E := Fin k → Phase) 0 δ hδ).continuous
  have hMφ0 : 0 ≤ Mφ := (hφ0 0).trans (hMφ 0)
  set Cb := (volume (Metric.closedBall (0 : Fin k → Phase) δ)).toReal with hCb
  refine ⟨Mφ * Cb + Mφ * C, fun f hf h z => ?_⟩
  obtain ⟨hint, hJC⟩ := integrable_pow256_of_lint hf hC h
  have hψcs : HasCompactSupport (fun y => mollifier (E := Fin k → Phase) δ hδ (z - y)) :=
    (mollifier_hasCompactSupport (E := Fin k → Phase) δ hδ).comp_homeomorph (Homeomorph.subLeft z)
  have hψi : Integrable (fun y => mollifier (E := Fin k → Phase) δ hδ (z - y)) :=
    (hφc.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport hψcs
  have hψle : ∫ y, mollifier (E := Fin k → Phase) δ hδ (z - y) ≤ Mφ * Cb := by
    have hind : ∀ y, mollifier (E := Fin k → Phase) δ hδ (z - y)
        ≤ Mφ * (Metric.closedBall z δ).indicator (fun _ => (1 : ℝ)) y := by
      intro y
      by_cases hy : y ∈ Metric.closedBall z δ
      · rw [Set.indicator_of_mem hy, mul_one]; exact hMφ _
      · rw [Set.indicator_of_notMem hy, mul_zero]
        have hfar : δ ≤ ‖z - y‖ := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hy
          rw [norm_sub_rev]; push Not at hy; exact hy.le
        rw [mollifier_eq_zero δ hδ hfar]
    have hib : Integrable (fun y => Mφ * (Metric.closedBall z δ).indicator (fun _ => (1 : ℝ)) y) :=
      ((integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := z) (r := δ)).ne).integrable_indicator
        Metric.isClosed_closedBall.measurableSet).const_mul Mφ
    calc ∫ y, mollifier (E := Fin k → Phase) δ hδ (z - y)
        ≤ ∫ y, Mφ * (Metric.closedBall z δ).indicator (fun _ => (1 : ℝ)) y := integral_mono hψi hib hind
      _ = Mφ * Cb := by
        rw [integral_const_mul, integral_indicator_const _ Metric.isClosed_closedBall.measurableSet,
          smul_eq_mul, mul_one, measureReal_def, Measure.addHaar_closedBall_center]
  have hprod : Integrable (fun y => mollifier (E := Fin k → Phase) δ hδ (z - y) * ‖f y‖ ^ (256 : ℕ)) volume := by
    refine Integrable.bdd_mul (c := Mφ) hint (hφc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 _)]; exact hMφ _
  have hsplit : (fun y => mollifier (E := Fin k → Phase) δ hδ (z - y) * (1 + ‖f y‖ ^ (256 : ℕ)))
      = fun y => mollifier (E := Fin k → Phase) δ hδ (z - y) + mollifier (E := Fin k → Phase) δ hδ (z - y) * ‖f y‖ ^ (256 : ℕ) := by
    funext y; ring
  have hRHS : Integrable (fun y => mollifier (E := Fin k → Phase) δ hδ (z - y) * (1 + ‖f y‖ ^ (256 : ℕ))) := by
    rw [hsplit]; exact hψi.add hprod
  have hbd : ∀ y, mollifier (E := Fin k → Phase) δ hδ (z - y) * ‖f y‖
      ≤ mollifier (E := Fin k → Phase) δ hδ (z - y) * (1 + ‖f y‖ ^ (256 : ℕ)) :=
    fun y => mul_le_mul_of_nonneg_left (le_one_add_pow256 _ (norm_nonneg _)) (hφ0 _)
  have hLint : Integrable (fun y => mollifier (E := Fin k → Phase) δ hδ (z - y) * ‖f y‖) volume := by
    refine hRHS.mono' ?_ (ae_of_all _ fun y => ?_)
    · exact ((hφc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf.norm.aestronglyMeasurable)
    · rw [Real.norm_of_nonneg (mul_nonneg (hφ0 _) (norm_nonneg _))]; exact hbd y
  have hpow : ∫ y, mollifier (E := Fin k → Phase) δ hδ (z - y) * ‖f y‖ ^ (256 : ℕ) ≤ Mφ * C := by
    have h1 : ∫ y, mollifier (E := Fin k → Phase) δ hδ (z - y) * ‖f y‖ ^ (256 : ℕ)
        ≤ ∫ y, Mφ * ‖f y‖ ^ (256 : ℕ) := by
      refine integral_mono hprod (hint.const_mul Mφ) fun y => ?_
      exact mul_le_mul_of_nonneg_right (hMφ _) (by positivity)
    rw [integral_const_mul] at h1
    have := mul_le_mul_of_nonneg_left hJC hMφ0
    linarith
  calc ‖mollConv (mollifier (E := Fin k → Phase) δ hδ) f z‖
      ≤ ∫ y, mollifier (E := Fin k → Phase) δ hδ (z - y) * ‖f y‖ := norm_mollConv_le hφ0 f z
    _ ≤ ∫ y, mollifier (E := Fin k → Phase) δ hδ (z - y) * (1 + ‖f y‖ ^ (256 : ℕ)) :=
        integral_mono hLint hRHS hbd
    _ = (∫ y, mollifier (E := Fin k → Phase) δ hδ (z - y)) + ∫ y, mollifier (E := Fin k → Phase) δ hδ (z - y) * ‖f y‖ ^ (256 : ℕ) := by
        rw [hsplit, integral_add hψi hprod]
    _ ≤ Mφ * Cb + Mφ * C := add_le_add hψle hpow

end lpTools

section sliceCont

variable {k : ℕ}

/-- Continuity of the slice gradient and Laplacian terms in `z` for a `C²` function. -/
theorem continuous_sliceTerm (W : (Fin k → Phase) → ℝ) (hW : ContDiff ℝ 2 W)
    (b : (Fin k → Phase) → Fin k → Pos) (hb : Continuous b) (σ : ℝ) (i : Fin k) :
    Continuous (fun z : Fin k → Phase =>
      inner ℝ (z i).2 (gradient (fun x => W (update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => W (update z i ((z i).1, v))) (z i).2)
        + σ * Laplacian.laplacian (fun v => W (update z i ((z i).1, v))) (z i).2) := by
  have hdiff : ∀ z, DifferentiableAt ℝ W z := fun z => hW.differentiable (by norm_num) z
  have hX : Continuous (fun z : Fin k → Phase => fderiv ℝ W z (linX i (z i).2)) :=
    (hW.continuous_fderiv (by norm_num)).clm_apply
      ((linX i).continuous.comp (continuous_snd.comp (continuous_apply i)))
  have hV : Continuous (fun z : Fin k → Phase => fderiv ℝ W z (linV i (b z i))) :=
    (hW.continuous_fderiv (by norm_num)).clm_apply ((linV i).continuous.comp ((continuous_apply i).comp hb))
  have hL : Continuous (fun z : Fin k → Phase => ∑ j : Fin 3,
      fderiv ℝ (fderiv ℝ W) z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
        (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) :=
    continuous_finsetSum _ fun j _ => continuous_fderiv_fderiv_apply hW _ _
  have ex : ∀ z : Fin k → Phase, inner ℝ (z i).2 (gradient (fun x => W (update z i (x, (z i).2))) (z i).1)
      = fderiv ℝ W z (linX i (z i).2) := fun z => inner_gradient_slice_x W z i (z i).2 (hdiff z)
  have ev : ∀ z : Fin k → Phase, inner ℝ (b z i) (gradient (fun v => W (update z i ((z i).1, v))) (z i).2)
      = fderiv ℝ W z (linV i (b z i)) := fun z => inner_gradient_slice_v W z i (b z i) (hdiff z)
  have el : ∀ z : Fin k → Phase, Laplacian.laplacian (fun v => W (update z i ((z i).1, v))) (z i).2
      = ∑ j : Fin 3, fderiv ℝ (fderiv ℝ W) z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
        (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) := fun z => by
    rw [laplacian_slice_eq W hW z i]
    exact Finset.sum_congr rfl fun j _ => by rw [fderiv_apply_const W hW z _ _]
  simp only [ex, ev, el]
  exact (hX.add hV).add (continuous_const.mul hL)

/-- Continuity of the squared log-gradient term in `z`. -/
theorem continuous_logQ (W : (Fin k → Phase) → ℝ) (hW : ContDiff ℝ 2 W) (hw0 : ∀ z, 0 < W z)
    (i : Fin k) :
    Continuous (fun z : Fin k → Phase =>
      ‖gradient (fun v => Real.log (W (update z i ((z i).1, v)))) (z i).2‖ ^ 2) := by
  have h : ∀ z : Fin k → Phase, ‖gradient (fun v => Real.log (W (update z i ((z i).1, v)))) (z i).2‖ ^ 2
      = ∑ j : Fin 3, ((W z)⁻¹ * fderiv ℝ W z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) ^ 2 :=
    fun z => norm_sq_grad_log_slice hW hw0 z i
  simp only [h]
  refine continuous_finsetSum _ fun j _ => ?_
  exact ((hW.continuous.inv₀ fun z => (hw0 z).ne').mul
    ((hW.continuous_fderiv (by norm_num)).clm_apply continuous_const)).pow 2

/-- Continuity of the divergence-type term `fderiv (inner (𝒥 · ) e_j)` for a `C¹` field. -/
theorem continuous_divTerm (𝒥 : Fin k → (Fin k → Phase) → Pos) (h𝒥 : ∀ i, ContDiff ℝ 1 (𝒥 i))
    (i : Fin k) (j : Fin 3) :
    Continuous (fun z : Fin k → Phase =>
      fderiv ℝ (fun y => inner ℝ (𝒥 i y) (EuclideanSpace.basisFun (Fin 3) ℝ j))
        z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))) := by
  have hc : ContDiff ℝ 1 (fun y => inner ℝ (𝒥 i y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) :=
    (h𝒥 i).inner ℝ contDiff_const
  exact (hc.continuous_fderiv (by norm_num)).clm_apply continuous_const

end sliceCont

section perTime

variable {k : ℕ}

/-- Auxiliary result `continuous_lapSum` for the energy inequality. -/
theorem continuous_lapSum (W : (Fin k → Phase) → ℝ) (hW : ContDiff ℝ 2 W) :
    Continuous (fun z : Fin k → Phase =>
      ∑ i, Laplacian.laplacian (fun v => W (update z i ((z i).1, v))) (z i).2) := by
  refine continuous_finsetSum _ fun i _ => ?_
  have el : ∀ z : Fin k → Phase, Laplacian.laplacian (fun v => W (update z i ((z i).1, v))) (z i).2
      = ∑ j : Fin 3, fderiv ℝ (fderiv ℝ W) z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
        (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) := fun z => by
    rw [laplacian_slice_eq W hW z i]
    exact Finset.sum_congr rfl fun j _ => by rw [fderiv_apply_const W hW z _ _]
  simp only [el]
  exact continuous_finsetSum _ fun j _ => continuous_fderiv_fderiv_apply hW _ _

/-- Auxiliary result `continuous_innerSum` for the energy inequality. -/
theorem continuous_innerSum (W : (Fin k → Phase) → ℝ) (hW : ContDiff ℝ 2 W)
    (b : (Fin k → Phase) → Fin k → Pos) (hb : Continuous b) :
    Continuous (fun z : Fin k → Phase => ∑ i,
      (inner ℝ (z i).2 (gradient (fun x => W (update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => W (update z i ((z i).1, v))) (z i).2))) := by
  refine continuous_finsetSum _ fun i _ => ?_
  have hdiff : ∀ z, DifferentiableAt ℝ W z := fun z => hW.differentiable (by norm_num) z
  have hX : Continuous (fun z : Fin k → Phase => fderiv ℝ W z (linX i (z i).2)) :=
    (hW.continuous_fderiv (by norm_num)).clm_apply
      ((linX i).continuous.comp (continuous_snd.comp (continuous_apply i)))
  have hV : Continuous (fun z : Fin k → Phase => fderiv ℝ W z (linV i (b z i))) :=
    (hW.continuous_fderiv (by norm_num)).clm_apply ((linV i).continuous.comp ((continuous_apply i).comp hb))
  have ex : ∀ z : Fin k → Phase, inner ℝ (z i).2 (gradient (fun x => W (update z i (x, (z i).2))) (z i).1)
      = fderiv ℝ W z (linX i (z i).2) := fun z => inner_gradient_slice_x W z i (z i).2 (hdiff z)
  have ev : ∀ z : Fin k → Phase, inner ℝ (b z i) (gradient (fun v => W (update z i ((z i).1, v))) (z i).2)
      = fderiv ℝ W z (linV i (b z i)) := fun z => inner_gradient_slice_v W z i (b z i) (hdiff z)
  simp only [ex, ev]
  exact hX.add hV

/-- The per-time energy estimate: the `z`-integrated mollified power increment is bounded by the
energy-moll integrand at time `u` (pure `z`-integrals, `Fdel` identity and `energy_static`). -/
theorem perU_bound {Lb : ℝ≥0} (σ : ℝ) (hσ : 0 < σ) (b : (Fin k → Phase) → Fin k → Pos)
    (hb : LipschitzWith Lb b) (hbx : ∀ z z' : Fin k → Phase, (∀ i, (z i).1 = (z' i).1) → b z = b z')
    (Wf : (Fin k → Phase) → ℝ) (hWm : Measurable Wf) (hW0 : ∀ z, 0 ≤ Wf z) {CW : ℝ}
    (hWb : ∀ z, Wf z ≤ CW) (δ : ℝ) (hδ : 0 < δ) {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦)
    {Cg : ℝ} (g : (Fin k → Phase) → ℝ) (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hgb : ∀ z, g z ≤ Cg) (hgs : ∀ z, z ∉ 𝒦 → g z = 0)
    (J : Fin k → (Fin k → Phase) → Pos) (hJloc : ∀ i, LocallyIntegrable (J i) volume)
    (w : (Fin k → Phase) → ℝ) (hw : ContDiff ℝ 2 w) (hw0 : ∀ z, 0 < w z)
    (dw : (Fin k → Phase) → ℝ) (hdw : Continuous dw) :
    (∫ z, (256 * mollConv (mollifier (E := Fin k → Phase) δ hδ) g z ^ (255 : ℕ) * Fdel σ b Wf δ hδ g J z * w z
        + mollConv (mollifier (E := Fin k → Phase) δ hδ) g z ^ (256 : ℕ) * dw z))
      ≤ (∫ z, mollConv (mollifier (E := Fin k → Phase) δ hδ) g z ^ (256 : ℕ) * w z *
            ((dw z + ∑ i, (inner ℝ (z i).2 (gradient (fun x => w (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b z i) (gradient (fun v => w (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w (Function.update z i ((z i).1, v))) (z i).2)) / w z
              + (256 / 2) * ∑ i, ‖gradient (fun v => Real.log (w (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2))
        + (256 * 255 / (2 * σ) + 256 / 2) * ∑ i, (∫ z, mollConv (mollifier (E := Fin k → Phase) δ hδ) g z ^ (254 : ℕ)
            * ‖mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) z‖ ^ 2 * w z)
        - ∫ z, 256 * mollConv (mollifier (E := Fin k → Phase) δ hδ) g z ^ (255 : ℕ) * w z *
            (commK δ hδ (Tfield b) g z + mollConv (mollifier (E := Fin k → Phase) δ hδ) (fun y => Wf y * g y) z) := by
  classical
  set G := mollConv (mollifier (E := Fin k → Phase) δ hδ) g with hGdef
  have hφcs := mollifier_hasCompactSupport (E := Fin k → Phase) δ hδ
  have hφ0c : ContDiff ℝ 0 (mollifier (E := Fin k → Phase) δ hδ) := mollifier_contDiff 0 δ hδ
  have hφ1 : ContDiff ℝ 1 (mollifier (E := Fin k → Phase) δ hδ) := mollifier_contDiff 1 δ hδ
  have hφ2 : ContDiff ℝ 2 (mollifier (E := Fin k → Phase) δ hδ) := mollifier_contDiff 2 δ hδ
  have hKc : IsCompact (Metric.cthickening δ 𝒦) := h𝒦.cthickening
  have hfb : ∀ y, |g y| ≤ Cg := fun y => abs_le.2 ⟨by linarith [hg0 y, hgb y], hgb y⟩
  have hgI : Integrable g volume :=
    integrable_of_bdd_support h𝒦 hgm.aestronglyMeasurable (c := Cg) hfb hgs
  have hGC : ContDiff ℝ 2 G := contDiff_mollConv hφ2 hφcs hgI.locallyIntegrable
  have hGs : HasCompactSupport G := hasCompactSupport_mollConv_real δ hδ h𝒦 hgs
  have hGz : ∀ z, z ∉ Metric.cthickening δ 𝒦 → G z = 0 :=
    fun z hz => mollConv_eq_zero_of_far δ hδ hgs hz
  have hG0 : ∀ z, 0 ≤ G z := fun z => mollConv_nonneg_real δ hδ hg0 z
  have hJC : ∀ i, ContDiff ℝ 1 (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i)) :=
    fun i => contDiff_mollConv hφ1 hφcs (hJloc i)
  have hbc : Continuous b := hb.continuous
  have hwc : Continuous w := hw.continuous
  have hWgs : ∀ y, y ∉ 𝒦 → Wf y * g y = 0 := fun y hy => by rw [hgs y hy, mul_zero]
  have hWgb : ∀ y, |Wf y * g y| ≤ CW * Cg := fun y => by
    rw [abs_mul, abs_of_nonneg (hW0 y), abs_of_nonneg (hg0 y)]
    exact mul_le_mul (hWb y) (hgb y) (hg0 y) ((hW0 y).trans (hWb y))
  have hWgI : Integrable (fun y => Wf y * g y) volume :=
    integrable_of_bdd_support h𝒦 (hWm.mul hgm).aestronglyMeasurable (c := CW * Cg) (fun y => by
      rw [Real.norm_eq_abs]; exact hWgb y) hWgs
  have hMc : Continuous (fun z => mollConv (mollifier (E := Fin k → Phase) δ hδ) (fun y => Wf y * g y) z) :=
    (contDiff_mollConv hφ0c hφcs hWgI.locallyIntegrable).continuous
  have hcommc := (commK_continuous_cs δ hδ (continuous_Tfield hb) (L := 1 + (Lb : ℝ)) (by positivity)
    (Tfield_lipschitz b hb) h𝒦 hgm hfb hgs).1
  have hcommS := (commK_continuous_cs δ hδ (continuous_Tfield hb) (L := 1 + (Lb : ℝ)) (by positivity)
    (Tfield_lipschitz b hb) h𝒦 hgm hfb hgs).2
  have hcs : ∀ F : (Fin k → Phase) → ℝ, Continuous F → (∀ z, z ∉ Metric.cthickening δ 𝒦 → F z = 0) →
      Integrable F := fun F hF hz => hF.integrable_of_hasCompactSupport (HasCompactSupport.intro hKc hz)
  -- continuity of the static pieces
  have hdivC : Continuous (fun z : Fin k → Phase => ∑ i, ∑ j : Fin 3,
      fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_divTerm (fun i => mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i))
        (fun i => hJC i) i j
  have hSGc : Continuous (fun z : Fin k → Phase => (σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2) - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1) + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2))) - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))))) :=
    ((continuous_const.mul (continuous_lapSum G hGC)).sub (continuous_innerSum G hGC b hbc)).sub hdivC
  -- the Fdel identity (pointwise)
  have hFdel : ∀ z, Fdel σ b Wf δ hδ g J z = ((σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2) - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1) + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2))) - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))))) - commK δ hδ (Tfield b) g z
      - mollConv (mollifier (E := Fin k → Phase) δ hδ) (fun y => Wf y * g y) z := by
    intro z
    rw [Fdel_eq σ b hb Wf hWm hW0 hWb δ hδ hgm hfb h𝒦 hgs hJloc z]
  -- integrability of the pieces
  have hIA : Integrable (fun z => 256 * G z ^ 255 * w z * ((σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2) - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1) + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2))) - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j)))))) := by
    refine hcs _ ?_ fun z hz => by simp [hGz z hz]
    exact ((continuous_const.mul (hGC.continuous.pow 255)).mul hwc).mul hSGc
  have hIB : Integrable (fun z => G z ^ 256 * dw z) := by
    refine hcs _ ((hGC.continuous.pow 256).mul hdw) fun z hz => by simp [hGz z hz]
  have hIC : Integrable (fun z => 256 * G z ^ 255 * w z *
      (commK δ hδ (Tfield b) g z + mollConv (mollifier (E := Fin k → Phase) δ hδ) (fun y => Wf y * g y) z)) := by
    refine hcs _ (((continuous_const.mul (hGC.continuous.pow 255)).mul hwc).mul (hcommc.add hMc))
      fun z hz => by simp [hGz z hz]
  have hSw : Continuous (fun z : Fin k → Phase => ∑ i,
      (inner ℝ (z i).2 (gradient (fun x => w (update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => w (update z i ((z i).1, v))) (z i).2)
        + σ * Laplacian.laplacian (fun v => w (update z i ((z i).1, v))) (z i).2)) :=
    continuous_finsetSum _ fun i _ => continuous_sliceTerm w hw b hbc σ i
  have hQw : Continuous (fun z : Fin k → Phase => ∑ i,
      ‖gradient (fun v => Real.log (w (update z i ((z i).1, v)))) (z i).2‖ ^ 2) :=
    continuous_finsetSum _ fun i _ => continuous_logQ w hw hw0 i
  have hSp : Continuous (fun z : Fin k → Phase => (∑ i, (inner ℝ (z i).2 (gradient (fun x => w (update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => w (update z i ((z i).1, v))) (z i).2)))
        + σ * (∑ i, Laplacian.laplacian (fun v => w (update z i ((z i).1, v))) (z i).2)) :=
    (continuous_innerSum w hw b hbc).add (continuous_const.mul (continuous_lapSum w hw))
  have hIT1 : Integrable (fun z => G z ^ 256 * w z * ((dw z + ∑ i,
      (inner ℝ (z i).2 (gradient (fun x => w (Function.update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => w (Function.update z i ((z i).1, v))) (z i).2)
        + σ * Laplacian.laplacian (fun v => w (Function.update z i ((z i).1, v))) (z i).2)) / w z
      + (256 / 2) * ∑ i, ‖gradient (fun v => Real.log (w (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2)) := by
    refine hcs _ ?_ fun z hz => by simp [hGz z hz]
    exact ((((hGC.continuous.pow 256).mul hwc)).mul
      (((hdw.add hSw).div hwc fun z => (hw0 z).ne').add (continuous_const.mul hQw)))
  have hIR : Integrable (fun z => G z ^ 256 * w z * ((∑ i,
      (inner ℝ (z i).2 (gradient (fun x => w (update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => w (update z i ((z i).1, v))) (z i).2))
      + σ * (∑ i, Laplacian.laplacian (fun v => w (update z i ((z i).1, v))) (z i).2)) / w z
      + (256 / 2) * ∑ i, ‖gradient (fun v => Real.log (w (update z i ((z i).1, v)))) (z i).2‖ ^ 2)) := by
    refine hcs _ ?_ fun z hz => by simp [hGz z hz]
    exact (((hGC.continuous.pow 256).mul hwc)).mul
      ((hSp.div hwc fun z => (hw0 z).ne').add (continuous_const.mul hQw))
  -- pointwise identities
  have hsplit : ∀ z, 256 * G z ^ 255 * Fdel σ b Wf δ hδ g J z * w z + G z ^ 256 * dw z
      = 256 * G z ^ 255 * w z * ((σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2) - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1) + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2))) - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))))) + G z ^ 256 * dw z
        - 256 * G z ^ 255 * w z * (commK δ hδ (Tfield b) g z + mollConv (mollifier (E := Fin k → Phase) δ hδ) (fun y => Wf y * g y) z) := by
    intro z; rw [hFdel z]; ring
  have hTsplit : ∀ z, G z ^ 256 * w z * ((dw z + ∑ i,
      (inner ℝ (z i).2 (gradient (fun x => w (Function.update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => w (Function.update z i ((z i).1, v))) (z i).2)
        + σ * Laplacian.laplacian (fun v => w (Function.update z i ((z i).1, v))) (z i).2)) / w z
      + (256 / 2) * ∑ i, ‖gradient (fun v => Real.log (w (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2)
      = G z ^ 256 * dw z + G z ^ 256 * w z * ((∑ i,
      (inner ℝ (z i).2 (gradient (fun x => w (update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => w (update z i ((z i).1, v))) (z i).2))
      + σ * (∑ i, Laplacian.laplacian (fun v => w (update z i ((z i).1, v))) (z i).2)) / w z
      + (256 / 2) * ∑ i, ‖gradient (fun v => Real.log (w (update z i ((z i).1, v)))) (z i).2‖ ^ 2) := by
    intro z
    have hwz : w z ≠ 0 := (hw0 z).ne'
    have hsum : ∑ i, (inner ℝ (z i).2 (gradient (fun x => w (update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => w (update z i ((z i).1, v))) (z i).2)
        + σ * Laplacian.laplacian (fun v => w (update z i ((z i).1, v))) (z i).2)
        = (∑ i, (inner ℝ (z i).2 (gradient (fun x => w (update z i (x, (z i).2))) (z i).1)
          + inner ℝ (b z i) (gradient (fun v => w (update z i ((z i).1, v))) (z i).2)))
          + σ * (∑ i, Laplacian.laplacian (fun v => w (update z i ((z i).1, v))) (z i).2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    field_simp
    ring
  -- energy_static at p = 256
  have hES := energy_static σ hσ 256 (by norm_num) b hb hbx G hGC hGs hG0
    (fun i => mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i)) hJC w hw hw0
  simp only [show (256 : ℕ) - 1 = 255 from by norm_num, show (256 : ℕ) - 2 = 254 from by norm_num,
    Nat.cast_ofNat] at hES
  have hc : (256 : ℝ) * ((256 : ℝ) - 1) / (2 * σ) + 256 / 2 = 256 * 255 / (2 * σ) + 256 / 2 := by
    norm_num
  rw [hc] at hES
  -- assemble
  have hHH : ∫ z, (256 * G z ^ 255 * Fdel σ b Wf δ hδ g J z * w z + G z ^ 256 * dw z)
      = (∫ z, 256 * G z ^ 255 * w z * ((σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2) - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1) + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2))) - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j)))))) + (∫ z, G z ^ 256 * dw z)
        - ∫ z, 256 * G z ^ 255 * w z * (commK δ hδ (Tfield b) g z + mollConv (mollifier (E := Fin k → Phase) δ hδ) (fun y => Wf y * g y) z) := by
    have e1 : ∫ z, (256 * G z ^ 255 * w z * ((σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2) - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1) + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2))) - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))))) + G z ^ 256 * dw z
        - 256 * G z ^ 255 * w z * (commK δ hδ (Tfield b) g z + mollConv (mollifier (E := Fin k → Phase) δ hδ) (fun y => Wf y * g y) z))
        = (∫ z, (256 * G z ^ 255 * w z * ((σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2) - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1) + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2))) - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))))) + G z ^ 256 * dw z)) - ∫ z, 256 * G z ^ 255 * w z * (commK δ hδ (Tfield b) g z + mollConv (mollifier (E := Fin k → Phase) δ hδ) (fun y => Wf y * g y) z) :=
      integral_sub (hIA.add hIB) hIC
    have e2 : ∫ z, (256 * G z ^ 255 * w z * ((σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2) - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1) + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2))) - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))))) + G z ^ 256 * dw z)
        = (∫ z, 256 * G z ^ 255 * w z * ((σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2) - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1) + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2))) - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j)))))) + ∫ z, G z ^ 256 * dw z := integral_add hIA hIB
    rw [integral_congr_ae (ae_of_all _ hsplit), e1, e2]
  have hT : ∫ z, G z ^ 256 * w z * ((dw z + ∑ i,
      (inner ℝ (z i).2 (gradient (fun x => w (Function.update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => w (Function.update z i ((z i).1, v))) (z i).2)
        + σ * Laplacian.laplacian (fun v => w (Function.update z i ((z i).1, v))) (z i).2)) / w z
      + (256 / 2) * ∑ i, ‖gradient (fun v => Real.log (w (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2)
      = (∫ z, G z ^ 256 * dw z) + ∫ z, G z ^ 256 * w z * ((∑ i,
      (inner ℝ (z i).2 (gradient (fun x => w (update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => w (update z i ((z i).1, v))) (z i).2))
      + σ * (∑ i, Laplacian.laplacian (fun v => w (update z i ((z i).1, v))) (z i).2)) / w z
      + (256 / 2) * ∑ i, ‖gradient (fun v => Real.log (w (update z i ((z i).1, v)))) (z i).2‖ ^ 2) := by
    rw [integral_congr_ae (ae_of_all _ hTsplit), integral_add hIB hIR]
  linarith [hES, hHH, hT]

end perTime

section prodSlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Auxiliary result `fderiv_slice_snd` for the energy inequality. -/
theorem fderiv_slice_snd {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (F : ℝ × Q → ℝ) (u : ℝ) (z v : Q) (hF : DifferentiableAt ℝ F (u, z)) :
    fderiv ℝ (fun y => F (u, y)) z v = fderiv ℝ F (u, z) (0, v) := by
  have h := hF.hasFDerivAt.comp z (hasFDerivAt_prodMk_right u z)
  have hfun : (fun y => F (u, y)) = F ∘ (fun y => (u, y)) := rfl
  rw [hfun, h.fderiv]
  simp

/-- Auxiliary result `fderiv_slice_fst` for the energy inequality. -/
theorem fderiv_slice_fst {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (F : ℝ × Q → ℝ) (u : ℝ) (z : Q) (hF : DifferentiableAt ℝ F (u, z)) :
    fderiv ℝ (fun t => F (t, z)) u 1 = fderiv ℝ F (u, z) (1, 0) := by
  have h := hF.hasFDerivAt.comp u (hasFDerivAt_prodMk_left u z)
  have hfun : (fun t => F (t, z)) = F ∘ (fun t => (t, z)) := rfl
  rw [hfun, h.fderiv]
  simp

/-- Auxiliary result `fderiv_apply_const_gen` for the energy inequality. -/
theorem fderiv_apply_const_gen (F : E → ℝ) (hF : ContDiff ℝ 2 F) (x P R : E) :
    fderiv ℝ (fun y => fderiv ℝ F y P) x R = fderiv ℝ (fderiv ℝ F) x R P := by
  have hD : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have := fderiv_clm_apply (𝕜 := ℝ) (c := fderiv ℝ F) (u := fun _ => P) (x := x) hD
    (differentiableAt_const P)
  rw [show (fun y => fderiv ℝ F y P) = fun y => fderiv ℝ F y P from rfl, this]
  simp

/-- Auxiliary result `fderiv_fderiv_slice` for the energy inequality. -/
theorem fderiv_fderiv_slice {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (F : ℝ × Q → ℝ) (hF : ContDiff ℝ 2 F) (u : ℝ) (z P R : Q) :
    fderiv ℝ (fun y => fderiv ℝ (fun y' => F (u, y')) y P) z R
      = fderiv ℝ (fderiv ℝ F) (u, z) (0, R) (0, P) := by
  have hdiff : ∀ y : Q, DifferentiableAt ℝ F (u, y) := fun y =>
    (hF.differentiable (by norm_num)) (u, y)
  have h1 : (fun y => fderiv ℝ (fun y' => F (u, y')) y P) = fun y => fderiv ℝ F (u, y) (0, P) :=
    funext fun y => by rw [fderiv_slice_snd F u y P (hdiff y)]
  rw [h1]
  have hH : ContDiff ℝ 1 (fun q : ℝ × Q => fderiv ℝ F q (0, P)) :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  rw [fderiv_slice_snd (fun q : ℝ × Q => fderiv ℝ F q (0, P)) u z R
    ((hH.differentiable (by norm_num)) (u, z))]
  rw [fderiv_apply_const_gen F hF (u, z) (0, P) (0, R)]

/-- Auxiliary result `continuous_fderiv_fderiv_pair` for the energy inequality. -/
theorem continuous_fderiv_fderiv_pair {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (F : Q → ℝ) (hF : ContDiff ℝ 2 F) (a b : Q) :
    Continuous (fun x => fderiv ℝ (fderiv ℝ F) x a b) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
  exact ((h1.continuous_fderiv (by norm_num)).clm_apply continuous_const).clm_apply continuous_const

end prodSlice

section jointW

variable {k : ℕ}

/-- Auxiliary result `joint_slice_eq` for the energy inequality. -/
theorem joint_slice_eq (Wq : ℝ × (Fin k → Phase) → ℝ) (hW : ContDiff ℝ 2 Wq)
    (b : (Fin k → Phase) → Fin k → Pos) (σ : ℝ) (q : ℝ × (Fin k → Phase)) (i : Fin k) :
    inner ℝ (q.2 i).2 (gradient (fun x => Wq (q.1, update q.2 i (x, (q.2 i).2))) (q.2 i).1)
      + inner ℝ (b q.2 i) (gradient (fun v => Wq (q.1, update q.2 i ((q.2 i).1, v))) (q.2 i).2)
      + σ * Laplacian.laplacian (fun v => Wq (q.1, update q.2 i ((q.2 i).1, v))) (q.2 i).2
      = fderiv ℝ Wq q (0, linX i (q.2 i).2) + fderiv ℝ Wq q (0, linV i (b q.2 i))
        + σ * ∑ j : Fin 3, fderiv ℝ (fderiv ℝ Wq) q
            (0, linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
            (0, linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
  have hWc : ContDiff ℝ 2 (fun y => Wq (q.1, y)) := hW.comp (contDiff_const.prodMk contDiff_id)
  have hd : DifferentiableAt ℝ (fun y => Wq (q.1, y)) q.2 := hWc.differentiable (by norm_num) _
  have hdW : DifferentiableAt ℝ Wq q := hW.differentiable (by norm_num) q
  have hx := inner_gradient_slice_x (fun y => Wq (q.1, y)) q.2 i (q.2 i).2 hd
  have hv := inner_gradient_slice_v (fun y => Wq (q.1, y)) q.2 i (b q.2 i) hd
  have hL := laplacian_slice_eq (fun y => Wq (q.1, y)) hWc q.2 i
  rw [hx, hv, hL, fderiv_slice_snd Wq q.1 q.2 _ hdW, fderiv_slice_snd Wq q.1 q.2 _ hdW]
  simp only [fderiv_fderiv_slice Wq hW q.1 q.2]

end jointW

section jointW2

variable {k : ℕ}

/-- Auxiliary result `continuous_joint_S` for the energy inequality. -/
theorem continuous_joint_S (Wq : ℝ × (Fin k → Phase) → ℝ) (hW : ContDiff ℝ 2 Wq)
    (b : (Fin k → Phase) → Fin k → Pos) (hb : Continuous b) (σ : ℝ) :
    Continuous (fun q : ℝ × (Fin k → Phase) => ∑ i,
      (inner ℝ (q.2 i).2 (gradient (fun x => Wq (q.1, update q.2 i (x, (q.2 i).2))) (q.2 i).1)
        + inner ℝ (b q.2 i) (gradient (fun v => Wq (q.1, update q.2 i ((q.2 i).1, v))) (q.2 i).2)
        + σ * Laplacian.laplacian (fun v => Wq (q.1, update q.2 i ((q.2 i).1, v))) (q.2 i).2)) := by
  refine continuous_finsetSum _ fun i _ => ?_
  simp only [joint_slice_eq Wq hW b σ _ i]
  have hc1 : Continuous (fun q : ℝ × (Fin k → Phase) => fderiv ℝ Wq q (0, linX i (q.2 i).2)) :=
    (hW.continuous_fderiv (by norm_num)).clm_apply (continuous_const.prodMk
      ((linX i).continuous.comp (continuous_snd.comp ((continuous_apply i).comp continuous_snd))))
  have hc2 : Continuous (fun q : ℝ × (Fin k → Phase) => fderiv ℝ Wq q (0, linV i (b q.2 i))) :=
    (hW.continuous_fderiv (by norm_num)).clm_apply (continuous_const.prodMk
      ((linV i).continuous.comp ((continuous_apply i).comp (hb.comp continuous_snd))))
  have hc3 : Continuous (fun q : ℝ × (Fin k → Phase) => σ * ∑ j : Fin 3, fderiv ℝ (fderiv ℝ Wq) q
      (0, linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) (0, linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) :=
    continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_fderiv_fderiv_pair Wq hW _ _)
  exact (hc1.add hc2).add hc3

/-- Auxiliary result `continuous_joint_Q` for the energy inequality. -/
theorem continuous_joint_Q (Wq : ℝ × (Fin k → Phase) → ℝ) (hW : ContDiff ℝ 2 Wq)
    (hW0 : ∀ q, 0 < Wq q) :
    Continuous (fun q : ℝ × (Fin k → Phase) => ∑ i,
      ‖gradient (fun v => Real.log (Wq (q.1, update q.2 i ((q.2 i).1, v)))) (q.2 i).2‖ ^ 2) := by
  refine continuous_finsetSum _ fun i _ => ?_
  have e : ∀ q : ℝ × (Fin k → Phase), ‖gradient (fun v => Real.log (Wq (q.1, update q.2 i ((q.2 i).1, v)))) (q.2 i).2‖ ^ 2
      = ∑ j : Fin 3, ((Wq q)⁻¹ * fderiv ℝ Wq q (0, linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) ^ 2 := by
    intro q
    have hWc : ContDiff ℝ 2 (fun y => Wq (q.1, y)) := hW.comp (contDiff_const.prodMk contDiff_id)
    have hdW : DifferentiableAt ℝ Wq q := hW.differentiable (by norm_num) q
    rw [norm_sq_grad_log_slice hWc (fun y => hW0 (q.1, y)) q.2 i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_slice_snd Wq q.1 q.2 _ hdW]
  simp only [e]
  refine continuous_finsetSum _ fun j _ => ?_
  exact ((hW.continuous.inv₀ fun q => (hW0 q).ne').mul
    ((hW.continuous_fderiv (by norm_num)).clm_apply continuous_const)).pow 2

/-- Auxiliary result `continuous_joint_dw` for the energy inequality. -/
theorem continuous_joint_dw (Wq : ℝ × (Fin k → Phase) → ℝ) (hW : ContDiff ℝ 2 Wq) :
    Continuous (fun q : ℝ × (Fin k → Phase) => fderiv ℝ Wq q (1, 0)) :=
  (hW.continuous_fderiv (by norm_num)).clm_apply continuous_const

end jointW2

section locInt

/-- An `L^256` bound gives local integrability (bounded sets). -/
theorem locallyIntegrable_of_lint {k : ℕ} {f : (Fin k → Phase) → Pos} (hf : Measurable f) {C : ℝ}
    (hC : 0 ≤ C) (h : ∫⁻ y, (‖f y‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal C) :
    LocallyIntegrable f volume := by
  obtain ⟨hint, -⟩ := integrable_pow256_of_lint hf hC h
  intro x
  refine ⟨Metric.closedBall x 1, closedBall_mem_nhds x one_pos, ?_⟩
  have hb : IntegrableOn (fun y => 1 + ‖f y‖ ^ (256 : ℕ)) (Metric.closedBall x 1) volume :=
    (integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := x) (r := 1)).ne).add
      hint.integrableOn
  refine Integrable.mono' hb hf.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  exact le_one_add_pow256 _ (norm_nonneg _)

end locInt

section fubini

/-- Auxiliary result `fubini_interval` for the energy inequality. -/
theorem fubini_interval {k : ℕ} {F : ℝ × (Fin k → Phase) → ℝ} (hF : Measurable F) {s t : ℝ}
    (hst : s ≤ t) {K : Set (Fin k → Phase)} (hK : IsCompact K) {M : ℝ}
    (hbd : ∀ u ∈ Icc s t, ∀ z, |F (u, z)| ≤ M) (hsupp : ∀ u ∈ Icc s t, ∀ z, z ∉ K → F (u, z) = 0) :
    ∫ z, ∫ u in s..t, F (u, z) = ∫ u in s..t, ∫ z, F (u, z) := by
  set U : (Fin k → Phase) × ℝ → ℝ := fun p => (Ioc s t).indicator (fun u => F (u, p.1)) p.2 with hU
  have hUm : Measurable U := by
    have hfun : U = fun p : (Fin k → Phase) × ℝ =>
        (Set.univ ×ˢ Ioc s t).indicator (fun p : (Fin k → Phase) × ℝ => F (p.2, p.1)) p := by
      funext p
      by_cases hp : p.2 ∈ Ioc s t
      · simp [hU, Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ Set.univ ×ˢ Ioc s t from ⟨trivial, hp⟩)]
      · simp [hU, Set.indicator_of_notMem hp,
          Set.indicator_of_notMem (show p ∉ Set.univ ×ˢ Ioc s t from fun h => hp h.2)]
    rw [hfun]
    exact Measurable.indicator (hF.comp (measurable_snd.prodMk measurable_fst))
      (MeasurableSet.univ.prod measurableSet_Ioc)
  have hfin : volume (K ×ˢ Icc s t) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hK.measure_lt_top.ne measure_Icc_lt_top.ne
  have hUint : Integrable U (volume.prod volume) := by
    have hg : Integrable ((K ×ˢ Icc s t).indicator (fun _ => |M|)) (volume.prod volume) := by
      refine (integrableOn_const (μ := volume.prod volume) (by rw [← Measure.volume_eq_prod]; exact hfin)).integrable_indicator ?_
      exact hK.isClosed.measurableSet.prod measurableSet_Icc
    refine Integrable.mono' hg hUm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have hg0 : 0 ≤ (K ×ˢ Icc s t).indicator (fun _ => |M|) p :=
      Set.indicator_nonneg (fun _ _ => abs_nonneg M) p
    show |U p| ≤ _
    rw [hU]
    show |(Ioc s t).indicator (fun u => F (u, p.1)) p.2| ≤ _
    by_cases hpz : p.2 ∈ Ioc s t
    · have hmem : p.2 ∈ Icc s t := Ioc_subset_Icc_self hpz
      rw [Set.indicator_of_mem hpz]
      show |F (p.2, p.1)| ≤ _
      by_cases hzK : p.1 ∈ K
      · have hpm : p ∈ K ×ˢ Icc s t := ⟨hzK, hmem⟩
        rw [Set.indicator_of_mem hpm]
        exact (hbd p.2 hmem p.1).trans (le_abs_self M)
      · rw [hsupp p.2 hmem p.1 hzK, abs_zero]
        exact hg0
    · rw [Set.indicator_of_notMem hpz, abs_zero]
      exact hg0
  have h1 : ∀ z, ∫ u in s..t, F (u, z) = ∫ u, U (z, u) := by
    intro z
    rw [intervalIntegral.integral_of_le hst, ← integral_indicator measurableSet_Ioc]
  have h2 : ∀ u, ∫ z, U (z, u) = (Ioc s t).indicator (fun u => ∫ z, F (u, z)) u := by
    intro u
    by_cases hu : u ∈ Ioc s t
    · rw [Set.indicator_of_mem hu]
      exact integral_congr_ae (ae_of_all _ fun z => by simp [hU, Set.indicator_of_mem hu])
    · rw [Set.indicator_of_notMem hu]
      exact integral_eq_zero_of_ae (ae_of_all _ fun z => by simp [hU, Set.indicator_of_notMem hu])
  calc ∫ z, ∫ u in s..t, F (u, z) = ∫ z, ∫ u, U (z, u) := by simp only [h1]
    _ = ∫ u, ∫ z, U (z, u) := integral_integral_swap hUint
    _ = ∫ u, (Ioc s t).indicator (fun u => ∫ z, F (u, z)) u := by
        exact integral_congr_ae (ae_of_all _ h2)
    _ = ∫ u in Ioc s t, ∫ z, F (u, z) := integral_indicator measurableSet_Ioc
    _ = ∫ u in s..t, ∫ z, F (u, z) := (intervalIntegral.integral_of_le hst).symm

end fubini

section assembly

variable {k : ℕ}

/-- Auxiliary result `interval_prod_integrable` for the energy inequality. -/
theorem interval_prod_integrable {F : ℝ × (Fin k → Phase) → ℝ} (hF : Measurable F) {s t : ℝ}
    (hst : s ≤ t) {K : Set (Fin k → Phase)} (hK : IsCompact K) {M : ℝ}
    (hbd : ∀ u ∈ Icc s t, ∀ z, |F (u, z)| ≤ M) (hsupp : ∀ u ∈ Icc s t, ∀ z, z ∉ K → F (u, z) = 0) :
    Integrable (fun p : (Fin k → Phase) × ℝ => (Ioc s t).indicator (fun u => F (u, p.1)) p.2)
      (volume.prod volume) := by
  set U : (Fin k → Phase) × ℝ → ℝ := fun p => (Ioc s t).indicator (fun u => F (u, p.1)) p.2 with hU
  have hUm : Measurable U := by
    have hfun : U = fun p : (Fin k → Phase) × ℝ =>
        (Set.univ ×ˢ Ioc s t).indicator (fun p : (Fin k → Phase) × ℝ => F (p.2, p.1)) p := by
      funext p
      by_cases hp : p.2 ∈ Ioc s t
      · simp [hU, Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ Set.univ ×ˢ Ioc s t from ⟨trivial, hp⟩)]
      · simp [hU, Set.indicator_of_notMem hp,
          Set.indicator_of_notMem (show p ∉ Set.univ ×ˢ Ioc s t from fun h => hp h.2)]
    rw [hfun]
    exact Measurable.indicator (hF.comp (measurable_snd.prodMk measurable_fst))
      (MeasurableSet.univ.prod measurableSet_Ioc)
  have hfin : volume (K ×ˢ Icc s t) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hK.measure_lt_top.ne measure_Icc_lt_top.ne
  have hUint : Integrable U (volume.prod volume) := by
    have hg : Integrable ((K ×ˢ Icc s t).indicator (fun _ => |M|)) (volume.prod volume) := by
      refine (integrableOn_const (μ := volume.prod volume) (by rw [← Measure.volume_eq_prod]; exact hfin)).integrable_indicator ?_
      exact hK.isClosed.measurableSet.prod measurableSet_Icc
    refine Integrable.mono' hg hUm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have hg0 : 0 ≤ (K ×ˢ Icc s t).indicator (fun _ => |M|) p :=
      Set.indicator_nonneg (fun _ _ => abs_nonneg M) p
    show |U p| ≤ _
    rw [hU]
    show |(Ioc s t).indicator (fun u => F (u, p.1)) p.2| ≤ _
    by_cases hpz : p.2 ∈ Ioc s t
    · have hmem : p.2 ∈ Icc s t := Ioc_subset_Icc_self hpz
      rw [Set.indicator_of_mem hpz]
      show |F (p.2, p.1)| ≤ _
      by_cases hzK : p.1 ∈ K
      · have hpm : p ∈ K ×ˢ Icc s t := ⟨hzK, hmem⟩
        rw [Set.indicator_of_mem hpm]
        exact (hbd p.2 hmem p.1).trans (le_abs_self M)
      · rw [hsupp p.2 hmem p.1 hzK, abs_zero]
        exact hg0
    · rw [Set.indicator_of_notMem hpz, abs_zero]
      exact hg0
  exact hUint

/-- Auxiliary result `integrable_interval_z` for the energy inequality. -/
theorem integrable_interval_z {F : ℝ × (Fin k → Phase) → ℝ} (hF : Measurable F) {s t : ℝ}
    (hst : s ≤ t) {K : Set (Fin k → Phase)} (hK : IsCompact K) {M : ℝ}
    (hbd : ∀ u ∈ Icc s t, ∀ z, |F (u, z)| ≤ M) (hsupp : ∀ u ∈ Icc s t, ∀ z, z ∉ K → F (u, z) = 0) :
    Integrable (fun z => ∫ u in s..t, F (u, z)) volume := by
  have hU := (interval_prod_integrable hF hst hK hbd hsupp).integral_prod_left
  refine hU.congr (ae_of_all _ fun z => ?_)
  show ∫ u, (Ioc s t).indicator (fun u => F (u, z)) u = ∫ u in s..t, F (u, z)
  rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hst]

/-- Auxiliary result `integrable_of_bdd_compact` for the energy inequality. -/
theorem integrable_of_bdd_compact {f : (Fin k → Phase) → ℝ} (hfm : Measurable f) {C : ℝ}
    (hfb : ∀ y, |f y| ≤ C) {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦)
    (hfs : ∀ y, y ∉ 𝒦 → f y = 0) : Integrable f volume :=
  integrable_of_bdd_support h𝒦 hfm.aestronglyMeasurable (c := C)
    (fun z => by rw [Real.norm_eq_abs]; exact hfb z) hfs

/-- Auxiliary result `cont_mollConv_compact` for the energy inequality. -/
theorem cont_mollConv_compact (δ : ℝ) (hδ : 0 < δ) {f : (Fin k → Phase) → ℝ}
    (hfm : Measurable f) {C : ℝ} (hfb : ∀ y, |f y| ≤ C) {𝒦 : Set (Fin k → Phase)}
    (h𝒦 : IsCompact 𝒦) (hfs : ∀ y, y ∉ 𝒦 → f y = 0) :
    Continuous (mollConv (mollifier (E := Fin k → Phase) δ hδ) f) ∧
      HasCompactSupport (mollConv (mollifier (E := Fin k → Phase) δ hδ) f) := by
  have hint := integrable_of_bdd_compact hfm hfb h𝒦 hfs
  refine ⟨(contDiff_mollConv (n := (0 : ℕ∞)) (mollifier_contDiff (E := Fin k → Phase) 0 δ hδ)
    (mollifier_hasCompactSupport (E := Fin k → Phase) δ hδ) hint.locallyIntegrable).continuous, ?_⟩
  exact hasCompactSupport_mollConv_real δ hδ h𝒦 hfs

/-- Auxiliary result `measurable_commK_joint` for the energy inequality. -/
theorem measurable_commK_joint (δ : ℝ) (hδ : 0 < δ) {T : (Fin k → Phase) → (Fin k → Phase)}
    (hT : Continuous T) {g : ℝ × (Fin k → Phase) → ℝ} (hg : Measurable g) :
    Measurable (fun p : ℝ × (Fin k → Phase) => commK δ hδ T (fun y => g (p.1, y)) p.2) := by
  have hK : Measurable (fun q : (Fin k → Phase) × (Fin k → Phase) =>
      fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (q.1 - q.2) (T q.2 - T q.1)) := by
    have hc : Continuous (fun q : (Fin k → Phase) × (Fin k → Phase) =>
        fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (q.1 - q.2) (T q.2 - T q.1)) :=
      ((mollifier_contDiff (E := Fin k → Phase) 1 δ hδ).continuous_fderiv (by norm_num)).comp
        (continuous_fst.sub continuous_snd) |>.clm_apply
          ((hT.comp continuous_snd).sub (hT.comp continuous_fst))
    exact hc.measurable
  have hm := measurable_param_integral_mul (α := ℝ)
    (K := fun z y => fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y) (T y - T z)) hK hg
  have e : (fun p : ℝ × (Fin k → Phase) => commK δ hδ T (fun y => g (p.1, y)) p.2)
      = fun p => ∫ y, fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (p.2 - y) (T y - T p.2)
          * g (p.1, y) := by
    funext p
    unfold commK
    congr 1
    funext y
    exact mul_comm _ _
  rw [e]
  exact hm

/-- Auxiliary result `commK_bound` for the energy inequality. -/
theorem commK_bound (δ : ℝ) (hδ : 0 < δ) {T : (Fin k → Phase) → (Fin k → Phase)}
    {L : ℝ} (hL : 0 ≤ L) (hTL : ∀ y z, ‖T y - T z‖ ≤ L * ‖y - z‖)
    {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) {Cg : ℝ} :
    ∃ C : ℝ, ∀ (f : (Fin k → Phase) → ℝ), Measurable f → (∀ y, |f y| ≤ Cg) →
      (∀ y, y ∉ 𝒦 → f y = 0) → ∀ z, |commK δ hδ T f z| ≤ C := by
  obtain ⟨Mφ, hMφ⟩ : ∃ Mφ : ℝ, ∀ w, ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) w‖ ≤ Mφ := by
    obtain ⟨C, hC⟩ := ((mollifier_contDiff (E := Fin k → Phase) 1 δ hδ).continuous_fderiv
      (by norm_num)).bounded_above_of_compact_support
      ((mollifier_hasCompactSupport (E := Fin k → Phase) δ hδ).fderiv ℝ)
    exact ⟨C, fun w => hC w⟩
  refine ⟨volume.real 𝒦 * (Cg * (Mφ * L * δ)), fun f hfm hfb hfs z => ?_⟩
  have hC0 : 0 ≤ Cg := (abs_nonneg _).trans (hfb 0)
  have hpt : ∀ y, ‖f y * fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y) (T y - T z)‖
      ≤ 𝒦.indicator (fun _ => Cg * (Mφ * L * δ)) y := by
    intro y
    by_cases hy : y ∈ 𝒦
    · rw [indicator_of_mem hy, norm_mul, Real.norm_eq_abs]
      have hK := norm_commKernel_le δ hδ hL hTL hMφ z y
      exact mul_le_mul (hfb y) (by simpa using hK) (norm_nonneg _) hC0
    · rw [hfs y hy, indicator_of_notMem hy]
      simp
  have hint : Integrable (𝒦.indicator (fun _ => Cg * (Mφ * L * δ))) volume :=
    (integrableOn_const (μ := volume) (s := 𝒦) h𝒦.measure_lt_top.ne).integrable_indicator
      h𝒦.measurableSet
  unfold commK
  rw [← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le hint (ae_of_all _ hpt)
  rw [integral_indicator_const _ h𝒦.measurableSet, smul_eq_mul] at hb
  exact hb

end assembly

section boundTools

variable {k : ℕ}

/-- Auxiliary result `bound_on_box` for the energy inequality. -/
theorem bound_on_box {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : ℝ × E → ℝ}
    (hΦ : Continuous Φ) (s t : ℝ) (K : Set E) (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc s t, ∀ z ∈ K, |Φ (u, z)| ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := s) (b := t)).prod hK).exists_bound_of_continuousOn
    hΦ.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun u hu z hz => ?_⟩
  have h1 : ‖Φ (u, z)‖ ≤ M := hM (u, z) ⟨hu, hz⟩
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (le_max_left _ _)

/-- Auxiliary result `bdd_all_of` for the energy inequality. -/
theorem bdd_all_of {E : Type*} {F : ℝ → E → ℝ} {s t : ℝ} {K : Set E} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ u ∈ Icc s t, ∀ z ∈ K, |F u z| ≤ M)
    (hsupp : ∀ u ∈ Icc s t, ∀ z, z ∉ K → F u z = 0) :
    ∀ u ∈ Icc s t, ∀ z, |F u z| ≤ M := by
  intro u hu z
  by_cases hz : z ∈ K
  · exact hbd u hu z hz
  · rw [hsupp u hu z hz, abs_zero]
    exact hM

/-- Auxiliary result `abs_pow_le_of` for the energy inequality. -/
theorem abs_pow_le_of {G Cg : ℝ} (hG0 : 0 ≤ G) (hGC : G ≤ Cg) (n : ℕ) :
    |G ^ n| ≤ Cg ^ n := by
  rw [abs_pow, abs_of_nonneg hG0]
  exact pow_le_pow_left₀ hG0 hGC n

/-- Auxiliary result `abs_mul4_le` for the energy inequality. -/
theorem abs_mul4_le {a b c d A B C D : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C)
    (hd : |d| ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    |a * b * c * d| ≤ A * B * C * D := by
  rw [abs_mul, abs_mul, abs_mul]
  have h1 : |a| * |b| ≤ A * B := mul_le_mul ha hb (abs_nonneg _) hA
  have h2 : |a| * |b| * |c| ≤ A * B * C :=
    mul_le_mul h1 hc (abs_nonneg _) (mul_nonneg hA hB)
  exact mul_le_mul h2 hd (abs_nonneg _) (mul_nonneg (mul_nonneg hA hB) hC)

/-- Auxiliary result `abs_mul3_le` for the energy inequality. -/
theorem abs_mul3_le {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C)
    (hA : 0 ≤ A) (hB : 0 ≤ B) : |a * b * c| ≤ A * B * C := by
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hA) hc (abs_nonneg _) (mul_nonneg hA hB)

/-- Auxiliary result `abs_add_le_of` for the energy inequality. -/
theorem abs_add_le_of {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
  (abs_add_le a b).trans (add_le_add ha hb)

end boundTools

section mainThm

variable {k : ℕ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The energy inequality for the mollified density** (`δ` fixed). -/
theorem energy_moll (σ : ℝ) (hσ : 0 < σ) (b : (Fin k → Phase) → Fin k → Pos) {Lb : ℝ≥0}
    (hb : LipschitzWith Lb b) (hbx : ∀ z z' : Fin k → Phase, (∀ i, (z i).1 = (z' i).1) → b z = b z')
    (Wf : (Fin k → Phase) → ℝ) (hWm : Measurable Wf) (hW0 : ∀ z, 0 ≤ Wf z) {CW : ℝ} (hWb : ∀ z, Wf z ≤ CW)
    (J : ℝ → Fin k → (Fin k → Phase) → Pos) (hJ : ∀ i, Measurable fun q : ℝ × (Fin k → Phase) => J q.1 i q.2)
    (g : ℝ → (Fin k → Phase) → ℝ) (hg : Measurable fun q : ℝ × (Fin k → Phase) => g q.1 q.2)
    (hg0 : ∀ t z, 0 ≤ g t z) {T : ℝ} (hT : 0 ≤ T) {Cg : ℝ} (𝒦 : Set (Fin k → Phase)) (h𝒦 : IsCompact 𝒦)
    (hgb : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, g t z ≤ Cg) (hgs : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, z ∉ 𝒦 → g t z = 0)
    (w : ℝ → (Fin k → Phase) → ℝ) (hw : ContDiff ℝ 2 fun q : ℝ × (Fin k → Phase) => w q.1 q.2) (hw0 : ∀ t z, 0 < w t z)
    (hJp : ∀ i, ∃ CJ : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∫⁻ z, (‖J t i z‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal CJ)
    (HI : ∀ ψ : (Fin k → Phase) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ∫ z, ψ z * g t z ≤ (∫ z, ψ z * g s z)
          + ∫ u in s..t, ((∫ z, (genK σ ψ z (b z) - Wf z * ψ z) * g u z)
            + ∑ i : Fin k, ∫ z, inner ℝ (J u i z)
                (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)))
    (δ : ℝ) (hδ : 0 < δ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
      ∫ z, mollConv (mollifier δ hδ) (g t) z ^ (256 : ℕ) * w t z
        ≤ (∫ z, mollConv (mollifier δ hδ) (g s) z ^ (256 : ℕ) * w s z)
        + ∫ u in s..t, ((∫ z, mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + (256 / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2))
          + (256 * 255 / (2 * σ) + 256 / 2) * ∑ i : Fin k,
              (∫ z, mollConv (mollifier δ hδ) (g u) z ^ (254 : ℕ) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z)
          - ∫ z, 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * w u z *
              (commK δ hδ (Tfield b) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf y * g u y) z)) := by
  classical
  choose CJ hCJ using hJp
  have hCJ0 : ∀ i, 0 ≤ max (CJ i) 0 := fun i => le_max_right _ _
  have hCJ' : ∀ i, ∀ t ∈ Icc (0:ℝ) T,
      ∫⁻ z, (‖J t i z‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal (max (CJ i) 0) :=
    fun i t ht => (hCJ i t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hs' : s ∈ Icc (0:ℝ) T := ⟨hs, hst.trans htT⟩
  have hu'' : ∀ u ∈ Icc s t, u ∈ Icc (0:ℝ) T := fun u hu => ⟨hs.trans hu.1, hu.2.trans htT⟩
  have hCg0 : 0 ≤ Cg := (hg0 s 0).trans (hgb s hs' 0)
  have hCW0 : 0 ≤ CW := (hW0 0).trans (hWb 0)
  have hWb' : ∀ y, |Wf y| ≤ |CW| := fun y => by
    rw [abs_of_nonneg (hW0 y)]; exact (hWb y).trans (le_abs_self _)
  obtain ⟨CF, hCF⟩ := exists_bound_Fdel_unif σ b hb Wf hWb' δ hδ h𝒦 Cg
    (fun i => max (CJ i) 0) hCJ0
  have hgm : ∀ t, Measurable (g t) := fun t => hg.comp (measurable_const.prodMk measurable_id)
  have hJm : ∀ t i, Measurable (J t i) :=
    fun t i => (hJ i).comp (measurable_const.prodMk measurable_id)
  have hFb : ∀ t ∈ Icc (0:ℝ) T, ∀ z, |Fdel σ b Wf δ hδ (g t) (J t) z| ≤ CF := fun t ht z =>
    hCF (J t) (fun i => hCJ' i t ht) z (g t) (hgm t)
      (fun y => by rw [abs_of_nonneg (hg0 t y)]; exact hgb t ht y) (fun y hy => hgs t ht y hy)
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hFb s hs' 0)
  have hKc : IsCompact (cthickening δ 𝒦) := h𝒦.cthickening
  have hGm : Measurable (fun p : ℝ × (Fin k → Phase) => mollConv (mollifier δ hδ) (g p.1) p.2) :=
    measurable_mollConv_joint δ hδ hg
  have hG0 : ∀ t ∈ Icc (0:ℝ) T, ∀ z, 0 ≤ mollConv (mollifier δ hδ) (g t) z := fun t _ z =>
    mollConv_nonneg_real δ hδ (fun y => hg0 t y) z
  have hGC : ∀ t ∈ Icc (0:ℝ) T, ∀ z, mollConv (mollifier δ hδ) (g t) z ≤ Cg := fun t ht z =>
    mollConv_le_real δ hδ (hgm t) (fun y => hg0 t y) (hgb t ht) z
  have hGs : ∀ t ∈ Icc (0:ℝ) T, ∀ z, z ∉ cthickening δ 𝒦 →
      mollConv (mollifier δ hδ) (g t) z = 0 :=
    fun t ht z hz => mollConv_eq_zero_of_far δ hδ (hgs t ht) hz
  have hGcont : ∀ t ∈ Icc (0:ℝ) T, Continuous (mollConv (mollifier δ hδ) (g t)) := fun t ht =>
    (cont_mollConv_compact δ hδ (hgm t) (C := Cg)
      (fun y => by rw [abs_of_nonneg (hg0 t y)]; exact hgb t ht y) h𝒦 (hgs t ht)).1
  have hwc : Continuous (fun q : ℝ × (Fin k → Phase) => w q.1 q.2) := hw.continuous
  have hwm : Measurable (fun q : ℝ × (Fin k → Phase) => w q.1 q.2) := hwc.measurable
  have hwslice : ∀ u : ℝ, ContDiff ℝ 2 (w u) := fun u => hw.comp (contDiff_const.prodMk contDiff_id)
  have hdwc : Continuous (fun q : ℝ × (Fin k → Phase) => fderiv ℝ (fun r => w r q.2) q.1 1) := by
    have e : (fun q : ℝ × (Fin k → Phase) => fderiv ℝ (fun r => w r q.2) q.1 1)
        = fun q => fderiv ℝ (fun q' : ℝ × (Fin k → Phase) => w q'.1 q'.2) q (1, 0) :=
      funext fun q => fderiv_slice_fst (fun q' : ℝ × (Fin k → Phase) => w q'.1 q'.2) q.1 q.2
        (hw.differentiable (by norm_num) _)
    rw [e]
    exact continuous_joint_dw _ hw
  have hdwu : ∀ u : ℝ, Continuous (fun z => fderiv ℝ (fun r => w r z) u 1) := fun u => by
    have e : (fun z => fderiv ℝ (fun r => w r z) u 1)
        = fun z => fderiv ℝ (fun q' : ℝ × (Fin k → Phase) => w q'.1 q'.2) (u, z) (1, 0) :=
      funext fun z => fderiv_slice_fst (fun q' : ℝ × (Fin k → Phase) => w q'.1 q'.2) u z
        (hw.differentiable (by norm_num) _)
    rw [e]
    exact (continuous_joint_dw _ hw).comp (continuous_const.prodMk continuous_id)
  have hSc := continuous_joint_S (fun q : ℝ × (Fin k → Phase) => w q.1 q.2) hw b hb.continuous σ
  have hQc := continuous_joint_Q (fun q : ℝ × (Fin k → Phase) => w q.1 q.2) hw
    (fun q => hw0 q.1 q.2)
  have hHc : Continuous (fun q : ℝ × (Fin k → Phase) =>
      (fderiv ℝ (fun r => w r q.2) q.1 1 + ∑ i : Fin k, ((inner ℝ (q.2 i).2
          (gradient (fun x => w q.1 (Function.update q.2 i (x, (q.2 i).2))) (q.2 i).1)
        + inner ℝ (b q.2 i) (gradient (fun v => w q.1 (Function.update q.2 i ((q.2 i).1, v)))
          (q.2 i).2)) + σ * Laplacian.laplacian (fun v => w q.1 (Function.update q.2 i ((q.2 i).1, v)))
          (q.2 i).2)) / w q.1 q.2
      + (256 / 2 : ℝ) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w q.1 (Function.update q.2 i ((q.2 i).1, v))))
          (q.2 i).2‖ ^ 2) :=
    ((hdwc.add hSc).div hwc (fun q => (hw0 q.1 q.2).ne')).add
      ((continuous_const : Continuous fun _ : ℝ × (Fin k → Phase) => (256 / 2 : ℝ)).mul hQc)
  have hKc' : IsCompact (cthickening δ 𝒦) := hKc
  obtain ⟨Mw, hMw0, hMw⟩ := bound_on_box hwc s t _ hKc
  obtain ⟨Mdw, hMdw0, hMdw⟩ := bound_on_box hdwc s t _ hKc
  obtain ⟨MH, hMH0, hMH⟩ := bound_on_box hHc s t _ hKc
  -- commutator bound
  obtain ⟨Cc, hCc⟩ := commK_bound δ hδ (T := Tfield b) (L := 1 + (Lb : ℝ))
    (by positivity) (Tfield_lipschitz b hb) h𝒦 (Cg := Cg)
  have hCm : ∀ t ∈ Icc (0:ℝ) T, ∀ z, 0 ≤ mollConv (mollifier δ hδ) (fun y => Wf y * g t y) z ∧
      mollConv (mollifier δ hδ) (fun y => Wf y * g t y) z ≤ CW * Cg := by
    intro t ht z
    have hf0 : ∀ y, 0 ≤ Wf y * g t y := fun y => mul_nonneg (hW0 y) (hg0 t y)
    have hfb : ∀ y, Wf y * g t y ≤ CW * Cg := fun y =>
      mul_le_mul (hWb y) (hgb t ht y) (hg0 t y) hCW0
    exact ⟨mollConv_nonneg_real δ hδ hf0 z, mollConv_le_real δ hδ (hWm.mul (hgm t)) hf0 hfb z⟩
  -- L^256 control of J
  have hKJ' : ∀ i, ∃ K : ℝ, ∀ f : (Fin k → Phase) → Pos, Measurable f →
      (∫⁻ y, (‖f y‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal (max (CJ i) 0)) →
      ∀ z, ‖mollConv (mollifier δ hδ) f z‖ ≤ K :=
    fun i => exists_norm_mollConv_le δ hδ (hCJ0 i)
  choose KJ hKJ using hKJ'
  have ht' : t ∈ Icc (0:ℝ) T := ⟨hs.trans hst, htT⟩
  have hCc0 : 0 ≤ Cc := (abs_nonneg _).trans (hCc (g s) (hgm s)
    (fun y => by rw [abs_of_nonneg (hg0 s y)]; exact hgb s hs' y) (hgs s hs') 0)
  have hGs' : ∀ u ∈ Icc s t, ∀ z, z ∉ cthickening δ 𝒦 → mollConv (mollifier δ hδ) (g u) z = 0 :=
    fun u hu z hz => hGs u (hu'' u hu) z hz
  have hwtc : ∀ t : ℝ, Continuous (fun z : Fin k → Phase => w t z) := fun t =>
    hwc.comp (continuous_const.prodMk continuous_id)
  -- integrability in z of the endpoint terms
  have hAint : ∀ t ∈ Icc (0:ℝ) T,
      Integrable (fun z => mollConv (mollifier δ hδ) (g t) z ^ (256 : ℕ) * w t z) volume := fun t ht =>
    Continuous.integrable_of_hasCompactSupport (((hGcont t ht).pow 256).mul (hwtc t))
      (HasCompactSupport.intro hKc (fun z hz => by simp [hGs t ht z hz]))
  -- X term: measurability, bound, support, interval integrability
  have hXm := ((hGm.pow_const 256).mul hwm).mul hHc.measurable
  have hXbd : ∀ u ∈ Icc s t, ∀ z ∈ cthickening δ 𝒦, |mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + (256 / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2)| ≤ Cg ^ 256 * Mw * MH :=
    fun u hu z hz => abs_mul3_le (abs_pow_le_of (hG0 u (hu'' u hu) z) (hGC u (hu'' u hu) z) 256)
      (hMw u hu z hz) (hMH u hu z hz) (pow_nonneg hCg0 _) hMw0
  have hXsupp : ∀ u ∈ Icc s t, ∀ z, z ∉ cthickening δ 𝒦 → mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + (256 / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2) = 0 :=
    fun u hu z hz => by rw [hGs' u hu z hz]; simp
  have hXi : IntervalIntegrable (fun u => ∫ z, mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + (256 / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2)) volume s t :=
    intervalIntegrable_param_integral (F := fun u z => mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + (256 / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2)) hXm hst hKc
      (bdd_all_of (F := fun u z => mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + (256 / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2)) (mul_nonneg (mul_nonneg (pow_nonneg hCg0 _) hMw0) hMH0)
        hXbd hXsupp) hXsupp
  -- commutator term Y
  have hYm : Measurable (fun q : ℝ × (Fin k → Phase) => (fun u z => 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * w u z *
              (commK δ hδ (Tfield b) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf y * g u y) z)) q.1 q.2) :=
    ((measurable_const.mul (hGm.pow_const 255)).mul hwm).mul
      ((measurable_commK_joint δ hδ (continuous_Tfield hb) hg).add
        (measurable_mollConv_joint δ hδ ((hWm.comp measurable_snd).mul hg)))
  have hYbd : ∀ u ∈ Icc s t, ∀ z ∈ cthickening δ 𝒦,
      |256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * w u z *
              (commK δ hδ (Tfield b) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf y * g u y) z)| ≤ 256 * Cg ^ 255 * Mw * (Cc + CW * Cg) := by
    intro u hu z hz
    have hu0 := hu'' u hu
    have hc : |commK δ hδ (Tfield b) (g u) z| ≤ Cc :=
      hCc (g u) (hgm u) (fun y => by rw [abs_of_nonneg (hg0 u y)]; exact hgb u hu0 y)
        (hgs u hu0) z
    have hm := hCm u hu0 z
    have hsum : |commK δ hδ (Tfield b) (g u) z
        + mollConv (mollifier δ hδ) (fun y => Wf y * g u y) z| ≤ Cc + CW * Cg :=
      abs_add_le_of hc (by rw [abs_of_nonneg hm.1]; exact hm.2)
    have h256 : |256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ)| ≤ 256 * Cg ^ 255 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 256)]
      exact mul_le_mul_of_nonneg_left (abs_pow_le_of (hG0 u hu0 z) (hGC u hu0 z) 255) (by norm_num)
    exact abs_mul3_le h256 (hMw u hu z hz) hsum (mul_nonneg (by norm_num) (pow_nonneg hCg0 _)) hMw0
  have hYsupp : ∀ u ∈ Icc s t, ∀ z, z ∉ cthickening δ 𝒦 → 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * w u z *
              (commK δ hδ (Tfield b) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf y * g u y) z) = 0 :=
    fun u hu z hz => by rw [hGs' u hu z hz]; simp
  have hYi : IntervalIntegrable (fun u => ∫ z, 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * w u z *
              (commK δ hδ (Tfield b) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf y * g u y) z)) volume s t :=
    intervalIntegrable_param_integral (F := fun u z => 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * w u z *
              (commK δ hδ (Tfield b) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf y * g u y) z)) hYm hst hKc
      (bdd_all_of (F := fun u z => 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * w u z *
              (commK δ hδ (Tfield b) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf y * g u y) z))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCg0 _)) hMw0)
          (add_nonneg hCc0 (mul_nonneg hCW0 hCg0)))
        hYbd hYsupp) hYsupp
  -- Z terms (one for each i)
  have hZi : ∀ i : Fin k, IntervalIntegrable (fun u => ∫ z, mollConv (mollifier δ hδ) (g u) z ^ (254 : ℕ) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z) volume s t := by
    intro i
    have hZm : Measurable (fun q : ℝ × (Fin k → Phase) => (fun u z => mollConv (mollifier δ hδ) (g u) z ^ (254 : ℕ) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z) q.1 q.2) :=
      ((hGm.pow_const 254).mul ((measurable_mollConv_joint δ hδ (hJ i)).norm.pow_const 2)).mul hwm
    have hZbd : ∀ u ∈ Icc s t, ∀ z ∈ cthickening δ 𝒦,
        |mollConv (mollifier δ hδ) (g u) z ^ (254 : ℕ) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z| ≤ Cg ^ 254 * KJ i ^ 2 * Mw := by
      intro u hu z hz
      have hu0 := hu'' u hu
      have hN : ‖mollConv (mollifier δ hδ) (J u i) z‖ ≤ KJ i :=
        hKJ i (J u i) (hJm u i) (hCJ' i u hu0) z
      have hN2 : |‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2| ≤ KJ i ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hN 2
      exact abs_mul3_le (abs_pow_le_of (hG0 u hu0 z) (hGC u hu0 z) 254) hN2 (hMw u hu z hz)
        (pow_nonneg hCg0 _) (sq_nonneg _)
    have hZsupp : ∀ u ∈ Icc s t, ∀ z, z ∉ cthickening δ 𝒦 → mollConv (mollifier δ hδ) (g u) z ^ (254 : ℕ) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z = 0 :=
      fun u hu z hz => by rw [hGs' u hu z hz]; simp
    exact intervalIntegrable_param_integral (F := fun u z => mollConv (mollifier δ hδ) (g u) z ^ (254 : ℕ) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z) hZm hst hKc
      (bdd_all_of (F := fun u z => mollConv (mollifier δ hδ) (g u) z ^ (254 : ℕ) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z)
        (mul_nonneg (mul_nonneg (pow_nonneg hCg0 _) (sq_nonneg _)) hMw0)
        hZbd hZsupp) hZsupp
  have hZsum : IntervalIntegrable (fun u => ∑ i : Fin k, ∫ z, mollConv (mollifier δ hδ) (g u) z ^ (254 : ℕ) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z) volume s t := by
    have h := IntervalIntegrable.sum (μ := volume) (a := s) (b := t) (Finset.univ : Finset (Fin k))
      (fun i (_ : i ∈ Finset.univ) => hZi i)
    convert h using 1
    funext u
    simp [Finset.sum_apply]
  have hBi : IntervalIntegrable (fun u => (256 * 255 / (2 * σ) + 256 / 2) * ∑ i : Fin k, ∫ z, mollConv (mollifier δ hδ) (g u) z ^ (254 : ℕ) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z)
      volume s t := hZsum.const_mul _
  have hPsi : IntervalIntegrable (fun u => ((∫ z, mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + (256 / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2))
          + (256 * 255 / (2 * σ) + 256 / 2) * ∑ i : Fin k,
              (∫ z, mollConv (mollifier δ hδ) (g u) z ^ (254 : ℕ) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z)
          - ∫ z, 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * w u z *
              (commK δ hδ (Tfield b) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf y * g u y) z))) volume s t := (hXi.add hBi).sub hYi
  -- the F term (pointwise in z) and its integrability
  have hFm : Measurable (fun q : ℝ × (Fin k → Phase) => (fun u z => 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * Fdel σ b Wf δ hδ (g u) (J u) z * w u z + mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * fderiv ℝ (fun r : ℝ => w r z) u 1) q.1 q.2) :=
    (((measurable_const.mul (hGm.pow_const 255)).mul
        (measurable_Fdel_param σ b hb Wf hWm δ hδ hJ hg)).mul hwm).add
      ((hGm.pow_const 256).mul hdwc.measurable)
  have hFbd : ∀ u ∈ Icc s t, ∀ z ∈ cthickening δ 𝒦,
      |256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * Fdel σ b Wf δ hδ (g u) (J u) z * w u z + mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * fderiv ℝ (fun r : ℝ => w r z) u 1| ≤ 256 * Cg ^ 255 * CF * Mw + Cg ^ 256 * Mdw := by
    intro u hu z hz
    have hu0 := hu'' u hu
    have h1 : |256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * Fdel σ b Wf δ hδ (g u) (J u) z
        * w u z| ≤ 256 * Cg ^ 255 * CF * Mw :=
      abs_mul4_le (by norm_num) (abs_pow_le_of (hG0 u hu0 z) (hGC u hu0 z) 255)
        (hFb u hu0 z) (hMw u hu z hz) (by norm_num) (pow_nonneg hCg0 _) hCF0
    have h2 : |mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * fderiv ℝ (fun r : ℝ => w r z) u 1|
        ≤ Cg ^ 256 * Mdw := by
      rw [abs_mul]
      exact mul_le_mul (abs_pow_le_of (hG0 u hu0 z) (hGC u hu0 z) 256) (hMdw u hu z hz)
        (abs_nonneg _) (pow_nonneg hCg0 _)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hFsupp : ∀ u ∈ Icc s t, ∀ z, z ∉ cthickening δ 𝒦 → 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * Fdel σ b Wf δ hδ (g u) (J u) z * w u z + mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * fderiv ℝ (fun r : ℝ => w r z) u 1 = 0 :=
    fun u hu z hz => by rw [hGs' u hu z hz]; simp
  have hMF0 : 0 ≤ 256 * Cg ^ 255 * CF * Mw + Cg ^ 256 * Mdw :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCg0 _)) hCF0) hMw0)
      (mul_nonneg (pow_nonneg hCg0 _) hMdw0)
  have hFbdAll := bdd_all_of (F := fun u z => 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * Fdel σ b Wf δ hδ (g u) (J u) z * w u z + mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * fderiv ℝ (fun r : ℝ => w r z) u 1) hMF0 hFbd hFsupp
  have hFi : IntervalIntegrable (fun u => ∫ z, 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * Fdel σ b Wf δ hδ (g u) (J u) z * w u z + mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * fderiv ℝ (fun r : ℝ => w r z) u 1) volume s t :=
    intervalIntegrable_param_integral (F := fun u z => 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * Fdel σ b Wf δ hδ (g u) (J u) z * w u z + mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * fderiv ℝ (fun r : ℝ => w r z) u 1) hFm hst hKc hFbdAll hFsupp
  have hFint : Integrable (fun z => ∫ u in s..t, 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * Fdel σ b Wf δ hδ (g u) (J u) z * w u z + mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * fderiv ℝ (fun r : ℝ => w r z) u 1) volume :=
    integrable_interval_z (F := fun q : ℝ × (Fin k → Phase) => (fun u z => 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * Fdel σ b Wf δ hδ (g u) (J u) z * w u z + mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * fderiv ℝ (fun r : ℝ => w r z) u 1) q.1 q.2) hFm hst hKc
      hFbdAll hFsupp
  -- pointwise in z
  have hpt : ∀ z, mollConv (mollifier δ hδ) (g t) z ^ (256 : ℕ) * w t z
      - mollConv (mollifier δ hδ) (g s) z ^ (256 : ℕ) * w s z ≤ ∫ u in s..t, 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * Fdel σ b Wf δ hδ (g u) (J u) z * w u z + mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * fderiv ℝ (fun r : ℝ => w r z) u 1 := by
    intro z
    have h := pow_pointwise σ b hb Wf hWm δ hδ h𝒦 hT g hg hg0 hgb J hJ hFb w hw hw0 HI z hs hst htT
    simp only [rpow_256_nat, rpow_255_nat] at h
    exact h
  have hmono : ∫ z, (mollConv (mollifier δ hδ) (g t) z ^ (256 : ℕ) * w t z
      - mollConv (mollifier δ hδ) (g s) z ^ (256 : ℕ) * w s z)
      ≤ ∫ z, ∫ u in s..t, 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * Fdel σ b Wf δ hδ (g u) (J u) z * w u z + mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * fderiv ℝ (fun r : ℝ => w r z) u 1 :=
    integral_mono ((hAint t ht').sub (hAint s hs')) hFint hpt
  have hfub : ∫ z, ∫ u in s..t, 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * Fdel σ b Wf δ hδ (g u) (J u) z * w u z + mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * fderiv ℝ (fun r : ℝ => w r z) u 1 = ∫ u in s..t, ∫ z, 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * Fdel σ b Wf δ hδ (g u) (J u) z * w u z + mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * fderiv ℝ (fun r : ℝ => w r z) u 1 :=
    fubini_interval (F := fun q : ℝ × (Fin k → Phase) => (fun u z => 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * Fdel σ b Wf δ hδ (g u) (J u) z * w u z + mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * fderiv ℝ (fun r : ℝ => w r z) u 1) q.1 q.2) hFm hst hKc
      hFbdAll hFsupp
  have hu_bd : ∀ u ∈ Icc s t, ∫ z, 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * Fdel σ b Wf δ hδ (g u) (J u) z * w u z + mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * fderiv ℝ (fun r : ℝ => w r z) u 1 ≤ ((∫ z, mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + (256 / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2))
          + (256 * 255 / (2 * σ) + 256 / 2) * ∑ i : Fin k,
              (∫ z, mollConv (mollifier δ hδ) (g u) z ^ (254 : ℕ) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z)
          - ∫ z, 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * w u z *
              (commK δ hδ (Tfield b) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf y * g u y) z)) := by
    intro u hu
    have hu0 := hu'' u hu
    exact perU_bound σ hσ b hb hbx Wf hWm hW0 hWb δ hδ h𝒦 (g u) (hgm u) (hg0 u) (hgb u hu0)
      (hgs u hu0) (J u) (fun i => locallyIntegrable_of_lint (hJm u i) (hCJ0 i) (hCJ' i u hu0))
      (w u) (hwslice u) (hw0 u) (fun z => fderiv ℝ (fun r : ℝ => w r z) u 1) (hdwu u)
  have hu_int : ∫ u in s..t, ∫ z, 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * Fdel σ b Wf δ hδ (g u) (J u) z * w u z + mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * fderiv ℝ (fun r : ℝ => w r z) u 1 ≤ ∫ u in s..t, ((∫ z, mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + (256 / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2))
          + (256 * 255 / (2 * σ) + 256 / 2) * ∑ i : Fin k,
              (∫ z, mollConv (mollifier δ hδ) (g u) z ^ (254 : ℕ) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z)
          - ∫ z, 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * w u z *
              (commK δ hδ (Tfield b) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf y * g u y) z)) :=
    intervalIntegral.integral_mono_on hst hFi hPsi hu_bd
  linarith [hmono, hfub, hu_int, integral_sub (hAint t ht') (hAint s hs')]

end mainThm

end VPFPChaos.Hierarchy
