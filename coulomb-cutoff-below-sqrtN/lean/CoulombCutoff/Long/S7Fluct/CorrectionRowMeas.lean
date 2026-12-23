module

public import CoulombCutoff.Long.S7Fluct.CorrectionRowShell

/-! # Measurability of fluctuation primitives
Time is clamped only for the continuous representative. The primitives
on the required window are exactly those of the original adjoint.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology
open scoped ENNReal

theorem fluct_Ukernel_rep {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) {Λ : ℝ} {adj : ℝ → Phase → ℝ}
    (hadj : IsAdjointEquation ω f T adj) (hbC : AdjointC2b T Λ adj) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, .score⟩) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l < 1) :
    ∃ U : ℝ → Phase → Phase → ℝ, Continuous (fun p : ℝ × Phase × Phase => U p.1 p.2.1 p.2.2) ∧
      ∀ σ ∈ Icc (0 : ℝ) (T + l), ∀ a b, (fluctCtx e adj).Ukernel (e.Ktau N) σ a b = U σ a b := by
  subst he
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε, .score⟩ with he
  have hT := hD.T_pos
  have hω' : ω = 1 ∨ ω = -1 := by
    have := hD.ω_mem
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hN0 : (0 : ℝ) < N := by have := hS.two_le; positivity
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hD.ω_mem hD.T_pos hD.datum hD.mollifier
    hD.moll_const
  obtain ⟨-, hψd, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hS.two_le
  have htr : ∀ s r z, g s (φ s r z) = g r z := fun s r z => by
    show initialReference ϕ Cg W fin N (φ 0 s (φ s r z)) = initialReference ϕ Cg W fin N (φ 0 r z)
    rw [IsVlasovCharacteristic.comp hω' hS.sol hS.char 0 s r z]
  have hmap : ∀ u, (vlasovMeasure g 0).map (φ u 0) = vlasovMeasure g u := fun u => by
    unfold vlasovMeasure
    rw [map_withDensity_of_measurePreserving
      (IsVlasovCharacteristic.measurePreserving_of_classical hω' hS.sol hS.char u 0)
      (IsVlasovCharacteristic.measurableEmbedding hω' hS.sol hS.char u 0) (S := φ 0 u)
      (fun x => by rw [IsVlasovCharacteristic.comp hω' hS.sol hS.char 0 u 0 x, hS.char.self])]
    congr 1
    funext z
    simp only [Function.comp_apply, htr]
  have h0m : (0 : ℝ) ∈ Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  obtain ⟨-, hpos, hint1, -⟩ := hbt 0 h0m
  have hint : Integrable (g 0) volume := by
    by_contra hni
    rw [integral_undef hni] at hint1
    exact zero_ne_one hint1
  have hprob : IsProbabilityMeasure (vlasovMeasure g 0) := by
    refine ⟨?_⟩
    rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun z => (hpos z).le),
      hint1]
    simp
  have hτ : 0 < tauLong β κ N :=
    Real.rpow_pos_of_pos (fixedCore_lScale_pos (by have := hS.two_le; omega)) _
  have hC₀ := hS.kernel.nonneg_C₀ hε
  have hK0 : Kε 0 = 0 := by
    have := hS.kernel.odd 0
    rw [neg_zero] at this
    have h2 : (2 : ℝ) • Kε 0 = 0 := by rw [two_smul]; nth_rewrite 1 [this]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hKc : Continuous Kε := by
    have : LipschitzWith (Real.toNNReal (C₀ * (cutoffScale β N ^ 3)⁻¹)) Kε :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
        exact (hS.kernel.lipschitz x y).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    exact this.continuous
  have hτc : Continuous (e.Ktau N) := by
    unfold PairEnv.Ktau PairEnv.Kcut kernelCut
    exact (hD.profile.contDiff.continuous.comp (continuous_norm.div_const _)).smul hKc
  set BK := C₀ * (cutoffScale β N ^ 3)⁻¹ * (2 * tauLong β κ N) with hBK
  have hτb : ∀ x, ‖e.Ktau N x‖ ≤ BK := fun x => by
    show ‖χ (‖x‖ / tauLong β κ N) • Kε x‖ ≤ BK
    have hχ := hD.profile.mem_Icc_fixedCore (‖x‖ / tauLong β κ N)
    rcases le_or_gt 2 (‖x‖ / tauLong β κ N) with h2 | h2
    · rw [hD.profile.eq_zero _ h2, zero_smul, norm_zero]
      positivity
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ.1]
      have hx : ‖x‖ ≤ 2 * tauLong β κ N := by
        rw [div_lt_iff₀ hτ] at h2
        linarith
      have h1 := hS.kernel.lipschitz x 0
      rw [hK0, sub_zero, sub_zero] at h1
      calc χ (‖x‖ / tauLong β κ N) * ‖Kε x‖ ≤ 1 * ‖Kε x‖ :=
            mul_le_mul_of_nonneg_right hχ.2 (norm_nonneg _)
        _ ≤ BK := by
          rw [one_mul, hBK]
          exact h1.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  have hB : ∀ s ∈ Icc (-1 : ℝ) (T + 1), ∀ z, ‖vGrad adj s z‖ ≤ Λ :=
    fun s hs z => hbC.norm_vGrad_le_of_mem hs z
  have hjoint : ∀ τ ∈ Ioo (-1 : ℝ) (T+1), ∀ w : Phase,
      ContinuousAt (fun p : ℝ × Phase => vGrad adj p.1 p.2) (τ,w) :=
    fun τ hτ w => (vGrad_differentiableAt_window hD.ω_mem hD.T_pos hD.datum hS.sol hS.init hadj hbC hτ w).continuousAt
  have hφc := IsVlasovCharacteristic.continuous hω' hS.sol hS.char
  -- the clamp to `[0, T + l] ⊂ (-1, T + 1)`
  set a : ℝ := 0 with ha
  set b : ℝ := T + l with hb
  have hab : a ≤ b := by rw [ha, hb]; linarith
  set cl : ℝ → ℝ := fun s => max a (min b s) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hclm : ∀ s, cl s ∈ Ioo (-1 : ℝ) (T + 1) := fun s => by
    have h1 : a ≤ cl s := le_max_left _ _
    have h2 : cl s ≤ b := max_le hab (min_le_left _ _)
    exact ⟨by rw [ha] at h1; linarith, by rw [hb] at h2; linarith⟩
  have hcl_eq : ∀ s ∈ Icc a b, cl s = s := fun s hs => by
    simp only [hcl]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  set h : ℝ → Phase → Phase → ℝ := fun s x y => hQ (vGrad adj (cl s)) (e.Ktau N) x y with hh
  set ζ : ℝ → Phase → Phase := fun s w => φ (cl s) 0 w with hζ
  have hψc : Continuous fun p : ℝ × Phase => vGrad adj (cl p.1) p.2 := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have h1 := (hjoint (cl p.1) (hclm p.1) p.2)
    exact h1.comp (f := fun p : ℝ × Phase => ((cl p.1, p.2) : ℝ × Phase))
      ((hclc.comp continuous_fst).prodMk continuous_snd).continuousAt
  have hc : Continuous fun p : ℝ × Phase × Phase => h p.1 p.2.1 p.2.2 := by
    simp only [hh, hQ]
    have h1 : Continuous fun p : ℝ × Phase × Phase => vGrad adj (cl p.1) p.2.1 :=
      hψc.comp (f := fun p : ℝ × Phase × Phase => ((p.1, p.2.1) : ℝ × Phase)) (by fun_prop)
    have h2 : Continuous fun p : ℝ × Phase × Phase => vGrad adj (cl p.1) p.2.2 :=
      hψc.comp (f := fun p : ℝ × Phase × Phase => ((p.1, p.2.2) : ℝ × Phase)) (by fun_prop)
    exact (h1.sub h2).inner (hτc.comp ((continuous_fst.comp (continuous_fst.comp
      continuous_snd)).sub (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have hζc : Continuous fun p : ℝ × Phase => ζ p.1 p.2 :=
    hφc.comp (f := fun p : ℝ × Phase => ((cl p.1, 0, p.2) : ℝ × ℝ × Phase))
      ((hclc.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
  have hhb : ∀ s x y, |h s x y| ≤
      (Λ + Λ) * BK :=
    fun s x y => abs_hQ_le _ _ (hB (cl s) (Ioo_subset_Icc_self (hclm s))) hτb x y
  refine ⟨Wabs (vlasovMeasure g 0) h ζ, Wabs_continuous (vlasovMeasure g 0) h ζ hc hζc hhb, ?_⟩
  intro u hu x y
  have hcu : cl u = u := hcl_eq u hu
  have huI : u ∈ Ioo (-1 : ℝ) (T + 1) := hcu ▸ hclm u
  have hψu : Continuous (vGrad adj u) := continuous_iff_continuousAt.2 fun w =>
    (hjoint u huI w).comp (f := fun w : Phase => ((u, w) : ℝ × Phase))
      (continuous_const.prodMk continuous_id).continuousAt
  have hpc : Continuous (φ u 0) :=
    hφc.comp (f := fun w : Phase => ((u, 0, w) : ℝ × ℝ × Phase))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hcontr : Continuous fun p : Phase × Phase => hQ (vGrad adj u) (e.Ktau N) p.1 p.2 := by
    unfold hQ
    exact ((hψu.comp continuous_fst).sub (hψu.comp continuous_snd)).inner
      (hτc.comp ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)))
  have hm : Measurable fun p : Phase × Phase => hQ (vGrad adj u) (e.Ktau N) p.1 p.2 :=
    hcontr.measurable
  show UQ (vlasovMeasure g u) (vGrad adj u) (e.Ktau N) x y = Wabs (vlasovMeasure g 0) h ζ u x y
  unfold UQ projFirst projSecond Wabs
  simp only [hh, hζ, hcu]
  rw [← hmap u]
  have e1 : ∀ F : Phase → ℝ, AEStronglyMeasurable F ((vlasovMeasure g 0).map (φ u 0)) →
      ∫ w, F w ∂((vlasovMeasure g 0).map (φ u 0)) = ∫ w, F (φ u 0 w) ∂(vlasovMeasure g 0) :=
    fun F hF => integral_map hpc.aemeasurable hF
  have m1 : AEStronglyMeasurable (fun w => hQ (vGrad adj u) (e.Ktau N) w y)
      ((vlasovMeasure g 0).map (φ u 0)) :=
    (hcontr.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have m2 : AEStronglyMeasurable (fun w => hQ (vGrad adj u) (e.Ktau N) x w)
      ((vlasovMeasure g 0).map (φ u 0)) :=
    (hcontr.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have m3 : AEStronglyMeasurable (fun w => ∫ w', hQ (vGrad adj u) (e.Ktau N) w w'
      ∂((vlasovMeasure g 0).map (φ u 0))) ((vlasovMeasure g 0).map (φ u 0)) := by
    have := hm.stronglyMeasurable.integral_prod_right' (ν := (vlasovMeasure g 0).map (φ u 0))
    exact this.aestronglyMeasurable
  have e4 : ∀ w, ∫ w', hQ (vGrad adj u) (e.Ktau N) (φ u 0 w) w'
      ∂((vlasovMeasure g 0).map (φ u 0)) =
      ∫ w', hQ (vGrad adj u) (e.Ktau N) (φ u 0 w) (φ u 0 w') ∂(vlasovMeasure g 0) := fun w =>
    e1 (fun w' => hQ (vGrad adj u) (e.Ktau N) (φ u 0 w) w')
      ((hcontr.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  rw [e1 _ m1, e1 _ m2, e1 _ m3]
  simp only [e4]


theorem fluct_continuous_primPB_clamp {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) {Λ : ℝ} {adj : ℝ → Phase → ℝ}
    (hadj : IsAdjointEquation ω f T adj) (hbC : AdjointC2b T Λ adj) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, .score⟩) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l < 1) :
    Continuous (fun p : ℝ × Phase × Phase => fluctPrimP e adj N l (clampT T p.1) p.2.1 p.2.2) ∧
      Continuous (fun p : ℝ × Phase × Phase => fluctPrimB e adj N l (clampT T p.1) p.2.1 p.2.2) := by
  obtain ⟨U, hUc, hU⟩ := fluct_Ukernel_rep hD hS hadj hbC e he hl0 hl1
  have hT := hD.T_pos
  have hφc : Continuous fun p : ℝ × ℝ × Phase => e.φ p.1 p.2.1 p.2.2 :=
    e.measAux_continuous_φ hD hS.toObs he
  have hweighted : ∀ w : ℝ → ℝ, Continuous w → Continuous fun p : ℝ × Phase × Phase =>
      ∫ s in (0 : ℝ)..l, w s * (fluctCtx e adj).Ukernel (e.Ktau N) (clampT T p.1 + s)
        ((fluctCtx e adj).pathAt (clampT T p.1) s p.2.1) ((fluctCtx e adj).pathAt (clampT T p.1) s p.2.2) := by
    intro w hw
    let F : ℝ × Phase × Phase → ℝ → ℝ := fun p s => w s *
      U (clampT T p.1 + s) (e.φ (clampT T p.1 + s) (clampT T p.1) p.2.1)
        (e.φ (clampT T p.1 + s) (clampT T p.1) p.2.2)
    have hFc : Continuous (Function.uncurry F) := by
      have ht : Continuous fun q : (ℝ × Phase × Phase) × ℝ => clampT T q.1.1 :=
        (continuous_clampT T).comp (continuous_fst.comp continuous_fst)
      have hts : Continuous fun q : (ℝ × Phase × Phase) × ℝ => clampT T q.1.1 + q.2 :=
        ht.add continuous_snd
      have h1 : Continuous fun q : (ℝ × Phase × Phase) × ℝ =>
          e.φ (clampT T q.1.1 + q.2) (clampT T q.1.1) q.1.2.1 :=
        hφc.comp (f := fun q : (ℝ × Phase × Phase) × ℝ =>
          ((clampT T q.1.1 + q.2, clampT T q.1.1, q.1.2.1) : ℝ × ℝ × Phase))
          (hts.prodMk (ht.prodMk (continuous_fst.comp (continuous_snd.comp continuous_fst))))
      have h2 : Continuous fun q : (ℝ × Phase × Phase) × ℝ =>
          e.φ (clampT T q.1.1 + q.2) (clampT T q.1.1) q.1.2.2 :=
        hφc.comp (f := fun q : (ℝ × Phase × Phase) × ℝ =>
          ((clampT T q.1.1 + q.2, clampT T q.1.1, q.1.2.2) : ℝ × ℝ × Phase))
          (hts.prodMk (ht.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst))))
      have h3 := hUc.comp (f := fun q : (ℝ × Phase × Phase) × ℝ =>
          ((clampT T q.1.1 + q.2, e.φ (clampT T q.1.1 + q.2) (clampT T q.1.1) q.1.2.1,
            e.φ (clampT T q.1.1 + q.2) (clampT T q.1.1) q.1.2.2) : ℝ × Phase × Phase))
        (hts.prodMk (h1.prodMk h2))
      exact (hw.comp continuous_snd).mul h3
    have e1 : (fun p : ℝ × Phase × Phase =>
        ∫ s in (0 : ℝ)..l, w s * (fluctCtx e adj).Ukernel (e.Ktau N) (clampT T p.1 + s)
          ((fluctCtx e adj).pathAt (clampT T p.1) s p.2.1) ((fluctCtx e adj).pathAt (clampT T p.1) s p.2.2)) =
        fun p => ∫ s in (0 : ℝ)..l, F p s := by
      funext p
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hl0] at hs
      have := clampT_mem hT.le p.1
      have hm : clampT T p.1 + s ∈ Icc (0 : ℝ) (T + l) :=
        ⟨by linarith [this.1, hs.1], by linarith [this.2, hs.2]⟩
      show w s * (fluctCtx e adj).Ukernel (e.Ktau N) (clampT T p.1 + s) ((fluctCtx e adj).pathAt (clampT T p.1) s p.2.1)
        ((fluctCtx e adj).pathAt (clampT T p.1) s p.2.2) = F p s
      rw [hU _ hm]
      rfl
    rw [e1]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc 0 l
  constructor
  · have h := (hweighted (fun s => 1 - s / l) (by fun_prop)).const_mul ((N : ℝ)⁻¹)
    exact h
  · have h := (hweighted (fun _ => 1) continuous_const).const_mul (((N : ℝ) * l)⁻¹)
    simp only [one_mul] at h
    exact h

theorem fluct_measurable_gP_hP (e : PairEnv) (adj : ℝ → Phase → ℝ) {N : ℕ} {l T : ℝ}
    (hP : Continuous fun p : ℝ × Phase × Phase => fluctPrimP e adj N l (clampT T p.1) p.2.1 p.2.2) :
    Measurable (fun p : ℝ × Phase × Phase => fluctGP e adj N l (clampT T p.1) p.2.1 p.2.2) ∧
      Measurable (fun p : ℝ × Phase × Phase => fluctHP e adj N l (clampT T p.1) p.2.1 p.2.2) := by
  constructor
  · let f : ℝ × Pos × Phase → Pos → ℝ := fun a v => fluctPrimP e adj N l (clampT T a.1) (a.2.1, v) a.2.2
    have hf : Continuous f.uncurry := by
      have : Continuous fun q : (ℝ × Pos × Phase) × Pos => ((q.1.1, (q.1.2.1, q.2), q.1.2.2) :
          ℝ × Phase × Phase) := by fun_prop
      have h4 := hP.comp this
      simp only [Function.comp_def] at h4
      exact h4
    have h1 := measurable_fderiv_with_param ℝ hf
    have h2 : Measurable fun p : (ℝ × Pos × Phase) × Pos => gradient (f p.1) p.2 := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.measurable.comp h1
    have h3 : Measurable fun p : ℝ × Phase × Phase =>
        (((p.1, p.2.1.1, p.2.2), p.2.1.2) : (ℝ × Pos × Phase) × Pos) := by
      have : Continuous fun p : ℝ × Phase × Phase =>
          (((p.1, p.2.1.1, p.2.2), p.2.1.2) : (ℝ × Pos × Phase) × Pos) := by fun_prop
      exact this.measurable
    have h5 := h2.comp h3
    unfold fluctGP gradV
    exact h5
  · let f : ℝ × Pos × Phase → Pos → ℝ := fun a x => fluctPrimP e adj N l (clampT T a.1) (x, a.2.1) a.2.2
    have hf : Continuous f.uncurry := by
      have : Continuous fun q : (ℝ × Pos × Phase) × Pos => ((q.1.1, (q.2, q.1.2.1), q.1.2.2) :
          ℝ × Phase × Phase) := by fun_prop
      have h4 := hP.comp this
      simp only [Function.comp_def] at h4
      exact h4
    have h1 := measurable_fderiv_with_param ℝ hf
    have h2 : Measurable fun p : (ℝ × Pos × Phase) × Pos => gradient (f p.1) p.2 := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.measurable.comp h1
    have h3 : Measurable fun p : ℝ × Phase × Phase =>
        (((p.1, p.2.1.2, p.2.2), p.2.1.1) : (ℝ × Pos × Phase) × Pos) := by
      have : Continuous fun p : ℝ × Phase × Phase =>
          (((p.1, p.2.1.2, p.2.2), p.2.1.1) : (ℝ × Pos × Phase) × Pos) := by fun_prop
      exact this.measurable
    have h5 := h2.comp h3
    unfold fluctHP gradX
    exact h5


theorem fluct_rowg_continuous {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) {Λ : ℝ} {adj : ℝ → Phase → ℝ}
    (hadj : IsAdjointEquation ω f T adj) (hbC : AdjointC2b T Λ adj) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, .score⟩
    Continuous (fun p : Phase × Phase => fluctPrimP e adj N l t p.1 p.2) ∧
      Continuous (fun p : Phase × Phase => fluctPrimB e adj N l t p.1 p.2) ∧
      Measurable (fun p : Phase × Phase => fluctGP e adj N l t p.1 p.2) ∧
      Measurable (fun p : Phase × Phase => fluctHP e adj N l t p.1 p.2) := by
  intro e
  obtain ⟨h1, h2⟩ := fluct_continuous_primPB_clamp hD hS hadj hbC e rfl hl0 hl1
  obtain ⟨h3, h4⟩ := fluct_measurable_gP_hP e adj h1
  have hc : Continuous fun p : Phase × Phase => ((t, p.1, p.2) : ℝ × Phase × Phase) := by
    fun_prop
  have hct : clampT T t = t := clampT_of_mem ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h1.comp hc
    simpa only [Function.comp_def, hct] using this
  · have := h2.comp hc
    simpa only [Function.comp_def, hct] using this
  · have := h3.comp hc.measurable
    simpa only [Function.comp_def, hct] using this
  · have := h4.comp hc.measurable
    simpa only [Function.comp_def, hct] using this


end CoulombCutoff
