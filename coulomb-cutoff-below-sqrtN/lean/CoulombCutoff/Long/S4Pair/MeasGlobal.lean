module

public import CoulombCutoff.Long.S4Pair.MeasPre
public import CoulombCutoff.Long.S4Pair.MeasGlobalLeafAux

/-!
# Global-in-time measurability of `g^τ` (node B.4.10)

Auxiliary; realises no numbered statement of rev3.  Reduction of
`PairEnv.gP_tau_measurable_global` (`RAux`) to a negative-time leaf:
* `PairEnv.measG_Ukernel_rep`: `PairEnv.measAux_Ukernel_rep` with an arbitrary window
  `[a, b] ⊂ (-1, T' + 1)`, `T' > 0` arbitrary (`referenceDensity_bounds` holds for every `T' > 0`;
  the dispersion hypothesis of `PairSol`, the only `T`-dependent one, is not used);
* `PairEnv.measG_continuous_primP_clamp`: `P^l` is jointly continuous with time clamped to
  `[a, b]`, `-1 < a ≤ b ≤ T'`;
* `PairEnv.measG_measurable_gP_of_continuous`: `g^l` is measurable once `P^l` is jointly continuous
  (any reparametrisation `c` of the time; `measurable_fderiv_with_param`);
* `PairEnv.gP_tau_measurable_upper`: `(t, y, z) ↦ g^τ_{max(-1/2, t)}(y, z)` is measurable (limit of
  the clamps to `[-1/2, n + 1]`, `measurable_of_tendsto_metrizable`);
* `PairEnv.gP_tau_measurable_neg`: the same for `min(t, -1/2)`, i.e. negative times, where
  `referenceDensity_bounds` gives no bound on the score: limit of the clamps to
  `[-(n+1), -1/2]` (`PairEnv.measGN_continuous_primP_clamp`, `MeasGlobalLeafAux.lean`, whose only
  leaf is the time-reversed score bound `PairEnv.measGN_score_neg`, risk M).

Main declarations: `PairEnv.gP_tau_measurable_upper`, `PairEnv.gP_tau_measurable_neg`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-- **A jointly continuous representative of `U^{K^τ}` on an arbitrary window** (as
`PairEnv.measAux_Ukernel_rep`, whose proof is reused verbatim up to the window): for `T' > 0` and
`[a, b] ⊂ (-1, T' + 1)` there is a jointly continuous `U` with `U^{K^τ}_σ(x, y) = U(σ, x, y)` for
`σ ∈ [a, b]` (`referenceDensity_bounds` with `T'`; transport to the base time `0`,
`Wabs_continuous`). -/
theorem PairEnv.measG_Ukernel_rep {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩) {T' a b : ℝ}
    (hT' : 0 < T') (ha1 : -1 < a) (hab : a ≤ b) (hb1 : b < T' + 1) :
    ∃ U : ℝ → Phase → Phase → ℝ, Continuous (fun p : ℝ × Phase × Phase => U p.1 p.2.1 p.2.2) ∧
      ∀ σ ∈ Icc a b, ∀ x y, e.ctx.Ukernel (e.Ktau N) σ x y = U σ x y := by
  subst he
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε⟩ with he
  have hω' : ω = 1 ∨ ω = -1 := by
    have := hD.ω_mem
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hN0 : (0 : ℝ) < N := by have := hS.two_le; positivity
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hD.ω_mem hT' hD.datum hD.mollifier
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
  have h0m : (0 : ℝ) ∈ Icc (-1 : ℝ) (T' + 1) := ⟨by norm_num, by linarith⟩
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
  have hB : ∀ s ∈ Icc (-1 : ℝ) (T' + 1), ∀ z, ‖score g s z‖ ≤ Cσ 1 * (N : ℝ) ^ (1 : ℝ) :=
    fun s hs z => by
      obtain ⟨-, -, -, -, -, -, -, hscore, -⟩ := hbt s hs
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hscore 1 one_pos z)
  have hφc := IsVlasovCharacteristic.continuous hω' hS.sol hS.char
  -- the clamp to `[a, b] ⊂ (-1, T' + 1)`
  set cl : ℝ → ℝ := fun s => max a (min b s) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hclm : ∀ s, cl s ∈ Ioo (-1 : ℝ) (T' + 1) := fun s => by
    have h1 : a ≤ cl s := le_max_left _ _
    have h2 : cl s ≤ b := max_le hab (min_le_left _ _)
    exact ⟨by linarith, by linarith⟩
  have hcl_eq : ∀ s ∈ Icc a b, cl s = s := fun s hs => by
    simp only [hcl]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  set h : ℝ → Phase → Phase → ℝ := fun s x y => hQ (score g (cl s)) (e.Ktau N) x y with hh
  set ζ : ℝ → Phase → Phase := fun s w => φ (cl s) 0 w with hζ
  have hψc : Continuous fun p : ℝ × Phase => score g (cl p.1) p.2 := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have h1 := (hψd (cl p.1) (hclm p.1) p.2).continuousAt
    exact h1.comp (f := fun p : ℝ × Phase => ((cl p.1, p.2) : ℝ × Phase))
      ((hclc.comp continuous_fst).prodMk continuous_snd).continuousAt
  have hc : Continuous fun p : ℝ × Phase × Phase => h p.1 p.2.1 p.2.2 := by
    simp only [hh, hQ]
    have h1 : Continuous fun p : ℝ × Phase × Phase => score g (cl p.1) p.2.1 :=
      hψc.comp (f := fun p : ℝ × Phase × Phase => ((p.1, p.2.1) : ℝ × Phase)) (by fun_prop)
    have h2 : Continuous fun p : ℝ × Phase × Phase => score g (cl p.1) p.2.2 :=
      hψc.comp (f := fun p : ℝ × Phase × Phase => ((p.1, p.2.2) : ℝ × Phase)) (by fun_prop)
    exact (h1.sub h2).inner (hτc.comp ((continuous_fst.comp (continuous_fst.comp
      continuous_snd)).sub (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have hζc : Continuous fun p : ℝ × Phase => ζ p.1 p.2 :=
    hφc.comp (f := fun p : ℝ × Phase => ((cl p.1, 0, p.2) : ℝ × ℝ × Phase))
      ((hclc.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
  have hhb : ∀ s x y, |h s x y| ≤
      (Cσ 1 * (N : ℝ) ^ (1 : ℝ) + Cσ 1 * (N : ℝ) ^ (1 : ℝ)) * BK :=
    fun s x y => abs_hQ_le _ _ (hB (cl s) (Ioo_subset_Icc_self (hclm s))) hτb x y
  refine ⟨Wabs (vlasovMeasure g 0) h ζ, Wabs_continuous (vlasovMeasure g 0) h ζ hc hζc hhb, ?_⟩
  intro u hu x y
  have hcu : cl u = u := hcl_eq u hu
  have huI : u ∈ Ioo (-1 : ℝ) (T' + 1) := hcu ▸ hclm u
  have hψu : Continuous (score g u) := continuous_iff_continuousAt.2 fun w =>
    (hψd u huI w).continuousAt.comp (f := fun w : Phase => ((u, w) : ℝ × Phase))
      (continuous_const.prodMk continuous_id).continuousAt
  have hpc : Continuous (φ u 0) :=
    hφc.comp (f := fun w : Phase => ((u, 0, w) : ℝ × ℝ × Phase))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hcontr : Continuous fun p : Phase × Phase => hQ (score g u) (e.Ktau N) p.1 p.2 := by
    unfold hQ
    exact ((hψu.comp continuous_fst).sub (hψu.comp continuous_snd)).inner
      (hτc.comp ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)))
  have hm : Measurable fun p : Phase × Phase => hQ (score g u) (e.Ktau N) p.1 p.2 :=
    hcontr.measurable
  show UQ (vlasovMeasure g u) (score g u) (e.Ktau N) x y = Wabs (vlasovMeasure g 0) h ζ u x y
  unfold UQ projFirst projSecond Wabs
  simp only [hh, hζ, hcu]
  rw [← hmap u]
  have e1 : ∀ F : Phase → ℝ, AEStronglyMeasurable F ((vlasovMeasure g 0).map (φ u 0)) →
      ∫ w, F w ∂((vlasovMeasure g 0).map (φ u 0)) = ∫ w, F (φ u 0 w) ∂(vlasovMeasure g 0) :=
    fun F hF => integral_map hpc.aemeasurable hF
  have m1 : AEStronglyMeasurable (fun w => hQ (score g u) (e.Ktau N) w y)
      ((vlasovMeasure g 0).map (φ u 0)) :=
    (hcontr.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have m2 : AEStronglyMeasurable (fun w => hQ (score g u) (e.Ktau N) x w)
      ((vlasovMeasure g 0).map (φ u 0)) :=
    (hcontr.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have m3 : AEStronglyMeasurable (fun w => ∫ w', hQ (score g u) (e.Ktau N) w w'
      ∂((vlasovMeasure g 0).map (φ u 0))) ((vlasovMeasure g 0).map (φ u 0)) := by
    have := hm.stronglyMeasurable.integral_prod_right' (ν := (vlasovMeasure g 0).map (φ u 0))
    exact this.aestronglyMeasurable
  have e4 : ∀ w, ∫ w', hQ (score g u) (e.Ktau N) (φ u 0 w) w'
      ∂((vlasovMeasure g 0).map (φ u 0)) =
      ∫ w', hQ (score g u) (e.Ktau N) (φ u 0 w) (φ u 0 w') ∂(vlasovMeasure g 0) := fun w =>
    e1 (fun w' => hQ (score g u) (e.Ktau N) (φ u 0 w) w')
      ((hcontr.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  rw [e1 _ m1, e1 _ m2, e1 _ m3]
  simp only [e4]

/-- **`P^l` is jointly continuous with time clamped to `[a, b]`** (as
`PairEnv.measAux_continuous_primPB_clamp`): for `0 ≤ l < 1`, `-1 < a ≤ b ≤ T'`,
`(t, z, z') ↦ P^l(max a (min t b), z, z')` is continuous (parametric interval integral of the
representative of `PairEnv.measG_Ukernel_rep` on `[a, b + l]` along the continuous
characteristics). -/
theorem PairEnv.measG_continuous_primP_clamp {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l < 1) {T' a b : ℝ} (hT' : 0 < T') (ha1 : -1 < a) (hab : a ≤ b) (hbT : b ≤ T') :
    Continuous (fun p : ℝ × Phase × Phase => e.primP N l (max a (min p.1 b)) p.2.1 p.2.2) := by
  obtain ⟨U, hUc, hU⟩ := e.measG_Ukernel_rep hD hS he hT' ha1 (b := b + l) (by linarith)
    (by linarith)
  have hφc : Continuous fun p : ℝ × ℝ × Phase => e.φ p.1 p.2.1 p.2.2 :=
    e.measAux_continuous_φ hD hS he
  set cl : ℝ → ℝ := fun t => max a (min t b) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclm : ∀ t, cl t ∈ Icc a b := fun t =>
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  let F : ℝ × Phase × Phase → ℝ → ℝ := fun p s => (1 - s / l) *
    U (cl p.1 + s) (e.φ (cl p.1 + s) (cl p.1) p.2.1) (e.φ (cl p.1 + s) (cl p.1) p.2.2)
  have hFc : Continuous (Function.uncurry F) := by
    have ht : Continuous fun q : (ℝ × Phase × Phase) × ℝ => cl q.1.1 :=
      hclc.comp (continuous_fst.comp continuous_fst)
    have hts : Continuous fun q : (ℝ × Phase × Phase) × ℝ => cl q.1.1 + q.2 :=
      ht.add continuous_snd
    have h1 : Continuous fun q : (ℝ × Phase × Phase) × ℝ =>
        e.φ (cl q.1.1 + q.2) (cl q.1.1) q.1.2.1 :=
      hφc.comp (f := fun q : (ℝ × Phase × Phase) × ℝ =>
        ((cl q.1.1 + q.2, cl q.1.1, q.1.2.1) : ℝ × ℝ × Phase))
        (hts.prodMk (ht.prodMk (continuous_fst.comp (continuous_snd.comp continuous_fst))))
    have h2 : Continuous fun q : (ℝ × Phase × Phase) × ℝ =>
        e.φ (cl q.1.1 + q.2) (cl q.1.1) q.1.2.2 :=
      hφc.comp (f := fun q : (ℝ × Phase × Phase) × ℝ =>
        ((cl q.1.1 + q.2, cl q.1.1, q.1.2.2) : ℝ × ℝ × Phase))
        (hts.prodMk (ht.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst))))
    have h3 := hUc.comp (f := fun q : (ℝ × Phase × Phase) × ℝ =>
        ((cl q.1.1 + q.2, e.φ (cl q.1.1 + q.2) (cl q.1.1) q.1.2.1,
          e.φ (cl q.1.1 + q.2) (cl q.1.1) q.1.2.2) : ℝ × Phase × Phase))
      (hts.prodMk (h1.prodMk h2))
    have hw : Continuous fun q : (ℝ × Phase × Phase) × ℝ => 1 - q.2 / l := by fun_prop
    exact hw.mul h3
  have e1 : (fun p : ℝ × Phase × Phase => e.primP N l (cl p.1) p.2.1 p.2.2) =
      fun p => (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, F p s := by
    funext p
    unfold PairEnv.primP AvgCtx.primPQ
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hl0] at hs
    have := hclm p.1
    have hm : cl p.1 + s ∈ Icc a (b + l) :=
      ⟨by linarith [this.1, hs.1], by linarith [this.2, hs.2]⟩
    show (1 - s / l) * e.ctx.Ukernel (e.Ktau N) (cl p.1 + s) (e.ctx.pathAt (cl p.1) s p.2.1)
      (e.ctx.pathAt (cl p.1) s p.2.2) = F p s
    rw [hU _ hm]
    rfl
  show Continuous fun p : ℝ × Phase × Phase => e.primP N l (cl p.1) p.2.1 p.2.2
  rw [e1]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc 0 l).const_mul _

/-- `g^l = ∇_v P^l` is jointly measurable in `(t, z, z')` along any reparametrisation `c` of the
time for which `P^l` is jointly continuous (`measurable_fderiv_with_param`; as
`PairEnv.measAux_measurable_gP_hP`). -/
theorem PairEnv.measG_measurable_gP_of_continuous (e : PairEnv) {N : ℕ} {l : ℝ} (c : ℝ → ℝ)
    (hP : Continuous fun p : ℝ × Phase × Phase => e.primP N l (c p.1) p.2.1 p.2.2) :
    Measurable (fun p : ℝ × Phase × Phase => e.gP N l (c p.1) p.2.1 p.2.2) := by
  let f : ℝ × Pos × Phase → Pos → ℝ := fun a v => e.primP N l (c a.1) (a.2.1, v) a.2.2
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
  unfold PairEnv.gP gradV
  exact h5

/-- **`g^τ` is jointly measurable for times `≥ -1/2`**: `(t, y, z) ↦ g^τ_{max(-1/2, t)}(y, z)` is
measurable.  It is the pointwise limit (eventually constant in `n`) of the measurable maps
`g^τ_{max(-1/2, min(t, n + 1))}` (`PairEnv.measG_continuous_primP_clamp` with `T' = n + 1`,
`PairEnv.measG_measurable_gP_of_continuous`); `measurable_of_tendsto_metrizable`. -/
theorem PairEnv.gP_tau_measurable_upper {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) :
    Measurable fun p : ℝ × Phase × Phase =>
      (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ : PairEnv).gP N
        (tauLong β κ N) (max (-1 / 2) p.1) p.2.1 p.2.2 := by
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ with he
  have hβ : 1 / 2 ≤ β := hD.β_mem.1
  have hκ : 0 < κ := hD.κ_mem.1
  have hN1' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by have := hS.two_le; omega)
  have hL : 1 < lScale N := Real.one_lt_rpow hN1' (by norm_num)
  have hτ1 : tauLong β κ N < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith [gammaExp_pos hβ hκ])
  have hτ0 : 0 ≤ tauLong β κ N :=
    (Real.rpow_pos_of_pos (by linarith) _).le
  have hG : ∀ m : ℕ, Measurable fun p : ℝ × Phase × Phase =>
      e.gP N (tauLong β κ N) (max (-1 / 2) (min p.1 ((m : ℝ) + 1))) p.2.1 p.2.2 := fun m =>
    e.measG_measurable_gP_of_continuous (fun t => max (-1 / 2) (min t ((m : ℝ) + 1)))
      (e.measG_continuous_primP_clamp hD hS rfl hτ0 hτ1 (T' := (m : ℝ) + 1) (by positivity)
        (by norm_num) (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith) le_rfl)
  refine measurable_of_tendsto_metrizable hG (tendsto_pi_nhds.2 fun p => ?_)
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge p.1
  refine tendsto_atTop_of_eventually_const (i₀ := m₀) fun m hm => ?_
  have h1 : p.1 ≤ (m : ℝ) + 1 := by
    have : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  simp only [min_eq_left h1]

/-- **`g^τ` is jointly measurable for times `≤ -1/2`** (node B.4.10):
`(t, y, z) ↦ g^τ_{min(t, -1/2)}(y, z)` is measurable.  Proof: the pointwise limit (eventually
constant in `n`) of the measurable maps `g^τ_{max(-(n+1), min(t, -1/2))}`
(`PairEnv.measGN_continuous_primP_clamp` with `T' = n + 1`,
`PairEnv.measG_measurable_gP_of_continuous`).  Original informal sketch: as
`PairEnv.gP_tau_measurable_upper` (`measurable_fderiv_with_param` once `P^τ` is jointly continuous;
transport to the base time `0`, `Wabs_continuous`), which needs a locally uniform (in `σ`) bound of
the score `ψ_σ = ∇_v log g_σ` and its joint continuity for `σ < -1`, where
`referenceDensity_bounds` gives nothing (it covers `[-1, T + 1]` only): time reversal of the
long-datum regularity theory (`vp_bounds_long`, `referenceDensity_bounds`) to negative times.
These times are never used (all estimates are at `t ∈ [0, T]`); the leaf only serves the global
statement `PairEnv.gP_tau_measurable_global`. -/
theorem PairEnv.gP_tau_measurable_neg {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) :
    Measurable fun p : ℝ × Phase × Phase =>
      (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ : PairEnv).gP N
        (tauLong β κ N) (min p.1 (-1 / 2)) p.2.1 p.2.2 := by
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ with he
  have hβ : 1 / 2 ≤ β := hD.β_mem.1
  have hκ : 0 < κ := hD.κ_mem.1
  have hN1' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by have := hS.two_le; omega)
  have hL : 1 < lScale N := Real.one_lt_rpow hN1' (by norm_num)
  have hτ1 : tauLong β κ N < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith [gammaExp_pos hβ hκ])
  have hτ0 : 0 ≤ tauLong β κ N :=
    (Real.rpow_pos_of_pos (by linarith) _).le
  have hG : ∀ m : ℕ, Measurable fun p : ℝ × Phase × Phase =>
      e.gP N (tauLong β κ N) (max (-((m : ℝ) + 1)) (min p.1 (-1 / 2))) p.2.1 p.2.2 := fun m =>
    e.measG_measurable_gP_of_continuous (fun t => max (-((m : ℝ) + 1)) (min t (-1 / 2)))
      (e.measGN_continuous_primP_clamp hD hS rfl hτ0 hτ1 (T' := (m : ℝ) + 1) (by positivity)
        (by linarith) (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith) (by norm_num))
  refine measurable_of_tendsto_metrizable hG (tendsto_pi_nhds.2 fun p => ?_)
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (-p.1)
  refine tendsto_atTop_of_eventually_const (i₀ := m₀) fun m hm => ?_
  have h1 : -((m : ℝ) + 1) ≤ min p.1 (-1 / 2) := by
    have : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
    refine le_min (by linarith) (by linarith)
  simp only [max_eq_right h1]

end CoulombCutoff
