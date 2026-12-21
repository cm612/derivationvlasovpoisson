module

public import CoulombCutoff.Long.S4Pair.MeasPre
public import CoulombCutoff.Infra.VP.Apriori.Reduction

/-!
# Measurability of `g^τ` at negative times, decomposition (node B.4.10)

Auxiliary to `MeasGlobal.lean`; realises no numbered statement of rev3.  Reduction of
`PairEnv.gP_tau_measurable_neg` to one analytic leaf:
* `PairEnv.measGN_score_neg` (leaf, risk M): for every `T' > 0` the score `ψ_s = ∇_v log g_s` is
  jointly continuous at every `(s, z)` with `s ∈ (-(T'+1), 1)` and bounded on
  `[-(T'+1), 1] × ℝ⁶` (time reversal of `referenceDensity_bounds`, which covers `[-1, T'+1]`);
* `PairEnv.measGN_Ukernel_rep` (proved): a jointly continuous representative of `U^{K^τ}` on any
  window `[a, b] ⊂ (-(T'+1), 1)` (the proof of `PairEnv.measG_Ukernel_rep` with the score facts of
  the leaf in place of those of `referenceDensity_bounds`);
* `PairEnv.measGN_continuous_primP_clamp` (proved): `P^l` is jointly continuous with time clamped
  to `[a, b]`, `-(T'+1) < a ≤ b ≤ 0`, `0 ≤ l < 1` (as `PairEnv.measG_continuous_primP_clamp`).

Main declarations: `PairEnv.measGN_score_neg`, `PairEnv.measGN_Ukernel_rep`,
`PairEnv.measGN_continuous_primP_clamp`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Velocity reflection is an involution. -/
private theorem measGN_reflect_reflect (z : Phase) : phaseReflect (phaseReflect z) = z := by
  simp [phaseReflect_apply]

/-- Reflection preserves the long-datum hypotheses, including Hölder control of the gradient. -/
private theorem measGN_longDatum_reflect {W fin : Phase → ℝ} {n : ℝ} (h : IsLongDatum W n fin) :
    IsLongDatum (W ∘ phaseReflect) n (fin ∘ phaseReflect) := by
  refine ⟨h.n_gt, fun z => h.W_pos _, h.W_contDiff.comp phaseReflect.contDiff,
    integrable_comp_phaseReflect h.W_integrable, ?_, fun z => h.nonneg _,
    integrable_comp_phaseReflect h.integrable, ?_, ?_, ?_, ?_, ?_⟩
  · exact (integral_comp_phaseReflect W).trans h.W_integral
  · exact (integral_comp_phaseReflect fin).trans h.integral_eq_one
  · obtain ⟨C, hC⟩ := h.W_decay
    refine ⟨C, fun z => ?_⟩
    simpa only [phaseReflect_apply, norm_neg, Function.comp_apply] using hC (phaseReflect z)
  · obtain ⟨C, hC⟩ := h.W_grad
    refine ⟨C, fun z => ?_⟩
    change ‖fderiv ℝ (W ∘ phaseReflect) z‖ ≤ C * W (phaseReflect z)
    rw [← norm_iteratedFDeriv_one, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right,
      norm_iteratedFDeriv_one]
    exact hC _
  · obtain ⟨C, hC⟩ := h.W_hess
    exact ⟨C, fun z => by
      rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
      exact hC _⟩
  · intro s hs hs' α hα hα'
    let G : Phase → ℝ := fun z => (fin z / W z) ^ s
    obtain ⟨hG, ⟨C, hC⟩, C', hC'⟩ := h.holder s hs hs' α hα hα'
    change ContDiff ℝ 1 (G ∘ phaseReflect) ∧
      (∃ D : ℝ, ∀ z, |(G ∘ phaseReflect) z| ≤ D ∧ ‖fderiv ℝ (G ∘ phaseReflect) z‖ ≤ D) ∧
      ∃ D : NNReal, HolderWith D α (fderiv ℝ (G ∘ phaseReflect))
    refine ⟨hG.comp phaseReflect.contDiff, ⟨C, fun z => ⟨(hC _).1, ?_⟩⟩, C', ?_⟩
    · rw [← norm_iteratedFDeriv_one, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right,
        norm_iteratedFDeriv_one]
      exact (hC _).2
    · let R : Phase →L[ℝ] Phase := phaseReflect.toContinuousLinearEquiv.toContinuousLinearMap
      have hR : ‖R‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound R zero_le_one fun z => by
        change ‖phaseReflect z‖ ≤ 1 * ‖z‖
        rw [phaseReflect.norm_map, one_mul]
      have hL : LipschitzWith 1 (fun L : Phase →L[ℝ] ℝ => L.comp R) :=
        LipschitzWith.of_dist_le_mul fun A B => by
          rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
            ← ContinuousLinearMap.sub_comp]
          exact ((A - B).opNorm_comp_le R).trans (mul_le_of_le_one_right (norm_nonneg _) hR)
      have hd : ∀ z, fderiv ℝ (G ∘ phaseReflect) z = (fderiv ℝ G (phaseReflect z)).comp R :=
        fun z => phaseReflect.toContinuousLinearEquiv.comp_right_fderiv
      intro x y
      rw [hd, hd]
      calc edist ((fderiv ℝ G (phaseReflect x)).comp R) ((fderiv ℝ G (phaseReflect y)).comp R)
          ≤ edist (fderiv ℝ G (phaseReflect x)) (fderiv ℝ G (phaseReflect y)) := by
            simpa using hL.edist_le_mul (fderiv ℝ G (phaseReflect x)) (fderiv ℝ G (phaseReflect y))
        _ ≤ (C' : ℝ≥0∞) * edist (phaseReflect x) (phaseReflect y) ^ (α : ℝ) :=
          hC'.edist_le _ _
        _ = _ := by rw [phaseReflect.isometry.edist_eq]

/-- Reflection preserves the mollifier hypotheses. -/
private theorem measGN_mollifier_reflect {ϕ : Phase → ℝ} (hϕ : IsMollifier ϕ) :
    IsMollifier (ϕ ∘ phaseReflect) := by
  refine ⟨hϕ.contDiff.comp phaseReflect.contDiff, fun z => hϕ.nonneg _, ?_,
    (integral_comp_phaseReflect ϕ).trans hϕ.integral_eq_one⟩
  intro z hz
  simpa only [phaseReflect_apply, norm_neg] using hϕ.support (phaseReflect z) hz

/-- Mollification commutes with simultaneous reflection of its kernel and datum. -/
private theorem measGN_mollify_reflect (ϕ fin : Phase → ℝ) (h : ℝ) (z : Phase) :
    mollify (ϕ ∘ phaseReflect) h (fin ∘ phaseReflect) z = mollify ϕ h fin (phaseReflect z) := by
  unfold mollify
  rw [← integral_comp_phaseReflect (fun y : Phase =>
    (h ^ 6)⁻¹ * ϕ (h⁻¹ • (phaseReflect z - y)) * fin y)]
  congr 1
  funext y
  simp only [Function.comp_apply, map_smul, map_sub, phaseReflect_apply]

/-- The reflected mollifier uses the same constant. -/
private theorem measGN_mollifierConstant_reflect {ϕ W fin : Phase → ℝ} {Cg : ℝ}
    (h : MollifierConstant ϕ Cg W fin) :
    MollifierConstant (ϕ ∘ phaseReflect) Cg (W ∘ phaseReflect) (fin ∘ phaseReflect) := by
  refine ⟨h.1, fun N hN z => ?_⟩
  rw [measGN_mollify_reflect]
  exact h.2 N hN _

/-- Time and velocity reversal of a global solution. -/
private theorem measGN_sol_reverse {ω : ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) : IsClassicalVPSolution ω (timeReverse f) := by
  have hr := ((isClassicalVPSolution_iff_on_univ ω f).1 hf).timeReverse
  rw [Set.preimage_univ] at hr
  exact (isClassicalVPSolution_iff_on_univ ω _).2 hr

/-- Characteristics under time and velocity reversal. -/
private noncomputable def measGN_reverseFlow (φ : ℝ → ℝ → Phase → Phase) :
    ℝ → ℝ → Phase → Phase :=
  fun s t z => phaseReflect (φ (-s) (-t) (phaseReflect z))

private theorem measGN_char_reverse {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) :
    IsVlasovCharacteristic ω (timeReverse f) (measGN_reverseFlow φ) := by
  refine ⟨fun t z => ?_, fun t z s => ?_⟩
  · rw [measGN_reverseFlow, hφ.self, measGN_reflect_reflect]
  · have h := (hφ.deriv (-t) (phaseReflect z) (-s)).scomp s (hasDerivAt_neg' s)
    have h' : HasDerivAt (fun r => phaseReflect (φ (-r) (-t) (phaseReflect z)))
        (phaseReflect ((-1 : ℝ) • ((φ (-s) (-t) (phaseReflect z)).2,
          selfField ω f (-s) (φ (-s) (-t) (phaseReflect z)).1))) s :=
      phaseReflect.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h
    simpa [measGN_reverseFlow, selfField_timeReverse, neg_one_smul, phaseReflect_apply] using h'

/-- The score is odd under simultaneous time and velocity reversal. -/
private theorem measGN_score_reverse (g : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) :
    score (timeReverse g) t z = -score g (-t) (phaseReflect z) := by
  let R : Pos ≃ₗᵢ[ℝ] Pos := LinearIsometryEquiv.neg ℝ
  let k : Pos → ℝ := fun v => Real.log (g (-t) (z.1, v))
  change (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ (k ∘ R) z.2) =
    -(InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ k (-z.2))
  have hD : fderiv ℝ (k ∘ R) z.2 = (fderiv ℝ k (R z.2)).comp
      R.toContinuousLinearEquiv.toContinuousLinearMap := R.toContinuousLinearEquiv.comp_right_fderiv
  rw [hD]
  rw [← map_neg]
  congr 1
  ext v
  change (fderiv ℝ k (-z.2)) (-v) = -fderiv ℝ k (-z.2) v
  rw [map_neg]

/-- **The score at negative times** (leaf, risk M; node B.4.10): for `T' > 0` there is `C` with
`(s, z) ↦ ψ_s(z) = ∇_v log g_s(z)` continuous at every `(s, z)`, `s ∈ (-(T'+1), 1)`, and
`|ψ_s(z)| ≤ C` for `s ∈ [-(T'+1), 1]`.
Informal proof: time reversal `R(x, v) = (x, -v)`.  `f'_t = f_{-t} ∘ R` is a classical solution
(`IsClassicalVPSolution`: `ρ'_t = ρ_{-t}`, `E'_t = E_{-t}`, the equation by the chain rule, the
field bound on `[-T, T]` is symmetric), `φ'_{s,t} = R ∘ φ_{-s,-t} ∘ R` are its characteristics,
`f'_0 = f_in ∘ R`; the datum `(W ∘ R, n, f_in ∘ R)` is again `IsLongDatum` (`R` is a linear
isometry preserving Lebesgue measure: integrals, `‖∇(W∘R)‖ = ‖∇W‖∘R`,
`LinearIsometry.norm_iteratedFDeriv_comp_right`, the Hölder seminorm of `∇((f_in/W)^s ∘ R)`),
`ϕ ∘ R` is a mollifier and `MollifierConstant (ϕ ∘ R) Cg (W ∘ R) (f_in ∘ R)` holds since
`mollify (ϕ∘R) h (f_in∘R) = (mollify ϕ h f_in) ∘ R` (change of variables `z' ↦ R z'`).  Hence the
reversed reference density is `g'_t = g_{-t} ∘ R` and `ψ'_t = -ψ_{-t} ∘ R`;
`referenceDensity_bounds` for the reversed data with horizon `T'` gives differentiability of
`ψ'` on `(-1, T'+1)` and `|ψ'_t| ≤ C_σ(1) N` on `[-1, T'+1]`, i.e. the claim for
`s ∈ (-(T'+1), 1)`, resp. `[-(T'+1), 1]`. -/
theorem PairEnv.measGN_score_neg {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) {T' : ℝ} (hT' : 0 < T') :
    ∃ Cs : ℝ,
      (∀ s ∈ Ioo (-(T' + 1)) 1, ∀ z : Phase, ContinuousAt
        (fun q : ℝ × Phase => score (referenceDensity ϕ Cg W fin φ N) q.1 q.2) (s, z)) ∧
      ∀ s ∈ Icc (-(T' + 1)) 1, ∀ z : Phase,
        ‖score (referenceDensity ϕ Cg W fin φ N) s z‖ ≤ Cs := by
  let g := referenceDensity ϕ Cg W fin φ N
  let gR := referenceDensity (ϕ ∘ phaseReflect) Cg (W ∘ phaseReflect)
    (fin ∘ phaseReflect) (measGN_reverseFlow φ) N
  have hfR : timeReverse f 0 = fin ∘ phaseReflect := by
    funext z
    simp only [timeReverse, neg_zero, hS.init, Function.comp_apply, phaseReflect_apply]
  have hgR : gR = timeReverse g := by
    funext t z
    change initialReference (ϕ ∘ phaseReflect) Cg (W ∘ phaseReflect) (fin ∘ phaseReflect) N
      (phaseReflect (φ (-0) (-t) (phaseReflect z))) =
      initialReference ϕ Cg W fin N (φ 0 (-t) (phaseReflect z))
    rw [neg_zero]
    unfold initialReference
    simp only [measGN_mollify_reflect, Function.comp_apply, measGN_reflect_reflect]
  have hscore (t : ℝ) (z : Phase) : score g t z = -score gR (-t) (phaseReflect z) := by
    rw [hgR, measGN_score_reverse, neg_neg, measGN_reflect_reflect, neg_neg]
  obtain ⟨_, Cσ, _, hB⟩ := referenceDensity_bounds hD.ω_mem hT'
    (measGN_longDatum_reflect hD.datum) (measGN_mollifier_reflect hD.mollifier)
    (measGN_mollifierConstant_reflect hD.moll_const)
  obtain ⟨_, hd, hb⟩ := hB (timeReverse f) (measGN_sol_reverse hS.sol) hfR
    (measGN_reverseFlow φ) (measGN_char_reverse hS.char) N hS.two_le
  refine ⟨Cσ 1 * (N : ℝ) ^ (1 : ℝ), ?_, ?_⟩
  · intro s hs z
    change ContinuousAt (fun p : ℝ × Phase => score g p.1 p.2) (s, z)
    have he : (fun p : ℝ × Phase => score g p.1 p.2) =
        fun p : ℝ × Phase => -score gR (-p.1) (phaseReflect p.2) := funext fun p => hscore _ _
    rw [he]
    have harg : Continuous (fun p : ℝ × Phase => (-p.1, phaseReflect p.2)) :=
      continuous_fst.neg.prodMk (phaseReflect.continuous.comp continuous_snd)
    have hmem : -s ∈ Ioo (-1 : ℝ) (T' + 1) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hc : ContinuousAt (fun p : ℝ × Phase => score gR p.1 p.2) (-s, phaseReflect z) :=
      (hd (-s) hmem (phaseReflect z)).continuousAt
    exact (hc.comp (f := fun p : ℝ × Phase => (-p.1, phaseReflect p.2))
      (harg.continuousAt (x := (s, z)))).neg
  · intro s hs z
    change ‖score g s z‖ ≤ _
    rw [hscore, norm_neg]
    have hmem : -s ∈ Icc (-1 : ℝ) (T' + 1) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    obtain ⟨_, _, _, _, _, _, _, hbd, _⟩ := hb (-s) hmem
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hbd 1 one_pos (phaseReflect z))

/-- **A jointly continuous representative of `U^{K^τ}` on a negative window** (as
`PairEnv.measG_Ukernel_rep`): for `T' > 0` and `[a, b] ⊂ (-(T'+1), 1)` there is a jointly
continuous `U` with `U^{K^τ}_σ(x, y) = U(σ, x, y)` for `σ ∈ [a, b]` (`PairEnv.measGN_score_neg`;
transport to the base time `0`, `Wabs_continuous`). -/
theorem PairEnv.measGN_Ukernel_rep {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩) {T' a b : ℝ}
    (hT' : 0 < T') (ha1 : -(T' + 1) < a) (hab : a ≤ b) (hb1 : b < 1) :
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
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hD.ω_mem one_pos hD.datum hD.mollifier
    hD.moll_const
  obtain ⟨-, -, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hS.two_le
  obtain ⟨Cs, hψd, hB⟩ := PairEnv.measGN_score_neg hD hS hT'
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
  have h0m : (0 : ℝ) ∈ Icc (-1 : ℝ) (1 + 1) := ⟨by norm_num, by norm_num⟩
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
  have hφc := IsVlasovCharacteristic.continuous hω' hS.sol hS.char
  -- the clamp to `[a, b] ⊂ (-(T' + 1), 1)`
  set cl : ℝ → ℝ := fun s => max a (min b s) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hclm : ∀ s, cl s ∈ Ioo (-(T' + 1)) 1 := fun s => by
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
    have h1 := hψd (cl p.1) (hclm p.1) p.2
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
  have hhb : ∀ s x y, |h s x y| ≤ (Cs + Cs) * BK :=
    fun s x y => abs_hQ_le _ _ (hB (cl s) (Ioo_subset_Icc_self (hclm s))) hτb x y
  refine ⟨Wabs (vlasovMeasure g 0) h ζ, Wabs_continuous (vlasovMeasure g 0) h ζ hc hζc hhb, ?_⟩
  intro u hu x y
  have hcu : cl u = u := hcl_eq u hu
  have huI : u ∈ Ioo (-(T' + 1)) 1 := hcu ▸ hclm u
  have hψu : Continuous (score g u) := continuous_iff_continuousAt.2 fun w =>
    (hψd u huI w).comp (f := fun w : Phase => ((u, w) : ℝ × Phase))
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

/-- **`P^l` is jointly continuous with time clamped to a negative window `[a, b]`** (as
`PairEnv.measG_continuous_primP_clamp`): for `0 ≤ l < 1`, `-(T'+1) < a ≤ b ≤ 0`,
`(t, z, z') ↦ P^l(max a (min t b), z, z')` is continuous. -/
theorem PairEnv.measGN_continuous_primP_clamp {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l < 1) {T' a b : ℝ} (hT' : 0 < T') (ha1 : -(T' + 1) < a) (hab : a ≤ b) (hb0 : b ≤ 0) :
    Continuous (fun p : ℝ × Phase × Phase => e.primP N l (max a (min p.1 b)) p.2.1 p.2.2) := by
  obtain ⟨U, hUc, hU⟩ := e.measGN_Ukernel_rep hD hS he hT' ha1 (b := b + l) (by linarith)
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


end CoulombCutoff
