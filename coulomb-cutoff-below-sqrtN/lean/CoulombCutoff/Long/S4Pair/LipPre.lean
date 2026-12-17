module

public import CoulombCutoff.Long.S4Pair.ShortAverage
public import CoulombCutoff.Long.S2Law.RefDensityScore
public import CoulombCutoff.Short.S4Average.Pairs

/-!
# Upstream lemmas for the local-Lipschitz calculus (auxiliary to node B.4.15)

Auxiliary; realises no numbered statement of rev3.  These declarations were moved here, unchanged,
from `FixedCoreDefs` (`fixedCore_lScale_pos`, `IsCutoffProfile.mem_Icc_fixedCore`), `AssemblyAuxFlow` (`IsCutoffKernel.nonneg_C₀`) and `MeasAux`
(`PairEnv.measAux_Ukernel_rep`), so that the `MeasAuxLip*` modules and `ADiffAux` (upstream of
`AssemblyAux`) can use them.

Main declarations: `fixedCore_lScale_pos`, `IsCutoffKernel.nonneg_C₀`, `IsCutoffProfile.mem_Icc_fixedCore`,
`PairEnv.measAux_Ukernel_rep`, `measAux_mLong_mem`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-- `L = N^{1/42} > 0` for `N ≥ 1`. -/
theorem fixedCore_lScale_pos {N : ℕ} (hN : 1 ≤ N) : 0 < lScale N := by
  unfold lScale
  have : (0 : ℝ) < N := by exact_mod_cast hN
  positivity

/-- The Lipschitz constant `C₀` of a cutoff kernel is nonnegative. -/
theorem IsCutoffKernel.nonneg_C₀ {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε)
    (hK : IsCutoffKernel ω ε C₀ Kε) : 0 ≤ C₀ := by
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ : ∃ x : Pos, x ≠ 0 := exists_ne 0
  have h1 := hK.lipschitz x 0
  have h2 : 0 < ‖x - 0‖ := by simpa using hx
  have h3 : C₀ * (ε ^ 3)⁻¹ * ‖x - 0‖ < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h (by positivity)) h2
  linarith [norm_nonneg (Kε x - Kε 0)]

/-- `0 ≤ χ ≤ 1` for a cutoff profile. -/
theorem IsCutoffProfile.mem_Icc_fixedCore {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) (s : ℝ) :
    0 ≤ χ s ∧ χ s ≤ 1 := by
  constructor
  · have h := hχ.antitone (le_max_left s 2)
    rw [hχ.eq_zero _ (le_max_right s 2)] at h
    exact h
  · have h := hχ.antitone (min_le_left s 1)
    rw [hχ.eq_one _ (min_le_right s 1)] at h
    exact h

/-- **A jointly continuous representative of `U^{K^τ}`** (B.2.1; as `continuousOn_Ukernel_char`,
G23): for `0 ≤ l < 1` there is a jointly continuous `W` with `U^{K^τ}_σ(a, b) = W(σ, a, b)` for
`σ ∈ [0, T + l]`.  Transport to the base time `0`: `μ_σ = (φ_{σ,0})_# μ_0` (`g_σ ∘ φ_{σ,0} = g_0`,
volume preservation), so `U_σ = Wabs μ_0 h ζ σ` with `h_σ = h^{K^τ}` for `ψ_{cl σ}` and
`ζ_σ = φ_{cl σ, 0}`, `cl` the clamp to `[0, T + l] ⊂ (-1, T + 1)`; `Wabs_continuous` (dominated
convergence, `|ψ| ≤ C_σ N`, `K^τ` bounded) gives the continuity. -/
theorem PairEnv.measAux_Ukernel_rep {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l < 1) :
    ∃ U : ℝ → Phase → Phase → ℝ, Continuous (fun p : ℝ × Phase × Phase => U p.1 p.2.1 p.2.2) ∧
      ∀ σ ∈ Icc (0 : ℝ) (T + l), ∀ a b, e.ctx.Ukernel (e.Ktau N) σ a b = U σ a b := by
  subst he
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε⟩ with he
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
  have hB : ∀ s ∈ Icc (-1 : ℝ) (T + 1), ∀ z, ‖score g s z‖ ≤ Cσ 1 * (N : ℝ) ^ (1 : ℝ) :=
    fun s hs z => by
      obtain ⟨-, -, -, -, -, -, -, hscore, -⟩ := hbt s hs
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hscore 1 one_pos z)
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
  have huI : u ∈ Ioo (-1 : ℝ) (T + 1) := hcu ▸ hclm u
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

/-- `0 ≤ m < 1` for `N ≥ 2`, `β ≥ 1/2`, `κ > 0` (`m = L^{-e}`, `L = N^{1/42} > 1`,
`e ≥ (21 + 3y)/2 > 0`). -/
theorem measAux_mLong_mem {β κ : ℝ} (hβ : 1 / 2 ≤ β) (hκ : 0 < κ) {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ mLong β κ N ∧ mLong β κ N < 1 := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hL : 1 < lScale N := Real.one_lt_rpow hN1 (by norm_num)
  have he : 0 < eExp β κ := by
    unfold eExp eZero yExp
    have h1 : (21 + 3 * (42 * β - 21)) / 2 ≤
        max (21 - 3 * aStar β / 2) ((21 + 3 * (42 * β - 21)) / 2) := le_max_right _ _
    linarith
  exact ⟨Real.rpow_nonneg (by linarith) _, Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith)⟩

end CoulombCutoff
