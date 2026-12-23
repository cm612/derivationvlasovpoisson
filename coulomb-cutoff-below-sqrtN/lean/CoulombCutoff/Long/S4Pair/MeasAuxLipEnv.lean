module

public import CoulombCutoff.Long.S4Pair.LipPre
public import CoulombCutoff.Long.S4Pair.MeasAuxLipU
public import CoulombCutoff.Long.S4Pair.MeasAuxLipPrim
public import CoulombCutoff.Long.S2Law.RefDensityScore

/-!
# `P^m, P^τ` are locally Lipschitz (auxiliary to node B.2.1)

Auxiliary to `PairEnv.measAuxAe_primP_locLip` (`MeasAuxAe`); realises no numbered statement.
For `0 < l < 1`, `(t, z, z') ↦ P^l(t, z, z')` is locally Lipschitz on `[0, T] × Phase × Phase`:
`U_σ = U^{K^τ}_σ` of the reference density is bounded and Lipschitz in `(a, b)` uniformly in
`σ ∈ [0, T + l]` (`UQ_bdd_lip`; the score is bounded and Lipschitz by `referenceDensity_bounds`,
`K^τ` bounded and Lipschitz), continuous by `measAux_Ukernel_rep`, and
`locLip_timeIntegral` gives the result.

Main declarations: `PairEnv.primP_locLip_Icc_of_lt_one`, `PairEnv.primP_locLip_of_lt_one`.
-/

@[expose] public section

namespace CoulombCutoff

open Set MeasureTheory

/-- A locally Lipschitz function agrees on a set with any function equal to it there. -/
theorem locLipOn_congr {α : Type*} [PseudoMetricSpace α] {S : Set α} {f g : α → ℝ}
    (hf : LocallyLipschitzOn S f) (h : EqOn f g S) : LocallyLipschitzOn S g := by
  intro x hx
  obtain ⟨K, t, ht, hK⟩ := hf hx
  refine ⟨K, t ∩ S, Filter.inter_mem ht self_mem_nhdsWithin, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
  rw [← h hy.2, ← h hz.2]
  exact hK.dist_le_mul y hy.1 z hz.1

/-- A constant multiple of a locally Lipschitz real function is locally Lipschitz. -/
theorem locLipOn_const_mul {α : Type*} [PseudoMetricSpace α] {S : Set α} {f : α → ℝ}
    (hf : LocallyLipschitzOn S f) (c : ℝ) : LocallyLipschitzOn S (fun x => c * f x) := by
  intro x hx
  obtain ⟨K, t, ht, hK⟩ := hf hx
  refine ⟨K * ‖c‖₊, t, ht, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul]
  have := hK.dist_le_mul y hy z hz
  rw [Real.dist_eq] at this
  rw [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]
  nlinarith [abs_nonneg c]

/-- The score of a positive `C²` density is differentiable. -/
theorem score_differentiable {g : ℝ → Phase → ℝ} {t : ℝ} (hC2 : ContDiff ℝ 2 (g t))
    (hp : ∀ z, 0 < g t z) : Differentiable ℝ (score g t) := by
  have hd : Differentiable ℝ (g t) := hC2.differentiable (by norm_num)
  have hdd : Differentiable ℝ (fderiv ℝ (g t)) :=
    (hC2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : score g t = fun y => velocityRiesz ((g t y)⁻¹ • fderiv ℝ (g t) y) :=
    funext fun y => score_eq_toDual_symm_smul (hd y) (hp y)
  rw [e]
  intro y
  exact velocityRiesz.differentiableAt.comp y (((hd y).inv (hp y).ne').smul (hdd y))

/-- `ψ_s` is differentiable on the closed window `[-1, T+1]`, for both observables. -/
theorem PairEnv.psi_slice_differentiable {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) (T + 1)) : Differentiable ℝ (e.ψ s) := by
  subst he
  cases ob with
  | score =>
    obtain ⟨_, _, -, -, _, hEnv⟩ := capEnv_facts hD
    obtain ⟨-, -, -, hC2, hpos, -⟩ := hEnv f φ N Kε .score hS
    exact score_differentiable (hC2 s hs) (hpos s hs)
  | adj b =>
    have hC2 := hS.adm.2.contDiff s hs
    have hd : Differentiable ℝ (b s) := hC2.differentiable (by norm_num)
    have hdd : Differentiable ℝ (fderiv ℝ (b s)) :=
      (hC2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    have h : vGrad b s = fun y => velGrad (fderiv ℝ (b s) y) :=
      funext fun z => vGrad_eq_velGrad_of_differentiableAt (hd z)
    show Differentiable ℝ (vGrad b s)
    rw [h]
    exact fun y => velGrad.differentiableAt.comp y (hdd y)

/-- **`P^l` is locally Lipschitz on the closed interval for `0 < l < 1`** (the content of
`PairEnv.measAuxAe_primP_locLip`; see the module docstring). -/
theorem PairEnv.primP_locLip_Icc_of_lt_one {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩) {l : ℝ} (hl0 : 0 < l)
    (hl1 : l < 1) :
    LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ (univ : Set (Phase × Phase)))
      (fun q : ℝ × Phase × Phase => e.primP N l q.1 q.2.1 q.2.2) := by
  obtain ⟨U, hUc, hU⟩ := e.measAux_Ukernel_rep hD hS he hl0.le hl1
  subst he
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε, ob⟩ with he
  have hT := hD.T_pos
  have hN0 : (0 : ℝ) < N := by have := hS.two_le; positivity
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hτ : 0 < tauLong β κ N :=
    Real.rpow_pos_of_pos (fixedCore_lScale_pos (by have := hS.two_le; omega)) _
  have hC₀ := hS.kernel.nonneg_C₀ hε
  have hK0 : Kε 0 = 0 := by
    have := hS.kernel.odd 0
    rw [neg_zero] at this
    have h2 : (2 : ℝ) • Kε 0 = 0 := by rw [two_smul]; nth_rewrite 1 [this]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hD.ω_mem hD.T_pos hD.datum hD.mollifier
    hD.moll_const
  obtain ⟨-, hψd, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hS.two_le
  obtain ⟨B1, hB1, hpsi⟩ := PairEnv.psi_facts hD hS e he
  -- the kernel `K^τ`
  have hLk : 0 ≤ C₀ * (cutoffScale β N ^ 3)⁻¹ := by positivity
  obtain ⟨BQ, LQ, hBQ0, hLQ0, hQb, hQL⟩ := kernelCut_global_bdd_lip hD.profile hLk
    (fun x y => hS.kernel.lipschitz x y) hK0 hτ
  have hQc : Continuous (e.Ktau N) := by
    refine (LipschitzWith.of_dist_le_mul (K := LQ.toNNReal) fun x y => ?_).continuous
    rw [Real.coe_toNNReal _ hLQ0, dist_eq_norm, dist_eq_norm]
    exact hQL x y
  -- the score
  have hσI : ∀ σ ∈ Icc (0 : ℝ) (T + l), σ ∈ Icc (-1 : ℝ) (T + 1) := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hscore : ∀ σ ∈ Icc (0 : ℝ) (T + l), Differentiable ℝ (e.ψ σ) ∧
      (∀ z, ‖e.ψ σ z‖ ≤ B1) ∧ ∀ z z', ‖e.ψ σ z - e.ψ σ z'‖ ≤ B1 * dist z z' := by
    intro σ hσ
    obtain ⟨h1, h2, h3, -⟩ := hpsi σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    exact ⟨h1, h2, h3⟩
  -- bounds on `U`
  have hUbL : ∀ σ ∈ Icc (0 : ℝ) (T + l), (∀ a b, |U σ a b| ≤ 4 * ((B1 + B1) * BQ)) ∧
      ∀ a a' b b', |U σ a b - U σ a' b'| ≤
        2 * (B1 * BQ + (B1 + B1) * LQ) * (dist a a' + dist b b') := by
    intro σ hσ
    obtain ⟨hd, hb, hL⟩ := hscore σ hσ
    obtain ⟨-, hpos, hint, -⟩ := hbt σ (hσI σ hσ)
    have : IsProbabilityMeasure (vlasovMeasure g σ) :=
      vlasovMeasure_isProbability_of (fun z => (hpos z).le) hint
    have := UQ_bdd_lip (vlasovMeasure g σ) hd.continuous hQc hb hL hQb hQL hLQ0 hB1
    refine ⟨fun a b => ?_, fun a a' b b' => ?_⟩
    · rw [← hU σ hσ a b]; exact this.1 a b
    · rw [← hU σ hσ a b, ← hU σ hσ a' b']; exact this.2 a a' b b'
  have hmain := locLip_timeIntegral_Icc hS.sol hS.char hT hl0
    (U := U) (BU := 4 * ((B1 + B1) * BQ)) (LU := 2 * (B1 * BQ + (B1 + B1) * LQ))
    hUc.continuousOn (fun σ hσ a b => (hUbL σ hσ).1 a b) (fun σ hσ => (hUbL σ hσ).2)
  have hmain' := locLipOn_const_mul hmain (N : ℝ)⁻¹
  refine locLipOn_congr hmain' fun q hq => ?_
  obtain ⟨⟨ht0, htT⟩, -⟩ := hq
  show (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, (1 - s / l) * U (q.1 + s) (φ (q.1 + s) q.1 q.2.1)
      (φ (q.1 + s) q.1 q.2.2) = (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, (1 - s / l) *
      e.ctx.Ukernel (e.Ktau N) (q.1 + s) (e.ctx.pathAt q.1 s q.2.1) (e.ctx.pathAt q.1 s q.2.2)
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hl0.le] at hs
  have hm : q.1 + s ∈ Icc (0 : ℝ) (T + l) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [hU _ hm]
  rfl

/-- **`P^l` is locally Lipschitz for `0 < l < 1`** (the content of
`PairEnv.measAuxAe_primP_locLip`; see the module docstring). -/
theorem PairEnv.primP_locLip_of_lt_one {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩) {l : ℝ} (hl0 : 0 < l)
    (hl1 : l < 1) :
    LocallyLipschitzOn (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase × Phase)))
      (fun q : ℝ × Phase × Phase => e.primP N l q.1 q.2.1 q.2.2) :=
  (e.primP_locLip_Icc_of_lt_one hD hS he hl0 hl1).mono
    (Set.prod_mono Ioo_subset_Icc_self subset_rfl)

end CoulombCutoff
