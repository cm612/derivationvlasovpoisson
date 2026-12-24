module
public import RepulsiveChaos.Restart.Shell.Taylor.RowMean
public import RepulsiveChaos.Restart.Shell.Defs
public import RepulsiveChaos.Likelihood.ShellProof

/-! ST7: the centring row term of the shell kernel is `C²` in the free mark, with bounds
`B Csh r³ / max²` for the first two derivatives. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology ContinuousLinearMap

/-- Norm of the derivative of a function of the first component. -/
lemma norm_iteratedFDeriv_fst_comp {A : Pos → Pos} (hA : ContDiff ℝ 2 A) {n : ℕ} (hn : n ≤ 2)
    (z : Phase) :
    ‖iteratedFDeriv ℝ n (fun y : Phase => A y.1) z‖ ≤ ‖iteratedFDeriv ℝ n A z.1‖ := by
  have h := ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.fst ℝ Pos Pos)
    hA z (i := n) (by exact_mod_cast hn)
  have hfst : ‖ContinuousLinearMap.fst ℝ Pos Pos‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ Pos Pos
  show ‖iteratedFDeriv ℝ n (A ∘ (ContinuousLinearMap.fst ℝ Pos Pos)) z‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _i : Fin n, ‖ContinuousLinearMap.fst ℝ Pos Pos‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hfst
  exact mul_le_of_le_one_right (norm_nonneg _) hp

/-- The real inner product as a bilinear map has norm at most one. -/
lemma norm_innerSL_real_le : ‖(innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one (fun u v => by
    have h : (innerSL ℝ u) v = inner ℝ u v := rfl
    rw [one_mul, h]
    exact norm_inner_le_norm u v)

/-- A product of a bounded `C²` vector field and a bounded `C²` field in the first
component: `C²` with the Leibniz bound `4 Cs B`. -/
lemma norm_iteratedFDeriv_inner_le {Cs B : ℝ} {score : Phase → Pos} {A : Pos → Pos}
    (hs : ContDiff ℝ 2 score) (hA : ContDiff ℝ 2 A) (hCs0 : 0 ≤ Cs)
    (hCs : ∀ i : ℕ, i ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ i score z‖ ≤ Cs)
    (hB : ∀ i : ℕ, i ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ i A x‖ ≤ B) :
    ContDiff ℝ 2 (fun z : Phase => inner ℝ (score z) (A z.1)) ∧
      ∀ n : ℕ, n ≤ 2 → ∀ z : Phase,
        ‖iteratedFDeriv ℝ n (fun z : Phase => inner ℝ (score z) (A z.1)) z‖ ≤ 4 * Cs * B := by
  have hAf : ContDiff ℝ 2 (fun y : Phase => A y.1) := hA.comp contDiff_fst
  refine ⟨hs.inner ℝ hAf, fun n hn z => ?_⟩
  have hL := ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_le_one
    (innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ) hs hAf (x := z) (n := n) (by exact_mod_cast hn)
    norm_innerSL_real_le
  have hfun : (fun y : Phase => (innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ) (score y) (A y.1)) =
      fun z : Phase => inner ℝ (score z) (A z.1) := rfl
  rw [hfun] at hL
  refine hL.trans ?_
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i score z‖ *
        ‖iteratedFDeriv ℝ (n - i) (fun y : Phase => A y.1) z‖ ≤ (n.choose i : ℝ) * (Cs * B) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := hCs i (by omega) z
    have h2 := (norm_iteratedFDeriv_fst_comp hA (n := n - i) (by omega) z).trans
      (hB (n - i) (by omega) z.1)
    calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i score z‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun y : Phase => A y.1) z‖
        = (n.choose i : ℝ) * (‖iteratedFDeriv ℝ i score z‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun y : Phase => A y.1) z‖) := by ring
      _ ≤ (n.choose i : ℝ) * (Cs * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) hCs0) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hsum]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by norm_num) z.1)
  have h2n : (2:ℝ) ^ n ≤ 4 := by
    interval_cases n <;> norm_num
  have hCB : 0 ≤ Cs * B := mul_nonneg hCs0 hB0
  nlinarith

/-- (ST7) The three centring terms of `centredScore f K s` (row means in either slot and the double mean) are `C²` in the free mark with bounds
`≤ B Csh r³/max²` for `n = 0,1,2` WITHOUT negative powers of `r`: substitute `y = x - ζ` in `∫ ⟨s(z) - s(w), K(x - y)⟩ ρ_s(w) dw`, so that all derivatives fall on the smooth
score and density (`f ∈ C⁴`, envelopes of `density_derivatives`, bounds on `score` of `field_score_derivatives`) and `‖K‖_{L¹} ≤ Csh r³/max²`. [R: 150 lines] -/
theorem shell_row_terms_C2 (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (sh : RestartShell), N₀ ≤ N → ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ s ∈ paddedWindow T pad,
        ContDiff ℝ 2 (fun z : Phase => ∫ w, pairScore f sh.kernel s z w ∂markLaw f s) ∧
        ∀ n : ℕ, n ≤ 2 → ∀ z : Phase,
          ‖iteratedFDeriv ℝ n (fun z : Phase => ∫ w, pairScore f sh.kernel s z w ∂markLaw f s) z‖ ≤
            B*sh.r^3/(max sh.r (coreRadius δ N))^2 := by
  refine ⟨|256 * Csh * Cdata ^ 2 * volume.real (Metric.ball (0:Pos) 1) *
      ∫ y : Pos, Real.exp (-cdata * ‖y‖)| + 1, by positivity, 0, ?_⟩
  intro N f φ t sh _ hS s hs
  have hf := hS.data
  obtain ⟨hr0, -, -, hKc, hKodd, hKs, hKb, -⟩ := hS.valid
  have hc : 0 < cdata := hf.c_pos
  have hCd : 0 ≤ Cdata := hf.C_pos.le
  have hM0 : 0 ≤ Csh / (max sh.r (coreRadius δ N)) ^ 2 := by positivity
  have h4 : ContDiffOn ℝ 4 (fun p : ℝ × Phase => f p.1 p.2)
      (paddedWindow T pad ×ˢ (univ : Set Phase)) := hf.smooth
  have hfs : ContDiff ℝ 4 (f s) :=
    h4.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun z => ⟨hs, mem_univ z⟩)
  have hfs2 : ContDiff ℝ 2 (f s) := hfs.of_le (by norm_num)
  have hsc3 : ContDiff ℝ 3 (score f s) :=
    (outer_score_smooth hf).comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun z => ⟨hs, mem_univ z⟩)
  have hs2 : ContDiff ℝ 2 (score f s) := hsc3.of_le (by norm_num)
  have hCs : ∀ i : ℕ, i ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ i (score f s) z‖ ≤ Cdata := by
    intro i hi z
    have h := hf.field_score_derivatives s hs z i (by omega)
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans h
  have hEnv : ∀ z : Phase, Cdata * Real.exp (-cdata * (‖z.1‖ + ‖z.2‖)) ≤
      Cdata * Real.exp (-cdata * ‖z.2‖) := fun z =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
      nlinarith [mul_nonneg hc.le (norm_nonneg z.1)])) hCd
  have hgb : ∀ z : Phase, ‖f s z‖ ≤ Cdata * Real.exp (-cdata * ‖z.2‖) := fun z => by
    have h := hf.density_derivatives s hs z 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at h
    exact h.trans (hEnv z)
  have hgd : ∀ z : Phase, ‖fderiv ℝ (f s) z‖ ≤ Cdata * Real.exp (-cdata * ‖z.2‖) := fun z => by
    have h := hf.density_derivatives s hs z 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at h
    exact h.trans (hEnv z)
  have hgdd : ∀ z : Phase, ‖iteratedFDeriv ℝ 2 (f s) z‖ ≤ Cdata * Real.exp (-cdata * ‖z.2‖) :=
    fun z => (hf.density_derivatives s hs z 2 (by norm_num)).trans (hEnv z)
  have hA := rowConv_scalar_C2 sh.kernel hc hM0 hCd hKc hKb hKs (f s) hfs2 hgb hgd hgdd
  have hprod := norm_iteratedFDeriv_inner_le (Cs := Cdata) hs2 hA.1 hCd hCs
    (fun i hi x => hA.2 i hi x)
  have hfunEq : (fun z : Phase => ∫ w, pairScore f sh.kernel s z w ∂markLaw f s) =
      fun z : Phase => inner ℝ (score f s z) (rowConv sh.kernel scalarRow (f s) z.1) := by
    funext z
    rw [((centredScore_facts hf sh.kernel hKc.measurable hKodd
      ⟨Csh / (max sh.r (coreRadius δ N)) ^ 2, hM0, hKb⟩ s hs).2.1 z).2,
      forceMean_eq_rowConv hf hs sh.kernel z.1]
  rw [hfunEq]
  refine ⟨hprod.1, fun n hn z => ?_⟩
  have hρ : (0:ℝ) ≤ 4 * sh.r := by linarith
  have hV := shell_closedBall_real (0:Pos) hρ
  calc ‖iteratedFDeriv ℝ n (fun z : Phase => inner ℝ (score f s z) (rowConv sh.kernel scalarRow (f s) z.1)) z‖
      ≤ 4 * Cdata * (Csh / (max sh.r (coreRadius δ N)) ^ 2 * Cdata *
          (volume.real (Metric.closedBall (0:Pos) (4 * sh.r)) *
            ∫ y : Pos, Real.exp (-cdata * ‖y‖))) := hprod.2 n hn z
    _ = (256 * Csh * Cdata ^ 2 * volume.real (Metric.ball (0:Pos) 1) *
          ∫ y : Pos, Real.exp (-cdata * ‖y‖)) * sh.r ^ 3 / (max sh.r (coreRadius δ N)) ^ 2 := by
        rw [hV]; ring
    _ ≤ (|256 * Csh * Cdata ^ 2 * volume.real (Metric.ball (0:Pos) 1) *
          ∫ y : Pos, Real.exp (-cdata * ‖y‖)| + 1) * sh.r ^ 3 / (max sh.r (coreRadius δ N)) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [le_abs_self (256 * Csh * Cdata ^ 2 * volume.real (Metric.ball (0:Pos) 1) *
          ∫ y : Pos, Real.exp (-cdata * ‖y‖))]


end RepulsiveChaos
