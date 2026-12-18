module

public import CoulombCutoff.Long.S3Shift.Inverse
public import CoulombCutoff.Long.S3Shift.Quadrows
public import CoulombCutoff.Long.S3Shift.DetAux
public import CoulombCutoff.Long.S3Shift.HShiftAux
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The Jacobian of the change of variables: `eq:det` (rev3 §3.3)

Realises `eq:det` of rev3 (L1020-1036, R3.3.8; node B.3.8): on the image of the good set, with
`S(Z) = Z - (0, d(Z))` (in the new variables), `G_t(Z) = ∏ g_t(z_i)`,
`log [G_t(S Z) det DS(Z) / G_t(Z)] = -∑_{i≠k} h(z_i, z_k) + o(p)`,
`h(z_i, z_k) = ψ_t(z_i)·d_{ik} + div_{v_i} d_{ik}`, and `∫ h(z, y) dμ_t(z) = 0` by integration by
parts. Route: `D_v d` has operator norm `≲ max_i J_i ≪ 1` and squared Hilbert-Schmidt norm
`≲ ∑ J_i²`; higher traces by `eq:quadrows`, the density remainder by `eq:score`.

Lean form:
* `ShiftGood c ...`: the good set of §3.2 (the conclusions of `eq:rowsB` for `B, B^+, J`,
  `eq:quadrows` and `eq:occ`) in the original variables `Z`, with the parameters
  `σ, C_σ, c₀, C₁, C₂` of `rowsB_bound`, `quadrows_bound`;
* `hShift` is `h`; `div_{v_i}` is the trace of `fderiv` in the velocity of the first point;
* `det_expansion`: for `N ≥ N₀(δ)` and a point `Z̃` of the image of the good set (`S(Z̃)` good and
  `max_i |ṽ_i - v_i| ≤ η`, the bound of `velocityChange_exists`), `det DS(Z̃) > 0` and the
  logarithm differs from `-∑_{i≠k} h` by at most `δ p` (`o(p)` read literally: for every `δ > 0`);
  `σ` is small (`σ ≤ σ₀`) so that `C_σ L^σ m M_1 ≪ η`; `S` is `shiftInverse` and `DS` the Fréchet
  derivative on `Config N`; `ContinuousLinearMap.det` is its determinant;
* `hShift_integral_zero`: `∫ h(z, y) dμ_t(z) = 0` for every `y`.
Differs from the paper: `o(p)` is made uniform in the good set; the intermediate bounds on `D_v d`
(operator norm `≲ max J_i`, Hilbert-Schmidt `≲ ∑ J_i²`) are consequences of `shift_domination`
(B.3.3) and are not restated; no cutoff factor is needed on the image (it equals one there,
`velocityChange_exists`).

Proof of `det_expansion` (decomposition, `DetAux.lean`): `det_expansion_core` is the deterministic
statement at one point (`s3Det_det_part`: `det DS = det(1 - D_v d)` by Sylvester and the
log-determinant expansion; `s3Det_density_part`: Taylor for `log g_t`); the row and column sums of
`|D_v d|` at `Z̃` are `≲ (m/ε) B^+_i(Z) ≲ C_σ L^σ m² M_1/ε ≤ C_σ L^{σ - c} ≪ 1` (`s3Det_pair_ball`,
`σ ≤ σ₀ = c/2`), and `|d_i(Z̃)|`, `|D_v d|`-rows are `≲ B^{enl}_i(Z) + J^{enl}_i(Z)`
(`s3Det_pair_enl`), whose squares sum to `≤ L^{-c₀} p`; `|∇_v ψ_t| ≤ C L^{c₀/2}`
(`s3Det_score_lip`).

Main declarations: `ShiftGood`, `hShift`, `det_expansion_core`, `det_expansion`,
`hShift_integral_zero`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The good set of §3.2 in the original variables (rev3 L962-998; B.3.8): `eq:occ` with
constants `C₁, C₂`, the bounds of `eq:rowsB` (for `B, B^+, J`) with `C_σ L^σ` and the exponent
`c₀`, and those of `eq:quadrows` for the enlarged rows `B^{enl}, J^{enl}` (support `|R| ≤ 8m`,
rev3 L959 and L1033-1034: they control the rows at the new points `Z̃`, `|ṽ - v| ≤ η`). -/
def ShiftGood (c : AvgCtx) (β κ Cb σ Cσ c₀ C₁ C₂ t : ℝ) {N : ℕ} (Z : Config N) : Prop :=
  OccupationCondition β C₁ C₂ Z ∧
  (∀ i, c.bRow Cb (cutoffScale β N) (mLong β κ N) t Z i ≤
      Cσ * lScale N ^ σ * (mLong β κ N * M1Long β N)) ∧
  (∀ i, c.bPlusRow Cb (cutoffScale β N) (mLong β κ N) t Z i ≤
      Cσ * lScale N ^ σ * (mLong β κ N * M1Long β N)) ∧
  (∀ i, c.jRow Cb (cutoffScale β N) (mLong β κ N) t Z i ≤
      Cσ * lScale N ^ σ * (mLong β κ N ^ 2 * M1Long β N / cutoffScale β N)) ∧
  (∀ i, c.jRow Cb (cutoffScale β N) (mLong β κ N) t Z i ≤ lScale N ^ (-c₀)) ∧
  (∑ i, (c.bRowEnl Cb (cutoffScale β N) (mLong β κ N) t Z i +
      c.jRowEnl Cb (cutoffScale β N) (mLong β κ N) t Z i) ^ 2 ≤ lScale N ^ (-c₀) * pLong β κ N) ∧
  ∑ i, c.bRowEnl Cb (cutoffScale β N) (mLong β κ N) t Z i ^ 2 ≤ 1

/-- `h(z, y) = ψ_t(z)·d(z, y) + div_v d(z, y)` (rev3 `eq:det`, L1026-1027; B.3.8), `ψ_t = score g t`,
`div_v` the trace of the derivative in the velocity of the first point. -/
noncomputable def hShift (c : AvgCtx) (Kε : Pos → Pos) (g : ℝ → Phase → ℝ) (N : ℕ) (m t : ℝ)
    (z y : Phase) : ℝ :=
  inner ℝ (score g t z) (c.dPair Kε N m t z y) +
    LinearMap.trace ℝ Pos (fderiv ℝ (fun v : Pos => c.dPair Kε N m t (z.1, v) y) z.2).toLinearMap

/-- **Deterministic core of `eq:det`** (rev3 L1026-1034): at a point `Z̃` where every pair map is
differentiable, if the row and column majorants of `|D_v d(Z̃)|` are `≤ 1/4` and `ψ_t` is
`L`-Lipschitz in `v`, then `det DS(Z̃) > 0` and
`|log [G_t(S Z̃) det DS(Z̃)/G_t(Z̃)] + ∑_{i ≠ k} h(z̃_i, z̃_k)| ≤ L ∑_i |d_i(Z̃)|² + 4 ∑_i row_i²`. -/
theorem det_expansion_core (c : AvgCtx) (Kε : Pos → Pos) (g : ℝ → Phase → ℝ) {N : ℕ}
    (m t Lψ : ℝ) (hL : 0 ≤ Lψ) (Zt : Config N) (hg : ∀ z, 0 < g t z)
    (hgd : ∀ x : Pos, Differentiable ℝ fun v : Pos => Real.log (g t (x, v)))
    (hψ : ∀ x v w : Pos, ‖score g t (x, w) - score g t (x, v)‖ ≤ Lψ * ‖w - v‖)
    (hdiff : ∀ i k, i ≠ k → DifferentiableAt ℝ
      (fun p : Phase × Phase => c.dPair Kε N m t p.1 p.2) (Zt i, Zt k))
    (hrow : ∀ i, s3DetRow c Kε m t Zt i ≤ 1 / 4) (hcol : ∀ k, s3DetCol c Kε m t Zt k ≤ 1 / 4) :
    0 < (fderiv ℝ (shiftInverse c Kε m t) Zt).det ∧
      |Real.log ((∏ i, g t (shiftInverse c Kε m t Zt i)) *
            (fderiv ℝ (shiftInverse c Kε m t) Zt).det / ∏ i, g t (Zt i)) +
          ∑ i, ∑ k ∈ Finset.univ.erase i, hShift c Kε g N m t (Zt i) (Zt k)| ≤
        Lψ * ∑ i, ‖velocityShift c Kε m t Zt i‖ ^ 2 + 4 * ∑ i, s3DetRow c Kε m t Zt i ^ 2 := by
  obtain ⟨hdet, hlog⟩ := s3Det_det_part c Kε m t Zt hdiff hrow hcol
  have hdens := s3Det_density_part c Kε g m t Lψ hL Zt hgd hψ
  refine ⟨hdet, ?_⟩
  set D := (fderiv ℝ (shiftInverse c Kε m t) Zt).det with hD
  have hP1 : 0 < ∏ i, g t (shiftInverse c Kε m t Zt i) := Finset.prod_pos fun i _ => hg _
  have hP2 : 0 < ∏ i, g t (Zt i) := Finset.prod_pos fun i _ => hg _
  have hsplit : Real.log ((∏ i, g t (shiftInverse c Kε m t Zt i)) * D / ∏ i, g t (Zt i)) =
      ∑ i, Real.log (g t (shiftInverse c Kε m t Zt i)) + Real.log D -
        ∑ i, Real.log (g t (Zt i)) := by
    rw [Real.log_div (mul_pos hP1 hdet).ne' hP2.ne', Real.log_mul hP1.ne' hdet.ne',
      Real.log_prod (fun i _ => (hg _).ne'), Real.log_prod (fun i _ => (hg _).ne')]
  have hh : ∑ i, ∑ k ∈ Finset.univ.erase i, hShift c Kε g N m t (Zt i) (Zt k) =
      ∑ i, inner ℝ (score g t (Zt i)) (velocityShift c Kε m t Zt i) +
        ∑ i, ∑ k ∈ Finset.univ.erase i,
          LinearMap.trace ℝ Pos (c.dvFst Kε N m t (Zt i) (Zt k)).toLinearMap := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [velocityShift, inner_sum, ← Finset.sum_add_distrib]
    rfl
  rw [hsplit, hh]
  have e : ∑ i, Real.log (g t (shiftInverse c Kε m t Zt i)) + Real.log D -
        ∑ i, Real.log (g t (Zt i)) +
      (∑ i, inner ℝ (score g t (Zt i)) (velocityShift c Kε m t Zt i) +
        ∑ i, ∑ k ∈ Finset.univ.erase i,
          LinearMap.trace ℝ Pos (c.dvFst Kε N m t (Zt i) (Zt k)).toLinearMap) =
      ∑ i, (Real.log (g t (shiftInverse c Kε m t Zt i)) - Real.log (g t (Zt i)) +
        inner ℝ (score g t (Zt i)) (velocityShift c Kε m t Zt i)) +
      (Real.log D + ∑ i, ∑ k ∈ Finset.univ.erase i,
          LinearMap.trace ℝ Pos (c.dvFst Kε N m t (Zt i) (Zt k)).toLinearMap) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add hdens hlog)

/-- **`eq:det`** (rev3 L1020-1036, R3.3.8; B.3.8), at points `Z̃` where every pair map `d_{ik}` is
differentiable (`K_ε` is only Lipschitz; the transfer handles the null set of the other points by
Rademacher, DEVLOG). -/
theorem det_expansion :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ Cb : ℝ, 0 < Cb →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∀ Cσ c₀ C₁ C₂ : ℝ, 0 < c₀ →
    ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Zt : Config N,
      (let c' := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ
       ShiftGood c' β κ Cb σ Cσ c₀ C₁ C₂ t (shiftInverse c' Kε (mLong β κ N) t Zt) →
       (∀ i, ‖(Zt i).2 - (shiftInverse c' Kε (mLong β κ N) t Zt i).2‖ ≤ etaScale β N) →
       (∀ i k, i ≠ k → DifferentiableAt ℝ
          (fun p : Phase × Phase => c'.dPair Kε N (mLong β κ N) t p.1 p.2) (Zt i, Zt k)) →
         0 < ContinuousLinearMap.det (fderiv ℝ (shiftInverse c' Kε (mLong β κ N) t) Zt) ∧
         |Real.log ((∏ i, referenceDensity ϕ Cg W fin φ N t
                (shiftInverse c' Kε (mLong β κ N) t Zt i)) *
              ContinuousLinearMap.det (fderiv ℝ (shiftInverse c' Kε (mLong β κ N) t) Zt) /
              (∏ i, referenceDensity ϕ Cg W fin φ N t (Zt i))) +
            ∑ i, ∑ k ∈ Finset.univ.erase i,
              hShift c' Kε (referenceDensity ϕ Cg W fin φ N) N (mLong β κ N) t (Zt i) (Zt k)| ≤
           δ * pLong β κ N) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  obtain ⟨cL, hcL, HL⟩ := largecost_inequalities hD.beta_mem hD.kappa_mem
  obtain ⟨Kd, hKd, NA, HA⟩ := s3Det_pair_enl ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  obtain ⟨Kl, hKl, NB, HB⟩ := s3Det_pair_ball ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  refine ⟨cL / 2, by positivity, ?_⟩
  intro σ hσ hσle Cσ c₀ C₁ C₂ hc₀ δ hδ
  obtain ⟨Cψ, hCψ, NC, HC⟩ := s3Det_score_lip ω T β c κ W n fin ϕ Cg hD (c₀ / 2) (by positivity)
  obtain ⟨ND, hND⟩ := eventually_le_lScale_rpow (16 * Kl * |Cσ|) (by positivity : 0 < cL / 2)
  obtain ⟨NE, hNE⟩ :=
    eventually_le_lScale_rpow ((Cψ + 4) * Kd ^ 2 / δ) (by positivity : 0 < c₀ / 2)
  refine ⟨max (max NA NB) (max NC (max ND (max NE 1))), ?_⟩
  intro f φ hsol N hN Kε hK t ht Zt
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNA, hNB⟩, hNC, hND', hNE', hN1⟩ := hN
  dsimp only
  intro hgood hη hdiff
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  set m := mLong β κ N with hm_def
  set ε := cutoffScale β N with hε_def
  set Z := shiftInverse cx Kε m t Zt with hZ
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < ε := Real.rpow_pos_of_pos hNp _
  have hm : 0 < m := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
  have hL1 : 1 ≤ lScale N := lScale_one_le hN1
  have hM1 : 0 ≤ M1Long β N := by unfold M1Long; exact Real.rpow_nonneg (by linarith) _
  have hp : 0 ≤ pLong β κ N := by unfold pLong; exact Real.rpow_nonneg (by linarith) _
  obtain ⟨hgpos, hgd, hψ⟩ := HC f φ hsol N hNC t ht
  obtain ⟨-, -, hBp, -, -, hsq, -⟩ := hgood
  -- the pair bounds at the new points
  have hA : ∀ i k, i ≠ k → ‖cx.dPair Kε N m t (Zt i) (Zt k)‖ +
      ‖cx.dvFst Kε N m t (Zt i) (Zt k)‖ + ‖cx.dvSnd Kε N m t (Zt i) (Zt k)‖ ≤
      Kd * (cx.bPairEnl Cb ε N m t (Z i) (Z k) + cx.jPairEnl Cb ε N m t (Z i) (Z k)) :=
    fun i k _ => HA f φ hsol N hNA Kε hK t ht (Z i) (Z k) (Zt i) (Zt k) rfl rfl (hη i) (hη k)
  have hB : ∀ i k, ‖cx.dvFst Kε N m t (Zt i) (Zt k)‖ + ‖cx.dvSnd Kε N m t (Zt i) (Zt k)‖ ≤
      Kl * (m / ε) * cx.bPlusPair Cb ε N m t (Z i) (Z k) :=
    fun i k => HB f φ hsol N hNB Kε hK t ht (Z i) (Z k) (Zt i) (Zt k) rfl rfl (hη i) (hη k)
  -- smallness of the rows and columns
  have hsmall : Kl * (m / ε) * (Cσ * lScale N ^ σ * (m * M1Long β N)) ≤ 1 / 16 := by
    obtain ⟨-, -, h3, -⟩ := HL N hN1
    have e : Kl * (m / ε) * (Cσ * lScale N ^ σ * (m * M1Long β N)) =
        Kl * (Cσ * lScale N ^ σ * (m ^ 2 * M1Long β N / ε)) := by
      field_simp
    rw [e]
    exact s3Det_param_small hL1 hKl (by positivity) h3 hσle (hND N hND')
  have hKm : 0 ≤ Kl * (m / ε) := by positivity
  have hrowB : ∀ i, s3DetRow cx Kε m t Zt i ≤ Kl * (m / ε) * cx.bPlusRow Cb ε m t Z i := by
    intro i
    unfold s3DetRow AvgCtx.bPlusRow
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hB i k
  have hcolB : ∀ k, s3DetCol cx Kε m t Zt k ≤ 2 * (Kl * (m / ε) * cx.bPlusRow Cb ε m t Z k) := by
    intro k
    unfold s3DetCol AvgCtx.bPlusRow
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := hB k i
    have h2 := hB i k
    rw [s3Det_bPlusPair_symm cx Cb ε N m t (Z i) (Z k)] at h2
    linarith [norm_nonneg (cx.dvSnd Kε N m t (Zt k) (Zt i)),
      norm_nonneg (cx.dvFst Kε N m t (Zt i) (Zt k))]
  have hrow : ∀ i, s3DetRow cx Kε m t Zt i ≤ 1 / 4 := fun i =>
    (hrowB i).trans ((mul_le_mul_of_nonneg_left (hBp i) hKm).trans (by linarith))
  have hcol : ∀ k, s3DetCol cx Kε m t Zt k ≤ 1 / 4 := fun k =>
    (hcolB k).trans (by nlinarith [mul_le_mul_of_nonneg_left (hBp k) hKm])
  -- the core
  have hLψ : 0 ≤ Cψ * lScale N ^ (c₀ / 2) := mul_nonneg hCψ (Real.rpow_nonneg (by linarith) _)
  obtain ⟨hdet, hbound⟩ := det_expansion_core cx Kε (referenceDensity ϕ Cg W fin φ N) m t
    (Cψ * lScale N ^ (c₀ / 2)) hLψ Zt hgpos hgd hψ hdiff hrow hcol
  refine ⟨hdet, hbound.trans ?_⟩
  -- the quadratic sums
  have hdi : ∀ i, ‖velocityShift cx Kε m t Zt i‖ ≤
      Kd * (cx.bRowEnl Cb ε m t Z i + cx.jRowEnl Cb ε m t Z i) := by
    intro i
    unfold velocityShift AvgCtx.bRowEnl AvgCtx.jRowEnl
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have := hA i k (Finset.ne_of_mem_erase hk).symm
    linarith [norm_nonneg (cx.dvFst Kε N m t (Zt i) (Zt k)),
      norm_nonneg (cx.dvSnd Kε N m t (Zt i) (Zt k))]
  have hri : ∀ i, s3DetRow cx Kε m t Zt i ≤
      Kd * (cx.bRowEnl Cb ε m t Z i + cx.jRowEnl Cb ε m t Z i) := by
    intro i
    unfold s3DetRow AvgCtx.bRowEnl AvgCtx.jRowEnl
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have := hA i k (Finset.ne_of_mem_erase hk).symm
    linarith [norm_nonneg (cx.dPair Kε N m t (Zt i) (Zt k))]
  have hs1 : ∑ i, ‖velocityShift cx Kε m t Zt i‖ ^ 2 ≤
      Kd ^ 2 * ∑ i, (cx.bRowEnl Cb ε m t Z i + cx.jRowEnl Cb ε m t Z i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hdi i) 2
  have hs2 : ∑ i, s3DetRow cx Kε m t Zt i ^ 2 ≤
      Kd ^ 2 * ∑ i, (cx.bRowEnl Cb ε m t Z i + cx.jRowEnl Cb ε m t Z i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => by positivity) (hri i) 2
  have hS0 : 0 ≤ ∑ i, (cx.bRowEnl Cb ε m t Z i + cx.jRowEnl Cb ε m t Z i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  calc Cψ * lScale N ^ (c₀ / 2) * ∑ i, ‖velocityShift cx Kε m t Zt i‖ ^ 2 +
        4 * ∑ i, s3DetRow cx Kε m t Zt i ^ 2 ≤
      Cψ * lScale N ^ (c₀ / 2) *
          (Kd ^ 2 * ∑ i, (cx.bRowEnl Cb ε m t Z i + cx.jRowEnl Cb ε m t Z i) ^ 2) +
        4 * (Kd ^ 2 * ∑ i, (cx.bRowEnl Cb ε m t Z i + cx.jRowEnl Cb ε m t Z i) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hs1 hLψ) (by linarith)
    _ = (Cψ * lScale N ^ (c₀ / 2) + 4) *
        (Kd ^ 2 * ∑ i, (cx.bRowEnl Cb ε m t Z i + cx.jRowEnl Cb ε m t Z i) ^ 2) := by ring
    _ ≤ δ * pLong β κ N := s3Det_param_final hL1 hp hCψ hδ hc₀ hS0 hsq (hNE N hNE')

/-- **`∫ h(z, y) dμ_t(z) = 0`** (rev3 L1035-1036, R3.3.8; B.3.8): integration by parts in `v`,
since `ψ_t g_t = ∇_v g_t`. -/
theorem hShift_integral_zero :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ y : Phase,
      ∫ z, hShift (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
          (referenceDensity ϕ Cg W fin φ N) N (mLong β κ N) t z y
          ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) = 0 := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀ f φ hsol N hN Kε hK t ht y
  obtain ⟨Cs, Cd, Cρ, Lρ, Hset⟩ := refDensity_setup hD
  have hb := (Hset f φ hsol N hN t ht).1
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set cx := shiftCtx ω χ g f φ with hcx
  rw [hb.integral_vlasovMeasure]
  by_cases hint : Integrable (fun z : Phase => g t z • hShift cx Kε g N (mLong β κ N) t z y)
  swap
  · exact integral_undef hint
  rw [Measure.volume_eq_prod, integral_prod _ (by simpa [Measure.volume_eq_prod] using hint)]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  obtain ⟨⟨K, hKL⟩, MF, hMF⟩ :=
    dPair_slice_lipschitz ω T β c κ W n fin ϕ Cg hD χ hχ C₀ f φ hsol N hN Kε hK t ht x y
  have hGd : ContDiff ℝ 1 (fun v : Pos => g t (x, v)) :=
    (hb.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  exact integral_mul_inner_gradLog_add_trace_eq_zero (G := fun v : Pos => g t (x, v))
    (fun v => hb.pos _) hGd (hb.slice x) (fun v => hb.score_le (x, v)) hKL hMF

end CoulombCutoff
