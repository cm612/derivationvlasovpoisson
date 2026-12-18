module

public import CoulombCutoff.Long.S3Shift.Det
public import CoulombCutoff.Long.S3Shift.Bj
public import CoulombCutoff.Infra.Probability.Laplace
public import CoulombCutoff.Infra.Probability.BernsteinRow
public import CoulombCutoff.Long.S2Law.Disjoint
public import CoulombCutoff.Long.S3Shift.ShiftImageAux
public import CoulombCutoff.Long.S3Shift.Domination
public import CoulombCutoff.Long.S3Shift.HRowAux
public import CoulombCutoff.Long.S3Shift.ExpLinearAux

/-!
# Exponential estimate for the linear term (rev3 §3.3)

Realises the paragraph "We give the exponential estimate for the linear term" of rev3
(L1038-1067, R3.3.9; node B.3.9): choose `b̂ = N^{o(1)} b` dominating `|h|` and put
`H(y, y') = N ∫ b̂(z, y) b̂(z, y') dμ(z)`. On the image we can require
`max_i ∑_{k≠i} H(z_i, z_k) ≪ 1` (Bernstein at the original points); also
`∑_k H(z_k, z_k) ≾ m³/ε² ≪ p`. For any fixed real `c'` the integral of
`exp(c' ∑_{i≠k} h_{ik})` over this image against `G_t` is at most `e^{o(p)}`. Route: Jensen
reduces to two colour classes `I, J` (exponent `4c' ∑_{i∈I, k∈J} h_{ik}`); given `J` the
`X_i = 4c' ∑_{k∈J} h_{ik}` are independent and centred with `|X_i| ≪ 1`;
`e^x ≤ 1 + x + 2x²` (`|x| ≤ 1`, `exp_le_one_add_add_two_mul_sq`, A.I6.11) and `1 + x + 2x² > 0`
(`eq:mgf`); the `I` variables are integrated out giving `exp(C_{c'} ∑_{k,l∈J} H_{kl})`; the
off-diagonal sum has bounded exponential integral by Lemma 10 with `n = ⌈u⌉` (tail `≤ L^{-cu}`);
the diagonal sum is `≪ p`.

Lean form: the paper's claims are separate statements, with `b̂ = C_Λ L^σ (B + J)` (pair
kernels `bPair + jPair`, `σ > 0` small, `C_Λ` a constant) at the new points and its enlargement
`b̂⁺ = C_Λ L^σ (B⁺ + J⁺)` (`bPairEnl + jPairEnl`, support `|R| ≤ 8m`) at the original points:
* `hShift_dominated`: for a suitable `Cb`, `|h(z, y)| ≤ C_Λ L^σ (B + J)(z, y)` (the choice of `b̂`;
  from `eq:score`, `shift_domination`);
* `H_row_bound`: "Bernstein gives the assertion at the original points": with parameter `A` on
  `eq:occ`, `max_i ∑_{k≠i} H⁺(z_i, z_k) ≤ L^{-c₀}` for the enlarged kernel
  `H⁺ = N ∫ b̂⁺ b̂⁺ dμ`; `σ₀` and `c₀` are chosen before `σ ∈ (0, σ₀]` and `C_Λ` (the row sum is
  `≈ C_Λ² L^{2σ} × L^{-c}`, so the bound fails for large `σ`: `b̂ = N^{o(1)} b` is read as "`σ`
  small, chosen after `c₀`");
* `shiftImage_of_good`: "enlarge the majorants at the original points as above": if `Z` is good
  (`ShiftGood`, enlarged `H⁺` rows `≤ L^{-c₀}`) and `Z̃ = (x_i, v_i + d_i(Z̃))` with
  `|ṽ_i - v_i| ≤ η`, then `S(Z̃) = Z` and `Z̃ ∈ ShiftImage` (with exponent `c₀/2`): the reference
  positions move by `O(m η) ≪ ε` for `|s| ≤ m`, so `b̂(z, z̃_i) ≤ 3 b̂⁺(z, z_i)`. This is the link from
  the good set in the original variables to the image used below (G13);
* `H_diag_bound`: `H(z, z) ≤ C L^{σ' + 2σ} m³/(N ε²)` for every `z` and `σ' > 0`, so
  `∑_k H(z_k, z_k) ≲ L^{σ'+2σ} m³/ε²`;
* `exp_linear_term_le`: for every `c' ∈ ℝ`, `δ > 0` and `N ≥ N₀`, the lower integral over the image
  `{Z̃ : S(Z̃) good, |ṽ - v| ≤ η, max_i ∑_{k≠i} H(z̃_i, z̃_k) ≤ L^{-c₀}}` of `exp(c' ∑_{i≠k} h)`
  against `G_t = (g_t dz)^{⊗N}` is at most `e^{δ p}` (`e^{o(p)}`, literally). `|h| ≤ b̂` is a
  hypothesis (it is the definition of `b̂`; satisfiable by `hShift_dominated`).
Differs from the paper: `o(p)` literal; the enlargement is the fixed doubling `4m ↦ 8m` of the
support; D3 (lower integral).

Main declarations: `bHat`, `bHatEnl`, `Hker`, `ShiftImage`, `hShift_dominated`, `H_row_bound`,
`shiftImage_of_good`, `H_diag_bound`, `exp_linear_term_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-- `b̂ = Λ (B + J)`, the majorant of `|h|` (rev3 L1041; B.3.9). -/
noncomputable def bHat (c : AvgCtx) (Cb ε Λ : ℝ) (N : ℕ) (m t : ℝ) (z y : Phase) : ℝ :=
  Λ * (c.bPair Cb ε N m t z y + c.jPair Cb ε N m t z y)

/-- The enlarged majorant `b̂⁺ = Λ (B⁺ + J⁺)` at the original points, support `|R| ≤ 8m`
(rev3 L1045-1046, "enlarge the majorants at the original points as above"; B.3.9). -/
noncomputable def bHatEnl (c : AvgCtx) (Cb ε Λ : ℝ) (N : ℕ) (m t : ℝ) (z y : Phase) : ℝ :=
  Λ * (c.bPairEnl Cb ε N m t z y + c.jPairEnl Cb ε N m t z y)

/-- `H(y, y') = N ∫ b̂(z, y) b̂(z, y') dμ(z)` (rev3 L1041-1042; B.3.9). -/
noncomputable def Hker (μ : Measure Phase) (N : ℕ) (bh : Phase → Phase → ℝ) (y y' : Phase) : ℝ :=
  (N : ℝ) * ∫ z, bh z y * bh z y' ∂μ

/-- The image of the good set (rev3 L1043-1044, L1069; B.3.9): the points `Z̃` of the new variables
with `S(Z̃)` good (`ShiftGood`), `max_i |ṽ_i - v_i| ≤ η` and `max_i ∑_{k≠i} H(z̃_i, z̃_k) ≤ L^{-c₀}`,
`H` built from `b̂ = (C_Λ L^σ)(B + J)` and `μ` ("on the image we can require ..."). Good original
configurations are mapped into it by `shiftImage_of_good`. -/
def ShiftImage (c : AvgCtx) (Kε : Pos → Pos) (μ : Measure Phase) (β κ Cb σ Cσ c₀ C₁ C₂ CΛ t : ℝ)
    (N : ℕ) : Set (Config N) :=
  {Zt | ShiftGood c β κ Cb σ Cσ c₀ C₁ C₂ t (shiftInverse c Kε (mLong β κ N) t Zt) ∧
    (∀ i, ‖(Zt i).2 - (shiftInverse c Kε (mLong β κ N) t Zt i).2‖ ≤ etaScale β N) ∧
    (∀ i, ∑ k ∈ Finset.univ.erase i,
      Hker μ N (bHat c Cb (cutoffScale β N) (CΛ * lScale N ^ σ) N (mLong β κ N) t) (Zt i) (Zt k) ≤
        lScale N ^ (-c₀))}

/-- **`H ≤ 9 H⁺`** (rev3 L1043-1047; B.3.9): if the relative paths of `(z, y₁), (z, y₂)` and
`(z, y₁'), (z, y₂')` differ by at most `ε/4` on `[0, m]` for every `z`, then
`H(y₁, y₂) ≤ 9 H⁺(y₁', y₂')` (`H` from `b̂`, `H⁺` from the enlarged `b̂⁺`; `μ` a probability
measure, jointly continuous characteristics so that `H⁺` has a bounded measurable integrand). -/
theorem Hker_bHat_le_nine (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) {μ : Measure Phase}
    [IsProbabilityMeasure μ] {Cb ε Λ : ℝ} (hCb : 0 ≤ Cb) (hε : 0 < ε) (N : ℕ) {m : ℝ}
    (hm : 0 < m) (hεm : ε ≤ 16 * m) (t : ℝ) (y₁ y₂ y₁' y₂' : Phase)
    (hd₁ : ∀ z : Phase, ∀ s ∈ Set.Icc (0 : ℝ) m,
      ‖c.relPos t (-s) z y₁ - c.relPos t (-s) z y₁'‖ ≤ ε / 4)
    (hd₂ : ∀ z : Phase, ∀ s ∈ Set.Icc (0 : ℝ) m,
      ‖c.relPos t (-s) z y₂ - c.relPos t (-s) z y₂'‖ ≤ ε / 4) :
    Hker μ N (bHat c Cb ε Λ N m t) y₁ y₂ ≤ 9 * Hker μ N (bHatEnl c Cb ε Λ N m t) y₁' y₂' := by
  have hcont : ∀ z y : Phase, Continuous fun s : ℝ => c.relPos t (-s) z y := fun z y =>
    (c.relPos_neg_continuous_joint hφ t y).comp (by fun_prop : Continuous fun s : ℝ => (s, z))
  unfold Hker
  rw [← mul_assoc, mul_comm 9 (N : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
  rw [← integral_const_mul]
  -- the dominating function
  set e : Phase → Phase → ℝ := bHatEnl c Cb ε Λ N m t with he
  set Bd : ℝ := |Λ| * (Cb / N * (m * ε ^ (-(2 : ℝ))) + Cb * m / N * (m * ε ^ (-(3 : ℝ)))) with hBd
  have heb : ∀ z y : Phase, |e z y| ≤ Bd := by
    intro z y
    simp only [he, bHatEnl, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (add_nonneg (c.bPairEnl_nonneg hCb hε.le N hm.le t z y)
      (c.jPairEnl_nonneg hCb hε.le N hm.le t z y))]
    exact add_le_add (c.bPairEnl_le hCb hε N hm.le t z y (hcont z y))
      (c.jPairEnl_le hCb hε N hm.le t z y (hcont z y))
  have hem : ∀ y : Phase, Measurable fun z => e z y := fun y => by
    simp only [he, bHatEnl]
    exact ((c.measurable_bPairEnl hφ Cb ε N hm.le t y).add
      (c.measurable_jPairEnl hφ Cb ε N hm.le t y)).const_mul _
  have hint : Integrable (fun z => 9 * (e z y₁' * e z y₂')) μ := by
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound ((hem y₁').mul (hem y₂')).aestronglyMeasurable (Bd * Bd)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (heb z y₁') (heb z y₂') (abs_nonneg _) ((abs_nonneg _).trans (heb z y₁'))
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => ?_) hint
    (Filter.Eventually.of_forall fun z => ?_)
  · simp only [bHat]
    have : Λ * (c.bPair Cb ε N m t z y₁ + c.jPair Cb ε N m t z y₁) *
        (Λ * (c.bPair Cb ε N m t z y₂ + c.jPair Cb ε N m t z y₂)) =
        (Λ * Λ) * ((c.bPair Cb ε N m t z y₁ + c.jPair Cb ε N m t z y₁) *
          (c.bPair Cb ε N m t z y₂ + c.jPair Cb ε N m t z y₂)) := by ring
    show 0 ≤ _
    rw [this]
    exact mul_nonneg (mul_self_nonneg _) (mul_nonneg
      (add_nonneg (c.bPair_nonneg hCb hε.le N hm.le t _ _) (c.jPair_nonneg hCb hε.le N hm.le t _ _))
      (add_nonneg (c.bPair_nonneg hCb hε.le N hm.le t _ _) (c.jPair_nonneg hCb hε.le N hm.le t _ _)))
  · have h1 := c.pair_le_three_enl hCb hε N hm hεm t z y₁ z y₁' (hcont z y₁) (hcont z y₁')
      (hd₁ z)
    have h2 := c.pair_le_three_enl hCb hε N hm hεm t z y₂ z y₂' (hcont z y₂) (hcont z y₂')
      (hd₂ z)
    have a1 := add_nonneg (c.bPair_nonneg hCb hε.le N hm.le t z y₁)
      (c.jPair_nonneg hCb hε.le N hm.le t z y₁)
    have a2 := add_nonneg (c.bPair_nonneg hCb hε.le N hm.le t z y₂)
      (c.jPair_nonneg hCb hε.le N hm.le t z y₂)
    have b1 := add_nonneg (c.bPairEnl_nonneg hCb hε.le N hm.le t z y₁')
      (c.jPairEnl_nonneg hCb hε.le N hm.le t z y₁')
    have b2 := add_nonneg (c.bPairEnl_nonneg hCb hε.le N hm.le t z y₂')
      (c.jPairEnl_nonneg hCb hε.le N hm.le t z y₂')
    have key := mul_le_mul h1 h2 a2 (by positivity)
    simp only [bHat, he, bHatEnl]
    show Λ * _ * (Λ * _) ≤ 9 * (Λ * _ * (Λ * _))
    have e1 : Λ * (c.bPair Cb ε N m t z y₁ + c.jPair Cb ε N m t z y₁) *
        (Λ * (c.bPair Cb ε N m t z y₂ + c.jPair Cb ε N m t z y₂)) =
        (Λ * Λ) * ((c.bPair Cb ε N m t z y₁ + c.jPair Cb ε N m t z y₁) *
          (c.bPair Cb ε N m t z y₂ + c.jPair Cb ε N m t z y₂)) := by ring
    have e2 : 9 * (Λ * (c.bPairEnl Cb ε N m t z y₁' + c.jPairEnl Cb ε N m t z y₁') *
        (Λ * (c.bPairEnl Cb ε N m t z y₂' + c.jPairEnl Cb ε N m t z y₂'))) =
        (Λ * Λ) * (3 * (c.bPairEnl Cb ε N m t z y₁' + c.jPairEnl Cb ε N m t z y₁') *
          (3 * (c.bPairEnl Cb ε N m t z y₂' + c.jPairEnl Cb ε N m t z y₂'))) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left key (mul_self_nonneg _)

/-- **Choice of `b̂`** (rev3 L1041; B.3.9): for suitable `Cb`, `|h| ≤ C_Λ L^σ (B + J)`. -/
theorem hShift_dominated :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ : ℝ,
    ∃ Cb : ℝ, 0 < Cb ∧ ∀ σ : ℝ, 0 < σ → ∃ CΛ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z y : Phase,
      |hShift (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
          (referenceDensity ϕ Cg W fin φ N) N (mLong β κ N) t z y| ≤
        bHat (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Cb (cutoffScale β N)
          (CΛ * lScale N ^ σ) N (mLong β κ N) t z y := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀
  obtain ⟨Cb₀, N₀, hdom⟩ := shift_domination ω T β c κ W n fin ϕ Cg hD χ hχ C₀
  obtain ⟨C, Cσ, Csα, hR⟩ :=
    referenceDensity_bounds hD.sign hD.time_pos hD.datum hD.mollifier hD.mollifierConstant
  refine ⟨max Cb₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro σ hσ
  refine ⟨max |Cσ (σ / 42)| 3, max N₀ 2, ?_⟩
  intro f φ hsol N hN Kε hK t ht z y
  have hN1 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hNp _
  have hm : 0 < mLong β κ N := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
  have hL : 1 ≤ lScale N := lScale_one_le (by omega)
  have hL0 : 0 < lScale N := by linarith
  obtain ⟨-, -, hRt⟩ := hR f hsol.solution hsol.initial φ hsol.characteristic N hN2
  obtain ⟨-, -, -, -, -, -, -, hscore, -⟩ := hRt t ⟨by linarith [ht.1, hD.time_pos],
    by linarith [ht.2, hD.time_pos]⟩
  have hψ : ‖score (referenceDensity ϕ Cg W fin φ N) t z‖ ≤ |Cσ (σ / 42)| * lScale N ^ σ := by
    have h1 := (hscore (σ / 42) (by positivity) z)
    have h2 : (N : ℝ) ^ (σ / 42) = lScale N ^ σ := by
      rw [lScale, ← Real.rpow_mul hNp.le]; congr 1; ring
    rw [h2] at h1
    have h3 := (norm_nonneg (fderiv ℝ (score (referenceDensity ϕ Cg W fin φ N) t) z))
    calc _ ≤ Cσ (σ / 42) * lScale N ^ σ := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  obtain ⟨hd1, hd2, -⟩ := hdom f φ hsol N hN1 Kε hK t ht z y
  have hBle : cx.bPair Cb₀ (cutoffScale β N) N (mLong β κ N) t z y ≤
      cx.bPair (max Cb₀ 1) (cutoffScale β N) N (mLong β κ N) t z y :=
    cx.bPair_mono (le_max_left _ _) hε.le N hm.le t z y
  have hJle : cx.jPair Cb₀ (cutoffScale β N) N (mLong β κ N) t z y ≤
      cx.jPair (max Cb₀ 1) (cutoffScale β N) N (mLong β κ N) t z y :=
    cx.jPair_mono (le_max_left _ _) hε.le N hm.le t z y
  have hCb : 0 ≤ max Cb₀ 1 := (zero_le_one).trans (le_max_right _ _)
  have hB0 := cx.bPair_nonneg hCb hε.le N hm.le t z y
  have hJ0 := cx.jPair_nonneg hCb hε.le N hm.le t z y
  have hdn : ‖cx.dPair Kε N (mLong β κ N) t z y‖ ≤
      cx.bPair (max Cb₀ 1) (cutoffScale β N) N (mLong β κ N) t z y := by
    have := mul_nonneg hm.le (norm_nonneg (cx.aPair Kε N (mLong β κ N) t z y))
    linarith
  have hDv : ‖fderiv ℝ (fun v : Pos => cx.dPair Kε N (mLong β κ N) t (z.1, v) y) z.2‖ ≤
      cx.jPair (max Cb₀ 1) (cutoffScale β N) N (mLong β κ N) t z y := by
    have := mul_nonneg hm.le (norm_nonneg (fderiv ℝ (fun x : Pos =>
      cx.dPair Kε N (mLong β κ N) t (x, z.2) y) z.1))
    linarith
  have htr := abs_trace_le_three_mul_norm
    (fderiv ℝ (fun v : Pos => cx.dPair Kε N (mLong β κ N) t (z.1, v) y) z.2)
  have hin : |inner ℝ (score (referenceDensity ϕ Cg W fin φ N) t z)
      (cx.dPair Kε N (mLong β κ N) t z y)| ≤
      |Cσ (σ / 42)| * lScale N ^ σ * cx.bPair (max Cb₀ 1) (cutoffScale β N) N (mLong β κ N) t z y :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hψ hdn (norm_nonneg _) (by positivity))
  have hLσ : 1 ≤ lScale N ^ σ := Real.one_le_rpow hL hσ.le
  unfold hShift bHat
  refine (abs_add_le _ _).trans ?_
  have hmax1 : |Cσ (σ / 42)| ≤ max |Cσ (σ / 42)| 3 := le_max_left _ _
  have hmax2 : (3 : ℝ) ≤ max |Cσ (σ / 42)| 3 := le_max_right _ _
  have e1 : |Cσ (σ / 42)| * lScale N ^ σ ≤ max |Cσ (σ / 42)| 3 * lScale N ^ σ :=
    mul_le_mul_of_nonneg_right hmax1 (by positivity)
  have e2 : (3 : ℝ) ≤ max |Cσ (σ / 42)| 3 * lScale N ^ σ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right e1 hB0, mul_le_mul_of_nonneg_right e2 hJ0,
    mul_le_mul_of_nonneg_right e1 hB0]

/-- **Row sums of the enlarged `H`** (rev3 L1043-1050; B.3.9): "enlarge the majorants at the original
points ... The enlarged kernel has row integral `≾ m⁴/N` and supremum `≾ m³/(N ε²)` by `eq:bj`.
Bernstein gives the assertion at the original points": there are `σ₀, c₀ > 0` such that for
`σ ∈ (0, σ₀]`, every `C_Λ`, with parameter `A` on `eq:occ`,
`max_i ∑_{k≠i} H⁺(z_i, z_k) ≤ L^{-c₀}`, `H⁺` built from `b̂⁺ = C_Λ L^σ (B⁺ + J⁺)`. -/
theorem H_row_bound :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∃ σ₀ c₀ : ℝ, 0 < σ₀ ∧ 0 < c₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∀ CΛ C₁ C₂ : ℝ,
    0 < C₁ → ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptionalAt A (pLong β κ N) N (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z : Config N | OccupationCondition β C₁ C₂ Z ∧
          ¬ (∀ i, ∑ k ∈ Finset.univ.erase i,
              Hker (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) N
                (bHatEnl (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Cb (cutoffScale β N)
                  (CΛ * lScale N ^ σ) N (mLong β κ N) t) (Z i) (Z k) ≤ lScale N ^ (-c₀))} := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb
  obtain ⟨cs, hcs, HS⟩ := qr_scales hD.beta_mem hD.kappa_mem
  refine ⟨cs, cs, hcs, hcs, ?_⟩
  intro σ hσ hσ₀ CΛ C₁ C₂ hC₁ A hA
  obtain ⟨K1, N1, h1⟩ := bjEnl_row_one ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb cs hcs
  obtain ⟨K2, N2, h2⟩ := bjEnl_row_two_b ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb cs hcs
  obtain ⟨Ne, hNe⟩ := hrow_two_mul_le_exp hD.beta_mem hD.kappa_mem.1.le
  set k1 := max K1 0 with hk1
  set k2 := max K2 0 + 1 with hk2
  have hk10 : 0 ≤ k1 := le_max_right _ _
  have hk20 : 0 < k2 := by have := le_max_right K2 0; linarith
  have hA0 : 0 ≤ A := by linarith
  have hA1 : 0 ≤ A + 1 := by linarith
  set Kbig : ℝ := 2 * CΛ ^ 2 * k1 ^ 2 + 4 * (A + 1) * (CΛ ^ 2 + 1) * k2 with hKbig
  obtain ⟨Nq, hNq⟩ := eventually_le_lScale_rpow Kbig hcs
  refine ⟨max (max N1 N2) (max (max Ne Nq) 2), ?_⟩
  intro f φ hsol N hN t ht
  have hN1 : N1 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N2 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNe' : Ne ≤ N :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hNq' : Nq ≤ N :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN2' : 2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN1' : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1'
  have hNpos' : 0 < N := by omega
  have := qr_referenceDensity_isProbability hD hsol hN2' ht
  have hb1 := h1 f φ hsol N hN1 t ht
  have hb2 := h2 f φ hsol N hN2 t ht
  have hKq := hNq N hNq'
  have h2N := hNe N hNe'
  obtain ⟨hq1, hp1, -, -, hNm4, -, -, -, hpm3⟩ := HS N hN1'
  have hφc := qr_phi_continuous hD.sign hsol
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  set μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t with hμ
  set ε := cutoffScale β N with hεd
  set m := mLong β κ N with hmd
  set p := pLong β κ N with hpd
  set L := lScale N with hLd
  set q := L ^ cs with hq
  have hL1 : 1 ≤ L := lScale_one_le hN1'
  have hL0 : 0 < L := by linarith
  have hq0 : 0 < q := by linarith
  have hε : 0 < ε := Real.rpow_pos_of_pos hNpos _
  have hm : 0 < m := Real.rpow_pos_of_pos hL0 _
  have hp0 : 0 < p := by linarith
  set iq := q⁻¹ with hiq
  have hiq0 : 0 < iq := inv_pos.2 hq0
  have hiq1 : iq ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hqiq : q * iq = 1 := mul_inv_cancel₀ hq0.ne'
  rw [← inv_pow] at hNm4 hpm3
  have hLc : L ^ (-cs) = iq := by rw [Real.rpow_neg hL0.le]
  have hLσ0 : 0 ≤ L ^ σ := (Real.rpow_pos_of_pos hL0 _).le
  have hLσ : L ^ σ ≤ q := Real.rpow_le_rpow_of_exponent_le hL1 hσ₀
  set Λ := CΛ * L ^ σ with hΛ
  have hΛ2 : Λ ^ 2 ≤ CΛ ^ 2 * q ^ 2 := by
    rw [hΛ, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLσ0 hLσ 2) (sq_nonneg _)
  -- the enlarged kernel `b⁺ = B⁺ + J⁺`
  set Lb : Phase → Phase → ℝ := fun z z' =>
    cx.bPairEnl Cb ε N m t z z' + cx.jPairEnl Cb ε N m t z z' with hLb
  have hmb : Measurable (Function.uncurry Lb) := (cx.qrMeasurable_enl_pair hφc t hm.le Cb ε N).2
  have hLb0 : ∀ z z', 0 ≤ Lb z z' := fun z z' =>
    add_nonneg (cx.qrBPairEnl_nonneg hCb.le hε.le N hm.le t z z')
      (cx.qrJPairEnl_nonneg hCb.le hε.le N hm.le t z z')
  have hLbs : ∀ z z', Lb z z' = Lb z' z := fun z z' => by
    simp only [hLb]; rw [cx.bPairEnl_comm, cx.jPairEnl_comm]
  -- `eq:bj` for `b⁺`, per centre
  set X₁ : ℝ := k1 * q * m ^ 2 / (N : ℝ) ^ 1 with hX₁
  set X₂ : ℝ := k2 * q * (m ^ 3 / ε ^ 2) / (N : ℝ) ^ 2 with hX₂
  have hX₁0 : 0 ≤ X₁ := by positivity
  have hX₂0 : 0 < X₂ := by positivity
  have hrow1 : ∀ z, ∫⁻ w, ENNReal.ofReal (Lb z w) ∂μ ≤ ENNReal.ofReal X₁ := by
    have hR := hrow_le_ofReal_div (Y := rowNormOne μ Lb) (X := k1 * q * m ^ 2) hNpos' 1
      (by
        rw [pow_one]
        refine hb1.trans (ENNReal.ofReal_le_ofReal ?_)
        gcongr
        exact le_max_left _ _)
    exact fun z => (qr_lintegral_le_rowNormOne μ Lb hLb0 z).trans hR
  have hrow2 : ∀ z, ∫⁻ w, ENNReal.ofReal (Lb z w ^ 2) ∂μ ≤ ENNReal.ofReal X₂ := by
    have hR := hrow_le_ofReal_div (Y := rowNorm μ Lb ^ 2) (X := k2 * q * (m ^ 3 / ε ^ 2)) hNpos' 2
      (by
        refine hb2.trans (ENNReal.ofReal_le_ofReal ?_)
        gcongr
        linarith [le_max_left K2 0])
    exact fun z => (qr_lintegral_sq_le_rowNorm μ Lb
      (fun z => (hmb.comp measurable_prodMk_left : Measurable ((Function.uncurry Lb) ∘ Prod.mk z)))
      z).trans hR
  -- the enlarged `H⁺ = N Λ² ∫ b⁺ b⁺ dμ`
  set Hp := Hker μ N (bHatEnl cx Cb ε Λ N m t) with hHp
  have hH : ∀ y y', Hp y y' = N * Λ ^ 2 * ∫ z, Lb z y * Lb z y' ∂μ := by
    intro y y'
    simp only [hHp, Hker, bHatEnl]
    rw [show (N : ℝ) * Λ ^ 2 * ∫ z, Lb z y * Lb z y' ∂μ =
      N * ∫ z, Λ ^ 2 * (Lb z y * Lb z y') ∂μ by rw [integral_const_mul]; ring]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hLb]; ring
  have hHm : Measurable (Function.uncurry Hp) := by
    have e : Function.uncurry Hp =
        fun p : Phase × Phase => (N : ℝ) * Λ ^ 2 * ∫ z, Lb z p.1 * Lb z p.2 ∂μ :=
      funext fun p => hH p.1 p.2
    rw [e]
    exact (hrow_measurable_kernel μ Lb hmb).const_mul _
  -- supremum `≾ m³/(N ε²)`
  set bb : ℝ := N * (Λ ^ 2 + 1) * (2 * X₂) with hbb
  have hbb0 : 0 < bb := by positivity
  have hH0 : ∀ y y', Hp y y' ∈ Set.Icc (0 : ℝ) bb := by
    intro y y'
    rw [hH]
    have hG0 := hrow_kernel_nonneg μ Lb hLb0 y y'
    have hG2 := hrow_kernel_le_sq μ Lb hmb hLb0 hLbs hX₂0.le hrow2 y y'
    refine ⟨mul_nonneg (by positivity) hG0, ?_⟩
    calc (N : ℝ) * Λ ^ 2 * ∫ z, Lb z y * Lb z y' ∂μ ≤ N * Λ ^ 2 * (2 * X₂) := by gcongr
      _ ≤ bb := by
          rw [hbb]
          gcongr
          linarith
  -- row integral `≾ m⁴/N`
  set aa : ℝ := Λ ^ 2 * (k1 * q * m ^ 2) ^ 2 with haa
  have hmean : ∀ y, ((N - 1 : ℕ) : ℝ) * ∫ y', Hp y y' ∂μ ≤ aa := by
    intro y
    have e : ∫ y', Hp y y' ∂μ = N * Λ ^ 2 * ∫ y', (∫ z, Lb z y * Lb z y' ∂μ) ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y' => hH y y')
    rw [e]
    have hR := hrow_kernel_row_le μ Lb hmb hLb0 hLbs hX₁0 hrow1 y
    have hR0 : 0 ≤ ∫ y', (∫ z, Lb z y * Lb z y' ∂μ) ∂μ :=
      integral_nonneg fun y' => hrow_kernel_nonneg μ Lb hLb0 y y'
    have hN1le : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    have hpos : 0 ≤ (N : ℝ) * Λ ^ 2 * ∫ y', (∫ z, Lb z y * Lb z y' ∂μ) ∂μ :=
      mul_nonneg (by positivity) hR0
    calc ((N - 1 : ℕ) : ℝ) * ((N : ℝ) * Λ ^ 2 * ∫ y', (∫ z, Lb z y * Lb z y' ∂μ) ∂μ)
        ≤ (N : ℝ) * ((N : ℝ) * Λ ^ 2 * ∫ y', (∫ z, Lb z y * Lb z y' ∂μ) ∂μ) :=
          mul_le_mul_of_nonneg_right hN1le hpos
      _ ≤ (N : ℝ) * ((N : ℝ) * Λ ^ 2 * X₁ ^ 2) := by gcongr
      _ = aa := by
          rw [haa, hX₁, pow_one]
          field_simp
  -- Bernstein for every row
  have hB := hrow_bernstein_rows μ Hp bb hbb0 hHm hH0 aa hmean ((A + 1) * p) (by positivity)
  -- `2 (a + A' p b) ≪ 1`
  have hm4 : m ^ 4 ≤ iq ^ 8 := by
    have : m ^ 4 ≤ (N : ℝ) * m ^ 4 :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast hN1')
    linarith
  have ta : aa ≤ CΛ ^ 2 * k1 ^ 2 * iq ^ 4 := by
    calc aa = Λ ^ 2 * (k1 ^ 2 * q ^ 2 * m ^ 4) := by rw [haa]; ring
      _ ≤ (CΛ ^ 2 * q ^ 2) * (k1 ^ 2 * q ^ 2 * iq ^ 8) := by gcongr
      _ = CΛ ^ 2 * k1 ^ 2 * iq ^ 4 * (q * iq) ^ 4 := by ring
      _ = CΛ ^ 2 * k1 ^ 2 * iq ^ 4 := by rw [hqiq]; ring
  have tb : (A + 1) * p * bb ≤ 2 * (A + 1) * (CΛ ^ 2 + 1) * k2 * iq ^ 4 := by
    have e : (A + 1) * p * bb =
        2 * (A + 1) * (Λ ^ 2 + 1) * k2 * q * (p * (m ^ 3 / ε ^ 2) / N) := by
      rw [hbb, hX₂]
      field_simp
    rw [e]
    have hΛ1 : Λ ^ 2 + 1 ≤ (CΛ ^ 2 + 1) * q ^ 2 := by
      have : 1 ≤ q ^ 2 := one_le_pow₀ hq1
      linarith
    calc 2 * (A + 1) * (Λ ^ 2 + 1) * k2 * q * (p * (m ^ 3 / ε ^ 2) / N)
        ≤ 2 * (A + 1) * ((CΛ ^ 2 + 1) * q ^ 2) * k2 * q * iq ^ 8 := by gcongr
      _ = 2 * (A + 1) * (CΛ ^ 2 + 1) * k2 * iq ^ 4 * (iq * (q * iq) ^ 3) := by ring
      _ ≤ 2 * (A + 1) * (CΛ ^ 2 + 1) * k2 * iq ^ 4 * 1 := by
          rw [hqiq, one_pow, mul_one]
          exact mul_le_mul_of_nonneg_left hiq1 (by positivity)
      _ = 2 * (A + 1) * (CΛ ^ 2 + 1) * k2 * iq ^ 4 := mul_one _
  have hkey : 2 * (aa + (A + 1) * p * bb) ≤ L ^ (-cs) := by
    rw [hLc]
    have hK : Kbig * iq ≤ 1 := by
      calc Kbig * iq ≤ q * iq := mul_le_mul_of_nonneg_right hKq hiq0.le
        _ = 1 := hqiq
    have hiq3 : iq ^ 3 ≤ iq := by
      calc iq ^ 3 = iq * iq ^ 2 := by ring
        _ ≤ iq * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hiq0.le hiq1) hiq0.le
        _ = iq := mul_one _
    calc 2 * (aa + (A + 1) * p * bb) ≤ Kbig * iq ^ 4 := by rw [hKbig]; linarith
      _ = (Kbig * iq) * iq ^ 3 := by ring
      _ ≤ 1 * iq ^ 3 := mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ iq := by rw [one_mul]; exact hiq3
  unfold ParamExceptionalAt
  refine (measure_mono ?_).trans (hB.trans ?_)
  · intro Z hZ
    obtain ⟨-, hZ⟩ := hZ
    intro hall
    exact hZ fun i => (hall i).le.trans hkey
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Real.exp (-((A + 1) * p)) = Real.exp (-(A * p)) * Real.exp (-p) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    have hNe1 : (N : ℝ) * Real.exp (-p) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith
    calc (N : ℝ) * (Real.exp (-(A * p)) * Real.exp (-p)) =
          Real.exp (-(A * p)) * ((N : ℝ) * Real.exp (-p)) := by ring
      _ ≤ Real.exp (-(A * p)) * 1 := mul_le_mul_of_nonneg_left hNe1 (Real.exp_pos _).le
      _ = Real.exp (-(A * p)) := mul_one _

/-- **From the good set to the image** (rev3 L1043-1047 with L1008-1010; B.3.9): if `Z` is good
(`ShiftGood` with exponent `c₀`, and the enlarged `H⁺` rows at `Z` are `≤ L^{-c₀}`), and
`Z̃ = (x_i, v_i + d_i(Z̃))` (`eq:inverse` where the cutoff is one) with `max_i |ṽ_i - v_i| ≤ η`, then
`S(Z̃) = Z` and `Z̃ ∈ ShiftImage` with exponent `c₀/2`. Route: for `|s| ≤ m` the reference positions
of `z̃_i` and `z_i` differ by `O(m η) ≤ ε/4` (`N ≥ N₀`), so `B(z, z̃_i) ≤ (16/9) B⁺(z, z_i)`,
`J(z, z̃_i) ≤ (64/27) J⁺(z, z_i)`, hence `H(z̃_i, z̃_k) ≤ 9 H⁺(z_i, z_k)` and
`9 L^{-c₀} ≤ L^{-c₀/2}`. -/
theorem shiftImage_of_good :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ Cb : ℝ, 0 < Cb →
    ∀ σ Cσ c₀ C₁ C₂ CΛ : ℝ, 0 < c₀ → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z Zt : Config N,
      ShiftGood (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) β κ Cb σ Cσ c₀ C₁ C₂ t Z →
      (∀ i, ∑ k ∈ Finset.univ.erase i,
          Hker (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) N
            (bHatEnl (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Cb (cutoffScale β N)
              (CΛ * lScale N ^ σ) N (mLong β κ N) t) (Z i) (Z k) ≤ lScale N ^ (-c₀)) →
      (∀ i, (Zt i).1 = (Z i).1 ∧ (Zt i).2 = (Z i).2 +
          velocityShift (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε (mLong β κ N) t
            Zt i) →
      (∀ i, ‖(Zt i).2 - (Z i).2‖ ≤ etaScale β N) →
        shiftInverse (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε (mLong β κ N) t Zt =
            Z ∧
          Zt ∈ ShiftImage (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
            (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) β κ Cb σ Cσ (c₀ / 2) C₁ C₂ CΛ t N := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb σ Cσ c₀ C₁ C₂ CΛ hc₀
  obtain ⟨N₁, hN₁⟩ := relPos_disp ω T β c κ W n fin ϕ Cg hD χ
  obtain ⟨cL, hcL, HL⟩ := largecost_inequalities hD.beta_mem hD.kappa_mem
  obtain ⟨N₂, hN₂⟩ := eventually_le_lScale_rpow 16 hcL
  obtain ⟨N₃, hN₃⟩ := eventually_le_lScale_rpow 9 (by linarith : 0 < c₀ / 2)
  refine ⟨max (max N₁ N₂) (max N₃ 2), ?_⟩
  intro f φ hsol N hN Kε hK t ht Z Zt hgood hH hZt hη
  have hN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3 : N₃ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2' : 2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hinv : shiftInverse (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
      (mLong β κ N) t Zt = Z := by
    funext i
    obtain ⟨h1, h2⟩ := hZt i
    refine Prod.ext (by simpa [shiftInverse] using h1) ?_
    simp only [shiftInverse]
    rw [h2]; abel
  refine ⟨hinv, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hinv]; exact hgood.half (by omega) hc₀
  · rw [hinv]; exact hη
  · have := referenceDensity_isProbability hD hsol hN2' ht
    set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
    have hφ : Continuous fun p : ℝ × ℝ × Phase => cx.φ p.1 p.2.1 p.2.2 :=
      longSolution_phi_continuous hD.sign hsol
    have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hNp _
    have hm : 0 < mLong β κ N := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
    have hεm : cutoffScale β N ≤ 16 * mLong β κ N := by
      have := cutoffScale_le_mLong hD.beta_mem hD.kappa_mem (by omega : 1 ≤ N)
      linarith
    -- `2 m η ≤ ε/4`
    have hL0 : 0 < lScale N := Real.rpow_pos_of_pos hNp _
    have hLc : (16 : ℝ)⁻¹ ≥ lScale N ^ (-cL) := by
      rw [Real.rpow_neg hL0.le]
      exact inv_anti₀ (by norm_num) (hN₂ N hN2)
    have hmη : mLong β κ N * etaScale β N ≤ lScale N ^ (-cL) * cutoffScale β N := by
      obtain ⟨-, -, -, -, -, -, h7, -⟩ := HL N (by omega)
      exact h7
    have hdisp : 2 * mLong β κ N * etaScale β N ≤ cutoffScale β N / 4 := by
      have : lScale N ^ (-cL) * cutoffScale β N ≤ (16 : ℝ)⁻¹ * cutoffScale β N :=
        mul_le_mul_of_nonneg_right hLc hε.le
      linarith
    have hrel : ∀ i : Fin N, ∀ z : Phase, ∀ s ∈ Set.Icc (0 : ℝ) (mLong β κ N),
        ‖cx.relPos t (-s) z ((Zt i).1, (Zt i).2) - cx.relPos t (-s) z ((Z i).1, (Z i).2)‖ ≤
          cutoffScale β N / 4 := by
      intro i z s hs
      have h := hN₁ f φ hsol N hN1 t ht z.1 (Zt i).1 z.2 (Zt i).2 z.2 (Z i).2 s hs
      have hx : (Zt i).1 = (Z i).1 := (hZt i).1
      rw [hx] at h
      rw [sub_self, norm_zero, zero_add] at h
      have h2 : 2 * mLong β κ N * ‖(Zt i).2 - (Z i).2‖ ≤ 2 * mLong β κ N * etaScale β N :=
        mul_le_mul_of_nonneg_left (hη i) (by positivity)
      rw [hx]
      exact (h.trans h2).trans hdisp
    intro i
    have hsum : ∀ k ∈ Finset.univ.erase i,
        Hker (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) N
          (bHat cx Cb (cutoffScale β N) (CΛ * lScale N ^ σ) N (mLong β κ N) t) (Zt i) (Zt k) ≤
        9 * Hker (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) N
          (bHatEnl cx Cb (cutoffScale β N) (CΛ * lScale N ^ σ) N (mLong β κ N) t) (Z i) (Z k) := by
      intro k _
      refine Hker_bHat_le_nine cx hφ hCb.le hε N hm hεm t _ _ _ _ ?_ ?_
      · intro z s hs
        simpa using hrel i z s hs
      · intro z s hs
        simpa using hrel k z s hs
    calc _ ≤ ∑ k ∈ Finset.univ.erase i, 9 * Hker (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) N
          (bHatEnl cx Cb (cutoffScale β N) (CΛ * lScale N ^ σ) N (mLong β κ N) t) (Z i) (Z k) :=
          Finset.sum_le_sum hsum
      _ = 9 * ∑ k ∈ Finset.univ.erase i, Hker (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) N
          (bHatEnl cx Cb (cutoffScale β N) (CΛ * lScale N ^ σ) N (mLong β κ N) t) (Z i) (Z k) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 9 * lScale N ^ (-c₀) := mul_le_mul_of_nonneg_left (hH i) (by norm_num)
      _ ≤ lScale N ^ (c₀ / 2) * lScale N ^ (-c₀) :=
          mul_le_mul_of_nonneg_right (hN₃ N hN3) (Real.rpow_nonneg hL0.le _)
      _ = lScale N ^ (-(c₀ / 2)) := by
          rw [← Real.rpow_add hL0]; ring_nf

/-- **Diagonal of `H`** (rev3 L1050-1051; B.3.9): `H(z, z) ≤ C_σ L^σ m³/(N ε²)`, hence
`∑_k H(z_k, z_k) ≾ m³/ε² ≪ p`. Deterministic (from `eq:bj`). -/
theorem H_diag_bound :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ σ CΛ : ℝ, ∀ σ' : ℝ, 0 < σ' → ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      Hker (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) N
          (bHat (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Cb (cutoffScale β N)
            (CΛ * lScale N ^ σ) N (mLong β κ N) t) z z ≤
        Cσ * lScale N ^ (σ' + 2 * σ) * (mLong β κ N ^ 3 / ((N : ℝ) * cutoffScale β N ^ 2)) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ CΛ σ' hσ'
  obtain ⟨C, N₁, h⟩ := bj_row_two_b ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ' hσ'
  refine ⟨CΛ ^ 2 * max C 0, max N₁ 2, ?_⟩
  intro f φ hsol N hN t ht z
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have := referenceDensity_isProbability hD hsol hN2 ht
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  set μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t with hμ
  have hφ : Continuous fun p : ℝ × ℝ × Phase => cx.φ p.1 p.2.1 p.2.2 :=
    longSolution_phi_continuous hD.sign hsol
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hNp _
  have hm : 0 < mLong β κ N := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
  have hL : 0 < lScale N := Real.rpow_pos_of_pos hNp _
  set b : Phase → Phase → ℝ := fun z z' => cx.bPair Cb (cutoffScale β N) N (mLong β κ N) t z z' +
    cx.jPair Cb (cutoffScale β N) N (mLong β κ N) t z z' with hb
  have hb0 : ∀ z z', 0 ≤ b z z' := fun z z' =>
    add_nonneg (cx.bPair_nonneg hCb.le hε.le N hm.le t z z') (cx.jPair_nonneg hCb.le hε.le N hm.le t z z')
  have hbs : ∀ z z', b z z' = b z' z := fun z z' => by
    simp only [hb]; rw [cx.bPair_symm, cx.jPair_symm]
  have hbm : ∀ y, Measurable fun w => b w y := fun y =>
    (cx.measurable_bPair hφ Cb _ N hm.le t y).add (cx.measurable_jPair hφ Cb _ N hm.le t y)
  have h1 := ofReal_integral_sq_le_rowNorm (μ := μ) hb0 hbs hbm z
  have h2 := h f φ hsol N hN1 t ht
  simp only [] at h2
  have h3 : (N : ℝ≥0∞) ^ 2 * ENNReal.ofReal (∫ w, b w z ^ 2 ∂μ) ≤
      ENNReal.ofReal (max C 0 * lScale N ^ σ' * (mLong β κ N ^ 3 / cutoffScale β N ^ 2)) := by
    refine (mul_le_mul' le_rfl h1).trans (h2.trans (ENNReal.ofReal_le_ofReal ?_))
    have : 0 ≤ lScale N ^ σ' * (mLong β κ N ^ 3 / cutoffScale β N ^ 2) := by positivity
    nlinarith [le_max_left C 0, le_max_right C 0]
  have hI0 : 0 ≤ ∫ w, b w z ^ 2 ∂μ := integral_nonneg fun w => by positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hNp.le, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have hH : Hker μ N (bHat cx Cb (cutoffScale β N) (CΛ * lScale N ^ σ) N (mLong β κ N) t) z z =
      N * (CΛ * lScale N ^ σ) ^ 2 * ∫ w, b w z ^ 2 ∂μ := by
    have e : ∀ w, bHat cx Cb (cutoffScale β N) (CΛ * lScale N ^ σ) N (mLong β κ N) t w z *
        bHat cx Cb (cutoffScale β N) (CΛ * lScale N ^ σ) N (mLong β κ N) t w z =
        (CΛ * lScale N ^ σ) ^ 2 * b w z ^ 2 := fun w => by simp only [bHat, hb]; ring
    unfold Hker
    simp_rw [e]
    rw [integral_const_mul]; ring
  rw [hH]
  have hrpow : lScale N ^ (σ' + 2 * σ) = lScale N ^ σ' * (lScale N ^ σ) ^ 2 := by
    rw [Real.rpow_add hL, ← Real.rpow_natCast (lScale N ^ σ) 2, ← Real.rpow_mul hL.le]
    norm_num; ring_nf; simp
  rw [hrpow]
  set I := ∫ w, b w z ^ 2 ∂μ
  have h4 : I ≤ max C 0 * lScale N ^ σ' * (mLong β κ N ^ 3 / cutoffScale β N ^ 2) / (N : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  calc (N : ℝ) * (CΛ * lScale N ^ σ) ^ 2 * I
      ≤ (N : ℝ) * (CΛ * lScale N ^ σ) ^ 2 *
        (max C 0 * lScale N ^ σ' * (mLong β κ N ^ 3 / cutoffScale β N ^ 2) / (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by field_simp

/-- `b̂` is jointly measurable, nonnegative for `Λ ≥ 0` and bounded (B.3.9; jointly continuous
characteristics). -/
theorem bHat_measurable_bounded (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) {Cb ε Λ : ℝ} (hCb : 0 ≤ Cb)
    (hε : 0 < ε) (hΛ : 0 ≤ Λ) (N : ℕ) {m : ℝ} (hm : 0 ≤ m) (t : ℝ) :
    Measurable (Function.uncurry (bHat c Cb ε Λ N m t)) ∧
      (∀ z y, 0 ≤ bHat c Cb ε Λ N m t z y) ∧
      ∀ z y, bHat c Cb ε Λ N m t z y ≤
        Λ * (Cb / N * (m * ε ^ (-(2 : ℝ))) + Cb * m / N * (m * ε ^ (-(3 : ℝ)))) := by
  have hcont : ∀ z y : Phase, Continuous fun s : ℝ => c.relPos t (-s) z y := fun z y =>
    (c.relPos_neg_continuous_joint hφ t y).comp (by fun_prop : Continuous fun s : ℝ => (s, z))
  refine ⟨?_, fun z y => ?_, fun z y => ?_⟩
  · have hB : Measurable (fun q : Phase × Phase => c.bPair Cb ε N m t q.1 q.2) := by
      unfold AvgCtx.bPair
      exact (qr_measurable_ite_rpow_pair (R := fun s q => c.relPos t (-s) q.1 q.2)
        (qr_relPos_joint_continuous c hφ t) ε (4 * m) 2 m hm).const_mul _
    have hJ : Measurable (fun q : Phase × Phase => c.jPair Cb ε N m t q.1 q.2) := by
      unfold AvgCtx.jPair
      exact (qr_measurable_ite_rpow_pair (R := fun s q => c.relPos t (-s) q.1 q.2)
        (qr_relPos_joint_continuous c hφ t) ε (4 * m) 3 m hm).const_mul _
    exact (hB.add hJ).const_mul Λ
  · exact mul_nonneg hΛ (add_nonneg (c.bPair_nonneg hCb hε.le N hm t z y)
      (c.jPair_nonneg hCb hε.le N hm t z y))
  · unfold bHat
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hΛ
    · unfold AvgCtx.bPair
      exact mul_le_mul_of_nonneg_left (integral_ite_rpow_le (hcont z y) hε (by norm_num) hm)
        (by positivity)
    · unfold AvgCtx.jPair
      exact mul_le_mul_of_nonneg_left (integral_ite_rpow_le (hcont z y) hε (by norm_num) hm)
        (by positivity)

/-- `ε ≤ L^{-1} m` (so `ε/m → 0`): the exponent arithmetic of `cutoffScale_le_mLong` with one unit
of slack (`e = e₀ + 12κ ≤ 42β - 1`). -/
theorem expLin_eps_le_mLong {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    cutoffScale β N ≤ lScale N ^ (-1 : ℝ) * mLong β κ N := by
  unfold cutoffScale mLong lScale
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.rpow_mul hN0, ← Real.rpow_mul hN0, ← Real.rpow_add hNp]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) ?_
  unfold eExp eZero aStar yExp
  have hκ1 := hκ.2
  have : max (21 - 3 * ((42 + 4 * (42 * β - 21)) / 11) / 2) ((21 + 3 * (42 * β - 21)) / 2) ≤
      42 * β - 12 * κ - 1 :=
    max_le (by linarith [hβ.1]) (by linarith [hβ.2])
  linarith

/-- A cutoff profile stays `≥ 1/2` slightly beyond `1` (`χ` continuous, `χ(1) = 1`). -/
theorem expLin_profile_near_one {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, x ≤ 1 + δ → 1 / 2 ≤ χ x := by
  have hc : ContinuousAt χ 1 := hχ.contDiff.continuous.continuousAt
  obtain ⟨δ, hδ, H⟩ := Metric.continuousAt_iff.1 hc (1 / 2) (by norm_num)
  refine ⟨δ / 2, by positivity, fun x hx => ?_⟩
  by_cases h1 : x ≤ 1
  · rw [hχ.eq_one x h1]; norm_num
  · have hd : dist x 1 < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have := H hd
    rw [Real.dist_eq, hχ.eq_one 1 le_rfl, abs_lt] at this
    linarith [this.1]

/-- **`B ≤ 4 B⁺` under an `ε/4` displacement** (rev3 L1060-1061): if the relative paths of `(z, z')`
and `(w, w')` differ by at most `ε/4` on `[0, m]` and `χ ≥ 1/2` on `(-∞, 1 + ε/(16m)]`, then
`B(z, z') ≤ 4 B⁺(w, w')` (`(ε + |R|)^{-2} ≤ 2 (ε² + |R'|²)^{-1}` and `χ(|R'|/4m) ≥ 1/2` on the
support `|R| ≤ 4m`). -/
theorem AvgCtx.bPair_le_four_bPlusPair (c : AvgCtx) (hχ : IsCutoffProfile c.χ) {Cb ε : ℝ}
    (hCb : 0 ≤ Cb) (hε : 0 < ε) (N : ℕ) {m : ℝ} (hm : 0 < m)
    (hχ' : ∀ x, x ≤ 1 + ε / (16 * m) → 1 / 2 ≤ c.χ x) (t : ℝ) (z z' w w' : Phase)
    (hc : Continuous fun s : ℝ => c.relPos t (-s) z z')
    (hc' : Continuous fun s : ℝ => c.relPos t (-s) w w')
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) m, ‖c.relPos t (-s) z z' - c.relPos t (-s) w w'‖ ≤ ε / 4) :
    c.bPair Cb ε N m t z z' ≤ 4 * c.bPlusPair Cb ε N m t w w' := by
  unfold AvgCtx.bPair AvgCtx.bPlusPair
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← intervalIntegral.integral_const_mul]
  have hχc : Continuous c.χ := hχ.contDiff.continuous
  have hcont : Continuous fun s : ℝ => c.χ (‖c.relPos t (-s) w w'‖ / (4 * m)) *
      (ε ^ 2 + ‖c.relPos t (-s) w w'‖ ^ 2)⁻¹ :=
    (hχc.comp (hc'.norm.div_const _)).mul ((continuous_const.add (hc'.norm.pow 2)).inv₀ fun s =>
      (add_pos_of_pos_of_nonneg (pow_pos hε 2) (sq_nonneg _)).ne')
  refine intervalIntegral.integral_mono_on hm.le
    (intervalIntegrable_ite_rpow hc hε (by norm_num : (0 : ℝ) ≤ 2) _ _)
    ((hcont.intervalIntegrable _ _).const_mul 4) fun s hs => ?_
  set r := ‖c.relPos t (-s) z z'‖ with hr
  set r' := ‖c.relPos t (-s) w w'‖ with hr'
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr0' : 0 ≤ r' := norm_nonneg _
  have hds := hd s hs
  have h1 : r' ≤ r + ε / 4 := by
    have := norm_sub_norm_le (c.relPos t (-s) w w') (c.relPos t (-s) z z')
    rw [norm_sub_rev] at this
    linarith
  have h2 : r ≤ r' + ε / 4 := by
    have := norm_sub_norm_le (c.relPos t (-s) z z') (c.relPos t (-s) w w')
    linarith
  have hq : 0 < ε ^ 2 + r' ^ 2 := by positivity
  have hχ0 : 0 ≤ c.χ (r' / (4 * m)) := hχ.zero_le _
  split_ifs with h
  · have hχ2 : 1 / 2 ≤ c.χ (r' / (4 * m)) := by
      refine hχ' _ ?_
      rw [div_le_iff₀ (by positivity)]
      have : (1 + ε / (16 * m)) * (4 * m) = 4 * m + ε / 4 := by field_simp; ring
      rw [this]
      linarith
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
    have key : ε ^ 2 + r' ^ 2 ≤ 2 * (ε + r) ^ 2 := by nlinarith
    have hpos2 : 0 < (ε + r) ^ 2 := by positivity
    have hinv : ((ε + r) ^ 2)⁻¹ ≤ 2 * (ε ^ 2 + r' ^ 2)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, div_le_iff₀ hpos2,
        show 2 * (1 / (ε ^ 2 + r' ^ 2)) * (ε + r) ^ 2 = 2 * (ε + r) ^ 2 / (ε ^ 2 + r' ^ 2) by ring,
        le_div_iff₀ hq]
      linarith
    calc ((ε + r) ^ 2)⁻¹ ≤ 2 * (ε ^ 2 + r' ^ 2)⁻¹ := hinv
      _ = 4 * (1 / 2 * (ε ^ 2 + r' ^ 2)⁻¹) := by ring
      _ ≤ 4 * (c.χ (r' / (4 * m)) * (ε ^ 2 + r' ^ 2)⁻¹) := by gcongr
  · exact mul_nonneg (by norm_num) (mul_nonneg hχ0 (inv_nonneg.2 hq.le))

/-- **`|X_i| ≪ 1` on the image** (rev3 L1060-1061, "On the image `|X_i| ≪ 1`"; B.3.9): the rows of
`b̂ = C_Λ L^σ (B + J)` at the new points of `ShiftImage` are eventually `≤ a`, for any `a > 0`.

Informal proof: let `Z = S(Z̃)` (good). Positions agree and `|ṽ - v| ≤ η`, so by `relPos_disp`
`|R̃_{-s} - R_{-s}| ≤ 4 m η ≤ ε/4` for `s ∈ [0, m]` (`m η ≤ L^{-c} ε`, `largecost_inequalities`).
Hence `(ε + |R̃|)^{-2} ≤ 4 (ε + |R|)^{-2} ≤ 4 (ε² + |R|²)^{-1}` and `|R̃| ≤ 4m ⇒ |R| ≤ 4m + ε/4`,
`χ(|R|/4m) ≥ χ(1 + ε/(16 m)) ≥ 1/2` eventually (`χ` continuous with `χ(1) = 1`, antitone, and
`ε/m → 0`), so `B(z̃_i, z̃_k) ≤ 8 B⁺(z_i, z_k)` (`bPlusPair`); `J ≤ (m/ε) B` pointwise
(`(ε + r)^{-3} ≤ ε^{-1} (ε + r)^{-2}`). With `ShiftGood` (`B⁺_i ≤ C_σ L^σ m M_1`) and
`m² M_1/ε ≤ L^{-c_L}` the row is `≤ 16 |C_Λ C_σ| L^{2σ - c_L} ≤ a` for `σ ≤ σ₀ = c_L/4`, `N ≥ N₀` (`AvgCtx.bPair_le_four_bPlusPair`, `expLin_eps_le_mLong`). -/
theorem expLin_rows_small :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ Cb : ℝ, 0 < Cb →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∀ Cσ CΛ c₀ C₁ C₂ a : ℝ, 0 < a → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ Zt ∈ ShiftImage (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
        (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) β κ Cb σ Cσ c₀ C₁ C₂ CΛ t N,
      ∀ i, ∑ k ∈ Finset.univ.erase i,
        bHat (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Cb (cutoffScale β N)
          (CΛ * lScale N ^ σ) N (mLong β κ N) t (Zt i) (Zt k) ≤ a := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  obtain ⟨cL, hcL, HL⟩ := largecost_inequalities hD.beta_mem hD.kappa_mem
  refine ⟨cL / 4, by positivity, ?_⟩
  intro σ hσ hσle Cσ CΛ c₀ C₁ C₂ a ha
  obtain ⟨Nd, hNd⟩ := relPos_disp ω T β c κ W n fin ϕ Cg hD χ
  obtain ⟨δ, hδ, hχδ⟩ := expLin_profile_near_one hχ
  obtain ⟨N1, hE1⟩ := eventually_le_lScale_rpow 16 hcL
  obtain ⟨N2, hE2⟩ := eventually_le_lScale_rpow (1 / (16 * δ)) one_pos
  obtain ⟨N3, hE3⟩ := eventually_le_lScale_rpow (8 * |CΛ| * |Cσ| / a) (by positivity : 0 < cL / 2)
  refine ⟨max (max Nd N1) (max (max N2 N3) 2), ?_⟩
  intro f φ hsol N hN Kε hK t ht Zt hZt i
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNd', hN1'⟩, ⟨hN2', hN3'⟩, hN2⟩ := hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  set ε := cutoffScale β N with hεd
  set m := mLong β κ N with hmd
  set L := lScale N with hLd
  set η := etaScale β N with hηd
  set Z := shiftInverse cx Kε m t Zt with hZ
  obtain ⟨hgood, hηZ, -⟩ := hZt
  obtain ⟨-, -, hBp, -, -, -, -⟩ := hgood
  have hε : 0 < ε := Real.rpow_pos_of_pos hNp _
  have hm : 0 < m := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
  have hL1 : 1 ≤ L := lScale_one_le (by omega)
  have hL0 : 0 < L := by linarith
  obtain ⟨-, -, h3, -, -, -, h7, -, -, -⟩ := HL N (by omega)
  have hLc16 : L ^ (-cL) ≤ 1 / 16 := by
    rw [Real.rpow_neg hL0.le, one_div]
    exact inv_anti₀ (by norm_num) (hE1 N hN1')
  have hmη : 4 * m * η ≤ ε / 4 := by
    have := mul_le_mul_of_nonneg_right hLc16 hε.le
    linarith
  have hεm : ε / (16 * m) ≤ δ := by
    have h1 := expLin_eps_le_mLong hD.beta_mem hD.kappa_mem (N := N) (by omega)
    have h2 := hE2 N hN2'
    rw [Real.rpow_one, div_le_iff₀ (by positivity)] at h2
    rw [Real.rpow_neg_one] at h1
    have hLi : L⁻¹ ≤ 16 * δ := by
      calc L⁻¹ = L⁻¹ * 1 := (mul_one _).symm
        _ ≤ L⁻¹ * (L * (16 * δ)) := by gcongr
        _ = 16 * δ := by field_simp
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hLi hm.le]
  have hχ' : ∀ x, x ≤ 1 + ε / (16 * m) → 1 / 2 ≤ cx.χ x := fun x hx => hχδ x (by linarith)
  have hχc : IsCutoffProfile cx.χ := hχ
  -- `B(z̃_i, z̃_k) ≤ 4 B⁺(z_i, z_k)` and `J ≤ (m/ε) B`
  have hpair : ∀ k, cx.bPair Cb ε N m t (Zt i) (Zt k) ≤
      4 * cx.bPlusPair Cb ε N m t (Z i) (Z k) := by
    intro k
    refine cx.bPair_le_four_bPlusPair hχc hCb.le hε N hm hχ' t _ _ _ _
      (shiftCtx_relPos_neg_continuous hsol.characteristic χ _ t _ _)
      (shiftCtx_relPos_neg_continuous hsol.characteristic χ _ t _ _) fun s hs => ?_
    have := hNd f φ hsol N hNd' t ht (Zt i).1 (Zt k).1 (Zt i).2 (Zt k).2 (Z i).2 (Z k).2 s hs
    calc _ ≤ 2 * m * (‖(Zt i).2 - (Z i).2‖ + ‖(Zt k).2 - (Z k).2‖) := this
      _ ≤ 2 * m * (η + η) := by gcongr; exacts [hηZ i, hηZ k]
      _ ≤ ε / 4 := by linarith
  have hJ : ∀ k, cx.jPair Cb ε N m t (Zt i) (Zt k) ≤ m / ε * cx.bPair Cb ε N m t (Zt i) (Zt k) :=
    fun k => cx.jPair_le_bPair hCb.le hε N hm t _ _
      (shiftCtx_relPos_neg_continuous hsol.characteristic χ _ t _ _)
  have hB0 : ∀ k, 0 ≤ cx.bPair Cb ε N m t (Zt i) (Zt k) := fun k =>
    cx.bPair_nonneg hCb.le hε.le N hm.le t _ _
  have hJ0 : ∀ k, 0 ≤ cx.jPair Cb ε N m t (Zt i) (Zt k) := fun k =>
    cx.jPair_nonneg hCb.le hε.le N hm.le t _ _
  by_cases hΛ : CΛ < 0
  · have hΛ' : CΛ * L ^ σ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hΛ.le (Real.rpow_nonneg hL0.le _)
    refine le_trans (Finset.sum_nonpos fun k _ => ?_) ha.le
    exact mul_nonpos_of_nonpos_of_nonneg hΛ' (add_nonneg (hB0 k) (hJ0 k))
  push Not at hΛ
  set Λ := CΛ * L ^ σ with hΛd
  have hΛ0 : 0 ≤ Λ := mul_nonneg hΛ (Real.rpow_nonneg hL0.le _)
  have hmε : 1 ≤ m / ε :=
    (one_le_div hε).2 (cutoffScale_le_mLong hD.beta_mem hD.kappa_mem (by omega))
  have hterm : ∀ k, bHat cx Cb ε Λ N m t (Zt i) (Zt k) ≤
      Λ * (1 + m / ε) * 4 * cx.bPlusPair Cb ε N m t (Z i) (Z k) := by
    intro k
    unfold bHat
    calc Λ * (cx.bPair Cb ε N m t (Zt i) (Zt k) + cx.jPair Cb ε N m t (Zt i) (Zt k))
        ≤ Λ * (cx.bPair Cb ε N m t (Zt i) (Zt k) + m / ε * cx.bPair Cb ε N m t (Zt i) (Zt k)) := by
          gcongr
          exact hJ k
      _ = Λ * (1 + m / ε) * cx.bPair Cb ε N m t (Zt i) (Zt k) := by ring
      _ ≤ Λ * (1 + m / ε) * (4 * cx.bPlusPair Cb ε N m t (Z i) (Z k)) := by
          gcongr
          exact hpair k
      _ = _ := by ring
  have hM1 : 0 ≤ M1Long β N := Real.rpow_nonneg hL0.le _
  have hBrow : cx.bPlusRow Cb ε m t Z i ≤ |Cσ| * L ^ σ * (m * M1Long β N) := by
    refine (hBp i).trans ?_
    gcongr
    exact le_abs_self _
  have hpow : L ^ σ * L ^ σ * L ^ (-cL) ≤ L ^ (-(cL / 2)) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hK3 : 8 * CΛ * |Cσ| ≤ a * L ^ (cL / 2) := by
    have := hE3 N hN3'
    rw [div_le_iff₀ ha, abs_of_nonneg hΛ, mul_comm (lScale N ^ (cL / 2)) a] at this
    exact this
  have hLinv : L ^ (cL / 2) * L ^ (-(cL / 2)) = 1 := by
    rw [← Real.rpow_add hL0]; simp
  calc ∑ k ∈ Finset.univ.erase i, bHat cx Cb ε Λ N m t (Zt i) (Zt k)
      ≤ ∑ k ∈ Finset.univ.erase i, Λ * (1 + m / ε) * 4 * cx.bPlusPair Cb ε N m t (Z i) (Z k) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = Λ * (1 + m / ε) * 4 * cx.bPlusRow Cb ε m t Z i := by
        rw [AvgCtx.bPlusRow, Finset.mul_sum]
    _ ≤ Λ * (2 * (m / ε)) * 4 * (|Cσ| * L ^ σ * (m * M1Long β N)) := by
        have h1 : 1 + m / ε ≤ 2 * (m / ε) := by linarith
        have h0 := cx.bPlusRow_nonneg hχc hCb.le ε hm.le t Z i
        have hXY := mul_le_mul h1 hBrow h0 (by positivity)
        have := mul_le_mul_of_nonneg_left hXY (by positivity : (0 : ℝ) ≤ Λ * 4)
        linarith [this]
    _ = 8 * CΛ * |Cσ| * (L ^ σ * L ^ σ) * (m ^ 2 * M1Long β N / ε) := by
        rw [hΛd]; field_simp; ring
    _ ≤ 8 * CΛ * |Cσ| * (L ^ σ * L ^ σ) * L ^ (-cL) := by gcongr
    _ = 8 * CΛ * |Cσ| * (L ^ σ * L ^ σ * L ^ (-cL)) := by ring
    _ ≤ 8 * CΛ * |Cσ| * L ^ (-(cL / 2)) := by gcongr
    _ ≤ a * L ^ (cL / 2) * L ^ (-(cL / 2)) := by gcongr
    _ = a := by rw [mul_assoc, hLinv, mul_one]

/-- **Unrestricted expectation of the off-diagonal sum** (rev3 L1064-1066, "its unrestricted
expectation is `≾ N m⁴ ≪ 1`"; B.3.9): `∑_{k ≠ l} E H(z_k, z_l) ≤ L^{-c₃}`.

Informal proof: for `k ≠ l`, `E H(z_k, z_l) = N ∫ (∫ b̂(z, y) dμ(y))² dμ(z)
≤ N Λ² ‖B + J‖²_{row,1} ≤ Λ² C² L^{2σ'} m⁴/N` (`bj_row_one`: `N ‖B + J‖_{row,1} ≤ C L^{σ'} m²`;
Tonelli on `μ ⊗ μ ⊗ μ`, the coordinates `k ≠ l` of `μ^{⊗N}` are independent); summing over `N²`
pairs, `≤ C_Λ² C² L^{2σ + 2σ'} N m⁴ ≤ C_Λ² C² L^{2σ + 2σ' - c_L}` (`N m³ ≤ L^{-c_L}`, `m ≤ 1`);
take `σ₀ = σ' = c_L/8`, `c₃ = c_L/4`. The measure-theoretic part is `expLin_offdiag_abstract`. -/
theorem expLin_offdiag_expect :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∃ σ₀ c₃ : ℝ, 0 < σ₀ ∧ 0 < c₃ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∀ CΛ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∑ k, ∑ l ∈ Finset.univ.erase k,
        ∫⁻ Z, ENNReal.ofReal (Hker (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) N
          (bHat (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Cb (cutoffScale β N)
            (CΛ * lScale N ^ σ) N (mLong β κ N) t) (Z k) (Z l))
          ∂Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) ≤
        ENNReal.ofReal (lScale N ^ (-c₃)) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb
  obtain ⟨cL, hcL, HL⟩ := largecost_inequalities hD.beta_mem hD.kappa_mem
  refine ⟨cL / 8, cL / 4, by positivity, by positivity, ?_⟩
  intro σ hσ hσle CΛ
  obtain ⟨Cσ, Nb, Hb⟩ :=
    bj_row_one ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb (cL / 8) (by positivity)
  obtain ⟨NK, hK⟩ := eventually_le_lScale_rpow (CΛ ^ 2 * Cσ ^ 2) (by positivity : 0 < cL / 4)
  refine ⟨max (max Nb NK) 2, ?_⟩
  intro f φ hsol N hN t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNb, hNK⟩, hN2⟩ := hN
  have hNpos : 0 < N := by omega
  have hNp : (0 : ℝ) < N := by exact_mod_cast hNpos
  have := referenceDensity_isProbability hD hsol hN2 ht
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set μ := vlasovMeasure g t with hμ
  set ε := cutoffScale β N with hεd
  set m := mLong β κ N with hmd
  set L := lScale N with hLd
  have hε : 0 < ε := Real.rpow_pos_of_pos hNp _
  have hm : 0 < m := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
  have hL1 : 1 ≤ L := lScale_one_le (by omega)
  have hL0 : 0 < L := by linarith
  have hφ : Continuous fun p : ℝ × ℝ × Phase => cx.φ p.1 p.2.1 p.2.2 :=
    longSolution_phi_continuous hD.sign hsol
  obtain ⟨hbm1, -, -⟩ := bHat_measurable_bounded cx hφ hCb.le hε zero_le_one N hm.le t
  set b : Phase → Phase → ℝ := fun z y => cx.bPair Cb ε N m t z y + cx.jPair Cb ε N m t z y
    with hb
  have hbm : Measurable (Function.uncurry b) := by
    have : Function.uncurry b = Function.uncurry (bHat cx Cb ε 1 N m t) := by
      funext q
      simp only [Function.uncurry, bHat, one_mul]
      rfl
    rw [this]
    exact hbm1
  have hb0 : ∀ z y, 0 ≤ b z y := fun z y =>
    add_nonneg (cx.bPair_nonneg hCb.le hε.le N hm.le t z y)
      (cx.jPair_nonneg hCb.le hε.le N hm.le t z y)
  -- rows of `B + J` (`bj_row_one`, `σ' = c_L/8`)
  set R : ℝ := |Cσ| * L ^ (cL / 8) * m ^ 2 / (N : ℝ) ^ 1 with hR
  have hR0 : 0 ≤ R := by positivity
  have hrow : ∀ z, ∫⁻ w, ENNReal.ofReal (b z w) ∂μ ≤ ENNReal.ofReal R := by
    have hR' := hrow_le_ofReal_div (Y := rowNormOne μ b) (X := |Cσ| * L ^ (cL / 8) * m ^ 2)
      hNpos 1 (by
        rw [pow_one]
        refine (Hb f φ hsol N hNb t ht).trans (ENNReal.ofReal_le_ofReal ?_)
        gcongr
        exact le_abs_self _)
    exact fun z => (qr_lintegral_le_rowNormOne μ b hb0 z).trans hR'
  have hmain := expLin_offdiag_abstract μ N b hbm hb0 (CΛ * L ^ σ) R hR0 hrow
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  -- scales: `N³ Λ² R² = C_Λ² C_σ² L^{2σ + c_L/4} N m⁴ ≤ L^{-c_L/4}`
  obtain ⟨-, -, -, -, -, -, -, h8, -, -⟩ := HL N (by omega)
  have hK' := hK N hNK
  have hLm : L ^ (-cL) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hm1 : m ≤ 1 := by
    have h3 : m ^ 3 ≤ 1 := by
      have : m ^ 3 ≤ (N : ℝ) * m ^ 3 :=
        le_mul_of_one_le_left (by positivity) (by exact_mod_cast hNpos)
      linarith
    exact (pow_le_one_iff_of_nonneg hm.le (by norm_num)).1 h3
  have hL2σ : L ^ (2 * σ) ≤ L ^ (cL / 4) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hσpow : (L ^ σ) ^ 2 = L ^ (2 * σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    ring_nf
  have hc8 : (L ^ (cL / 8)) ^ 2 = L ^ (cL / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    ring_nf
  have hcomb : L ^ (-cL) * L ^ (cL / 4) * L ^ (cL / 4) * L ^ (cL / 4) = L ^ (-(cL / 4)) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    ring_nf
  calc (N : ℝ) ^ 3 * (CΛ * L ^ σ) ^ 2 * R ^ 2
      = ((N : ℝ) * m ^ 3) * m * (CΛ ^ 2 * Cσ ^ 2) * (L ^ σ) ^ 2 * (L ^ (cL / 8)) ^ 2 := by
        rw [hR, div_pow, mul_pow, mul_pow, mul_pow, sq_abs]
        field_simp
    _ ≤ L ^ (-cL) * 1 * L ^ (cL / 4) * L ^ (cL / 4) * L ^ (cL / 4) := by
        rw [hσpow, hc8]
        gcongr
    _ = L ^ (-(cL / 4)) := by rw [mul_one, hcomb]

/-- The velocity derivative of a jointly continuous pair map is jointly measurable
(`measurable_fderiv_with_param`, parameter `(x, y)`, variable `v`). -/
theorem measurable_fderiv_vel_slice {f : Phase → Phase → Pos}
    (hf : Continuous fun q : Phase × Phase => f q.1 q.2) :
    Measurable fun q : Phase × Phase => fderiv ℝ (fun v : Pos => f (q.1.1, v) q.2) q.1.2 := by
  have hc : Continuous (Function.uncurry fun (p : Pos × Phase) (v : Pos) => f (p.1, v) p.2) :=
    hf.comp (by fun_prop : Continuous fun p : (Pos × Phase) × Pos => ((p.1.1, p.2), p.1.2))
  have hm := measurable_fderiv_with_param ℝ hc
  exact hm.comp (by fun_prop : Continuous fun q : Phase × Phase => ((q.1.1, q.2), q.1.2)).measurable

/-- **`h` is jointly measurable** (B.3.9): `(z, y) ↦ ψ_t(z)·d(z, y) + div_v d(z, y)`.

Informal proof: `d` is jointly continuous in `(z, y)` (`qr_relPos_joint_continuous`, `χ`
continuous, `K_ε` Lipschitz, `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous`);
the velocity derivative is measurable by `measurable_fderiv_with_param` (parameter `(x, y)`,
variable `v`) composed with the measurable rearrangement `((x, v), y) ↦ ((x, y), v)`, and the trace
is a continuous linear functional on `Pos →L[ℝ] Pos`; `ψ_t = score g t` is continuous
(`GoodRef.continuous_score`, `refDensity_setup`). -/
theorem hShift_measurable :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      Measurable (Function.uncurry (hShift (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
        (referenceDensity ϕ Cg W fin φ N) N (mLong β κ N) t)) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀ f φ hsol N hN Kε hK t ht
  obtain ⟨Cs, Cd, Cρ, Lρ, Hset⟩ := refDensity_setup hD
  have hb := (Hset f φ hsol N hN t ht).1
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set cx := shiftCtx ω χ g f φ with hcx
  set m := mLong β κ N with hmd
  have hφc : Continuous fun p : ℝ × ℝ × Phase => cx.φ p.1 p.2.1 p.2.2 :=
    longSolution_phi_continuous hD.sign hsol
  have hKc : Continuous Kε := by
    have : ∀ x y, dist (Kε x) (Kε y) ≤ C₀ * (cutoffScale β N ^ 3)⁻¹ * dist x y := fun x y => by
      rw [dist_eq_norm, dist_eq_norm]; exact hK.lipschitz x y
    exact (LipschitzWith.of_dist_le' this).continuous
  have hχc : Continuous χ := hχ.contDiff.continuous
  have hsK : Continuous fun x : Pos => cx.shiftK Kε m x := by
    unfold AvgCtx.shiftK
    exact (hχc.comp (continuous_norm.div_const m)).smul hKc
  have hR := qr_relPos_joint_continuous cx hφc t
  -- joint continuity of `d`
  have hd : Continuous fun q : Phase × Phase => cx.dPair Kε N m t q.1 q.2 := by
    have h1 : Continuous fun p : (Phase × Phase) × ℝ => cx.relPos t (-p.2) p.1.1 p.1.2 :=
      hR.comp (by fun_prop : Continuous fun p : (Phase × Phase) × ℝ => (p.2, p.1.1, p.1.2))
    have h2 : Continuous fun p : (Phase × Phase) × ℝ =>
        (1 - p.2 / m) • cx.shiftK Kε m (cx.relPos t (-p.2) p.1.1 p.1.2) :=
      (continuous_const.sub (continuous_snd.div_const m)).smul (hsK.comp h1)
    have hI : Continuous fun q : Phase × Phase =>
        ∫ s in (0 : ℝ)..m, (1 - s / m) • cx.shiftK Kε m (cx.relPos t (-s) q.1 q.2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (q : Phase × Phase) (s : ℝ) =>
          (1 - s / m) • cx.shiftK Kε m (cx.relPos t (-s) q.1 q.2)) h2 0 m
    exact (continuous_const (y := -(N : ℝ)⁻¹)).smul hI
  -- the velocity derivative
  have hDm' : Measurable fun q : Phase × Phase =>
      fderiv ℝ (fun v : Pos => cx.dPair Kε N m t (q.1.1, v) q.2) q.1.2 :=
    measurable_fderiv_vel_slice (f := fun z y => cx.dPair Kε N m t z y) hd
  have htr : Continuous fun A : Pos →L[ℝ] Pos => LinearMap.trace ℝ Pos A.toLinearMap :=
    LinearMap.continuous_of_finiteDimensional
      ((LinearMap.trace ℝ Pos).comp (ContinuousLinearMap.coeLM ℝ))
  have hsc : Measurable fun q : Phase × Phase => score g t q.1 :=
    (hb.continuous_score.comp continuous_fst).measurable
  have hfin : Measurable fun q : Phase × Phase =>
      inner ℝ (score g t q.1) (cx.dPair Kε N m t q.1 q.2) +
        LinearMap.trace ℝ Pos
          (fderiv ℝ (fun v : Pos => cx.dPair Kε N m t (q.1.1, v) q.2) q.1.2).toLinearMap :=
    (hsc.inner hd.measurable).add (htr.measurable.comp hDm')
  exact hfin

/-- **Exponential estimate for the linear term** (rev3 L1056-1067, R3.3.9; B.3.9). -/
theorem exp_linear_term_le :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ Cb : ℝ, 0 < Cb →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∀ Cσ CΛ c₀ C₁ C₂ : ℝ, 0 < c₀ →
    ∀ c' : ℝ, ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∀ z y : Phase,
        |hShift (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
            (referenceDensity ϕ Cg W fin φ N) N (mLong β κ N) t z y| ≤
          bHat (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Cb (cutoffScale β N)
            (CΛ * lScale N ^ σ) N (mLong β κ N) t z y) →
      ∫⁻ Zt in ShiftImage (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
            (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) β κ Cb σ Cσ c₀ C₁ C₂ CΛ t N,
          ENNReal.ofReal (Real.exp (c' * ∑ i, ∑ k ∈ Finset.univ.erase i,
            hShift (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
              (referenceDensity ϕ Cg W fin φ N) N (mLong β κ N) t (Zt i) (Zt k)))
          ∂(Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)) ≤
        ENNReal.ofReal (Real.exp (δ * pLong β κ N)) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  obtain ⟨cL, hcL, HL⟩ := largecost_inequalities hD.beta_mem hD.kappa_mem
  obtain ⟨σ₁, hσ₁, HE1⟩ := expLin_rows_small ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  obtain ⟨σ₂, c₃, hσ₂, hc₃, HE3⟩ := expLin_offdiag_expect ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb
  refine ⟨min (min σ₁ σ₂) (cL / 4), by positivity, ?_⟩
  intro σ hσ hσle Cσ CΛ c₀ C₁ C₂ hc₀ c' δ hδ
  have hσ1 : σ ≤ σ₁ := hσle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσ2 : σ ≤ σ₂ := hσle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσ3 : σ ≤ cL / 4 := hσle.trans (min_le_right _ _)
  obtain ⟨NA, HA⟩ := HE1 σ hσ hσ1 Cσ CΛ c₀ C₁ C₂ (4 * |c'| + 1)⁻¹ (by positivity)
  obtain ⟨NB, HB⟩ := HE3 σ hσ hσ2 CΛ
  obtain ⟨Cd, ND, HD⟩ :=
    H_diag_bound ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ CΛ (cL / 4) (by positivity)
  set C : ℝ := 32 * c' ^ 2 with hCdef
  have hC0 : 0 ≤ C := by positivity
  have ha : 0 < aExp β κ := disj_aExp_pos hD.beta_mem.1 hD.kappa_mem.1
  obtain ⟨N1, hE1⟩ := eventually_le_lScale_rpow 16 hc₀
  obtain ⟨N2, hE2⟩ := eventually_le_lScale_rpow (4 * Real.exp C) hc₃
  obtain ⟨N3, hE3⟩ := eventually_le_lScale_rpow (2 * C * |Cd| / δ) (by positivity : 0 < cL / 4)
  obtain ⟨N4, hE4⟩ := eventually_le_lScale_rpow (2 * (Real.log 2 + C) / δ) ha
  refine ⟨max (max (max NA NB) (max ND N1)) (max (max N2 N3) (max N4 2)), ?_⟩
  intro f φ hsol N hN Kε hK t ht hdom
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNA, hNB⟩, hND, hN1'⟩, ⟨hN2', hN3'⟩, hN4', hN2⟩ := hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have := referenceDensity_isProbability hD hsol hN2 ht
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set μ := vlasovMeasure g t with hμ
  set ε := cutoffScale β N with hεd
  set m := mLong β κ N with hmd
  set L := lScale N with hLd
  set p := pLong β κ N with hpd
  set Si := ShiftImage cx Kε μ β κ Cb σ Cσ c₀ C₁ C₂ CΛ t N with hSi
  set P := Measure.pi (fun _ : Fin N => μ) with hP
  have hε : 0 < ε := Real.rpow_pos_of_pos hNp _
  have hm : 0 < m := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
  have hL1 : 1 ≤ L := lScale_one_le (by omega)
  have hL0 : 0 < L := by linarith
  have hp : 0 ≤ p := Real.rpow_nonneg hL0.le _
  have hδp : 1 ≤ Real.exp (δ * p) := Real.one_le_exp (by positivity)
  by_cases hΛ : CΛ < 0
  · -- `b̂ ≤ 0`, so `h = 0` and the integrand is `1`
    have hh0 : ∀ z y, hShift cx Kε g N m t z y = 0 := by
      intro z y
      have h1 := hdom z y
      have h2 : bHat cx Cb ε (CΛ * L ^ σ) N m t z y ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hΛ.le (Real.rpow_nonneg hL0.le _))
          (add_nonneg (cx.bPair_nonneg hCb.le hε.le N hm.le t z y)
            (cx.jPair_nonneg hCb.le hε.le N hm.le t z y))
      exact abs_nonpos_iff.1 (h1.trans h2)
    simp only [hh0, Finset.sum_const_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one,
      setLIntegral_const, one_mul]
    calc P Si ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (Real.exp (δ * p)) := ENNReal.ofReal_le_ofReal hδp
  push Not at hΛ
  have hΛ0 : 0 ≤ CΛ * L ^ σ := mul_nonneg hΛ (Real.rpow_nonneg hL0.le _)
  have hφ : Continuous fun p : ℝ × ℝ × Phase => cx.φ p.1 p.2.1 p.2.2 :=
    longSolution_phi_continuous hD.sign hsol
  obtain ⟨hbm, hb0, hbM⟩ := bHat_measurable_bounded cx hφ hCb.le hε hΛ0 N hm.le t
  have hhm := hShift_measurable ω T β c κ W n fin ϕ Cg hD χ hχ C₀ f φ hsol N hN2 Kε hK t ht
  have hcen := hShift_integral_zero ω T β c κ W n fin ϕ Cg hD χ hχ C₀ f φ hsol N hN2 Kε hK t ht
  -- the hypotheses of the abstract estimate
  have hA1 : ∀ Z ∈ Si, ∀ i, 4 * |c'| * ∑ k ∈ Finset.univ.erase i,
      bHat cx Cb ε (CΛ * L ^ σ) N m t (Z i) (Z k) ≤ 1 := by
    intro Z hZ i
    have h1 := HA f φ hsol N hNA Kε hK t ht Z hZ i
    have h2 : 4 * |c'| * (4 * |c'| + 1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
  have hA2 : ∀ Z ∈ Si, ∀ i, ∑ k ∈ Finset.univ.erase i,
      (N : ℝ) * ∫ z, bHat cx Cb ε (CΛ * L ^ σ) N m t z (Z i) *
        bHat cx Cb ε (CΛ * L ^ σ) N m t z (Z k) ∂μ ≤ L ^ (-c₀) := fun Z hZ i => hZ.2.2 i
  have hρ : 16 * L ^ (-c₀) ≤ 1 := by
    rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hL0 _)]
    exact hE1 N hN1'
  have hdg : ∀ y, (N : ℝ) * ∫ z, bHat cx Cb ε (CΛ * L ^ σ) N m t z y *
      bHat cx Cb ε (CΛ * L ^ σ) N m t z y ∂μ ≤
        Cd * L ^ (cL / 4 + 2 * σ) * (m ^ 3 / ((N : ℝ) * ε ^ 2)) := fun y =>
    HD f φ hsol N hND t ht y
  have he := HB f φ hsol N hNB t ht
  have he₀ : 4 * L ^ (-c₃) * Real.exp C ≤ 1 := by
    have h := hE2 N hN2'
    rw [Real.rpow_neg hL0.le]
    have hq : 0 < L ^ c₃ := Real.rpow_pos_of_pos hL0 _
    rw [show 4 * (L ^ c₃)⁻¹ * Real.exp C = 4 * Real.exp C / L ^ c₃ by ring, div_le_one hq]
    exact h
  refine (expLin_abstract μ (hShift cx Kε g N m t) (bHat cx Cb ε (CΛ * L ^ σ) N m t) hhm hbm hb0
    hbM hdom hcen c' (L ^ (-c₀)) Si hA1 hA2 hρ hdg he he₀).trans
    (ENNReal.ofReal_le_ofReal ?_)
  -- the final scale inequality `2 exp(C (1 + N d)) ≤ exp(δ p)`
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := HL N (by omega)
  have hNd : (N : ℝ) * (Cd * L ^ (cL / 4 + 2 * σ) * (m ^ 3 / ((N : ℝ) * ε ^ 2))) ≤
      |Cd| * L ^ (-(cL / 4)) * p := by
    have e1 : (N : ℝ) * (Cd * L ^ (cL / 4 + 2 * σ) * (m ^ 3 / ((N : ℝ) * ε ^ 2))) =
        Cd * L ^ (cL / 4 + 2 * σ) * (m ^ 3 / ε ^ 2) := by
      field_simp
    rw [e1]
    have hX : 0 ≤ L ^ (cL / 4 + 2 * σ) * (m ^ 3 / ε ^ 2) := by positivity
    have hpow : L ^ (cL / 4 + 2 * σ) ≤ L ^ (3 * cL / 4) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    calc Cd * L ^ (cL / 4 + 2 * σ) * (m ^ 3 / ε ^ 2)
        = Cd * (L ^ (cL / 4 + 2 * σ) * (m ^ 3 / ε ^ 2)) := by ring
      _ ≤ |Cd| * (L ^ (cL / 4 + 2 * σ) * (m ^ 3 / ε ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hX
      _ ≤ |Cd| * (L ^ (3 * cL / 4) * (L ^ (-cL) * p)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hpow h9 (by positivity)
            (Real.rpow_nonneg hL0.le _)) (abs_nonneg _)
      _ = |Cd| * L ^ (-(cL / 4)) * p := by
          rw [← mul_assoc (L ^ (3 * cL / 4)), ← Real.rpow_add hL0]
          ring_nf
  have h3 : C * (|Cd| * L ^ (-(cL / 4))) ≤ δ / 2 := by
    have h := hE3 N hN3'
    have hq : 0 < L ^ (cL / 4) := Real.rpow_pos_of_pos hL0 _
    rw [Real.rpow_neg hL0.le]
    rw [div_le_iff₀ hδ] at h
    have : C * (|Cd| * (L ^ (cL / 4))⁻¹) = (2 * C * |Cd|) / (2 * L ^ (cL / 4)) := by
      field_simp
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  have h4 : Real.log 2 + C ≤ δ * p / 2 := by
    have h := hE4 N hN4'
    rw [div_le_iff₀ hδ] at h
    have : p = L ^ aExp β κ := rfl
    rw [← this] at h
    linarith
  have hfin : Real.log 2 + C * (1 + N * (Cd * L ^ (cL / 4 + 2 * σ) * (m ^ 3 / ((N : ℝ) * ε ^ 2))))
      ≤ δ * p := by
    have h5 : C * ((N : ℝ) * (Cd * L ^ (cL / 4 + 2 * σ) * (m ^ 3 / ((N : ℝ) * ε ^ 2)))) ≤
        δ / 2 * p := by
      calc _ ≤ C * (|Cd| * L ^ (-(cL / 4)) * p) := mul_le_mul_of_nonneg_left hNd hC0
        _ = C * (|Cd| * L ^ (-(cL / 4))) * p := by ring
        _ ≤ δ / 2 * p := mul_le_mul_of_nonneg_right h3 hp
    nlinarith
  calc 2 * Real.exp (C * (1 + N * (Cd * L ^ (cL / 4 + 2 * σ) * (m ^ 3 / ((N : ℝ) * ε ^ 2)))))
      = Real.exp (Real.log 2 +
          C * (1 + N * (Cd * L ^ (cL / 4 + 2 * σ) * (m ^ 3 / ((N : ℝ) * ε ^ 2))))) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (δ * p) := Real.exp_le_exp.2 hfin

end CoulombCutoff
