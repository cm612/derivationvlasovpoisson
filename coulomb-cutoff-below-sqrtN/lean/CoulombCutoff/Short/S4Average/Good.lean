module

public import CoulombCutoff.Short.S4Average.Active
public import CoulombCutoff.Short.S4Average.Gamma
public import CoulombCutoff.Short.S3Product.Omit

/-!
# The good set `𝒢`: `eq:good`

Realises `eq:good` (rev4 (4.9), L612-622; node A.S4.12; R4.4.12; Q8): applying Lemma 4 to `H` and
to `Γ` divided by its deterministic bound `C (log N)^C τ³ M`, and intersecting the retained sets,
gives `𝒢` omitting `O(p)` labels with `w_i = 1` and `∑_{i'∈𝒢} Γ(z_i, z_{i'}) ≲ D₀ τ³ M` for all
`i ∈ 𝒢`.
Lean form: `AvgCtx.goodSet c N t K Z` is the explicit intersection of the two retained sets
`omitGood` of `S3Product` (first-in-order choice, so no `choose`; the paper's "measurable choice"),
for the normalisation constant `K` of `Γ`; `AvgCtx.IsGoodFor c N t Z K 𝒢` is the list of
properties.  `goodSet_exists` gives `K = C (log N)^κ` with exceptional set of parameter `A`.
Differs from the paper: `goodSet_exists` holds for every `K = C₀ (log N)^{κ₀}` with `C₀ ≥ C₁₂`,
`κ₀ ≥ κ` (the consumers need `ActiveBounds` and `IsGoodFor` at the same `K`; F23'), `N ≥ 3`; Lemma 4 is applied twice and the omitted counts add (`O(p)` with
constant `2 C_{Lemma 4}`), rather than once to the pair; the set depends on `t` through `H`, `Γ`.
Proof: only the counts use the exceptional sets of Lemma 4 (`omit_labels_holds`, at parameter
`A + 1`, `two_events_le`); `w_i = 1` is the definition of `omitGood` (`weight_eq_one`), and the
row of `Γ` towards `𝒢` is the deterministic `omit_rows_le` (`≲ √D₀ log N ≤ D₀/2`), so that the
diagonal `Γ(z_i,z_i) ≤ K τ³ M` ("included by the supremum bound") fits in `K D₀ τ³ M` for
`D₀ ≥ 2`.

Main declarations: `AvgCtx.goodSet`, `AvgCtx.IsGoodFor`, `goodSet_exists`; helpers
`AvgCtx.measurable_Hvisit`, `AvgCtx.measurable_Gamma`, `AvgCtx.Gamma_comm`, `two_events_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The retained set: `omitGood H D₀ ∩ omitGood (Γ / (K τ³ M)) D₀` (A.S4.12). -/
noncomputable def AvgCtx.goodSet (c : AvgCtx) (N : ℕ) (t K : ℝ) (Z : Config N) : Finset (Fin N) :=
  omitGood (c.Hvisit N t) (D0Scale N) Z ∩
    omitGood (fun y y' => c.Gamma N t y y' / (K * tauScale N ^ 3 * Mscale N)) (D0Scale N) Z

/-- The properties of `eq:good` with constant `K`: at most `K p` omitted labels, and for
`i ∈ 𝒢` the weight is `1` and `∑_{i'∈𝒢} Γ(z_i, z_{i'}) ≤ K D₀ τ³ M` (A.S4.12). -/
def AvgCtx.IsGoodFor (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N) (K : ℝ) (𝒢 : Finset (Fin N)) :
    Prop :=
  ((𝒢ᶜ.card : ℕ) : ℝ) ≤ K * pScale N ∧
    ∀ i ∈ 𝒢, c.weight N t Z i = 1 ∧
      ∑ i' ∈ 𝒢, c.Gamma N t (Z i) (Z i') ≤ K * D0Scale N * tauScale N ^ 3 * Mscale N

/-- `H` is jointly measurable (continuity of `I` as a parametric interval integral of a jointly
continuous integrand, `continuous_pathAt_joint`; the same argument as `Hvisit_continuous` of
`LongSum.lean`). -/
theorem AvgCtx.measurable_Hvisit {χ : ℝ → ℝ} {ω T c' C Ψ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    Measurable (Function.uncurry (c.Hvisit N t)) := by
  obtain ⟨hc1, hc2, adm⟩ := hc
  have hI : Continuous (fun x : Phase × Phase => c.Iint N t x.1 x.2) := by
    unfold AvgCtx.Iint
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : Phase × Phase) (s : ℝ) => Real.exp (-|s| / tauScale N) * r0Scale N ^ 2 /
        (r0Scale N ^ 2 + ‖c.relPos t s x.1 x.2‖ ^ 2) ^ (3 / 2 : ℝ)) ?_ _ _
    have hj := AvgCtx.continuous_pathAt_joint hω hc2 adm t
    have hp1 : Continuous (fun q : (Phase × Phase) × ℝ => c.pathAt t q.2 q.1.1) :=
      hj.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
    have hp2 : Continuous (fun q : (Phase × Phase) × ℝ => c.pathAt t q.2 q.1.2) :=
      hj.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    have h1 : Continuous (fun q : (Phase × Phase) × ℝ =>
        ‖c.relPos t q.2 q.1.1 q.1.2‖) :=
      ((continuous_fst.comp hp1).sub (continuous_fst.comp hp2)).norm
    have h2 : Continuous (fun q : (Phase × Phase) × ℝ =>
        (r0Scale N ^ 2 + ‖c.relPos t q.2 q.1.1 q.1.2‖ ^ 2) ^ (3 / 2 : ℝ)) :=
      (continuous_const.add (h1.pow 2)).rpow_const (fun q => Or.inr (by norm_num))
    have h3 : Continuous (fun q : (Phase × Phase) × ℝ =>
        Real.exp (-|q.2| / tauScale N) * r0Scale N ^ 2) :=
      (Real.continuous_exp.comp ((continuous_snd.abs.neg).div_const _)).mul continuous_const
    have hr0 := r0Scale_pos hN
    exact h3.div h2 (fun q => by positivity)
  have h3 : Continuous (fun p : Phase × Phase => c.Iint N t p.1 p.2 / (1 + c.Iint N t p.1 p.2)) :=
    hI.div (continuous_const.add hI) (fun p => by
      have := c.Iint_nonneg N t p.1 p.2; positivity)
  have hm := mScale_pos hN
  have hcont : Continuous (fun p : Phase × Phase => c.Hvisit N t p.1 p.2) := by
    unfold AvgCtx.Hvisit
    refine h3.add ?_
    refine (continuous_const.add (((continuous_fst.comp continuous_fst).sub
      (continuous_fst.comp continuous_snd)).norm.pow 2 |>.div_const _)).rpow_const
      (fun p => Or.inl (by show (1:ℝ) + ‖p.1.1 - p.2.1‖ ^ 2 / mScale N ^ 2 ≠ 0; positivity))
  exact hcont.measurable

/-- `Γ` is jointly measurable (`gP_measurable`, Tonelli-measurability of the parametric
integral). -/
theorem AvgCtx.measurable_Gamma {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T) (hc' : 0 < c') {c : AvgCtx}
    (hc : c.Fits χ ω T c' C Ψ) (N : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Measurable (Function.uncurry (c.Gamma N t)) := by
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have := vlasovMeasure_isProbability (hc.2.2.bounds t hmem)
  have hg := gP_measurable χ hχ ω hω T hT c' hc' C Ψ N c hc t ht
  have hF : Measurable (fun q : (Phase × Phase) × Phase =>
      ‖c.gP N (tauScale N) t q.1.1 q.2‖ * ‖c.gP N (tauScale N) t q.1.2 q.2‖) :=
    ((hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).norm).mul
      ((hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).norm)
  have hI := (StronglyMeasurable.integral_prod_right' (ν := vlasovMeasure c.f t)
    hF.stronglyMeasurable).measurable
  exact hI.const_mul (N : ℝ)

/-- `Γ` is symmetric. -/
theorem AvgCtx.Gamma_comm (c : AvgCtx) (N : ℕ) (t : ℝ) (y y' : Phase) :
    c.Gamma N t y y' = c.Gamma N t y' y := by
  unfold AvgCtx.Gamma
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_comm _ _)

/-- Two events of probability `≤ e^{-(A+1)p}` have union of probability `≤ e^{-A p}`
(`p ≥ 1`, `2 e^{-1} ≤ 1`). -/
theorem two_events_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {E₁ E₂ : Set α}
    {A p : ℝ} (hp : 1 ≤ p) (h₁ : ν E₁ ≤ ENNReal.ofReal (Real.exp (-((A + 1) * p))))
    (h₂ : ν E₂ ≤ ENNReal.ofReal (Real.exp (-((A + 1) * p)))) :
    ν (E₁ ∪ E₂) ≤ ENNReal.ofReal (Real.exp (-(A * p))) := by
  refine (measure_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have h0 := (Real.exp_pos (-((A + 1) * p))).le
  rw [← ENNReal.ofReal_add h0 h0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : Real.exp (-((A + 1) * p)) = Real.exp (-(A * p)) * Real.exp (-p) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (-p) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have h5 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [h3]
  have := Real.exp_pos (-(A * p))
  nlinarith [Real.exp_pos (-p)]

/-- **`eq:good`** (A.S4.12; R4.4.12; Q8). -/
theorem goodSet_exists :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₁₂ κ : ℝ, ∀ C₀ : ℝ, C₁₂ ≤ C₀ → ∀ κ₀ : ℝ, κ ≤ κ₀ → ∀ A : ℝ, 1 ≤ A →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | ¬ c.IsGoodFor N t Z (C₀ * Real.log N ^ κ₀)
          (c.goodSet N t (C₀ * Real.log N ^ κ₀) Z)} := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₇, κ₇, N₇, hH7⟩ := Hvisit_row_le χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₁₁, κ₁₁, N₁₁, hG⟩ := Gamma_bound χ hχ ω hω T hT c' hc' C Ψ
  set C₁H : ℝ := max (max |C₇| κ₇) 1 with hC₁H
  obtain ⟨CH, hCH⟩ := omit_labels_holds C₁H
  obtain ⟨CG, hCG⟩ := omit_labels_holds 1
  obtain ⟨Cr, hCr⟩ := omit_rows_le
  refine ⟨|C₁₁| + |CH| + |CG| + 1, max κ₁₁ 0, ?_⟩
  intro C₀ hC₀ κ₀ hκ₀ A hA
  obtain ⟨NH, hNH⟩ := hCH (A + 1) (by linarith)
  obtain ⟨NG, hNG⟩ := hCG (A + 1) (by linarith)
  obtain ⟨Nl, -, hNl⟩ := exists_log_le_sqrt_D0Scale (2 * |Cr| + 2)
  refine ⟨max (max (max N₇ N₁₁) (max NH NG)) Nl, ?_⟩
  intro N hN hN3 c hc t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN7, hN11⟩, ⟨hNH', hNG'⟩⟩, hNl'⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob := vlasovMeasure_isProbability (hc.2.2.bounds t hmem)
  have hχc : IsCutoffProfile c.χ := hc.1 ▸ hχ
  have hL1 : 1 ≤ Real.log N := Gamma_one_le_log hN3
  have hL0 : 0 ≤ Real.log N := by linarith
  have hp1 := one_le_pScale hN1
  have hM1 := one_le_Mscale hN1
  have hτ0 := tauScale_pos hN1
  have hτ1 := tauScale_le_one hN1
  have hD0 : 0 < D0Scale N := Real.rpow_pos_of_pos hNpos _
  -- the constant `K = C₀ (log N)^{κ₀}`
  set K : ℝ := C₀ * Real.log N ^ κ₀ with hK
  have hκ₀0 : 0 ≤ κ₀ := (le_max_right _ _).trans hκ₀
  have hLκ₀ : 1 ≤ Real.log N ^ κ₀ := Real.one_le_rpow hL1 hκ₀0
  have hC₀1 : 1 ≤ C₀ := by
    have : 0 ≤ |C₁₁| + |CH| + |CG| := by positivity
    linarith
  have hKC₀ : C₀ ≤ K := le_mul_of_one_le_right (by linarith) hLκ₀
  have hKpos : 0 < K := by linarith
  have hK11 : ∀ x : ℝ, 0 ≤ x → C₁₁ * Real.log N ^ κ₁₁ * x ≤ K * x := by
    intro x hx
    refine mul_le_mul_of_nonneg_right ?_ hx
    have h1 : Real.log N ^ κ₁₁ ≤ Real.log N ^ κ₀ :=
      Real.rpow_le_rpow_of_exponent_le hL1 ((le_max_left _ _).trans hκ₀)
    have h2 : 0 ≤ Real.log N ^ κ₁₁ := Real.rpow_nonneg hL0 _
    calc C₁₁ * Real.log N ^ κ₁₁ ≤ |C₁₁| * Real.log N ^ κ₁₁ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h2
      _ ≤ |C₁₁| * Real.log N ^ κ₀ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ C₀ * Real.log N ^ κ₀ := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have : 0 ≤ |CH| + |CG| := by positivity
          linarith
  -- the normalised `Γ`
  obtain ⟨hGb, hGrow⟩ := hG N hN11 c hc t ht
  set S : ℝ := K * tauScale N ^ 3 * Mscale N with hS
  have hS0 : 0 < S := by positivity
  set H' : Phase → Phase → ℝ := fun y y' => c.Gamma N t y y' / S with hH'
  have hH'mem : ∀ y y', 0 ≤ H' y y' ∧ H' y y' ≤ 2 := by
    intro y y'
    obtain ⟨h0, h1⟩ := hGb y y'
    refine ⟨div_nonneg h0 hS0.le, ?_⟩
    rw [hH', div_le_iff₀ hS0]
    have := hK11 (tauScale N ^ 3 * Mscale N) (by positivity)
    have e : C₁₁ * Real.log N ^ κ₁₁ * (tauScale N ^ 3 * Mscale N) =
        C₁₁ * Real.log N ^ κ₁₁ * tauScale N ^ 3 * Mscale N := by ring
    rw [e] at this
    nlinarith
  have hH'row : ∀ y, (N : ℝ) * ∫ y', H' y y' ∂(vlasovMeasure c.f t) ≤
      1 * Real.log N ^ (1 : ℝ) := by
    intro y
    rw [Real.rpow_one, one_mul, hH', integral_div, ← mul_div_assoc, div_le_iff₀ hS0]
    refine (hGrow y).trans ?_
    have h1 := hK11 (tauScale N ^ 4) (by positivity)
    have e : C₁₁ * Real.log N ^ κ₁₁ * (tauScale N ^ 4) =
        C₁₁ * Real.log N ^ κ₁₁ * tauScale N ^ 4 := by ring
    rw [e] at h1
    refine h1.trans ?_
    have h2 : tauScale N ^ 4 ≤ tauScale N ^ 3 * Mscale N := by
      have : tauScale N ^ 4 = tauScale N ^ 3 * tauScale N := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (hτ1.trans hM1) (by positivity)
    have h3 : K * tauScale N ^ 3 * Mscale N ≤ Real.log N * (K * tauScale N ^ 3 * Mscale N) :=
      le_mul_of_one_le_left (by positivity) hL1
    calc K * tauScale N ^ 4 ≤ K * (tauScale N ^ 3 * Mscale N) :=
          mul_le_mul_of_nonneg_left h2 hKpos.le
      _ = K * tauScale N ^ 3 * Mscale N := by ring
      _ ≤ _ := h3
  have hH'meas : Measurable (Function.uncurry H') :=
    (c.measurable_Gamma hχ hω hT hc' hc N ht).div_const S
  have hH'sym : ∀ y y', H' y y' = H' y' y := fun y y' => by
    simp only [hH', c.Gamma_comm N t y y']
  -- `H` is admissible for Lemma 4
  obtain ⟨hHr, hHs, hHrow⟩ := hH7 N hN7 c hc t ht
  have hrowH : ∀ z, (N : ℝ) * ∫ z', c.Hvisit N t z z' ∂(vlasovMeasure c.f t) ≤
      C₁H * Real.log N ^ C₁H := by
    intro z
    refine (hHrow z).trans ?_
    have h1 : C₇ * Real.log N ^ κ₇ ≤ |C₇| * Real.log N ^ κ₇ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hL0 _)
    have h2 : Real.log N ^ κ₇ ≤ Real.log N ^ C₁H :=
      Real.rpow_le_rpow_of_exponent_le hL1 ((le_max_right _ _).trans (le_max_left _ _))
    have h3 : |C₇| ≤ C₁H := (le_max_left _ _).trans (le_max_left _ _)
    have h4 : 0 ≤ Real.log N ^ C₁H := Real.rpow_nonneg hL0 _
    nlinarith [abs_nonneg C₇, Real.rpow_nonneg hL0 κ₇]
  have hSH := hNH N hNH' (vlasovMeasure c.f t) hprob (c.Hvisit N t)
    (c.measurable_Hvisit hω hc hN1 t) hHs hHr hrowH
  have hSG := hNG N hNG' (vlasovMeasure c.f t) hprob H' hH'meas hH'sym hH'mem hH'row
  unfold ParamExceptional at hSH hSG ⊢
  refine le_trans (measure_mono ?_) (two_events_le hp1 hSH hSG)
  intro Z hZ
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
  obtain ⟨⟨hcardH, -, -⟩, ⟨hcardG, -, -⟩⟩ := hcon
  apply hZ
  -- the deterministic part
  have hgood : c.goodSet N t K Z = omitGood (c.Hvisit N t) (D0Scale N) Z ∩
      omitGood H' (D0Scale N) Z := rfl
  refine ⟨?_, fun i hi => ⟨?_, ?_⟩⟩
  · -- `O(p)` omitted labels
    rw [hgood, Finset.compl_inter]
    have h1 := Finset.card_union_le (omitGood (c.Hvisit N t) (D0Scale N) Z)ᶜ
      (omitGood H' (D0Scale N) Z)ᶜ
    have h2 : (((omitGood (c.Hvisit N t) (D0Scale N) Z)ᶜ ∪ (omitGood H' (D0Scale N) Z)ᶜ).card : ℝ)
        ≤ ((omitGood (c.Hvisit N t) (D0Scale N) Z)ᶜ.card : ℝ) +
          ((omitGood H' (D0Scale N) Z)ᶜ.card : ℝ) := by exact_mod_cast h1
    have h3 : CH * pScale N + CG * pScale N ≤ K * pScale N := by
      have : CH + CG ≤ K := by
        have := le_abs_self CH; have := le_abs_self CG
        have : 0 ≤ |C₁₁| := abs_nonneg _
        linarith
      nlinarith
    linarith
  · -- `w_i = 1`
    rw [hgood, Finset.mem_inter] at hi
    have h1 := hi.1
    simp only [omitGood, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    exact weight_eq_one hχc hN1 t Z i h1.2
  · -- `∑_{i'∈𝒢} Γ(z_i, z_{i'}) ≲ D₀ τ³ M`
    rw [← Finset.add_sum_erase _ _ hi]
    have hdiag : c.Gamma N t (Z i) (Z i) ≤ K * tauScale N ^ 3 * Mscale N := by
      have := hK11 (tauScale N ^ 3 * Mscale N) (by positivity)
      have e : C₁₁ * Real.log N ^ κ₁₁ * (tauScale N ^ 3 * Mscale N) =
          C₁₁ * Real.log N ^ κ₁₁ * tauScale N ^ 3 * Mscale N := by ring
      rw [e] at this
      have := (hGb (Z i) (Z i)).2
      nlinarith
    -- off-diagonal: rows of `Γ/S` towards the retained labels (`omit_rows_le`)
    have hsub : (c.goodSet N t K Z).erase i ⊆
        (Finset.univ \ omitGreedy H' (D0Scale N) Z).erase i := by
      intro j hj
      rw [hgood] at hj
      simp only [omitGood, Finset.mem_erase, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_sdiff] at hj ⊢
      exact ⟨hj.1, hj.2.2.1⟩
    have hoff1 : ∑ j ∈ (c.goodSet N t K Z).erase i, H' (Z i) (Z j) ≤
        Cr * Real.sqrt (D0Scale N) * Real.log N :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => (hH'mem _ _).1).trans
        (hCr N (by omega) H' hH'mem (D0Scale N)
          (Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)) Z i)
    have hlog := hNl N hNl'
    have hsq0 : 0 ≤ Real.sqrt (D0Scale N) := Real.sqrt_nonneg _
    have hsqsq : Real.sqrt (D0Scale N) * Real.sqrt (D0Scale N) = D0Scale N :=
      Real.mul_self_sqrt hD0.le
    have hoff2 : Cr * Real.sqrt (D0Scale N) * Real.log N ≤ D0Scale N / 2 := by
      have h1 : Cr * Real.sqrt (D0Scale N) * Real.log N ≤
          Real.sqrt (D0Scale N) * (|Cr| * Real.log N) := by
        have := mul_le_mul_of_nonneg_right (le_abs_self Cr) (mul_nonneg hsq0 hL0)
        nlinarith
      have h2 : |Cr| * Real.log N ≤ Real.sqrt (D0Scale N) / 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 hsq0
      nlinarith
    have hD2 : 2 ≤ D0Scale N := by
      have h2 : 2 ≤ Real.sqrt (D0Scale N) := by nlinarith [abs_nonneg Cr]
      nlinarith
    have hoff : ∑ j ∈ (c.goodSet N t K Z).erase i, c.Gamma N t (Z i) (Z j) ≤
        D0Scale N / 2 * S := by
      have e : ∑ j ∈ (c.goodSet N t K Z).erase i, c.Gamma N t (Z i) (Z j) =
          (∑ j ∈ (c.goodSet N t K Z).erase i, H' (Z i) (Z j)) * S := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hH']
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right (hoff1.trans hoff2) hS0.le
    have e2 : K * D0Scale N * tauScale N ^ 3 * Mscale N = D0Scale N * S := by rw [hS]; ring
    rw [e2]
    have : S ≤ D0Scale N / 2 * S := by nlinarith
    linarith

end CoulombCutoff
