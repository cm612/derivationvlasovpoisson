module

public import CoulombCutoff.MainTheoremLong
public import CoulombCutoff.Long.S2Law.Deduction
public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Long.S2Law.ReferenceDensity
public import CoulombCutoff.Long.S2Law.VPBoundsLong
public import CoulombCutoff.Long.S1Intro.Defs
public import CoulombCutoff.Infra.VP.Transport

/-!
# Remark 2(ii) of rev3, general weight: the entropy bound with a positive density `g_t`

Realises the sentence after Remark 2(ii) of rev3 (L230-237; node B.1.3): "(ii) When `W=f_{in}` we
also obtain `sup_{t≤T} Ent(F_N(t) | f_t^{⊗N}) ≲ N^{α_β+ν}`, where `Ent(P | Q) := ∫ log(dP/dQ) dP`
when `P` is absolutely continuous with respect to `Q`, and `Ent(P | Q) := +∞` otherwise. In general
the entropy estimate holds with `f_t` replaced by a positive density `g_t` at `L¹` distance `O(1/N)`,
transported by the same field. We return to `f_t` in (eq:likelihood) by estimating the probability of
starting close to its zero set."

Lean form: `remark2ii_general` takes an arbitrary weight `W` with `IsLongDatum W n fin` (not only
`W = f_in`) and produces, for every classical solution `f` with `f 0 = fin` satisfying the hypotheses
of Theorem 1 and every `N ≥ 2`, a function `g` with
* (a) `g t z > 0` on `[0,T]`;
* (b) `∫ g_t = 1` and `∫ |g_t - f_t| ≤ C/N` on `[0,T]`, with `C` independent of `f` and `N`;
* (c) transport: `g_t(φ_{t,0} z) = g_0 z` for every family `φ` of characteristics of `f`;
* (d) `Ent(F_N(t) | g_t^{⊗N}) = klDiv (law of Z(t)) (g_t^{⊗N}) ≤ C N^{α_β+ν}` for every cutoff
  kernel `K_ε` (`ε = N^{-β}`) and every particle flow `Φ` with that kernel.

Construction. `g` is the reference density `g_t = g_0 ∘ φ_{0,t}` of rev3 §2.1 (`eq:g`,
`referenceDensity`, B.2.8), with the mollifier `ϕ` and constant `C_g` of `exists_isMollifier` and
`exists_mollifierConstant`. (a) and (b) are the pointwise bounds `|g_t - f_t| ≤ C N^{-1} W_t` and
positivity of `referenceDensity_bounds`; `∫ W_t = ∫ W = 1` by Liouville for the characteristic flow
(`measurePreserving_characteristic_of_lipschitzOn`), which makes the `L¹` bound uniform. (c) uses the
uniqueness of characteristics (`IsVlasovCharacteristic.unique`, A.I4.1). (d) is clause 2 of
`long_deduction` (the entropy against the reference density, rev3 §2.3, B.2.12) with
`κ = min ν (1/200000)`, which gives `p = pLong β κ N = N^{α_β + 10κ/42} ≤ N^{α_β+ν}`
(`pLong_eq_rpow`, using `aZero β / 42 = α_β`).

Differs from the paper: (1) the paper states the `L¹` estimate and the entropy bound for "a positive
density `g_t`" without naming it; here `g` is the explicit reference density of `eq:g`, and the claim is
existential in `g` (chosen after `f` and `N`, before `K_ε` and `Φ`). (2) The constant in (b) is
`C/N` exactly, with no logarithm, because `W` is a probability density (`IsLongDatum`, `∫ W = 1`).
(3) The `L¹` distance is for `g_t` against `f_t` at the same time `t`; the transport in (c) is for
every characteristic family (unique). (4) The reading "`W = f_{in}`" of Remark 2(ii) is replaced by
an arbitrary `W` of `eq:data`, as the sentence asks; the entropy is against `initialLaw fin N` as in
`remark2ii_entropy`. (5) Hypotheses as in `remark2ii_entropy` (Theorem 1, `β ≤ 67/120 ∨` `eq:disp`,
`N ≥ 2`, `ν > 0`, `C₀` arbitrary); the constant `C` depends on `ω, T, β, c, C₀, ν, W, n, fin`.
(6) `κ` is chosen by the proof (`κ = min ν (1/200000)`), the paper's `κ` being a free parameter in
`(0, 10^{-5})`.

Main declarations: `aZero_div_42`, `pLong_eq_rpow`, `integral_weight_characteristic`,
`remark2ii_general`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The exponent identity `a_0 / 42 = α_β` (rev3 §2.2 and §1.3; B.1.12). -/
theorem aZero_div_42 (β : ℝ) : aZero β * (1 / 42) = alphaBeta β := by
  unfold aZero alphaBeta aStar yExp
  rw [max_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 42)]
  congr 1 <;> ring

/-- The particle-scale exponent: `p = L^a = N^{α_β + 10κ/42}` (rev3 §2.2, `p = L^a`). -/
theorem pLong_eq_rpow (β κ : ℝ) (N : ℕ) :
    pLong β κ N = (N : ℝ) ^ (alphaBeta β + 10 * κ / 42) := by
  unfold pLong lScale aExp
  rw [← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  linarith [aZero_div_42 β]

/-- Liouville for the characteristic flow on `[-1, T+1]`: `∫ W(φ_{0,t} z) dz = ∫ W` for a continuous
integrable `W` with `∫ W = 1` (the flow is measure preserving, A.I4.3). -/
theorem integral_weight_characteristic {ω T C : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) (hT : 0 ≤ T)
    (hfd : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x, ‖fderiv ℝ (selfField ω f t) x‖ ≤ C)
    {W : Phase → ℝ} (hWc : Continuous W) (hWi : Integrable W) (hW1 : ∫ z, W z = 1)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) (T + 1)) :
    Integrable (fun z => W (φ 0 t z)) ∧ ∫ z, W (φ 0 t z) = 1 := by
  have hs : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  have hLip : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), LipschitzWith (Real.toNNReal C) (selfField ω f τ) := by
    intro τ hτ
    refine lipschitzWith_of_nnNorm_fderiv_le (hf.field_differentiable τ) fun x => ?_
    apply NNReal.coe_le_coe.1
    rw [coe_nnNorm]
    exact (hfd τ hτ x).trans (Real.le_coe_toNNReal C)
  have mp := measurePreserving_characteristic_of_lipschitzOn hω hf hLip hφ hs ht
  refine ⟨mp.integrable_comp_of_integrable hWi, ?_⟩
  have h := integral_map (μ := volume) mp.measurable.aemeasurable hWc.aestronglyMeasurable
  rw [mp.map_eq] at h
  rw [← h]
  exact hW1

/-- **Remark 2(ii), general weight** (rev3 L230-237; B.1.3): for `IsLongDatum W n fin` there is a
positive density `g_t` at `L¹` distance `C/N` from `f_t`, transported by the characteristic flow,
with `Ent(F_N(t) | g_t^{⊗N}) ≤ C N^{α_β+ν}`. -/
theorem remark2ii_general :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ ν : ℝ, 0 < ν → ∀ n : ℝ, ∀ W : Phase → ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
    ∃ C : ℝ, ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ N : ℕ, 2 ≤ N → ∃ g : ℝ → Phase → ℝ,
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase, 0 < g t z) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∫ z, g t z = 1 ∧ ∫ z, |g t z - f t z| ≤ C / N) ∧
        (∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
          ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase, g t (φ t 0 z) = g 0 z) ∧
        (∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
          ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            InformationTheory.klDiv ((initialLaw fin N).map (Φ t))
                (Measure.pi (fun _ : Fin N => vlasovMeasure g t)) ≤
              ENNReal.ofReal (C * (N : ℝ) ^ (alphaBeta β + ν))) := by
  intro ω hωmem T hT β hβ c hc C₀ ν hν n W fin hdata
  have hω : ω = 1 ∨ ω = -1 := by simpa using hωmem
  -- the mollifier, its constant and the reference bounds, all chosen before `f`
  obtain ⟨ϕ, hϕ⟩ := exists_isMollifier
  obtain ⟨Cg, hCg⟩ := exists_mollifierConstant hdata hϕ
  obtain ⟨Cref, Cσ, Csα, hR⟩ := referenceDensity_bounds hωmem hT hdata hϕ hCg
  obtain ⟨Cw, αw, hvb⟩ := vp_bounds_long ω hωmem T hT W n fin hdata
  -- the parameter `κ` of `long_deduction`
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min ν (1 / 200000) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact lt_min hν (by norm_num)
  have hκ1 : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000) :=
    ⟨hκ0, by rw [hκ]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have hκν : 10 * κ / 42 ≤ ν := by
    have : κ ≤ ν := by rw [hκ]; exact min_le_left _ _
    linarith
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hωmem, hT, hβ, hc, hκ1, hdata, hϕ, hCg⟩
  obtain ⟨CL, hL⟩ := long_deduction log_correction_holds paths_holds ω T β c κ W n fin ϕ Cg hLD
    C₀ 1 one_pos
  refine ⟨max (max Cref 0) (max CL 0), ?_⟩
  intro f hf hf0 hdisp N hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω hf
  have hR' := hR f hf hf0 φ hφ N hN
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) T, t ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hfd : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x, ‖fderiv ℝ (selfField ω f t) x‖ ≤ Cw :=
    (hvb f hf hf0 φ hφ).fderiv_field_le
  have hsol : LongSolution ω T β c fin f φ := ⟨hf, hf0, hdisp, hφ⟩
  -- positivity of `g` and the constant bounds of `referenceDensity_bounds`
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      0 < referenceDensity ϕ Cg W fin φ N t z := fun t ht z =>
    (hR'.2.2 t (hmem t ht)).2.1 z
  -- the parameters of Remark 2(ii) general, uniform in `f`
  have hp0 : 0 ≤ pLong β κ N := by unfold pLong lScale; positivity
  have hpN : pLong β κ N ≤ (N : ℝ) ^ (alphaBeta β + ν) := by
    rw [pLong_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  have hpart : CL * pLong β κ N ≤
      max (max Cref 0) (max CL 0) * (N : ℝ) ^ (alphaBeta β + ν) :=
    calc CL * pLong β κ N ≤ max CL 0 * pLong β κ N :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hp0
      _ ≤ max CL 0 * (N : ℝ) ^ (alphaBeta β + ν) :=
          mul_le_mul_of_nonneg_left hpN (le_max_right _ _)
      _ ≤ max (max Cref 0) (max CL 0) * (N : ℝ) ^ (alphaBeta β + ν) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg hN0.le _)
  refine ⟨referenceDensity ϕ Cg W fin φ N, fun t ht z => hpos t ht z, ?_, ?_, ?_⟩
  · -- (b): `∫ g_t = 1` and the `L¹` bound
    intro t ht
    have hW := integral_weight_characteristic hω hf hφ hT.le hfd hdata.W_contDiff.continuous
      hdata.W_integrable hdata.W_integral (hmem t ht)
    refine ⟨(hR'.2.2 t (hmem t ht)).2.2.1, ?_⟩
    have hCC : Cref ≤ max (max Cref 0) (max CL 0) := (le_max_left Cref 0).trans (le_max_left _ _)
    have hbound : ∀ z, |referenceDensity ϕ Cg W fin φ N t z - f t z| ≤
        max (max Cref 0) (max CL 0) * (N : ℝ)⁻¹ * W (φ 0 t z) := fun z =>
      ((hR'.2.2 t (hmem t ht)).2.2.2.2.2.1 z).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCC (inv_nonneg.2 hN0.le)) (hdata.W_pos _).le)
    have hint : ∫ z, |referenceDensity ϕ Cg W fin φ N t z - f t z| ≤
        ∫ z, max (max Cref 0) (max CL 0) * (N : ℝ)⁻¹ * W (φ 0 t z) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
        (hW.1.const_mul (max (max Cref 0) (max CL 0) * (N : ℝ)⁻¹))
        (Filter.Eventually.of_forall hbound)
    rw [integral_const_mul, hW.2, mul_one] at hint
    rw [div_eq_mul_inv]
    exact hint
  · -- (c): transport along every characteristic family (uniqueness)
    intro φ' hφ' t _ z
    have he : φ = φ' := IsVlasovCharacteristic.unique hω hf hφ hφ'
    rw [← he]
    show initialReference ϕ Cg W fin N (φ 0 t (φ t 0 z)) =
      initialReference ϕ Cg W fin N (φ 0 0 z)
    rw [IsVlasovCharacteristic.comp hω hf hφ 0 t 0 z]
  · -- (d): entropy against the reference density, from `long_deduction`
    intro Kε hKε Φ hΦ t ht
    have hcl := hL f φ hsol N hN Kε hKε Φ hΦ
    exact (hcl.2.1 t ht).trans (ENNReal.ofReal_le_ofReal hpart)

end CoulombCutoff
