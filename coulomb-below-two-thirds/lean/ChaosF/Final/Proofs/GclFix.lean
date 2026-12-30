module
public import ChaosF.Final.Proofs.FluxFixA
public import ChaosF.Final.Proofs.GclStop

/-! # GCL part (4): the fixed-time particle gap for the general class `Cls` (general form of `flf_fix`).

`gcl_fix`: from `gcl_StopProp ζ T Cls` and `BaseData` for every `f ∈ Cls`, the statement `flx_FixG ζ β T Cls`.
The proofs are those of `flf_bad_prob` (through `gcl_transfer`, with the reference flow not needed: any `φ` serves in
`Tested`), `flf_good` (with `BaseData`, through `trf_centred`, `trf_abs`), and `flf_fix`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set Filter Metric
open scoped ENNReal

/-- The fixed-time transfer for a class `Cls` (general form of `flf_bad_prob`). -/
theorem gcl_bad_prob (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f) (hstop : gcl_StopProp ζ T Cls) :
    ∃ A C c : ℝ, 0 < A ∧ 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, Cls f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ (B : ℝ) (G : Set (Config N)),
        SampleGood A 1 (productLaw f t N) G → (∀ Z ∈ G, flx_gap ζ β f t Z ≤ ENNReal.ofReal B) →
        productLaw f 0 N {Z | ENNReal.ofReal B < flx_gap ζ β f t (particleFlow ζ β t Z)} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
  obtain ⟨A, C, c, hA, hC, hc, htr⟩ := gcl_transfer ζ hζ β hβ T pad C₀ c₀ Cls hCls hstop
  obtain ⟨N₀, hN₀⟩ := htr 0
  refine ⟨A, C, c, hA, hC, hc, N₀, fun f hf N hN hN2 t ht B G hG hGB => ?_⟩
  have hTest : Tested (N := N) ({ f := f, φ := fun _ _ z => z, ζ := ζ, β := β, T := T } : Env) A 0
      (fun Z te => t ≤ te → flx_gap ζ β f t (Z t) ≤ ENNReal.ofReal B) := by
    refine ⟨{t}, fun _ => G, ?_, ?_, ?_⟩
    · simp
    · intro s hs
      rw [Finset.mem_singleton] at hs
      subst hs
      exact ⟨ht, hG⟩
    · intro te _ Z _ hZ hte
      exact hGB _ (hZ t (Finset.mem_singleton_self t) hte)
  have hfin := (hN₀ f (fun _ _ z => z) hf N hN hN2 _ hTest).2
  refine le_trans (measure_mono ?_) hfin
  intro Z hZ
  simp only [Set.mem_setOf_eq] at hZ ⊢
  intro hQ
  exact absurd (hQ ht.2) (not_le.mpr hZ)

/-- The uniform cap of the particle gap, in the form used for the crude bound. -/
lemma gcl_cap {β : ℝ} (hβ : BetaRange β) {C₀ : ℝ} (hC0 : 0 ≤ C₀) {N : ℕ} (hN1 : 1 ≤ N) :
    (N : ℝ) * (8 / (coreRadius β N) ^ 2 + C₀) ≤ (8 + |C₀|) * (N : ℝ) ^ (5 / 2 : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h1 := fi_eps_bound hβ hN1
  have h2 : C₀ ≤ |C₀| * (N : ℝ) ^ (3 / 2 : ℝ) := by
    have := fi_eps_le_one (β := β) hN1
    nlinarith [abs_nonneg C₀, le_abs_self C₀]
  have hN52 : (N : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) ^ (5 / 2 : ℝ) := by
    calc (N : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) := by
          rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((1 : ℝ) + 3 / 2) := (Real.rpow_add hNr _ _).symm
      _ = (N : ℝ) ^ (5 / 2 : ℝ) := by norm_num
  have hsplit : (8 + |C₀|) * (N : ℝ) ^ (3 / 2 : ℝ) = 8 * (N : ℝ) ^ (3 / 2 : ℝ) + |C₀| * (N : ℝ) ^ (3 / 2 : ℝ) := by
    ring
  have h4 : 8 / (coreRadius β N) ^ 2 + C₀ ≤ (8 + |C₀|) * (N : ℝ) ^ (3 / 2 : ℝ) := by linarith
  calc (N : ℝ) * (8 / (coreRadius β N) ^ 2 + C₀) ≤ (N : ℝ) * ((8 + |C₀|) * (N : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h4 hNr.le
    _ = (8 + |C₀|) * (N : ℝ) ^ (5 / 2 : ℝ) := by rw [← hN52]; ring

/-- The particle law of the gap as an integral over the datum. -/
theorem gcl_lint_map {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {β T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫⁻ Z, flx_gap ζ β f t Z ∂(particleLaw (N := N) ζ β f t) =
      ∫⁻ Z, flx_gap ζ β f t (particleFlow ζ β t Z) ∂(productLaw f 0 N) := by
  have hN0 : 0 < N := by omega
  have hflow : Measurable (particleFlow ζ β t) :=
    (tag_flow_meas ζ hζ β (show 1 ≤ N by omega)).comp (measurable_const.prodMk measurable_id)
  have hgm : Measurable (fun Z : Config N => flx_gap ζ β f t Z) := by
    have hfun : (fun Z : Config N => flx_gap ζ β f t Z) = (fun Z : Config N => flx_gap ζ β (fi_f T f) t Z) :=
      funext fun Z => (fi_gap_eq ht Z).symm
    rw [hfun]
    exact fi_gapZ_meas_base hζ hf hN0 t
  unfold particleLaw
  rw [lintegral_map hgm hflow]

/-- The crude bound for every `N >= 2`: the particle gap has the uniform cap `N (8 ε⁻² + C₀)`. -/
theorem gcl_crude {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {β T pad C₀ c₀ : ℝ} (hβ : BetaRange β) {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫⁻ Z, flx_gap ζ β f t Z ∂(particleLaw (N := N) ζ β f t) ≤
      ENNReal.ofReal ((8 + |C₀|) * (N : ℝ) ^ (5 / 2 : ℝ)) := by
  have := tag_productLaw_probB hf N
  rw [gcl_lint_map hζ hf hN ht]
  have hC0 : 0 ≤ C₀ := hf.C_pos.le
  calc ∫⁻ Z, flx_gap ζ β f t (particleFlow ζ β t Z) ∂(productLaw f 0 N)
      ≤ ∫⁻ _Z, ENNReal.ofReal ((8 + |C₀|) * (N : ℝ) ^ (5 / 2 : ℝ)) ∂(productLaw f 0 N) :=
        lintegral_mono fun Z => (fi_gap_le_base hζ hf (by omega) ht (particleFlow ζ β t Z)).trans
          (ENNReal.ofReal_le_ofReal (gcl_cap hβ hC0 (show 1 ≤ N by omega)))
    _ = ENNReal.ofReal ((8 + |C₀|) * (N : ℝ) ^ (5 / 2 : ℝ)) := by
        rw [lintegral_const, measure_univ, mul_one]


/-- Splitting the particle integral along the bad event of the flow. -/
theorem gcl_split {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {β T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) (B : ℝ) (p : ℝ≥0∞)
    (hbad : productLaw f 0 N {Z | ENNReal.ofReal B < flx_gap ζ β f t (particleFlow ζ β t Z)} ≤ p) :
    ∫⁻ Z, flx_gap ζ β f t Z ∂(particleLaw (N := N) ζ β f t) ≤
      ENNReal.ofReal B + ENNReal.ofReal ((N : ℝ) * (8 / (coreRadius β N) ^ 2 + C₀)) * p := by
  have := tag_productLaw_probB hf N
  have hN0 : 0 < N := by omega
  rw [gcl_lint_map hζ hf hN ht]
  set Gm : ℝ≥0∞ := ENNReal.ofReal ((N : ℝ) * (8 / (coreRadius β N) ^ 2 + C₀)) with hGm
  have hpt : ∀ Z : Config N, flx_gap ζ β f t (particleFlow ζ β t Z) ≤
      ENNReal.ofReal B + Set.indicator {Z : Config N | ENNReal.ofReal B < flx_gap ζ β f t (particleFlow ζ β t Z)}
        (fun _ => Gm) Z := by
    intro Z
    by_cases hZ : ENNReal.ofReal B < flx_gap ζ β f t (particleFlow ζ β t Z)
    · rw [Set.indicator_of_mem (show Z ∈ {Z : Config N | ENNReal.ofReal B <
          flx_gap ζ β f t (particleFlow ζ β t Z)} from hZ)]
      exact (fi_gap_le_base hζ hf hN0 ht _).trans le_add_self
    · rw [Set.indicator_of_notMem (fun h => hZ h), add_zero]
      exact not_lt.mp hZ
  calc ∫⁻ Z, flx_gap ζ β f t (particleFlow ζ β t Z) ∂(productLaw f 0 N)
      ≤ ∫⁻ Z, (ENNReal.ofReal B + Set.indicator {Z : Config N | ENNReal.ofReal B <
            flx_gap ζ β f t (particleFlow ζ β t Z)} (fun _ => Gm) Z) ∂(productLaw f 0 N) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal B + ∫⁻ Z, Set.indicator {Z : Config N | ENNReal.ofReal B <
            flx_gap ζ β f t (particleFlow ζ β t Z)} (fun _ => Gm) Z ∂(productLaw f 0 N) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal B + Gm * p :=
        add_le_add le_rfl ((lintegral_indicator_const_le _ _).trans (mul_le_mul_of_nonneg_left hbad zero_le))


/-- Step 1: the fixed-time gap bound on a good set of confidence `a`. -/
theorem gcl_good (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
        ∃ G : Set (Config N), SampleGood a 1 (productLaw f t N) G ∧ ∀ Z ∈ G,
          flx_gap ζ β f t Z ≤ ENNReal.ofReal (C * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
            likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2))) := by
  obtain ⟨C₁, hC₁, N₁, h1⟩ := trf_centred T pad Cf cf (a + 1) (by linarith)
  obtain ⟨C₃, hC₃, N₃, h3⟩ := trf_abs T pad Cf cf (a + 1) (by linarith)
  refine ⟨C₁ + 9 / 8 * C₃, by positivity, max N₁ N₃, fun f hf N hN hN2 t ht => ?_⟩
  have hNa : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNb : N₃ ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := by omega
  obtain ⟨G₁, hG₁, hsum₁⟩ := h1 f hf N hNa hN2 t ht
  obtain ⟨G₂, hG₂, hsum₂⟩ := h3 f hf N hNb hN2 t ht (coreRadius β N) (flf_eps_ge hβ hN1)
    (flf_eps_le_D hβ hN1) (flf_kap N (coreRadius β N)) (flf_kap_meas _ _) (flf_kap_nonneg _ _)
    (flf_kap_symm _ _) (flf_kap_le _ _) (flf_kap_zero _ _)
  refine ⟨G₁ ∩ G₂, flf_union ha hN1 hG₁ hG₂, ?_⟩
  intro Z hZ
  have hgap : flx_gap ζ β f t Z = ENNReal.ofReal (∑ i : Fin N, ‖newtonForce ζ β Z i - E f t (Z i).1‖) := by
    unfold flx_gap
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  have s1 := hsum₁ Z hZ.1
  have s2 := hsum₂ Z hZ.2
  have hq : charge N / coreRadius β N ^ 2 = (N : ℝ)⁻¹ / coreRadius β N ^ 2 := rfl
  rw [hq] at s2
  have e1 := flf_gap_real hζ hβ hN2 f t Z
  have hX0 : 0 ≤ (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  have hY0 : 0 ≤ likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2) := by
    apply mul_nonneg (sq_nonneg _)
    exact div_nonneg (inv_nonneg.2 (by positivity)) (sq_nonneg _)
  have hid : C₁ * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) = C₁ * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) := by ring
  have hid2 : (C₁ + 9 / 8 * C₃) * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
      likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2)) =
      C₁ * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) + 9 / 8 * (C₃ * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
      likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2))) + C₁ * (likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2)) := by
    ring
  have hbd : ∑ i : Fin N, ‖newtonForce ζ β Z i - E f t (Z i).1‖ ≤
      (C₁ + 9 / 8 * C₃) * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
        likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2)) := by
    rw [hid2]
    have hC1Y : 0 ≤ C₁ * (likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2)) :=
      mul_nonneg hC₁.le hY0
    have hC3 : 0 ≤ 9 / 8 * (C₃ * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
        likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2))) := by
      have := add_nonneg hX0 hY0
      positivity
    linarith
  rw [hgap]
  exact ENNReal.ofReal_le_ofReal hbd

/-- **gcl_fix**: the fixed-time particle gap bound `flx_FixG` for the class `Cls`. -/
theorem gcl_fix (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f)
    (hstop : gcl_StopProp ζ T Cls) : flx_FixG ζ β T Cls := by
  unfold flx_FixG
  obtain ⟨A, Cb, cb, hA, hCb, hcb, N₁, hbad⟩ := gcl_bad_prob ζ hζ β hβ T pad C₀ c₀ Cls hCls hstop
  obtain ⟨Cg, hCg, N₂, hgood⟩ := gcl_good ζ hζ β hβ T pad C₀ c₀ A hA
  obtain ⟨K, hK0, hK⟩ := fi_exp_bound cb hcb
  have hk0 : 0 < 8 + |C₀| := by positivity
  have hkK : 0 ≤ (8 + |C₀|) * Cb * K := by positivity
  have hkN : 0 ≤ (8 + |C₀|) * ((max N₁ N₂ : ℕ) : ℝ) ^ (11 / 6 : ℝ) := by positivity
  refine ⟨Cg + (8 + |C₀|) * Cb * K + (8 + |C₀|) * ((max N₁ N₂ : ℕ) : ℝ) ^ (11 / 6 : ℝ), by positivity,
    fun f hf0 N hN2 t ht => ?_⟩
  have hf := hCls f hf0
  have hN1 : 1 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hε : 0 < coreRadius β N := flx_hr β (by omega)
  have hX0 : 0 ≤ (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  have hY0 : 0 ≤ likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2) := by
    apply mul_nonneg (sq_nonneg _)
    exact div_nonneg (inv_nonneg.2 hNr.le) (sq_nonneg _)
  set X : ℝ := (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) with hX
  set Y : ℝ := likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2) with hY
  set k : ℝ := 8 + |C₀| with hk
  have hXY : 0 ≤ X + Y := add_nonneg hX0 hY0
  -- `N^(5/2) = X N^(11/6)`
  have hXN : X * (N : ℝ) ^ (11 / 6 : ℝ) = (N : ℝ) ^ (5 / 2 : ℝ) := by
    rw [hX]
    calc (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (11 / 6 : ℝ)
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (11 / 6 : ℝ) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((1 : ℝ) + -(1 / 3 : ℝ) + 11 / 6) := by
          rw [Real.rpow_add hNr, Real.rpow_add hNr]
      _ = (N : ℝ) ^ (5 / 2 : ℝ) := by norm_num
  have hN52 : (N : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) ^ (5 / 2 : ℝ) := by
    calc (N : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) := by
          rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((1 : ℝ) + 3 / 2) := (Real.rpow_add hNr _ _).symm
      _ = (N : ℝ) ^ (5 / 2 : ℝ) := by norm_num
  -- the uniform cap of the gap
  have hcap : (N : ℝ) * (8 / (coreRadius β N) ^ 2 + C₀) ≤ k * (N : ℝ) ^ (5 / 2 : ℝ) := by
    have h1 := fi_eps_bound hβ hN1
    have h2 : C₀ ≤ |C₀| * (N : ℝ) ^ (3 / 2 : ℝ) := by
      have := fi_eps_le_one (β := β) hN1
      nlinarith [abs_nonneg C₀, le_abs_self C₀]
    have h3 : k * (N : ℝ) ^ (3 / 2 : ℝ) = 8 * (N : ℝ) ^ (3 / 2 : ℝ) + |C₀| * (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [hk]; ring
    have h4 : 8 / (coreRadius β N) ^ 2 + C₀ ≤ k * (N : ℝ) ^ (3 / 2 : ℝ) := by linarith
    calc (N : ℝ) * (8 / (coreRadius β N) ^ 2 + C₀) ≤ (N : ℝ) * (k * (N : ℝ) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 hNr.le
      _ = k * (N : ℝ) ^ (5 / 2 : ℝ) := by rw [← hN52]; ring
  by_cases hbig : max N₁ N₂ ≤ N
  · -- the good event: the bad probability and the split along the flow
    obtain ⟨G, hGs, hGB⟩ := hgood f hf N (le_trans (le_max_right N₁ N₂) hbig) hN2 t ht
    have hbN := hbad f hf0 N (le_trans (le_max_left N₁ N₂) hbig) hN2 t ht (Cg * (X + Y)) G hGs hGB
    have hsplit := gcl_split hζ hf hN2 ht (Cg * (X + Y)) _ hbN
    have hG0 : 0 ≤ (N : ℝ) * (8 / (coreRadius β N) ^ 2 + C₀) :=
      mul_nonneg hNr.le (add_nonneg (by positivity) (hf.C_pos.le))
    rw [← ENNReal.ofReal_mul hG0] at hsplit
    have hexp0 : 0 ≤ Cb * Real.exp (-cb * likelihoodScale N) := by positivity
    have hreal : (N : ℝ) * (8 / (coreRadius β N) ^ 2 + C₀) * (Cb * Real.exp (-cb * likelihoodScale N))
        ≤ k * Cb * K * X := by
      have key : (N : ℝ) ^ (5 / 2 : ℝ) * (Cb * Real.exp (-cb * likelihoodScale N)) =
          X * (Cb * ((N : ℝ) ^ (11 / 6 : ℝ) * Real.exp (-cb * likelihoodScale N))) := by
        rw [← hXN]; ring
      calc (N : ℝ) * (8 / (coreRadius β N) ^ 2 + C₀) * (Cb * Real.exp (-cb * likelihoodScale N))
          ≤ k * (N : ℝ) ^ (5 / 2 : ℝ) * (Cb * Real.exp (-cb * likelihoodScale N)) :=
            mul_le_mul_of_nonneg_right hcap hexp0
        _ = k * (X * (Cb * ((N : ℝ) ^ (11 / 6 : ℝ) * Real.exp (-cb * likelihoodScale N)))) := by
            rw [mul_assoc, key]
        _ ≤ k * (X * (Cb * K)) := by
            apply mul_le_mul_of_nonneg_left _ hk0.le
            apply mul_le_mul_of_nonneg_left _ hX0
            exact mul_le_mul_of_nonneg_left (hK N hN1) hCb.le
        _ = k * Cb * K * X := by ring
    calc ∫⁻ Z, flx_gap ζ β f t Z ∂(particleLaw (N := N) ζ β f t)
        ≤ ENNReal.ofReal (Cg * (X + Y)) +
            ENNReal.ofReal ((N : ℝ) * (8 / (coreRadius β N) ^ 2 + C₀) * (Cb * Real.exp (-cb * likelihoodScale N))) :=
          hsplit
      _ ≤ ENNReal.ofReal (Cg * (X + Y)) + ENNReal.ofReal (k * Cb * K * X) :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal hreal)
      _ = ENNReal.ofReal (Cg * (X + Y) + k * Cb * K * X) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal ((Cg + (8 + |C₀|) * Cb * K + (8 + |C₀|) * ((max N₁ N₂ : ℕ) : ℝ) ^ (11 / 6 : ℝ)) *
            (X + Y)) := by
          apply ENNReal.ofReal_le_ofReal
          have hNN : 0 ≤ (8 + |C₀|) * ((max N₁ N₂ : ℕ) : ℝ) ^ (11 / 6 : ℝ) * (X + Y) := by positivity
          nlinarith [mul_nonneg hkK hY0]
  · -- the small range: the crude uniform cap
    replace hbig := not_le.mp hbig
    have hcr := gcl_crude hζ hβ hf hN2 ht
    have hNle : (N : ℝ) ≤ ((max N₁ N₂ : ℕ) : ℝ) := by exact_mod_cast hbig.le
    have hpow : (N : ℝ) ^ (11 / 6 : ℝ) ≤ ((max N₁ N₂ : ℕ) : ℝ) ^ (11 / 6 : ℝ) :=
      Real.rpow_le_rpow hNr.le hNle (by norm_num)
    calc ∫⁻ Z, flx_gap ζ β f t Z ∂(particleLaw (N := N) ζ β f t)
        ≤ ENNReal.ofReal (k * (N : ℝ) ^ (5 / 2 : ℝ)) := hcr
      _ ≤ ENNReal.ofReal ((Cg + (8 + |C₀|) * Cb * K + (8 + |C₀|) * ((max N₁ N₂ : ℕ) : ℝ) ^ (11 / 6 : ℝ)) *
            (X + Y)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← hXN]
          have hA1 : k * (X * (N : ℝ) ^ (11 / 6 : ℝ)) ≤ k * (X * ((max N₁ N₂ : ℕ) : ℝ) ^ (11 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hX0) hk0.le
          have hC1 : 0 ≤ Cg + (8 + |C₀|) * Cb * K := by positivity
          nlinarith [mul_nonneg hC1 hXY, mul_nonneg hkN hXY, mul_nonneg hkN hX0]



end ChaosF.Proofs
