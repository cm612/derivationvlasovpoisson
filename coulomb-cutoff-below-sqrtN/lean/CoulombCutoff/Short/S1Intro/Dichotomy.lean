module

public import CoulombCutoff.Setting.Densities
public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Setting.VlasovPoisson
public import CoulombCutoff.Infra.VP.Characteristics
public import CoulombCutoff.Short.S1Intro.Occupation
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Close encounters: the dichotomy at `r ~ N^{-1/2}`

Realises the motivating computation of rev4 §1.1 (R4.1.1, R4.1.2; nodes A.S1.4, A.S1.5):
for `N` independent Vlasov characteristics with the law `f_in` and the first particle tagged,
let `A_r` be the event that some other particle comes within distance `r` of the tagged one at
some time in `[0, T]`.  Then `P(A_r | z) = 1 - (1 - q_r(z))^{N-1}` with `q_r(z) ≍_{z,T} r²`, and
`P(A_{r_N}) → 1` if `√N r_N → ∞`, `→ 0` if `√N r_N → 0`.

Differs from the paper (D12): a theorem (the paper gives a sketch, not used later); the
characteristics are an arbitrary `IsVlasovCharacteristic` for the classical solution; the
time-`t` position of a particle started at `z` at time `0` is `φ t 0 z`.  The conditional
statement is for `N` further particles (`Config N`), `N + 1` particles in total.
The `Q13` positivity of `f_t` is part of the proof (`f_in > 0` and transport), not a hypothesis.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- The set of initial points `z'` whose characteristic comes within `r` of that of `z` at some
time in `[0, T]`: the visit event for one specified partner. -/
def visitSet (φ : ℝ → ℝ → Phase → Phase) (T r : ℝ) (z : Phase) : Set Phase :=
  {z' | ∃ t ∈ Set.Icc (0 : ℝ) T, ‖(φ t 0 z').1 - (φ t 0 z).1‖ ≤ r}

/-- The visit set is closed (joint continuity of the characteristic flow, compactness of
`[0, T]`). -/
theorem isClosed_visitSet {ω : ℝ} {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ) (T r : ℝ) (z : Phase) :
    IsClosed (visitSet φ T r z) := by
  have hc := IsVlasovCharacteristic.continuous_aux hf hφ
  have hcl : IsClosed {p : Set.Icc (0 : ℝ) T × Phase |
      ‖(φ (p.1 : ℝ) 0 p.2).1 - (φ (p.1 : ℝ) 0 z).1‖ ≤ r} := by
    refine isClosed_le ?_ continuous_const
    have h1 : Continuous fun p : Set.Icc (0 : ℝ) T × Phase => φ (p.1 : ℝ) 0 p.2 :=
      hc.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_const.prodMk continuous_snd))
    have h2 : Continuous fun p : Set.Icc (0 : ℝ) T × Phase => φ (p.1 : ℝ) 0 z :=
      hc.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_const.prodMk continuous_const))
    exact ((continuous_fst.comp h1).sub (continuous_fst.comp h2)).norm
  have := isClosedMap_snd_of_compactSpace (X := Set.Icc (0 : ℝ) T) (Y := Phase) _ hcl
  convert this using 1
  ext z'
  constructor
  · rintro ⟨t, ht, h⟩; exact ⟨(⟨t, ht⟩, z'), h, rfl⟩
  · rintro ⟨⟨⟨t, ht⟩, z''⟩, h, rfl⟩; exact ⟨t, ht, h⟩

/-- rev4 R4.1.2 (A.S1.5): given the tagged particle at `z`, the probability that one of `N`
independent partners visits is `1 - (1 - q_r(z))^N`, `q_r(z) = f_in dz (visitSet)`; and
`q_r(z) ≍_{z,T} r²` for `r ∈ (0, 1]`. -/
theorem closeEncounter_prob_formula {ω c M B T : ℝ} (hT : 0 < T) {fin : Phase → ℝ}
    (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    (h0 : f 0 = fin) {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ)
    (r : ℝ) (z : Phase) (N : ℕ) :
    MeasurableSet (visitSet φ T r z) ∧
      initialLaw fin N {Y | ∃ j, Y j ∈ visitSet φ T r z} =
        1 - (1 - initialMeasure fin (visitSet φ T r z)) ^ N := by
  have hS : MeasurableSet (visitSet φ T r z) := (isClosed_visitSet hf hφ T r z).measurableSet
  refine ⟨hS, ?_⟩
  have h1 : IsProbabilityMeasure (initialMeasure fin) := by
    refine ⟨?_⟩
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfin.integrable
        (Filter.Eventually.of_forall fun z => (hfin.pos z).le), hfin.integral_eq_one]
    simp
  have : IsProbabilityMeasure (initialLaw fin N) := by unfold initialLaw; infer_instance
  have hset : {Y : Config N | ∃ j, Y j ∈ visitSet φ T r z} =
      (Set.univ.pi fun _ : Fin N => (visitSet φ T r z)ᶜ)ᶜ := by
    ext Y; simp
  have hpi : MeasurableSet (Set.univ.pi fun _ : Fin N => (visitSet φ T r z)ᶜ) :=
    MeasurableSet.univ_pi fun _ => hS.compl
  rw [hset, prob_compl_eq_one_sub hpi]
  unfold initialLaw
  rw [Measure.pi_pi, prob_compl_eq_one_sub hS, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- rev4 R4.1.2 (A.S1.5): `c₁ r² ≤ q_r(z) ≤ c₂ r²` for `r ∈ (0,1]`, constants depending on
`z, T` (and the datum). -/
theorem q_r_asymp {ω c M B T : ℝ} (hω : ω = 1 ∨ ω = -1) (hT : 0 < T) {fin : Phase → ℝ}
    (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    (h0 : f 0 = fin) {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ)
    (z : Phase) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (c₁ * r ^ 2) ≤ initialMeasure fin (visitSet φ T r z) ∧
        initialMeasure fin (visitSet φ T r z) ≤ ENNReal.ofReal (c₂ * r ^ 2) := by
  obtain ⟨c', hc', C, hCb⟩ := vp_bounds hω hT.le c M B
  have hsub : ∀ τ ∈ Set.Icc (0 : ℝ) T, τ ∈ Set.Icc (-1 : ℝ) (T + 1) := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hb := fun τ hτ => hCb fin f hfin hf h0 τ (hsub τ hτ)
  have hE : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x, ‖selfField ω f τ x‖ ≤ C := fun τ hτ x => by
    have := (hb τ hτ).2.2.2.2.2.2 0 (by norm_num) x
    simpa [norm_iteratedFDeriv_zero] using this
  have hC : 0 ≤ C := (norm_nonneg _).trans (hE 0 ⟨le_rfl, hT.le⟩ 0)
  have hLip : ∀ τ ∈ Set.Icc (0 : ℝ) T, LipschitzWith (Real.toNNReal C) (selfField ω f τ) := by
    intro τ hτ
    have hb' := hb τ hτ
    refine lipschitzWith_of_nnNorm_fderiv_le (hb'.2.2.1.differentiable (by norm_num))
      (fun x => ?_)
    have := hb'.2.2.2.2.2.2 1 (by norm_num) x
    rw [norm_iteratedFDeriv_one] at this
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC]
    exact this
  have hdec : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ w : Phase, f τ w ≤ C * Real.exp (-(c' * ‖w.2‖)) :=
    fun τ hτ => (hb τ hτ).2.2.2.1
  obtain ⟨c₂, hc₂, hup⟩ := visit_measure_upper hω hf h0 hφ hT hC hc' hE hLip hdec z
  obtain ⟨c₁, hc₁, hlow⟩ := visit_measure_lower hω hfin hf hφ hT hC hE hLip z
  exact ⟨c₁, c₂, hc₁, hc₂, fun r hr hr1 => ⟨hlow r hr hr1, hup r hr hr1⟩⟩

/-- Joint closedness of the visit relation `{(z, z') | z' ∈ visitSet φ T r z}`. -/
theorem isClosed_visitRel {ω : ℝ} {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ) (T r : ℝ) :
    IsClosed {p : Phase × Phase | p.2 ∈ visitSet φ T r p.1} := by
  have hc := IsVlasovCharacteristic.continuous_aux hf hφ
  have hcl : IsClosed {q : Set.Icc (0 : ℝ) T × (Phase × Phase) |
      ‖(φ (q.1 : ℝ) 0 q.2.2).1 - (φ (q.1 : ℝ) 0 q.2.1).1‖ ≤ r} := by
    refine isClosed_le ?_ continuous_const
    have h1 : Continuous fun q : Set.Icc (0 : ℝ) T × (Phase × Phase) => φ (q.1 : ℝ) 0 q.2.2 :=
      hc.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_const.prodMk (continuous_snd.comp continuous_snd)))
    have h2 : Continuous fun q : Set.Icc (0 : ℝ) T × (Phase × Phase) => φ (q.1 : ℝ) 0 q.2.1 :=
      hc.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_const.prodMk (continuous_fst.comp continuous_snd)))
    exact ((continuous_fst.comp h1).sub (continuous_fst.comp h2)).norm
  have := isClosedMap_snd_of_compactSpace (X := Set.Icc (0 : ℝ) T) (Y := Phase × Phase) _ hcl
  convert this using 1
  ext p
  constructor
  · rintro ⟨t, ht, h⟩; exact ⟨(⟨t, ht⟩, p), h, rfl⟩
  · rintro ⟨⟨⟨t, ht⟩, p'⟩, h, rfl⟩; exact ⟨t, ht, h⟩

/-- The visit set grows with the radius. -/
theorem visitSet_mono (φ : ℝ → ℝ → Phase → Phase) (T : ℝ) {r r' : ℝ} (h : r ≤ r') (z : Phase) :
    visitSet φ T r z ⊆ visitSet φ T r' z := fun _ ⟨t, ht, hr⟩ => ⟨t, ht, hr.trans h⟩

/-- Conditioning on the tagged particle: `P(A_ρ) = E_{z₀} P(some partner visits z₀)`
(`measurePreserving_piFinSuccAbove`, `Measure.prod_apply`). -/
theorem initialLaw_tagged_eq {ω : ℝ} {fin : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) (T ρ : ℝ) (N : ℕ) :
    initialLaw fin (N + 1) {Z | ∃ j : Fin (N + 1), j ≠ 0 ∧ ∃ t ∈ Set.Icc (0 : ℝ) T,
        ‖(φ t 0 (Z j)).1 - (φ t 0 (Z 0)).1‖ ≤ ρ} =
      ∫⁻ z, initialLaw fin N {Y | ∃ j, Y j ∈ visitSet φ T ρ z} ∂(initialMeasure fin) := by
  set S : Set (Phase × Config N) := {p | ∃ j, p.2 j ∈ visitSet φ T ρ p.1} with hSdef
  have hS : MeasurableSet S := by
    have : S = ⋃ j : Fin N, (fun p : Phase × Config N => (p.1, p.2 j)) ⁻¹'
        {q : Phase × Phase | q.2 ∈ visitSet φ T ρ q.1} := by
      ext p; simp [hSdef]
    rw [this]
    exact MeasurableSet.iUnion fun j => (isClosed_visitRel hf hφ T ρ).measurableSet.preimage
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have : SigmaFinite (initialMeasure fin) := by unfold initialMeasure; infer_instance
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => initialMeasure fin) 0
  have hA : {Z : Config (N + 1) | ∃ j : Fin (N + 1), j ≠ 0 ∧ ∃ t ∈ Set.Icc (0 : ℝ) T,
      ‖(φ t 0 (Z j)).1 - (φ t 0 (Z 0)).1‖ ≤ ρ} =
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Phase) 0 ⁻¹' S := by
    ext Z
    simp only [Set.mem_preimage, hSdef, Set.mem_ofPred_eq]
    change _ ↔ ∃ j : Fin N, Z j.succ ∈ visitSet φ T ρ (Z 0)
    constructor
    · rintro ⟨j, hj, h⟩
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
      exact ⟨k, h⟩
    · rintro ⟨k, h⟩
      exact ⟨k.succ, Fin.succ_ne_zero k, h⟩
  unfold initialLaw
  rw [hA, he.measure_preimage hS.nullMeasurableSet, Measure.prod_apply hS]
  rfl

/-- In real terms: `1 - (1 - q)^N = ofReal (1 - (1 - q.toReal)^N)` for `q ≤ 1`. -/
theorem one_sub_one_sub_pow_eq_ofReal {q : ENNReal} (hq : q ≤ 1) (N : ℕ) :
    1 - (1 - q) ^ N = ENNReal.ofReal (1 - (1 - q.toReal) ^ N) := by
  have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
  have ha1 : q.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hq
  have ha0 : 0 ≤ 1 - q.toReal := by linarith
  have h1 : 1 - q = ENNReal.ofReal (1 - q.toReal) := by
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal hqt]
  rw [h1, ← ENNReal.ofReal_pow ha0, ENNReal.ofReal_sub _ (pow_nonneg ha0 N), ENNReal.ofReal_one]

/-- Measurability of `z ↦ P(some partner visits z)`. -/
theorem measurable_visitAny {ω : ℝ} {fin : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) (T ρ : ℝ) (N : ℕ) :
    Measurable fun z => initialLaw fin N {Y | ∃ j, Y j ∈ visitSet φ T ρ z} := by
  have : SigmaFinite (initialMeasure fin) := by unfold initialMeasure; infer_instance
  have hS : MeasurableSet {p : Phase × Config N | ∃ j, p.2 j ∈ visitSet φ T ρ p.1} := by
    have : {p : Phase × Config N | ∃ j, p.2 j ∈ visitSet φ T ρ p.1} = ⋃ j : Fin N,
        (fun p : Phase × Config N => (p.1, p.2 j)) ⁻¹'
          {q : Phase × Phase | q.2 ∈ visitSet φ T ρ q.1} := by
      ext p; simp
    rw [this]
    exact MeasurableSet.iUnion fun j => (isClosed_visitRel hf hφ T ρ).measurableSet.preimage
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  unfold initialLaw
  exact measurable_measure_prodMk_left hS

/-- rev4 §1.1 (R4.1.1; A.S1.4), the dichotomy: for `N + 1` independent characteristics with
the first tagged, `A_r = {∃ j ≥ 1, ∃ t ∈ [0,T], |x_j(t) - x_0(t)| ≤ r}`,
`P(A_{r_N}) → 1` if `√N r_N → ∞` and `→ 0` if `√N r_N → 0`. -/
theorem closeEncounterDichotomy {ω c M B T : ℝ} (hω : ω = 1 ∨ ω = -1) (hT : 0 < T)
    {fin : Phase → ℝ}
    (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    (h0 : f 0 = fin) {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ)
    (r : ℕ → ℝ) :
    let A : (N : ℕ) → Set (Config (N + 1)) := fun N =>
      {Z | ∃ j : Fin (N + 1), j ≠ 0 ∧ ∃ t ∈ Set.Icc (0 : ℝ) T,
        ‖(φ t 0 (Z j)).1 - (φ t 0 (Z 0)).1‖ ≤ r N}
    (Tendsto (fun N : ℕ => Real.sqrt N * r N) atTop atTop →
      Tendsto (fun N : ℕ => initialLaw fin (N + 1) (A N)) atTop (𝓝 1)) ∧
    (Tendsto (fun N : ℕ => Real.sqrt N * r N) atTop (𝓝 0) →
      Tendsto (fun N : ℕ => initialLaw fin (N + 1) (A N)) atTop (𝓝 0)) := by
  intro A
  have hμ : IsProbabilityMeasure (initialMeasure fin) := ⟨by
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfin.integrable
        (Filter.Eventually.of_forall fun z => (hfin.pos z).le), hfin.integral_eq_one]
    simp⟩
  have : IsProbabilityMeasure (initialLaw fin 0) := by unfold initialLaw; infer_instance
  -- `F N z`: the conditional probability given the tagged particle at `z`
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → Phase → ENNReal, F = fun N z =>
      initialLaw fin N {Y | ∃ j, Y j ∈ visitSet φ T (r N) z} := ⟨_, rfl⟩
  have hA : ∀ N, initialLaw fin (N + 1) (A N) = ∫⁻ z, F N z ∂(initialMeasure fin) := fun N => by
    rw [hFdef]; exact initialLaw_tagged_eq hf hφ T (r N) N
  have hFm : ∀ N, Measurable (F N) := fun N => by
    rw [hFdef]; exact measurable_visitAny hf hφ T (r N) N
  have hFle : ∀ N, F N ≤ᵐ[initialMeasure fin] fun _ => 1 := fun N =>
    Filter.Eventually.of_forall fun z => by
      have : IsProbabilityMeasure (initialLaw fin N) := by unfold initialLaw; infer_instance
      rw [hFdef]; exact prob_le_one
  -- the real form of `F N z`
  obtain ⟨a, hadef⟩ : ∃ a : ℕ → Phase → ℝ,
      a = fun N z => (initialMeasure fin (visitSet φ T (r N) z)).toReal := ⟨_, rfl⟩
  have ha0 : ∀ N z, 0 ≤ a N z := fun N z => by rw [hadef]; exact ENNReal.toReal_nonneg
  have ha1 : ∀ N z, a N z ≤ 1 := fun N z => by
    rw [hadef]; simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := initialMeasure fin))
  have hFa : ∀ N z, F N z = ENNReal.ofReal (1 - (1 - a N z) ^ N) := fun N z => by
    rw [hFdef, hadef]
    simp only
    rw [(closeEncounter_prob_formula hT hfin hf h0 hφ (r N) z N).2]
    exact one_sub_one_sub_pow_eq_ofReal prob_le_one N
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨fun hinf => ?_, fun hzero => ?_⟩
  · -- `√N r_N → ∞`: `F N z → 1` for every `z`
    have hlim : ∀ z, Tendsto (fun N => F N z) atTop (𝓝 1) := by
      intro z
      obtain ⟨c₁, c₂, hc₁, hc₂, hq⟩ := q_r_asymp hω hT hfin hf h0 hφ z
      obtain ⟨m, hmdef⟩ : ∃ m : ℕ → ℝ, m = fun N => min (r N) 1 := ⟨_, rfl⟩
      have hpos : ∀ᶠ N in atTop, 0 < r N := by
        filter_upwards [hinf.eventually_gt_atTop 0] with N hN
        by_contra hr
        push Not at hr
        have : Real.sqrt N * r N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hr
        linarith
      have hmN : Tendsto (fun N : ℕ => Real.sqrt N * m N) atTop atTop := by
        rw [tendsto_atTop]
        intro b
        filter_upwards [tendsto_atTop.1 hinf b, tendsto_atTop.1 hsqrt b] with N h1 h2
        simp only [hmdef]
        rcases le_total (r N) 1 with h | h
        · rw [min_eq_left h]; exact h1
        · rw [min_eq_right h, mul_one]; exact h2
      have hNm : Tendsto (fun N : ℕ => (N : ℝ) * m N ^ 2) atTop atTop := by
        have := (tendsto_pow_atTop (two_ne_zero)).comp hmN
        refine this.congr fun N => ?_
        simp only [Function.comp_apply]
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      have hexp : Tendsto (fun N : ℕ => 1 - Real.exp (-(c₁ * ((N : ℝ) * m N ^ 2)))) atTop
          (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (hNm.const_mul_atTop hc₁))
      rw [sub_zero] at hexp
      have hreal : Tendsto (fun N => 1 - (1 - a N z) ^ N) atTop (𝓝 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp tendsto_const_nhds ?_ ?_
        · filter_upwards [hpos] with N hN
          have hm0 : 0 < m N := by simp only [hmdef]; exact lt_min hN one_pos
          have hm1 : m N ≤ 1 := by simp only [hmdef]; exact min_le_right _ _
          have hmr : m N ≤ r N := by simp only [hmdef]; exact min_le_left _ _
          have hqm := (hq (m N) hm0 hm1).1
          have hle : ENNReal.ofReal (c₁ * m N ^ 2) ≤ initialMeasure fin (visitSet φ T (r N) z) :=
            hqm.trans (measure_mono (visitSet_mono φ T hmr z))
          have hca : c₁ * m N ^ 2 ≤ a N z := by
            rw [hadef]
            exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hle
          have h1 : (1 - a N z) ^ N ≤ Real.exp (-(a N z)) ^ N :=
            pow_le_pow_left₀ (by linarith [ha1 N z]) (by linarith [Real.add_one_le_exp (-(a N z))]) N
          have h2 : Real.exp (-(a N z)) ^ N = Real.exp (-((N : ℝ) * a N z)) := by
            rw [← Real.exp_natCast_mul]; ring_nf
          have h3 : Real.exp (-((N : ℝ) * a N z)) ≤ Real.exp (-(c₁ * ((N : ℝ) * m N ^ 2))) := by
            refine Real.exp_le_exp.2 ?_
            have := mul_le_mul_of_nonneg_left hca (Nat.cast_nonneg N)
            nlinarith
          linarith
        · exact Filter.Eventually.of_forall fun N => by
            have := pow_nonneg (sub_nonneg.2 (ha1 N z)) N
            linarith
      have := ENNReal.tendsto_ofReal hreal
      rw [ENNReal.ofReal_one] at this
      exact this.congr fun N => (hFa N z).symm
    have := tendsto_lintegral_of_dominated_convergence (μ := initialMeasure fin) (fun _ => 1) hFm
      hFle (by simp) (Filter.Eventually.of_forall hlim)
    simpa [hA] using this
  · -- `√N r_N → 0`: `F N z → 0` for every `z`
    have hlim : ∀ z, Tendsto (fun N => F N z) atTop (𝓝 0) := by
      intro z
      obtain ⟨c₁, c₂, hc₁, hc₂, hq⟩ := q_r_asymp hω hT hfin hf h0 hφ z
      obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℕ → ℝ, ρ = fun N => max (r N) (1 / (N : ℝ)) := ⟨_, rfl⟩
      have hsmall : ∀ᶠ N : ℕ in atTop, |Real.sqrt N * r N| < 1 := by
        have := (continuous_abs.tendsto 0).comp hzero
        rw [abs_zero] at this
        exact this.eventually (gt_mem_nhds one_pos)
      have hup : Tendsto (fun N : ℕ => c₂ * ((Real.sqrt N * r N) ^ 2 + 1 / (N : ℝ))) atTop
          (𝓝 (c₂ * (0 ^ 2 + 0))) :=
        tendsto_const_nhds.mul ((hzero.pow 2).add tendsto_one_div_atTop_nhds_zero_nat)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        mul_zero] at hup
      have hreal : Tendsto (fun N => 1 - (1 - a N z) ^ N) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
        · exact Filter.Eventually.of_forall fun N => by
            have : (1 - a N z) ^ N ≤ 1 :=
              pow_le_one₀ (by linarith [ha1 N z]) (by linarith [ha0 N z])
            linarith
        · filter_upwards [hsmall, Filter.eventually_ge_atTop 1] with N hN hN1
          have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
          have hsq1 : 1 ≤ Real.sqrt N := by
            rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hN1'
          have hr1 : r N ≤ 1 := by
            have h := (abs_lt.1 hN).2
            by_contra hr
            push Not at hr
            nlinarith
          have hinv0 : 0 < 1 / (N : ℝ) := by positivity
          have hinv1 : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hN1'
          have hρ0 : 0 < ρ N := by simp only [hρdef]; exact lt_max_of_lt_right hinv0
          have hρ1 : ρ N ≤ 1 := by simp only [hρdef]; exact max_le hr1 hinv1
          have hrρ : r N ≤ ρ N := by simp only [hρdef]; exact le_max_left _ _
          have hqρ := (hq (ρ N) hρ0 hρ1).2
          have hle : initialMeasure fin (visitSet φ T (r N) z) ≤ ENNReal.ofReal (c₂ * ρ N ^ 2) :=
            (measure_mono (visitSet_mono φ T hrρ z)).trans hqρ
          have hac : a N z ≤ c₂ * ρ N ^ 2 := by
            rw [hadef]
            exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
          have hρsq : ρ N ^ 2 ≤ r N ^ 2 + (1 / (N : ℝ)) ^ 2 := by
            simp only [hρdef]
            rcases le_total (r N) (1 / (N : ℝ)) with h | h
            · rw [max_eq_right h]; nlinarith [sq_nonneg (r N)]
            · rw [max_eq_left h]; nlinarith [sq_nonneg (1 / (N : ℝ))]
          have hbern : 1 - (N : ℝ) * a N z ≤ (1 - a N z) ^ N := by
            have := one_add_mul_le_pow (a := -(a N z)) (by linarith [ha1 N z]) N
            simpa [sub_eq_add_neg] using this
          have hkey : (N : ℝ) * ρ N ^ 2 ≤ (Real.sqrt N * r N) ^ 2 + 1 / (N : ℝ) := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
            have : (N : ℝ) * (1 / (N : ℝ)) ^ 2 = 1 / (N : ℝ) := by
              field_simp
            nlinarith [mul_le_mul_of_nonneg_left hρsq (Nat.cast_nonneg (α := ℝ) N)]
          have := mul_le_mul_of_nonneg_left hac (Nat.cast_nonneg (α := ℝ) N)
          have := mul_le_mul_of_nonneg_left hkey hc₂.le
          nlinarith
      have := ENNReal.tendsto_ofReal hreal
      rw [ENNReal.ofReal_zero] at this
      exact this.congr fun N => (hFa N z).symm
    have := tendsto_lintegral_of_dominated_convergence (μ := initialMeasure fin) (fun _ => 1) hFm
      hFle (by simp) (Filter.Eventually.of_forall hlim)
    simpa [hA] using this

end CoulombCutoff
