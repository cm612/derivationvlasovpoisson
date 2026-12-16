module

public import CoulombCutoff.Setting.Densities
public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Setting.VlasovPoisson
public import CoulombCutoff.Infra.VP.Characteristics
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
theorem q_r_asymp {ω c M B T : ℝ} (hT : 0 < T) {fin : Phase → ℝ}
    (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    (h0 : f 0 = fin) {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ)
    (z : Phase) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (c₁ * r ^ 2) ≤ initialMeasure fin (visitSet φ T r z) ∧
        initialMeasure fin (visitSet φ T r z) ≤ ENNReal.ofReal (c₂ * r ^ 2) := by
  sorry

/-- rev4 §1.1 (R4.1.1; A.S1.4), the dichotomy: for `N + 1` independent characteristics with
the first tagged, `A_r = {∃ j ≥ 1, ∃ t ∈ [0,T], |x_j(t) - x_0(t)| ≤ r}`,
`P(A_{r_N}) → 1` if `√N r_N → ∞` and `→ 0` if `√N r_N → 0`. -/
theorem closeEncounterDichotomy {ω c M B T : ℝ} (hT : 0 < T) {fin : Phase → ℝ}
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
  sorry

end CoulombCutoff
