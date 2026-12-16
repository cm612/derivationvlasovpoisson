module

public import CoulombCutoff.Infra.VP.Characteristics
public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Infra.Flow.Liouville
public import CoulombCutoff.Infra.Flow.Density
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Transport along characteristics

Realises "`f_t = f_s ∘ φ_{s,t}`", conservation of the measure `f_t dz` along characteristics and
positivity of `f_t` (infrastructure I4; nodes A.I4.2, A.I4.3; R4.2.1 first step, R4.4.1, R4.4.3,
R4.4.17a). With `φ s t z` the position at `s` of the characteristic through `z` at `t`:
`f s (φ s t z) = f t z`; `φ s t` preserves Lebesgue measure on `Phase` (Liouville for the
time-dependent field `(v, E_t(x))`, needs A.I2.3) and pushes `f_t dz` to `f_s dz`.
Differs from the paper: positivity of `f_t` (all `t`) is made explicit, from the datum's.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `f` is constant along characteristics (A.I4.2): `f_s (φ_{s,t} z) = f_t z`. -/
theorem vpSolution_comp_characteristic {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) (s t : ℝ) (z : Phase) : f s (φ s t z) = f t z := by
  have hd : ∀ r, HasDerivAt (fun r => f r (φ r t z)) 0 r := fun r => by
    have hcurve : HasDerivAt (fun r => (r, φ r t z)) (1, ((φ r t z).2, selfField ω f r (φ r t z).1))
        r := (hasDerivAt_id r).prodMk (h.deriv t z r)
    have hF : HasFDerivAt (fun p : ℝ × Phase => f p.1 p.2)
        (fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (r, φ r t z)) (r, φ r t z) :=
      ((hf.contDiff.differentiable one_ne_zero) _).hasFDerivAt
    have := hF.comp_hasDerivAt r hcurve
    have e := hf.equation r (φ r t z).1 (φ r t z).2
    exact this.congr_deriv (by simpa using e)
  have hconst := is_const_of_deriv_eq_zero (f := fun r => f r (φ r t z))
    (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s t
  simpa [h.self] using hconst

/-- Positivity of the solution at all times (A.I4.2; part of the regularity needed in R4.2.1):
`f_t > 0` if `f_0 = f_in` is a short datum. -/
theorem vpSolution_pos {ω c M B : ℝ} (hω : ω = 1 ∨ ω = -1) {fin : Phase → ℝ}
    (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    (hf0 : f 0 = fin) (t : ℝ) (z : Phase) : 0 < f t z := by
  obtain ⟨φ, h⟩ := exists_vlasovCharacteristic hω hf
  rw [← vpSolution_comp_characteristic hω hf h 0 t z, hf0]
  exact hfin.pos _

/-- Liouville for the characteristic flow (A.I4.3, needs A.I2.3): `φ_{s,t}` preserves Lebesgue
measure on `Phase`. The uniform Lipschitz bound on `E_t` is a hypothesis (REVIEW_FINDINGS F7); it
is discharged by `eq:bounds` (`∇E_t` bounded, `vp_bounds`) after transport. -/
theorem measurePreserving_characteristic {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {K : NNReal}
    (hLip : ∀ t, LipschitzWith K (selfField ω f t)) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) (s t : ℝ) :
    MeasurePreserving (φ s t) volume volume :=
  vlasovFlow_measurePreserving hf.field_continuous hLip
    ((isVlasovCharacteristic_iff ω f φ).1 h) s t

/-- `φ_{s,t}` pushes `f_t dz` to `f_s dz` (A.I4.3); the Lipschitz hypothesis on `E_t` is as in
`measurePreserving_characteristic`. -/
theorem map_characteristic_eq {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {K : NNReal}
    (hLip : ∀ t, LipschitzWith K (selfField ω f t)) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) (s t : ℝ) :
    (volume.withDensity fun z => ENNReal.ofReal (f t z)).map (φ s t) =
      volume.withDensity fun z => ENNReal.ofReal (f s z) := by
  have hcont : ∀ a b, Continuous (φ a b) := fun a b =>
    (IsVlasovCharacteristic.continuous hω hf h).comp (by fun_prop : Continuous fun z : Phase => (a, b, z))
  have hinv : ∀ a b z, φ b a (φ a b z) = z := fun a b z => by
    rw [IsVlasovCharacteristic.comp hω hf h b a b z, h.self]
  let e : Phase ≃ₜ Phase :=
    { toFun := φ s t, invFun := φ t s, left_inv := hinv s t, right_inv := hinv t s,
      continuous_toFun := hcont s t, continuous_invFun := hcont t s }
  rw [map_withDensity_of_measurePreserving (measurePreserving_characteristic hω hf hLip h s t)
    e.measurableEmbedding (hinv s t)]
  congr 1
  funext z
  simp only [Function.comp_apply]
  rw [vpSolution_comp_characteristic hω hf h t s z]

/-- Local-in-time Liouville: if `E_τ` is `K`-Lipschitz for `τ ∈ [a, b]` only, then `φ_{s,t}`, for
`s, t ∈ [a, b]`, preserves Lebesgue measure (freeze the field outside `[a, b]` and use uniqueness). -/
theorem measurePreserving_characteristic_of_lipschitzOn {ω : ℝ} (hω : ω = 1 ∨ ω = -1)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) {K : NNReal} {a b : ℝ}
    (hLip : ∀ t ∈ Set.Icc a b, LipschitzWith K (selfField ω f t)) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    MeasurePreserving (φ s t) volume volume := by
  have hab : a ≤ b := hs.1.trans hs.2
  set G : ℝ → Pos → Pos := fun τ x => selfField ω f (max a (min b τ)) x with hG
  have hmem : ∀ τ, max a (min b τ) ∈ Set.Icc a b := fun τ =>
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hGL : ∀ τ, LipschitzWith K (G τ) := fun τ => hLip _ (hmem τ)
  have hGc : Continuous (fun p : ℝ × Pos => G p.1 p.2) :=
    hf.field_continuous.comp ((by fun_prop : Continuous fun p : ℝ × Pos => max a (min b p.1)).prodMk
      continuous_snd)
  have hFL : ∀ τ, LipschitzWith (max 1 K) (vlasovField G τ) := lipschitzWith_vlasovField hGL
  have hFc : Continuous (Function.uncurry (vlasovField G)) := by
    have : Continuous fun p : ℝ × Phase => G p.1 p.2.1 :=
      hGc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact (continuous_snd.comp continuous_snd).prodMk this
  obtain ⟨ψ, hψ⟩ := exists_flow_of_lipschitz_timedep hFc hFL
  have hEq : ∀ τ ∈ Set.Icc a b, vlasovField G τ = vlasovField (selfField ω f) τ := fun τ hτ => by
    have : max a (min b τ) = τ := by rw [min_eq_right hτ.2, max_eq_right hτ.1]
    funext z
    simp only [vlasovField, hG, this]
  have hφψ : φ s t = ψ s t := by
    funext z
    have key := dist_le_of_solutions_Icc (F := vlasovField (selfField ω f)) (S := Set.univ)
      (K := max 1 K) (c := a) (d := b)
      (fun τ hτ => by
        have := (hFL τ).lipschitzOnWith (s := Set.univ)
        rwa [hEq τ hτ] at this)
      (f := fun r => φ r t z) (g := fun r => ψ r t z)
      (fun r _ => h.deriv t z r) (fun _ _ => trivial)
      (fun r hr => by have := hψ.deriv t z r; rwa [hEq r hr] at this) (fun _ _ => trivial)
      ht hs
    rw [h.self, hψ.self, dist_self, zero_mul] at key
    exact dist_le_zero.1 key
  rw [hφψ]
  exact vlasovFlow_measurePreserving hGc hGL hψ s t

/-- Local-in-time version of `map_characteristic_eq`: the Lipschitz bound on `E_τ` is only
required for `τ ∈ [a, b] ∋ s, t`. (`vlasovMeasure f t` is `volume.withDensity (ofReal ∘ f t)`.) -/
theorem map_characteristic_eq_of_lipschitzOn {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {K : NNReal} {a b : ℝ}
    (hLip : ∀ t ∈ Set.Icc a b, LipschitzWith K (selfField ω f t)) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    (volume.withDensity fun z => ENNReal.ofReal (f t z)).map (φ s t) =
      volume.withDensity fun z => ENNReal.ofReal (f s z) := by
  have hcont : ∀ a b, Continuous (φ a b) := fun a b =>
    (IsVlasovCharacteristic.continuous hω hf h).comp (by fun_prop : Continuous fun z : Phase => (a, b, z))
  have hinv : ∀ a b z, φ b a (φ a b z) = z := fun a b z => by
    rw [IsVlasovCharacteristic.comp hω hf h b a b z, h.self]
  let e : Phase ≃ₜ Phase :=
    { toFun := φ s t, invFun := φ t s, left_inv := hinv s t, right_inv := hinv t s,
      continuous_toFun := hcont s t, continuous_invFun := hcont t s }
  rw [map_withDensity_of_measurePreserving
    (measurePreserving_characteristic_of_lipschitzOn hω hf hLip h hs ht)
    e.measurableEmbedding (hinv s t)]
  congr 1
  funext z
  simp only [Function.comp_apply]
  rw [vpSolution_comp_characteristic hω hf h t s z]

end CoulombCutoff
