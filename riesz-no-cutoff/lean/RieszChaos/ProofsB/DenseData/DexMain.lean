module

public import RieszChaos.ProofsB.DenseData.DexStrong2
public import RieszChaos.Information.FixedDefs
public import RieszChaos.Setting.ParticleFlow

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Dense exponential data: existence of smooth fixed datums

For every `C_b^∞` profile `u` and every horizon `T > 0`, the normalised exponential
density `Z_u⁻¹ exp(-⟨z⟩ + u(z))` is the initial density of a smooth fixed datum
`IsSmoothFixedDatum T`.  The Coulomb solution comes from the ported α = 2 strong profile
(`dex_strongProfile`), the Riesz particle flows from `exists_rieszParticleFlow`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace RieszChaos.ProofsB

open RieszChaos

lemma dex_fixed_sub_profile (T t : ℝ) (ht : t ∈ fixedTimeInterval T) :
    t ∈ profileTimeInterval T :=
  ⟨ht.1, by have := ht.2; linarith⟩

/-- Restriction of a classical solution on `[0,T+1]` to the fixed window `[0,T]`. -/
lemma dex_fixed_classical {T : ℝ} (hT : 0 < T) {f : ℝ → Phase → ℝ}
    (h : IsClassicalVlasovOnInterval 2 T f) : IsFixedClassicalVlasovOn 2 T f := by
  have hsub : fixedTimeInterval T ⊆ profileTimeInterval T :=
    fun t ht => dex_fixed_sub_profile T t ht
  have hsub' := Set.prod_mono hsub (Subset.rfl : (Set.univ : Set Phase) ⊆ _)
  refine ⟨h.contDiffOn.mono hsub', fun t ht => h.integrable t (hsub ht),
    fun t ht => h.spatialDensity_integrable t (hsub ht),
    fun t ht => h.field_integrable t (hsub ht), ?_⟩
  intro t ht z
  have hu : UniqueDiffOn ℝ (fixedTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hm : (t, z) ∈ fixedTimeInterval T ×ˢ (Set.univ : Set Phase) := ⟨ht, mem_univ _⟩
  rw [fderivWithin_subset hsub' (hu (t, z) hm)
    (h.contDiffOn.differentiableOn (by norm_num) (t, z) (hsub' hm))]
  exact h.equation t (hsub ht) z

/-- Restriction of a uniform bounded Lipschitz bound to the fixed window. -/
lemma dex_fixed_bl {T : ℝ} {g : ℝ → Phase → Pos} (h : UniformBoundedLipschitz T g) :
    FixedBoundedLipschitzOn T g := by
  obtain ⟨C, hC0, hC⟩ := h.bounded
  obtain ⟨L, hL0, hL⟩ := h.lipschitz
  exact ⟨⟨C, hC0, fun t ht z => hC t (dex_fixed_sub_profile T t ht) z⟩,
    ⟨L, hL0, fun t ht z z' => hL t (dex_fixed_sub_profile T t ht) z z'⟩⟩

/-- **Dense datum existence.** For every `C_b^∞` profile `u` and every `T > 0` there is a
smooth fixed datum with initial density `normalizedExpDensity u`. -/
theorem dense_datum_exists (T : ℝ) (hT : 0 < T) (u : CbSmoothProfile) :
    ∃ x : FixedDatumRaw, fixedDatumInitial x = normalizedExpDensity u ∧
      IsSmoothFixedDatum T x := by
  have hD := dex_normalizedExp u
  obtain ⟨f, φ, hS⟩ := dex_exists_setup hD hT.le
  have hSP := dex_strongProfile hS hT
  have hα : IsRieszExponent 2 := ⟨by norm_num, by norm_num⟩
  choose S hS' using fun N : ℕ => exists_rieszParticleFlow 2 hα N
  refine ⟨(normalizedExpDensity u, f, S), rfl, ?_⟩
  exact
    { hT := hT
      initial_eq := hS.datum
      positive := fun t _ z => dex_positive hS t z
      classical := dex_fixed_classical hT hSP.classical
      mass_one := fun t _ => dex_mass_eq_one hS t
      field_boundedLipschitz := dex_fixed_bl hSP.field_boundedLipschitz
      score_boundedLipschitz := dex_fixed_bl hSP.score_boundedLipschitz
      flows := hS'
      contDiff_initial := hD.contDiff
      contDiff_time := fun t ht => hSP.schwartz.contDiff t (dex_fixed_sub_profile T t ht)
      rapid_decay := fun j k => by
        obtain ⟨C, hC0, hC⟩ := hSP.schwartz.bound j k
        exact ⟨C, hC0, fun t ht z => hC t (dex_fixed_sub_profile T t ht) z⟩ }

/-- **Dense data existence, by choice.** There is a choice of smooth fixed datums
`X u` for all `C_b^∞` profiles `u`. -/
theorem dense_data_exists (T : ℝ) (hT : 0 < T) : ∃ X : CbSmoothProfile → FixedDatumRaw,
    ∀ u, fixedDatumInitial (X u) = normalizedExpDensity u ∧ IsSmoothFixedDatum T (X u) := by
  choose X hX using fun u => dense_datum_exists T hT u
  exact ⟨X, hX⟩

end RieszChaos.ProofsB
