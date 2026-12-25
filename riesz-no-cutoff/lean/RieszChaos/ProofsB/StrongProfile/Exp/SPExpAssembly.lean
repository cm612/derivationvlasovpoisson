module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpScoreJet
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpFixed
public import RieszChaos.ProofsB.StrongProfile.Dilation.SPDilationMain

/-!
# Assembling the four short-interval profile bounds and dilating

The only analytic input left to the non-Gaussian route is a self-consistent
short-time field `E` for `spExpTransDens E` with bounded continuous spatial
derivatives of every order (`JetH unitW 0 m Pos`).  From it we assemble
positivity, the classical Riesz–Vlasov equation, unit mass and the four
short-interval profile bounds (`UniformSchwartz`,
`UniformBoundedLipschitzField`, `UniformBoundedLipschitzScore`,
`UniformLogDerivativeBounds`), then apply the production dilation reduction
`spDil_strongProfile` to obtain `StrongProfile` on a positive interval.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff
open RepulsiveChaos.ExampleSplit

namespace RieszChaos.I1

open RieszChaos

/-- All-order unweighted spatial jet of the transported field, the `spExp`
form of the production predicate `SpFieldJetAll` (using the Part D jet
calculus). -/
abbrev SpExpFieldJetAll (E : ℝ → Pos → Pos) : Prop :=
  ∀ m : ℕ, 1 ≤ m → JetH unitW 0 m Pos (fun t : ℝ => fun x : Pos => E t x)

/-- The four short-interval profile bounds for `spExpTransDens E`, given a
self-consistent bounded Lipschitz field `E` with an all-order spatial jet. -/
lemma spExp_local_profile_of_fieldJet
    (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2)
    {τ M L K : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 4) (hL0 : 0 ≤ L)
    {E : ℝ → Pos → Pos}
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hEd : ∀ t, Differentiable ℝ (E t))
    (hDEc : Continuous (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2))
    (hK : ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (E t) x‖ ≤ K)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hMτ : M * τ ≤ 1 / 32)
    (hEjet : SpExpFieldJetAll E)
    (hfixed : ∀ t ∈ Set.Icc 0 τ, ∀ x : Pos,
      E t x = rieszField α (spExpTransDens E) t x) :
    spExpTransDens E 0 = spExpDatum ∧
      IsClassicalVlasovOnInterval α (τ - 1) (spExpTransDens E) ∧
      (∀ t ∈ profileTimeInterval (τ - 1), ∀ z : Phase, 0 < spExpTransDens E t z) ∧
      (∫ z : Phase, spExpTransDens E 0 z = 1) ∧
      UniformSchwartz (τ - 1) (spExpTransDens E) ∧
      UniformBoundedLipschitzField α (τ - 1) (spExpTransDens E) ∧
      UniformBoundedLipschitzScore (τ - 1) (spExpTransDens E) ∧
      UniformLogDerivativeBounds (τ - 1) (spExpTransDens E) := by
  obtain ⟨hclass, hpos, hmass, hbl⟩ :=
    spExp_classicalVlasov_of_fixedField α hα1 hα2 hτ0 hτ1 hL0 hEc hEd hDEc hK hM hLip hMτ hfixed
  obtain ⟨-, hf0, -, -⟩ := spExp_transDens_transport hEc hEd hDEc hK
  have hEjet' : ∀ m : ℕ, 1 ≤ m → JetH unitW 0 m Pos (fun t : ℝ => fun x : Pos => E t x) := hEjet
  refine ⟨hf0, hclass, hpos, hmass,
    spExpTransDens_uniformSchwartz_of_jet hL0 hEc hLip hM hτ0.le hτ1 hMτ hEjet',
    hbl,
    spExpTransDens_uniformBoundedLipschitzScore_of_jet hL0 hEc hLip hM hτ0.le hτ1 hMτ hEjet',
    spExpTransDens_uniformLogDerivativeBounds_of_jet hL0 hEc hLip hM hτ0.le hτ1 hMτ hEjet'⟩

/-- **Dilation reduction for an explicit self-consistent field jet input**:
a self-consistent field on a short interval with bounded continuous spatial
derivatives of all orders yields a `StrongProfile` on a positive interval. -/
theorem spExp_strongProfile_of_fieldJet
    (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2)
    {τ M L K : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 4) (hL0 : 0 ≤ L)
    {E : ℝ → Pos → Pos}
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hEd : ∀ t, Differentiable ℝ (E t))
    (hDEc : Continuous (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2))
    (hK : ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (E t) x‖ ≤ K)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hMτ : M * τ ≤ 1 / 32)
    (hEjet : SpExpFieldJetAll E)
    (hfixed : ∀ t ∈ Set.Icc 0 τ, ∀ x : Pos,
      E t x = rieszField α (spExpTransDens E) t x) :
    ∃ (T : ℝ) (g : ℝ → Phase → ℝ), 0 < T ∧ StrongProfile α T g := by
  obtain ⟨-, hclass, hpos, hmass, hsch, hbl, hscore, hlog⟩ :=
    spExp_local_profile_of_fieldJet α hα1 hα2 hτ0 hτ1 hL0 hEc hEd hDEc hK hM hLip
      hMτ hEjet hfixed
  let f : ℝ → Phase → ℝ := spExpTransDens E
  have hfint : Integrable (f 0) := by
    have h0 : (0 : ℝ) ∈ profileTimeInterval (τ - 1) := by
      unfold profileTimeInterval
      constructor <;> linarith
    exact hclass.integrable 0 h0
  let T : ℝ := 1
  have hT : 0 < T := by norm_num
  let μ : ℝ := (τ / (T + 1)) ^ (2 / (α + 1))
  have hτdiv : 0 < τ / (T + 1) := div_pos hτ0 (by norm_num [T])
  have hμ : 0 < μ := Real.rpow_pos_of_pos hτdiv _
  have hlam_eq : spDilT α μ = τ / (T + 1) := by
    unfold spDilT
    rw [show μ = (τ / (T + 1)) ^ (2 / (α + 1)) from rfl, ← Real.rpow_mul hτdiv.le]
    have hexp : (2 / (α + 1)) * ((α + 1) / 2) = 1 := by field_simp
    rw [hexp, Real.rpow_one]
  have hT_eq : τ / spDilT α μ - 1 = T := by
    rw [hlam_eq]
    field_simp
    ring
  exact ⟨T, spDil α μ f, hT,
    spDil_strongProfile hμ hτ0 hT hT_eq hclass hpos hfint hmass hsch hbl hscore hlog⟩

/-- Joint continuity of the field from its all-order jet. -/
lemma spExpFieldJetAll_continuous {E : ℝ → Pos → Pos} (hEjet : SpExpFieldJetAll E) :
    Continuous (fun p : ℝ × Pos => E p.1 p.2) := by
  have h := hEjet 1 le_rfl
  rw [JetH.eq_def] at h
  exact h.1

/-- Spatial differentiability of the field from its all-order jet. -/
lemma spExpFieldJetAll_differentiable {E : ℝ → Pos → Pos} (hEjet : SpExpFieldJetAll E) :
    ∀ t, Differentiable ℝ (E t) := by
  have h := hEjet 1 le_rfl
  rw [JetH.eq_def] at h
  exact h.2.1

/-- Uniform spatial derivative bound from the all-order jet. -/
lemma spExpFieldJetAll_fderiv_bound {E : ℝ → Pos → Pos} (hEjet : SpExpFieldJetAll E) :
    ∃ K : ℝ, ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (E t) x‖ ≤ K := by
  have h := hEjet 1 le_rfl
  rw [JetH.eq_def] at h
  obtain ⟨K, hK⟩ := h.2.2.1
  refine ⟨K, fun t x => ?_⟩
  simpa [unitW] using hK t x

/-- Joint continuity of the spatial derivative from the all-order jet. -/
lemma spExpFieldJetAll_fderiv_continuous {E : ℝ → Pos → Pos} (hEjet : SpExpFieldJetAll E) :
    Continuous (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2) := by
  have h := hEjet 2 (by norm_num)
  rw [JetH.eq_def] at h
  have h2 := h.2.2.2
  rw [JetH.eq_def] at h2
  exact h2.1

/-- Bundled hypotheses for the self-consistent field `E` on the short
interval `[0, τ]`: bounded Lipschitz field, all-order spatial jet,
short-interval size condition, and the self-consistency identity
`E_t = K_α * ρ_{spExpTransDens E}`. -/
structure SPExpFieldHyp (α : ℝ) (τ : ℝ) (E : ℝ → Pos → Pos) : Prop where
  hτ0 : 0 < τ
  hτ1 : τ ≤ 1 / 4
  hM : ∃ M : ℝ, (∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M) ∧ M * τ ≤ 1 / 32
  hLip : ∃ L : ℝ, 0 ≤ L ∧ ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖
  hEjet : SpExpFieldJetAll E
  hfixed : ∀ t ∈ Set.Icc 0 τ, ∀ x : Pos,
    E t x = rieszField α (spExpTransDens E) t x

/-- A bundled self-consistent field with an all-order spatial jet yields a
`StrongProfile`. -/
theorem spExp_strongProfile_of_fieldHyp
    (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) {τ : ℝ} {E : ℝ → Pos → Pos}
    (hE : SPExpFieldHyp α τ E) :
    ∃ (T : ℝ) (g : ℝ → Phase → ℝ), 0 < T ∧ StrongProfile α T g := by
  obtain ⟨hτ0, hτ1, ⟨M, hM, hMτ⟩, ⟨L, hL0, hLip⟩, hEjet, hfixed⟩ := hE
  obtain ⟨K, hK⟩ := spExpFieldJetAll_fderiv_bound hEjet
  exact spExp_strongProfile_of_fieldJet α hα1 hα2 hτ0 hτ1 hL0
    (spExpFieldJetAll_continuous hEjet) (spExpFieldJetAll_differentiable hEjet)
    (spExpFieldJetAll_fderiv_continuous hEjet) hK hM hLip hMτ hEjet hfixed

/-- Existential version: existence of a short-interval self-consistent field
with an all-order spatial jet implies existence of a `StrongProfile`. -/
theorem spExp_exists_strongProfile_of_existsFieldHyp
    (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2)
    (h : ∃ (τ : ℝ) (E : ℝ → Pos → Pos), SPExpFieldHyp α τ E) :
    ∃ (T : ℝ) (g : ℝ → Phase → ℝ), 0 < T ∧ StrongProfile α T g := by
  obtain ⟨τ, E, hE⟩ := h
  exact spExp_strongProfile_of_fieldHyp α hα1 hα2 hE

end RieszChaos.I1
