module

public import RieszChaos.ProofsB.StrongProfile.Short.SPJetSchwartz
public import RieszChaos.ProofsB.StrongProfile.SFConvMain
public import RieszChaos.ProofsB.StrongProfile.Short.SPGaussianObstruction

/-!
# Short-interval Schwartz regularity for the fixed-field local solution

We collect the two unconditional finite-order facts proved for the actual
fixed field `E` of `sp_exists_fixedField_transportContDiff`:

* `sp_exists_fixedField_firstOrder`: first-order phase derivatives of
  `spTransDens E` obey all Japanese-bracket bounds uniformly on `[0, spTau]`;
* `sp_uniformSchwartz_of_fixedField_jet`: if the fixed field `E` has bounded
  jointly continuous spatial derivatives of all orders, then
  `spTransDens E` is uniformly Schwartz on `[0, spTau]`.

The missing bootstrap estimate is the all-order jet regularity of the fixed
field itself (`hEjet`), i.e. the convolution gain for `E = K_α * ρ` from the
regularity of the transported density `ρ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff
open RepulsiveChaos.ExampleSplit

namespace RieszChaos.I1

open RieszChaos

/-- **The precise missing estimate.**  All spatial derivatives of the fixed
field `E` are jointly continuous and uniformly bounded on the whole time
axis, packaged as jets of every finite order.  Equivalently, the convolution
`E = K_α * ρ` has to gain spatial regularity from the density `ρ`. -/
def SpFieldJetAll (E : ℝ → Pos → Pos) : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    JetH unitW 0 m Pos (fun t : ℝ => fun x : Pos => E t x)

lemma spFieldJetAll_iff_jet {E : ℝ → Pos → Pos} :
    SpFieldJetAll E ↔ ∀ m : ℕ, 1 ≤ m →
      JetH unitW 0 m Pos (fun t : ℝ => fun x : Pos => E t x) := Iff.rfl

/-- The actual fixed field of `sp_exists_fixedField_transportContDiff` has a
first-order phase derivative bound for `spTransDens E` with every polynomial
weight, uniformly on `[0, spTau]`. -/
theorem sp_exists_fixedField_firstOrder (α : ℝ) (hα : 1 < α) (hα2 : α < 2) :
    ∃ E : ℝ → Pos → Pos,
      (∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ spM α hα hα2) ∧
      (∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ spL α hα hα2 * ‖x - y‖) ∧
      Continuous (fun p : ℝ × Pos => E p.1 p.2) ∧
      (∀ (t : ℝ) (x : Pos), E t x = spFieldMap α (spTau α hα hα2) E t x) ∧
      (∀ t : ℝ, Differentiable ℝ (E t)) ∧
      (∃ D : ℝ, 0 ≤ D ∧ ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (E t) x‖ ≤ D) ∧
      Continuous (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2) ∧
      ContDiff ℝ 1 (fun p : ℝ × Phase => spTransDens E p.1 p.2) ∧
      (∀ (t : ℝ), t ∈ Set.Icc 0 (spTau α hα hα2) → ∀ x : Pos,
        E t x = rieszField α (spTransDens E) t x) ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval (spTau α hα hα2 - 1),
        ∀ z : Phase, japaneseBracket z ^ k *
          ‖iteratedFDeriv ℝ 1 (spTransDens E t) z‖ ≤ C) := by
  obtain ⟨hM0, hL0, hτpos, hτ1, hMτ, -⟩ := spConsts_spec α hα hα2
  set τ := spTau α hα hα2 with hτ_def
  obtain ⟨E, hbound, hlip, hcont, hfixed, hEd, hDbound, hDEcont, hTransC1,
    hself⟩ := sp_exists_fixedField_transportContDiff α hα hα2
  obtain ⟨D, hD0, hD⟩ := hDbound
  have hIcc : profileTimeInterval (τ - 1) = Set.Icc 0 τ := by
    unfold profileTimeInterval
    congr 2
    ring
  refine ⟨E, hbound, hlip, hcont, hfixed, hEd, ⟨D, hD0, hD⟩, hDEcont, hTransC1,
    hself, ?_⟩
  intro k
  let q : ℝ := (k : ℝ) + 1
  have hq : 0 ≤ q := by dsimp [q]; positivity
  obtain ⟨C0, hC00, hC0⟩ := spTransDens_fderiv_decay (E := E)
    (M := spM α hα hα2) (L := spL α hα hα2) (D := D) (τ := τ)
    hL0 hD0 hcont hEd hlip hbound hDEcont hD hτ1 hMτ hq
  refine ⟨C0, hC00, fun t ht z => ?_⟩
  rw [hIcc] at ht
  have h1 := hC0 t ht z
  have hnorm : ‖iteratedFDeriv ℝ 1 (spTransDens E t) z‖ =
      ‖fderiv ℝ (spTransDens E t) z‖ := norm_iteratedFDeriv_one _
  rw [hnorm]
  have hjbpos : 0 < japaneseBracket z := japaneseBracket_pos z
  have hprod : japaneseBracket z ^ k * japaneseBracket z ^ (-q) ≤ 1 := by
    have hk : japaneseBracket z ^ k = japaneseBracket z ^ (k : ℝ) :=
      (Real.rpow_natCast _ k).symm
    rw [hk, ← Real.rpow_add hjbpos]
    have hexp : (k : ℝ) + -q = -1 := by dsimp [q]; ring
    rw [hexp]
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket z) (by norm_num)
  have hjbk0 : 0 ≤ japaneseBracket z ^ k := pow_nonneg hjbpos.le k
  calc japaneseBracket z ^ k * ‖fderiv ℝ (spTransDens E t) z‖
      ≤ japaneseBracket z ^ k * (C0 * japaneseBracket z ^ (-q)) :=
        mul_le_mul_of_nonneg_left h1 hjbk0
    _ = C0 * (japaneseBracket z ^ k * japaneseBracket z ^ (-q)) := by ring
    _ ≤ C0 * 1 := mul_le_mul_of_nonneg_left hprod hC00
    _ = C0 := mul_one C0

/-- **Conditional all-order Schwartz regularity for the actual local
solution.**  If the fixed field `E` satisfies the all-order spatial jet
bounds `hEjet`, then `spTransDens E` is uniformly Schwartz on
`[0, spTau]`. -/
theorem sp_uniformSchwartz_of_fixedField_jet {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {E : ℝ → Pos → Pos}
    (hbound : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ spM α hα hα2)
    (hlip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ spL α hα hα2 * ‖x - y‖)
    (hcont : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hEjet : SpFieldJetAll E) :
    UniformSchwartz (spTau α hα hα2 - 1) (spTransDens E) := by
  obtain ⟨hM0, hL0, hτpos, hτ1, hMτ, -⟩ := spConsts_spec α hα hα2
  exact spTransDens_uniformSchwartz_of_jet hL0 hcont hlip hbound hτpos.le hτ1 hMτ hEjet

/-- Existential form: the accepted fixed field supplies the base solution,
and the all-order jet hypothesis is the exact remaining input for short-time
`UniformSchwartz`. -/
theorem sp_exists_fixedField_uniformSchwartzCondition (α : ℝ) (hα : 1 < α)
    (hα2 : α < 2) :
    ∃ E : ℝ → Pos → Pos,
      (∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ spM α hα hα2) ∧
      (∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ spL α hα hα2 * ‖x - y‖) ∧
      Continuous (fun p : ℝ × Pos => E p.1 p.2) ∧
      (∀ (t : ℝ), t ∈ Set.Icc 0 (spTau α hα hα2) → ∀ x : Pos,
        E t x = rieszField α (spTransDens E) t x) ∧
      (SpFieldJetAll E →
        UniformSchwartz (spTau α hα hα2 - 1) (spTransDens E)) := by
  obtain ⟨E, hbound, hlip, hcont, hfixed, hEd, hDbound, hDEcont, hTransC1,
    hself⟩ := sp_exists_fixedField_transportContDiff α hα hα2
  refine ⟨E, hbound, hlip, hcont, hself, ?_⟩
  intro hEjet
  exact sp_uniformSchwartz_of_fixedField_jet hα hα2 hbound hlip hcont hEjet

/-- **Obstruction for the Gaussian witness.**  The fixed-field local solution
already satisfies the first-order Schwartz bound, but its initial datum is the
Gaussian `spDatum`; hence both `UniformBoundedLipschitzScore` and
`UniformLogDerivativeBounds` fail at time `0` on every interval containing it.
Thus no smoothness of `E` can turn this witness into a `StrongProfile`. -/
theorem sp_fixedField_firstOrder_and_obstructions (α : ℝ) (hα : 1 < α)
    (hα2 : α < 2) :
    ∃ E : ℝ → Pos → Pos,
      (∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ spM α hα hα2) ∧
      (∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ spL α hα hα2 * ‖x - y‖) ∧
      Continuous (fun p : ℝ × Pos => E p.1 p.2) ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval (spTau α hα hα2 - 1),
        ∀ z : Phase, japaneseBracket z ^ k *
          ‖iteratedFDeriv ℝ 1 (spTransDens E t) z‖ ≤ C) ∧
      ¬ UniformBoundedLipschitzScore (spTau α hα hα2 - 1) (spTransDens E) ∧
      ¬ UniformLogDerivativeBounds (spTau α hα hα2 - 1) (spTransDens E) := by
  obtain ⟨E, hbound, hlip, hcont, hfixed, hEd, hDbound, hDEcont, hTransC1,
    hself, hfirst⟩ := sp_exists_fixedField_firstOrder α hα hα2
  have hL0 : 0 ≤ spL α hα hα2 := (spConsts_spec α hα hα2).2.1
  have hτpos : 0 < spTau α hα hα2 := (spConsts_spec α hα hα2).2.2.1
  have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hcont hlip)
  have h0 : (0 : ℝ) ∈ profileTimeInterval (spTau α hα hα2 - 1) := by
    unfold profileTimeInterval
    constructor
    · exact le_rfl
    · linarith
  refine ⟨E, hbound, hlip, hcont, hfirst, ?_, ?_⟩
  · exact not_uniformBoundedLipschitzScore_spTransDens hφ h0
  · exact not_uniformLogDerivativeBounds_spTransDens hφ h0

end RieszChaos.I1
