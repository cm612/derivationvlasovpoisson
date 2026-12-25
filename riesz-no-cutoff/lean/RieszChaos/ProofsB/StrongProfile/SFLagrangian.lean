module

public import RieszChaos.ProofsB.StrongProfile.SFFixedPoint
public import RieszChaos.ProofsB.StrongProfile.SFDensityDiff

/-!
# A nonzero positive local Lagrangian Riesz–Vlasov solution

The fixed field `E` of `sp_exists_fixedField` defines a flow, and the
transported Gaussian density is a positive probability density whose
Lagrangian transport identity holds and whose Riesz field agrees with `E` on
the short interval `[0, τ]`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace
open Classical

namespace RieszChaos.I1

open RieszChaos

theorem sp_exists_lagrangianSolution (α : ℝ) (hα : 1 < α) (hα2 : α < 2) :
    ∃ (E : ℝ → Pos → Pos) (φ : ℝ → ℝ → Phase → Phase) (f : ℝ → Phase → ℝ),
      (∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ spM α hα hα2) ∧
      (∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ spL α hα hα2 * ‖x - y‖) ∧
      Continuous (fun p : ℝ × Pos => E p.1 p.2) ∧
      CoulombCutoff.IsTimeDepFlow (spVF E) φ ∧
      (∀ (s t : ℝ), MeasurePreserving (φ s t) (volume : Measure Phase) volume) ∧
      (∀ (t : ℝ) (z : Phase), 0 < f t z) ∧
      (∀ t : ℝ, Integrable (f t)) ∧
      (∀ t : ℝ, (∫ z : Phase, f t z) = 1) ∧
      (∀ (t : ℝ), t ∈ Set.Icc 0 (spTau α hα hα2) → ∀ x : Pos,
        E t x = rieszField α f t x) ∧
      (∀ (s t : ℝ) (z : Phase), f t (φ t s z) = f s z) ∧
      (∀ (t : ℝ), t ∈ Set.Icc 0 (spTau α hα hα2) → ∀ z : Phase,
        ‖f t z‖ ≤ ((Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)) *
          Real.exp (-(1 / 8 : ℝ) * phaseNormSq z)) := by
  obtain ⟨hM0, hL0, hτpos, hτ1, hMτ, -⟩ := spConsts_spec α hα hα2
  set τ := spTau α hα hα2 with hτ_def
  set M := spM α hα hα2 with hMdef
  set L := spL α hα hα2 with hLdef
  obtain ⟨E, hEbound, hElip, hEcont, hEfixed⟩ := sp_exists_fixedField α hα hα2
  have hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2) := hEcont
  have hLipE : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖ := hElip
  -- Existence and properties of the characteristic flow.
  let φ : ℝ → ℝ → Phase → Phase := spFlow E
  have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) φ :=
    spFlow_isFlow (spFlow_exists hL0 hEc hLipE)
  have hFc : Continuous (Function.uncurry (spVF E)) := spVF_continuous_uncurry hEc
  have hF_lip : ∀ r : ℝ, LipschitzWith (Real.toNNReal (max 1 L)) (spVF E r) :=
    fun r => spVF_lipschitzWith hL0 hLipE r
  have hcont_ab : ∀ a b : ℝ, Continuous (φ a b) := by
    intro a b
    have hlip := CoulombCutoff.timedepFlow_lipschitz_in_initial hF_lip hφ a b
    have hc : LipschitzWith (Real.toNNReal (Real.exp ((max 1 L) * |a - b|))) (φ a b) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
      simpa [dist_eq_norm] using hlip x y
    exact hc.continuous
  have hinv : ∀ (a b : ℝ) (z : Phase), φ a b (φ b a z) = z := by
    intro a b z
    have h := CoulombCutoff.timedepFlow_comp hFc hF_lip hφ a b a z
    rw [hφ.self] at h
    exact h.symm
  -- Measure preservation for the Lipschitz field `E`.
  have hEnnLip : ∀ t : ℝ, LipschitzWith (Real.toNNReal L) (E t) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ hL0]
    simpa [dist_eq_norm] using hLipE t x y
  have hφh : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.hamField E) φ := hφ
  have hmp : ∀ (s t : ℝ), MeasurePreserving (φ s t) (volume : Measure Phase) volume :=
    fun s t => CoulombCutoff.hamFlow_measurePreserving hEc hEnnLip hφh s t
  -- The density and its elementary properties.
  let f : ℝ → Phase → ℝ := spTransDens E
  have hf_pos : ∀ (t : ℝ) (z : Phase), 0 < f t z := fun t z => spDatum_pos _
  have hf_int : ∀ t : ℝ, Integrable (f t) := by
    intro t
    have h := (hmp 0 t).integrable_comp_of_integrable spDatum_integrable
    change Integrable (fun z : Phase => spDatum (φ 0 t z)) volume at h
    change Integrable (fun z : Phase => spDatum (φ 0 t z)) volume
    exact h
  have hf_mass : ∀ t : ℝ, (∫ z : Phase, f t z) = 1 := by
    intro t
    let e : Phase ≃ₜ Phase :=
      { toFun := φ 0 t
        invFun := φ t 0
        left_inv := hinv t 0
        right_inv := hinv 0 t
        continuous_toFun := hcont_ab 0 t
        continuous_invFun := hcont_ab t 0 }
    have hcomp := (hmp 0 t).integral_comp e.toMeasurableEquiv.measurableEmbedding spDatum
    have hcomp' : (∫ z : Phase, spDatum (φ 0 t z)) = ∫ y : Phase, spDatum y := by
      simpa [e] using hcomp
    calc (∫ z : Phase, f t z) = ∫ z : Phase, spDatum (φ 0 t z) := rfl
      _ = ∫ y : Phase, spDatum y := hcomp'
      _ = 1 := spDatum_integral
  refine ⟨E, φ, f, hEbound, hElip, hEcont, hφ, hmp, hf_pos, hf_int, hf_mass, ?_, ?_, ?_⟩
  · -- field consistency on `[0, τ]`
    intro t ht x
    have hfix := hEfixed t x
    unfold spFieldMap at hfix
    rw [spClamp_eq_of_mem ht.1 ht.2] at hfix
    exact hfix
  · -- Lagrangian transport identity
    intro s t z
    have hcomp : φ 0 s z = φ 0 t (φ t s z) :=
      CoulombCutoff.timedepFlow_comp hFc hF_lip hφ 0 t s z
    change spDatum (φ 0 t (φ t s z)) = spDatum (φ 0 s z)
    rw [← hcomp]
  · -- Gaussian decay on `[0, τ]`
    intro t ht z
    exact spTransDens_point_bound (E := E) (M := M) (L := L) (τ := τ)
      hL0 hEc hLipE hEbound hτ1 hMτ ht.1 ht.2 z

end RieszChaos.I1
