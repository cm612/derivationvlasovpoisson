module

public import RieszChaos.ProofsB.E3.Defs
public import RieszChaos.ProofsB.E3.DiffRow
public import RieszChaos.ProofsB.E3.CanonFacts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- Row-wise `L²` continuity of the difference kernel in its first time
variable (fixed terminal times). -/
lemma qKernel_rowL2_continuous_u
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 1 ≤ N) (t Tau : ℝ) (z : Phase) :
    Continuous (fun u : ℝ =>
      SoftGrad.rowL2 (vlasovMeasure f 0)
        (fun z z' => m6CanonP hb hΦ N u Tau z z' - m6CanonP hb hΦ N u t z z') z) := by
  have hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hb.limiting hb.hT0
  have hPjoint := SoftGrad.m6CanonP_continuous_joint hb hΦ hN
  rw [continuous_iff_continuousAt]
  intro u0
  set R : ℝ := |u0| + |Tau| + |t| + 1 with hRdef
  have hR0 : 0 ≤ R := by positivity
  have hu0_strict : -R < u0 ∧ u0 < R := by
    constructor <;> linarith [neg_abs_le u0, le_abs_self u0, abs_nonneg Tau, abs_nonneg t]
  have hTauR : Tau ∈ Set.Icc (-R) R := by
    constructor <;> linarith [neg_abs_le Tau, le_abs_self Tau, abs_nonneg u0, abs_nonneg t]
  have htR : t ∈ Set.Icc (-R) R := by
    constructor <;> linarith [neg_abs_le t, le_abs_self t, abs_nonneg u0, abs_nonneg Tau]
  have hmem : Set.Ioo (-R) R ∈ 𝓝 u0 := Ioo_mem_nhds hu0_strict.1 hu0_strict.2
  obtain ⟨B1, hB10, hB1⟩ := SoftGrad.m6CanonP_bounded_on_R hb hΦ hN hR0
  have hcont1 : ∀ u : ℝ, Continuous (fun z' : Phase => m6CanonP hb hΦ N u Tau z z') := by
    intro u
    have h := hPjoint.comp
      (f := fun z' : Phase => (((u, Tau), (z, z')) : (ℝ × ℝ) × (Phase × Phase)))
      (by fun_prop)
    simpa [Function.comp_def] using h
  have hcont2 : ∀ u : ℝ, Continuous (fun z' : Phase => m6CanonP hb hΦ N u t z z') := by
    intro u
    have h := hPjoint.comp
      (f := fun z' : Phase => (((u, t), (z, z')) : (ℝ × ℝ) × (Phase × Phase)))
      (by fun_prop)
    simpa [Function.comp_def] using h
  have hinner : ContinuousAt (fun u : ℝ =>
      ∫ z' : Phase, (m6CanonP hb hΦ N u Tau z z' - m6CanonP hb hΦ N u t z z') ^ 2
        ∂(vlasovMeasure f 0)) u0 := by
    refine continuousAt_of_dominated (μ := vlasovMeasure f 0)
      (F := fun u z' => (m6CanonP hb hΦ N u Tau z z' - m6CanonP hb hΦ N u t z z') ^ 2)
      (bound := fun _ => (2 * B1) ^ 2) ?_ ?_ (integrable_const ((2 * B1) ^ 2)) ?_
    · filter_upwards [hmem] with u hu
      exact ((hcont1 u).sub (hcont2 u)).pow 2 |>.aestronglyMeasurable
    · filter_upwards [hmem] with u hu
      filter_upwards with z'
      have huI : u ∈ Set.Icc (-R) R := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have h1 := hB1 u huI Tau hTauR z z'
      have h2 := hB1 u huI t htR z z'
      have hdiff : |m6CanonP hb hΦ N u Tau z z' - m6CanonP hb hΦ N u t z z'| ≤ 2 * B1 := by
        refine le_trans (abs_sub _ _) ?_
        linarith
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    · filter_upwards with z'
      have hca : ContinuousAt (fun u : ℝ => m6CanonP hb hΦ N u Tau z z') u0 := by
        have h := hPjoint.comp
          (f := fun u : ℝ => (((u, Tau), (z, z')) : (ℝ × ℝ) × (Phase × Phase)))
          (by fun_prop)
        exact (by simpa [Function.comp_def] using h : Continuous _).continuousAt
      have hcb : ContinuousAt (fun u : ℝ => m6CanonP hb hΦ N u t z z') u0 := by
        have h := hPjoint.comp
          (f := fun u : ℝ => (((u, t), (z, z')) : (ℝ × ℝ) × (Phase × Phase)))
          (by fun_prop)
        exact (by simpa [Function.comp_def] using h : Continuous _).continuousAt
      exact ((hca.sub hcb).pow 2)
  simpa [SoftGrad.rowL2] using hinner.sqrt

end RieszChaos.ProofsB.E3
