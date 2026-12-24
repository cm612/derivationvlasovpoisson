module

public import RieszChaos.Setting.C2Profile
public import RieszChaos.ProofsB.PhysCompGlue
public import RieszChaos.ProofsB.Schatten4Majorant
public import RieszChaos.ProofsB.SchattenDuhamel
public import RieszChaos.ProofsB.S4Adjoint
public import RieszChaos.ProofsB.SchattenReduction
public import RieszChaos.Estimates.SchattenDefs

/-!
# Unconditional closure of `lemma_schatten`

This module assembles the swarm's ingredients into the exact statement of the
frozen `RieszChaos.lemma_schatten`:

* `exists_physCompMajorant` (PhysCompGlue.lean) supplies the physical
  composition-kernel majorant for `linearisedKernel`;
* `hT4_of_physCompOnly` (Schatten4Majorant.lean) turns it into uniform `hT4`
  with an explicit profile-level `S₄` bound `C4`;
* `sd_duhamel_isSchatten4` (SchattenDuhamel.lean) derives `hU4` from `hT4`
  via Riemann sums and strong-operator closedness;
* `schattenInputs_of_hT4_hU4` (S4Adjoint.lean) fills `SchattenInputs`,
  including `hU4adj` by adjoint invariance of `S₄`;
* `lemma_schatten_reduction` (SchattenReduction.lean) closes the frozen
  conclusion.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProduct InnerProductSpace

namespace RieszChaos

open RieszChaos.ProofsB

/-- **`lemma_schatten` under two phase derivatives.** The Schatten chain uses only
phase derivatives of order at most two (TeX 2274–2276 and 2325), so the frozen
statement is proved from the weaker `C2Profile` hypotheses; `BaseProfile` coerces to it. -/
theorem lemma_schatten_c2 {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hbase : C2Profile α T f)
    (D : LinearisedPropagatorData α T f) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    ∃ (hT : ∀ s ∈ profileTimeInterval T, IsSchatten4 (D.Tfam s))
      (hR : ∀ t ∈ Set.Icc (0 : ℝ) T,
        IsHilbertSchmidt (schattenAdjointRemainder D t) ∧
        IsHilbertSchmidt (schattenCovarianceRemainder D t))
      (hJ : ∀ t ∈ Set.Icc (0 : ℝ) T,
        IntervalIntegrable (fun s : ℝ => b_s D.Tfam s) volume 0 t)
      (C : ℝ), 0 ≤ C ∧
        (∀ s hs, schatten4Norm (D.Tfam s) (hT s hs) ≤ C) ∧
        (∀ t ht, hsNorm (schattenAdjointRemainder D t) (hR t ht).1 +
          hsNorm (schattenCovarianceRemainder D t) (hR t ht).2 ≤ C * t ^ 2) := by
  classical
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  obtain ⟨C, hC0, hcomp⟩ := exists_physCompMajorant hα1 hα2 hbase
  obtain ⟨hT4, hT4b⟩ := hT4_of_physCompOnly hbase D hC0 hcomp
  let C4 : ℝ := Real.sqrt (|C| * Real.sqrt
    (4 * (1 + (spatialDensityUniformBound hbase * (4 * Real.pi) + 1))))
  have hC4 : 0 ≤ C4 := Real.sqrt_nonneg _
  have hT4bound : ∀ s (hs : s ∈ profileTimeInterval T),
      schatten4Norm (D.Tfam s) (hT4 s hs) ≤ C4 := hT4b
  obtain ⟨CU, hCU0, hU4ex, _hU4adjEx⟩ :=
    sd_duhamel_isSchatten4 hbase D C4 hC4 hT4 hT4bound
  let hU4 : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T), IsSchatten4 (D.Ufam t 0 - 1) :=
    fun t ht => (hU4ex t ht).choose
  have hU4b : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T),
      schatten4Norm (D.Ufam t 0 - 1) (hU4 t ht) ≤ CU * t :=
    fun t ht => (hU4ex t ht).choose_spec
  let SI : SchattenInputs D :=
    schattenInputs_of_hT4_hU4 hC4 hCU0 hT4 hT4bound hU4 hU4b
  exact lemma_schatten_reduction hα1 hα2 hbase D SI

/-- **Exact frozen statement of `RieszChaos.lemma_schatten`**, proved from the
frozen hypotheses with no extra inputs; a corollary of `lemma_schatten_c2`. -/
theorem lemma_schatten_audit {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hbase : BaseProfile α T f)
    (D : LinearisedPropagatorData α T f) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    ∃ (hT : ∀ s ∈ profileTimeInterval T, IsSchatten4 (D.Tfam s))
      (hR : ∀ t ∈ Set.Icc (0 : ℝ) T,
        IsHilbertSchmidt (schattenAdjointRemainder D t) ∧
        IsHilbertSchmidt (schattenCovarianceRemainder D t))
      (hJ : ∀ t ∈ Set.Icc (0 : ℝ) T,
        IntervalIntegrable (fun s : ℝ => b_s D.Tfam s) volume 0 t)
      (C : ℝ), 0 ≤ C ∧
        (∀ s hs, schatten4Norm (D.Tfam s) (hT s hs) ≤ C) ∧
        (∀ t ht, hsNorm (schattenAdjointRemainder D t) (hR t ht).1 +
          hsNorm (schattenCovarianceRemainder D t) (hR t ht).2 ≤ C * t ^ 2) := lemma_schatten_c2 hα1 hα2 hbase D

end RieszChaos
