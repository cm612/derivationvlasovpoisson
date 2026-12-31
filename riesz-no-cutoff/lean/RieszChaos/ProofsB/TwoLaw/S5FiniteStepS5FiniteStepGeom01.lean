module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepGeom01
public import RieszChaos.ProofsB.TwoLaw.S5RegularityS5CharacteristicRegularity

/-! Version for two laws of
`RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepGeom01`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

theorem testedFamily_step_inputs_all_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hf : GPath α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N)
    (hstart : start = i ∨ start = j) :
    ∃ _H : ∀ t : ℕ, ScaledPathDerivInput (signBPrime row N) (signH row N)
        (signB row N) (testedFamily α χ row Φ n s N i j start Z t) 1,
      ∀ t : ℕ, ∀ z : Phase, ContinuousOn (fun q : ℝ =>
        fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z t) q) z)
        (Set.Icc (0 : ℝ) (signH row N)) := by
  classical
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hlpos : 0 < signB row N := signB_pos' row hN
  obtain ⟨hQ⟩ := exists_predictionScaledForceDerivInput_signB (α := α) hα hχ hrow hd hdα hN
  
  have hfun_eq : testedFamily α χ row Φ n s N i j start Z 0 =
      fun r z => independentPath Φ s r z := by
    funext r z
    exact testedFamily_zero α χ row Φ n s N i j start Z r z
  have h₁₀ : ScaledPathDerivInput b h (signB row N)
      (testedFamily α χ row Φ n s N i j start Z 0) 1 := by
    rw [hfun_eq]
    exact scaledPathDerivInput_independent_of_strongProfile_gen hα hf hΦ (j := 1)
      (by norm_num) hs hbpos hlpos hhle
  have hJ₀ : ∀ z : Phase, ContinuousOn (fun q : ℝ =>
      fderiv ℝ (scaledPath b h
        (testedFamily α χ row Φ n s N i j start Z 0) q) z)
      (Set.Icc (0 : ℝ) h) := by
    intro z
    have hjoint := continuousOn_fderiv_scaledPath_independent (Φ := Φ) hΦ hs hT hhpos hhle b
    have hfixed : ContinuousOn (fun r : ℝ =>
        fderiv ℝ (scaledPath b h (fun r z => independentPath Φ s r z) r) z)
        (Set.Icc (0 : ℝ) h) := by
      have hmap : ContinuousOn (fun r : ℝ => (r, z)) (Set.Icc (0 : ℝ) h) :=
        continuousOn_id.prodMk continuousOn_const
      have hcomp := hjoint.comp hmap (fun r hr => ⟨hr, mem_univ _⟩)
      simpa [Function.comp_def] using hcomp
    have hfun2 : (fun q : ℝ => fderiv ℝ (scaledPath b h
        (testedFamily α χ row Φ n s N i j start Z 0) q) z) =
        fun r : ℝ => fderiv ℝ (scaledPath b h
          (fun r z => independentPath Φ s r z) r) z := by
      funext r
      rw [hfun_eq]
    rw [hfun2]
    exact hfixed
  
  have hstepExists : ∀ t : ℕ,
      ∃ h₁ : ScaledPathDerivInput b h (signB row N)
        (testedFamily α χ row Φ n s N i j start Z t) 1,
        ∀ z : Phase, ContinuousOn (fun q : ℝ =>
          fderiv ℝ (scaledPath b h
            (testedFamily α χ row Φ n s N i j start Z t) q) z)
          (Set.Icc (0 : ℝ) h) := by
    intro t
    induction t with
    | zero => exact ⟨h₁₀, hJ₀⟩
    | succ t ih =>
        obtain ⟨h₁t, hJt⟩ := ih
        exact testedFamily_step_inputs (α := α) (T := T) (f := f) (Φ := Φ)
          (χ := χ) hα hχ hΦ hrow hd hN hs hT n i j start Z hstart hQ h₁t hJt
  refine ⟨fun t => Classical.choose (hstepExists t), ?_⟩
  intro t z
  exact (Classical.choose_spec (hstepExists t)) z

end RieszChaos
