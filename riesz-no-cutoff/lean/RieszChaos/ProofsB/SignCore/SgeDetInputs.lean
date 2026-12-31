module

public import RieszChaos.ProofsB.SignCore.SgeDetIndependent
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepGeom01

/-! # The order-one S5 inputs for the generating profile -/

@[expose] public section

open Set

namespace RieszChaos.ProofsB

theorem sge_det_step_inputs_all
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hf : SgcPath α T f) (flow : IndependentVlasovFlow α T f)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N)
    (hstart : start = i ∨ start = j) :
    ∃ _H : ∀ t : ℕ, ScaledPathDerivInput (signBPrime row N) (signH row N)
        (signB row N) (testedFamily α χ row flow.Φ n s N i j start Z t) 1,
      ∀ t : ℕ, ∀ z : Phase, ContinuousOn (fun q : ℝ =>
        fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j start Z t) q) z)
        (Set.Icc (0 : ℝ) (signH row N)) := by
  classical
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  obtain ⟨hQ⟩ := exists_predictionScaledForceDerivInput_signB (α := α) hα hχ hrow hd hdα hN
  -- base step: the independent characteristic family
  have hfun_eq : testedFamily α χ row flow.Φ n s N i j start Z 0 =
      fun r z => independentPath flow.Φ s r z := by
    funext r z
    exact testedFamily_zero α χ row flow.Φ n s N i j start Z r z
  have h₁₀ : ScaledPathDerivInput b h (signB row N)
      (testedFamily α χ row flow.Φ n s N i j start Z 0) 1 := by
    rw [hfun_eq]
    exact (sge_det_independent_input hf flow hs hbpos hhpos hhle).some
  have hJ₀ : ∀ z : Phase, ContinuousOn (fun q : ℝ =>
      fderiv ℝ (scaledPath b h
        (testedFamily α χ row flow.Φ n s N i j start Z 0) q) z)
      (Set.Icc (0 : ℝ) h) := by
    intro z
    have hjoint := continuousOn_fderiv_scaledPath_independent (Φ := flow.Φ) flow.characteristic hs hT hhpos hhle b
    have hfixed : ContinuousOn (fun r : ℝ =>
        fderiv ℝ (scaledPath b h (fun r z => independentPath flow.Φ s r z) r) z)
        (Set.Icc (0 : ℝ) h) := by
      have hmap : ContinuousOn (fun r : ℝ => (r, z)) (Set.Icc (0 : ℝ) h) :=
        continuousOn_id.prodMk continuousOn_const
      have hcomp := hjoint.comp hmap (fun r hr => ⟨hr, mem_univ _⟩)
      simpa [Function.comp_def] using hcomp
    have hfun2 : (fun q : ℝ => fderiv ℝ (scaledPath b h
        (testedFamily α χ row flow.Φ n s N i j start Z 0) q) z) =
        fun r : ℝ => fderiv ℝ (scaledPath b h
          (fun r z => independentPath flow.Φ s r z) r) z := by
      funext r
      rw [hfun_eq]
    rw [hfun2]
    exact hfixed
  -- induction
  have hstepExists : ∀ t : ℕ,
      ∃ h₁ : ScaledPathDerivInput b h (signB row N)
        (testedFamily α χ row flow.Φ n s N i j start Z t) 1,
        ∀ z : Phase, ContinuousOn (fun q : ℝ =>
          fderiv ℝ (scaledPath b h
            (testedFamily α χ row flow.Φ n s N i j start Z t) q) z)
          (Set.Icc (0 : ℝ) h) := by
    intro t
    induction t with
    | zero => exact ⟨h₁₀, hJ₀⟩
    | succ t ih =>
        obtain ⟨h₁t, hJt⟩ := ih
        exact testedFamily_step_inputs (α := α) (T := T) (f := f) (Φ := flow.Φ)
          (χ := χ) hα hχ flow.characteristic hrow hd hN hs hT n i j start Z hstart hQ h₁t hJt
  refine ⟨fun t => Classical.choose (hstepExists t), ?_⟩
  intro t z
  exact (Classical.choose_spec (hstepExists t)) z

#print axioms sge_det_step_inputs_all

end RieszChaos.ProofsB
