module

public import RieszChaos.ProofsB.SoftReverse.RvsSamCond
public import RieszChaos.ProofsB.SoftReverse.RvsTraMap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- **Conditional expectation formula (2).** For a probability measure `P` on `X`, a bounded
measurable `F` on `k + l` marks, the conditional expectation of `F` given the first `k` marks
under the product law is `x ↦ ∫ F(first-k(x), b) dP^{⊗l}(b)` almost everywhere. -/
theorem rvs_tra_condExp_formula {X : Type*} [MeasurableSpace X] (k l : ℕ)
    (P : Measure X) [IsProbabilityMeasure P]
    (F : (Fin (k + l) → X) → ℝ) (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    condExp (MeasurableSpace.comap
        (fun x : Fin (k + l) → X => fun i : Fin k => x (Fin.castAdd l i)) inferInstance)
        (Measure.pi fun _ : Fin (k + l) => P) F
      =ᵐ[Measure.pi fun _ : Fin (k + l) => P]
        fun x => ∫ b, F (Fin.append (fun i : Fin k => x (Fin.castAdd l i)) b)
          ∂(Measure.pi fun _ : Fin l => P) :=
  rvs_sam_condExp k l P F hF hC

/-- Transfer of the last block along the coordinatewise image map: integrating `g` against the
product of the image laws equals integrating `g ∘ E` against the product of the original law. -/
lemma rvs_tra_append_map {Ω : Type*} [MeasurableSpace Ω] {m k l : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Ω → RvsV m) (he : Measurable e)
    (g : (Fin (k + l) → RvsV m) → ℝ) (hg : Measurable g) (a : Fin k → Ω) :
    ∫ b' : Fin l → RvsV m, g (Fin.append (fun i => e (a i)) b')
        ∂(Measure.pi fun _ : Fin l => μ.map e)
      = ∫ b : Fin l → Ω, g (fun i : Fin (k + l) => e (Fin.append a b i))
          ∂(Measure.pi fun _ : Fin l => μ) := by
  have hE : Measurable (fun Z : Fin l → Ω => fun i => e (Z i)) :=
    measurable_pi_iff.mpr fun i => he.comp (measurable_pi_apply i)
  rw [← rvs_tra_map_pi (N := l) μ e he]
  have hpair : Measurable (fun y : Fin l → RvsV m => ((fun i : Fin k => e (a i)), y)) :=
    measurable_const.prodMk measurable_id
  have happ : Measurable (fun y : Fin l → RvsV m => Fin.append (fun i => e (a i)) y) :=
    (rvsAppend_measurable (X := RvsV m) (k := k) (l := l)).comp hpair
  rw [integral_map (f := fun b' : Fin l → RvsV m => g (Fin.append (fun i => e (a i)) b'))
    hE.aemeasurable (hg.comp happ).aestronglyMeasurable]
  congr 1
  funext b
  congr 1
  funext i
  induction i using Fin.addCases with
  | left j => simp
  | right j => simp

/-- **Image-law conditional expectation (2, corollary).** For a bounded measurable `F` on
`k + l` marks of the image law `μ.map e`, the conditional expectation of `F ∘ E` under the
original product law is `(condExp F) ∘ E` almost everywhere. -/
theorem rvs_tra_condExp {Ω : Type*} [MeasurableSpace Ω] {m k l : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Ω → RvsV m) (he : Measurable e)
    (F : (Fin (k + l) → RvsV m) → ℝ) (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    condExp (MeasurableSpace.comap
        (fun Z : Fin (k + l) → Ω => fun i : Fin k => Z (Fin.castAdd l i)) inferInstance)
        (Measure.pi fun _ : Fin (k + l) => μ) (fun Z => F (fun i => e (Z i)))
      =ᵐ[Measure.pi fun _ : Fin (k + l) => μ]
        fun Z => condExp (MeasurableSpace.comap
            (fun x : Fin (k + l) → RvsV m => fun i : Fin k => x (Fin.castAdd l i)) inferInstance)
          (Measure.pi fun _ : Fin (k + l) => μ.map e) F (fun i => e (Z i)) := by
  have hE : Measurable (fun Z : Fin (k + l) → Ω => fun i => e (Z i)) :=
    measurable_pi_iff.mpr fun i => he.comp (measurable_pi_apply i)
  have hFE : Measurable (fun Z : Fin (k + l) → Ω => F (fun i => e (Z i))) := hF.comp hE
  have h1 := rvs_sam_condExp (X := Ω) k l μ (fun Z => F (fun i => e (Z i))) hFE
    (fun Z => hC _)
  have h2 := rvs_sam_condExp (X := RvsV m) k l (μ.map e) F hF hC
  rw [← rvs_tra_map_pi (N := k + l) μ e he] at h2
  have h3 := ae_of_ae_map hE.aemeasurable h2
  rw [rvs_tra_map_pi (N := k + l) μ e he] at h3
  filter_upwards [h1, h3] with Z hZ1 hZ3
  rw [hZ1, hZ3]
  exact (rvs_tra_append_map μ e he F hF (fun i : Fin k => Z (Fin.castAdd l i))).symm

end RieszChaos.ProofsB
