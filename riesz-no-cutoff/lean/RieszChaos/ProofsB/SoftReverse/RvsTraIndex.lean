module

public import RieszChaos.ProofsB.SoftReverse.RvsTraCond
public import RieszChaos.ProofsB.SoftReverse.RvsSamM2a
public import RieszChaos.ProofsB.SoftReverse.RvsTruncScale
public import RieszChaos.ProofsB.SoftReverse.RvsTvMarg

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- The truncated exponential functional of the form is continuous. -/
lemma rvsTra_F_cont {m N : ℕ} (A : ℝ) (h : RvsV m →L[ℝ] RvsV m) :
    Continuous (fun x : Fin N → RvsV m => rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)) :=
  (rvsTruncGA_contDiff A).continuous.comp (continuous_const.sub (rvsFormCont2 h Finset.univ))

/-- Pointwise `0 ≤ · ≤ 2A` for the truncated functional. -/
lemma rvsTra_F_bdd {m N : ℕ} {A : ℝ} (hA : 1 ≤ A) (h : RvsV m →L[ℝ] RvsV m)
    (x : Fin N → RvsV m) :
    0 ≤ rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)
      ∧ rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x) ≤ 2 * A :=
  ⟨rvsTruncGA_nonneg hA _, rvsTruncGA_le_two hA _⟩

/-- Coordinatewise image map is measurable. -/
lemma rvsTra_evec {Ω : Type*} [MeasurableSpace Ω] {m k : ℕ} (e : Ω → RvsV m)
    (he : Measurable e) : Measurable (fun y : Fin k → Ω => fun i => e (y i)) :=
  measurable_pi_iff.mpr fun i => he.comp (measurable_pi_apply i)

/-- **Index identity (3).** For `N = k + l`, the one-index quantities transfer from the original
product law to the image product law: the mean of `W`, the conditional `L²` error, the
total-variation term `max(1 - V, 0)` (through the first-`k` marginal), and the bounds on `V`. -/
theorem rvs_tra_index {Ω : Type*} [MeasurableSpace Ω] {m k l : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Ω → RvsV m) (he : Measurable e)
    (hk : 1 ≤ k) {A : ℝ} (hA : 1 ≤ A) (h hp : RvsV m →L[ℝ] RvsV m) :
    (∫ Z : Fin (k + l) → Ω,
        rvsTruncGA A (-rvsM h - rvsForm h Finset.univ (fun i => e (Z i)))
          ∂(Measure.pi fun _ : Fin (k + l) => μ)
      = ∫ x : Fin (k + l) → RvsV m, rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)
          ∂(Measure.pi fun _ : Fin (k + l) => μ.map e)) ∧
    (∫ Z : Fin (k + l) → Ω,
        (condExp (MeasurableSpace.comap (rvsRestrict (X := Ω) (Nat.le_add_right k l))
              inferInstance)
            (Measure.pi fun _ : Fin (k + l) => μ)
            (fun Z => rvsTruncGA A (-rvsM h - rvsForm h Finset.univ (fun i => e (Z i)))) Z
          - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
              (fun i : Fin k => e (rvsRestrict (X := Ω) (Nat.le_add_right k l) Z i)))) ^ 2
          ∂(Measure.pi fun _ : Fin (k + l) => μ)
      = ∫ x : Fin (k + l) → RvsV m,
          (condExp (MeasurableSpace.comap
                (fun x : Fin (k + l) → RvsV m => fun i : Fin k => x (Fin.castAdd l i))
                inferInstance)
              (Measure.pi fun _ : Fin (k + l) => μ.map e)
              (fun x => rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)) x
            - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
                (fun i : Fin k => x (Fin.castAdd l i)))) ^ 2
          ∂(Measure.pi fun _ : Fin (k + l) => μ.map e)) ∧
    (∫ Z : Fin (k + l) → Ω,
        max (1 - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
          (fun i : Fin k => e (rvsRestrict (X := Ω) (Nat.le_add_right k l) Z i)))) 0
          ∂(Measure.pi fun _ : Fin (k + l) => μ)
      = ∫ x : Fin k → RvsV m, max (1 - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ x)) 0
          ∂(Measure.pi fun _ : Fin k => μ.map e)) ∧
    (Measurable (fun Z : Fin (k + l) → Ω => rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
        (fun i : Fin k => e (rvsRestrict (X := Ω) (Nat.le_add_right k l) Z i))))
      ∧ (∀ Z : Fin (k + l) → Ω, 0 ≤ rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
          (fun i : Fin k => e (rvsRestrict (X := Ω) (Nat.le_add_right k l) Z i))))
      ∧ (∀ Z : Fin (k + l) → Ω, rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
          (fun i : Fin k => e (rvsRestrict (X := Ω) (Nat.le_add_right k l) Z i))) ≤ 2 * A)) := by
  have hk' : k ≤ k + l := Nat.le_add_right k l
  have hR : Measurable (rvsRestrict (X := Ω) hk') := rvsRestrict_measurable hk'
  have hEk : Measurable (fun y : Fin k → Ω => fun i => e (y i)) := rvsTra_evec e he
  have hEN : Measurable (fun Z : Fin (k + l) → Ω => fun i => e (Z i)) := rvsTra_evec e he
  have hFh := rvsTra_F_cont (N := k + l) A h
  have hVp := rvsTra_F_cont (N := k) A hp
  have hfirst : Measurable (fun x : Fin (k + l) → RvsV m => fun i : Fin k => x (Fin.castAdd l i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (i) the mean of `W` transfers to the image product law
    rw [← rvs_tra_map_pi (N := k + l) μ e he,
      integral_map hEN.aemeasurable hFh.measurable.aestronglyMeasurable]
  · -- (ii) the conditional squared error transfers
    have hcor : condExp (MeasurableSpace.comap (rvsRestrict (X := Ω) hk') inferInstance)
        (Measure.pi fun _ : Fin (k + l) => μ)
        (fun Z => rvsTruncGA A (-rvsM h - rvsForm h Finset.univ (fun i => e (Z i))))
        =ᵐ[Measure.pi fun _ : Fin (k + l) => μ]
          fun Z => condExp (MeasurableSpace.comap
              (fun x : Fin (k + l) → RvsV m => fun i : Fin k => x (Fin.castAdd l i)) inferInstance)
            (Measure.pi fun _ : Fin (k + l) => μ.map e)
            (fun x => rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)) (fun i => e (Z i)) :=
      rvs_tra_condExp (μ := μ) (e := e) he
        (fun x => rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)) hFh.measurable
        (C := 2 * A) (fun x => abs_le.mpr ⟨by linarith [(rvsTra_F_bdd hA h x).1],
          (rvsTra_F_bdd hA h x).2⟩)
    have hc : Measurable (fun x : Fin (k + l) → RvsV m => condExp (MeasurableSpace.comap
        (fun x : Fin (k + l) → RvsV m => fun i : Fin k => x (Fin.castAdd l i)) inferInstance)
        (Measure.pi fun _ : Fin (k + l) => μ.map e)
        (fun x => rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)) x) :=
      (stronglyMeasurable_condExp).measurable.mono hfirst.comap_le le_rfl
    have hG2 : Measurable (fun x : Fin (k + l) → RvsV m =>
        (condExp (MeasurableSpace.comap
            (fun x : Fin (k + l) → RvsV m => fun i : Fin k => x (Fin.castAdd l i)) inferInstance)
            (Measure.pi fun _ : Fin (k + l) => μ.map e)
            (fun x => rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)) x
          - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
              (fun i : Fin k => x (Fin.castAdd l i)))) ^ 2) :=
      ((hc.sub (hVp.measurable.comp hfirst)).pow_const 2)
    calc _ = ∫ Z : Fin (k + l) → Ω,
          (fun x : Fin (k + l) → RvsV m =>
            (condExp (MeasurableSpace.comap
                (fun x : Fin (k + l) → RvsV m => fun i : Fin k => x (Fin.castAdd l i)) inferInstance)
                (Measure.pi fun _ : Fin (k + l) => μ.map e)
                (fun x => rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)) x
              - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
                  (fun i : Fin k => x (Fin.castAdd l i)))) ^ 2) (fun i => e (Z i))
          ∂(Measure.pi fun _ : Fin (k + l) => μ) := by
          refine integral_congr_ae ?_
          filter_upwards [hcor] with Z hZ
          rw [hZ]
          rfl
      _ = ∫ x : Fin (k + l) → RvsV m,
          (condExp (MeasurableSpace.comap
                (fun x : Fin (k + l) → RvsV m => fun i : Fin k => x (Fin.castAdd l i))
                inferInstance)
              (Measure.pi fun _ : Fin (k + l) => μ.map e)
              (fun x => rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)) x
            - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
                (fun i : Fin k => x (Fin.castAdd l i)))) ^ 2
          ∂(Measure.pi fun _ : Fin (k + l) => μ.map e) := by
          rw [← integral_map hEN.aemeasurable hG2.aestronglyMeasurable, rvs_tra_map_pi (N := k + l) μ e he]
  · -- (iii) the total-variation term transfers through the first-`k` marginal
    have hψ : Measurable (fun x : Fin k → RvsV m =>
        max (1 - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ x)) 0) :=
      (measurable_const.sub hVp.measurable).max measurable_const
    have hφ : Measurable (fun y : Fin k → Ω => max (1 - rvsTruncGA A (-rvsM hp - rvsForm hp
        Finset.univ (fun i => e (y i)))) 0) := hψ.comp hEk
    have e1 : ∫ Z : Fin (k + l) → Ω, max (1 - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
          (fun i : Fin k => e (rvsRestrict (X := Ω) hk' Z i)))) 0 ∂(Measure.pi fun _ : Fin (k + l) => μ)
        = ∫ y : Fin k → Ω, max (1 - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
          (fun i => e (y i)))) 0 ∂(Measure.pi fun _ : Fin k => μ) := by
      rw [← rvs_pi_marginal (X := Ω) μ hk',
        integral_map hR.aemeasurable hφ.aestronglyMeasurable]
    have e2 : ∫ y : Fin k → Ω, max (1 - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
          (fun i => e (y i)))) 0 ∂(Measure.pi fun _ : Fin k => μ)
        = ∫ x : Fin k → RvsV m, max (1 - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ x)) 0
          ∂(Measure.pi fun _ : Fin k => μ.map e) := by
      rw [← rvs_tra_map_pi (N := k) μ e he, integral_map hEk.aemeasurable hψ.aestronglyMeasurable]
    exact e1.trans e2
  · -- (iv) measurability and bounds for `V`
    refine ⟨hVp.measurable.comp (hEk.comp hR), fun Z => (rvsTra_F_bdd hA hp _).1,
      fun Z => (rvsTra_F_bdd hA hp _).2⟩

end RieszChaos.ProofsB
