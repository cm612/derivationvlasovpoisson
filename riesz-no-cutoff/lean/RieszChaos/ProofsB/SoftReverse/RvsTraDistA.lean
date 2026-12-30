module

public import RieszChaos.ProofsB.SoftReverse.RvsTraIndex
public import RieszChaos.ProofsB.SoftReverse.RvsTvMarg

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- **Index identities for general `N` (1).** For `k ≤ N` and `1 ≤ k`, writing `N = k + l`, the
identities (i)–(iii) and the bounds (iv) of `rvs_tra_index` hold with the left-hand sides over
`Fin N` (restriction `rvsRestrict hkN`) and the right-hand sides over `Fin (k + l)`, `Fin k`. -/
theorem rvs_tra_index_le {Ω : Type*} [MeasurableSpace Ω] {m k N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Ω → RvsV m) (he : Measurable e)
    (hk1 : 1 ≤ k) (hkN : k ≤ N) {A : ℝ} (hA : 1 ≤ A) (h hp : RvsV m →L[ℝ] RvsV m) :
    ∃ l : ℕ, N = k + l ∧
    (∫ Z : Fin N → Ω,
        rvsTruncGA A (-rvsM h - rvsForm h Finset.univ (fun i => e (Z i)))
          ∂(Measure.pi fun _ : Fin N => μ)
      = ∫ x : Fin (k + l) → RvsV m, rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)
          ∂(Measure.pi fun _ : Fin (k + l) => μ.map e)) ∧
    (∫ Z : Fin N → Ω,
        (condExp (MeasurableSpace.comap (rvsRestrict (X := Ω) hkN) inferInstance)
            (Measure.pi fun _ : Fin N => μ)
            (fun Z => rvsTruncGA A (-rvsM h - rvsForm h Finset.univ (fun i => e (Z i)))) Z
          - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
              (fun i : Fin k => e (rvsRestrict (X := Ω) hkN Z i)))) ^ 2
          ∂(Measure.pi fun _ : Fin N => μ)
      = ∫ x : Fin (k + l) → RvsV m,
          (condExp (MeasurableSpace.comap
                (fun x : Fin (k + l) → RvsV m => fun i : Fin k => x (Fin.castAdd l i))
                inferInstance)
              (Measure.pi fun _ : Fin (k + l) => μ.map e)
              (fun x => rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)) x
            - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
                (fun i : Fin k => x (Fin.castAdd l i)))) ^ 2
          ∂(Measure.pi fun _ : Fin (k + l) => μ.map e)) ∧
    (∫ Z : Fin N → Ω,
        max (1 - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
          (fun i : Fin k => e (rvsRestrict (X := Ω) hkN Z i)))) 0
          ∂(Measure.pi fun _ : Fin N => μ)
      = ∫ x : Fin k → RvsV m, max (1 - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ x)) 0
          ∂(Measure.pi fun _ : Fin k => μ.map e)) ∧
    (Measurable (fun Z : Fin N → Ω => rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
        (fun i : Fin k => e (rvsRestrict (X := Ω) hkN Z i))))
      ∧ (∀ Z : Fin N → Ω, 0 ≤ rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
          (fun i : Fin k => e (rvsRestrict (X := Ω) hkN Z i))))
      ∧ (∀ Z : Fin N → Ω, rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
          (fun i : Fin k => e (rvsRestrict (X := Ω) hkN Z i))) ≤ 2 * A)) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hkN
  obtain ⟨h1, h2, h3, h4⟩ := rvs_tra_index μ e he hk1 hA h hp
  exact ⟨l, rfl, h1, h2, h3, h4⟩

/-- **Trimmed TV equals marginal TV.** The total variation between the two trimmed measures on
the first-`k` σ-algebra equals the total variation of the first-`k` marginal law against the
`k`-fold product. -/
theorem rvsTra_tv_trim_eq {N : ℕ} (S : ℝ → Config N → Config N) (fin : Phase → ℝ)
    (fd : ℝ → Phase → ℝ) (t : ℝ) (k : ℕ) (hk : k ≤ N)
    [IsProbabilityMeasure (oneParticleMeasure (fd t))]
    (R : Config N → ℝ) (hR : Measurable R) (hR0 : ∀ Z, 0 ≤ R Z)
    (hR1 : ∫ Z, R Z ∂(productLaw fd t N) = 1)
    (hF : particleLaw S fin t = (productLaw fd t N).withDensity fun Z => ENNReal.ofReal (R Z))
    [IsProbabilityMeasure (particleLaw S fin t)] :
    @tvDistPaper (Config N) (MeasurableSpace.comap (rvsRestrict (X := Phase) hk) inferInstance)
        ((productLaw fd t N).trim (rvsRestrict_measurable (X := Phase) hk).comap_le)
        (((productLaw fd t N).withDensity fun Z => ENNReal.ofReal (R Z)).trim
          (rvsRestrict_measurable (X := Phase) hk).comap_le)
      = tvDistPaper (marginalLaw S fin t k hk) (productLaw fd t k) := by
  haveI hG : IsProbabilityMeasure (productLaw fd t N) := by
    unfold productLaw productMeasure; infer_instance
  haveI hP : IsProbabilityMeasure ((productLaw fd t N).withDensity fun Z => ENNReal.ofReal (R Z)) := by
    rw [← hF]; infer_instance
  have hf := rvsRestrict_measurable (X := Phase) hk
  have hmarg : (productLaw fd t N).map (rvsRestrict (X := Phase) hk) = productLaw fd t k := by
    unfold productLaw productMeasure; exact rvs_pi_marginal _ hk
  have hm : marginalLaw S fin t k hk
      = ((productLaw fd t N).withDensity fun Z => ENNReal.ofReal (R Z)).map
          (rvsRestrict (X := Phase) hk) := by
    rw [← hF]; rfl
  rw [tvDistPaper_comm, ← rvs_tv_map_eq_trim hf, hm, ← hmarg]

end RieszChaos.ProofsB
