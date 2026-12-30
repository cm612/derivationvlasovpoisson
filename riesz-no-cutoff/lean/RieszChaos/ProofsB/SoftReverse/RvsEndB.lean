module

public import RieszChaos.ProofsB.SoftReverse.RvsAsmFin
public import RieszChaos.ProofsB.SoftReverse.RvsTraMap
public import RieszChaos.ProofsB.SoftReverse.RvsKerE
public import RieszChaos.ProofsB.SoftReverse.RvsSoftInput

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set RieszChaos

namespace RieszChaos.ProofsB

/-- The real identity `k + (φ - k) = φ` for `k ≤ φ`. -/
lemma rvsEnd_sum_cast (φ k : ℕ) (hk : k ≤ φ) :
    (k : ℝ) + ((φ - k : ℕ) : ℝ) = (φ : ℝ) := by
  have : k + (φ - k) = φ := by omega
  exact_mod_cast this

lemma rvsEnd_hR_seq {m : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (F : RvsFeat μ m)
    (h : RvsV m →L[ℝ] RvsV m) (R : ℝ) (hR : ∀ z, ‖h (F.e z)‖ ≤ R) :
    ∀ᵐ x ∂(μ.map F.e), ‖h x‖ ≤ R :=
  rvs_tra_map_bdd_h μ F.e F.meas h hR

lemma rvsEnd_hL_seq {m : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (F : RvsFeat μ m)
    (h : RvsV m →L[ℝ] RvsV m) (L : ℝ) (hL : ∀ z w, |inner ℝ (F.e z) (h (F.e w))| ≤ L) :
    ∀ᵐ x ∂(μ.map F.e), ∀ᵐ y ∂(μ.map F.e), |inner ℝ x (h y)| ≤ L :=
  rvs_tra_map_inner μ F.e F.meas h hL

lemma rvsEnd_bdd_seq {m : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (F : RvsFeat μ m) :
    ∃ K : ℝ, ∀ᵐ x ∂(μ.map F.e), ‖x‖ ≤ K := by
  obtain ⟨Cb, _, hCb⟩ := F.bdd
  exact ⟨Cb, rvs_tra_map_bdd μ F.e F.meas hCb⟩

/-- The asm sequence built from feature data: `P j` is the image law of `F j`,
`l j = φ j - k j`, so that `k j + l j = φ j`. -/
noncomputable def rvsEndSeq (C₁ C₂ σ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hσ0 : 0 ≤ σ) (hσ : σ < 1 / 3)
    (φ k : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (hk1 : ∀ j, 1 ≤ k j)
    (hkφ : ∀ j, k j ≤ φ j)
    (hkN : ∀ j, (φ j : ℝ) / Real.log (φ j) ≤ (k j : ℝ))
    (m : ℕ → ℕ) (μ : ℕ → Measure Phase) (hμ : ∀ j, IsProbabilityMeasure (μ j))
    (F : ∀ j, RvsFeat (μ j) (m j))
    (h : ∀ j, RvsV (m j) →L[ℝ] RvsV (m j))
    (hsym : ∀ j, RvsSymm (h j)) (hop : ∀ j (x : RvsV (m j)), ‖h j x‖ ≤ (1 / 8) * ‖x‖)
    (hR : ∀ j z, ‖h j ((F j).e z)‖ ≤ √(C₁ * Real.log (φ j)))
    (hL : ∀ j z w, |inner ℝ ((F j).e z) (h j ((F j).e w))| ≤ C₂ * (φ j : ℝ) ^ σ)
    (hHS : ∀ j, rvsHS (h j) ≤ (1 / 2000) * Real.log (φ j)) : rvsAsmSeq :=
  { C₁ := C₁, C₂ := C₂, σ := σ, hC₁ := hC₁, hC₂ := hC₂, hσ0 := hσ0, hσ := hσ
    m := m, k := k, l := fun j => φ j - k j, hk := hk1
    P := fun j => (μ j).map (F j).e
    prob := fun j => by
      haveI := hμ j
      exact rvs_tra_map_isProb (μ j) (F j).e (F j).meas
    hcent := fun j => by
      haveI := hμ j
      exact rvs_tra_map_mean (μ j) (F j).e (F j).meas (F j).mean
    hcov := fun j a b => by
      haveI := hμ j
      exact rvs_tra_map_cov (μ j) (F j).e (F j).meas (F j).cov a b
    hbdd := fun j => by
      haveI := hμ j
      exact rvsEnd_bdd_seq (μ j) (F j)
    h := h
    hsym := hsym
    hop := hop
    hR := fun j => by
      haveI := hμ j
      rw [rvsEnd_sum_cast (φ j) (k j) (hkφ j)]
      exact rvsEnd_hR_seq (μ j) (F j) (h j) _ (hR j)
    hL := fun j => by
      haveI := hμ j
      rw [rvsEnd_sum_cast (φ j) (k j) (hkφ j)]
      exact rvsEnd_hL_seq (μ j) (F j) (h j) _ (hL j)
    hHS := fun j => by
      rw [rvsEnd_sum_cast (φ j) (k j) (hkφ j)]
      exact hHS j
    hkN := Eventually.of_forall fun j => by
      rw [rvsEnd_sum_cast (φ j) (k j) (hkφ j)]
      exact hkN j
    hN := by
      have e : (fun j => (k j : ℝ) + ((φ j - k j : ℕ) : ℝ)) = fun j => (φ j : ℝ) :=
        funext fun j => rvsEnd_sum_cast (φ j) (k j) (hkφ j)
      show Tendsto (fun j => (k j : ℝ) + ((φ j - k j : ℕ) : ℝ)) atTop atTop
      rw [e]
      exact tendsto_natCast_atTop_atTop.comp hφ }

end RieszChaos.ProofsB
