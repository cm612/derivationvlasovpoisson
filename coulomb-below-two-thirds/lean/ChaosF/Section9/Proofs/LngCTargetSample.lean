module

public import ChaosF.Section9.Proofs.WeightedSampling

@[expose] public section

namespace ChaosF.Proofs
open Classical
open S3 (VisitTest)

/-- Select a common list hitting the heavy witness set of every target. -/
theorem lngC_target_sample : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    ∀ (k : ℕ) (ω : Fin k → ℝ) (Ω A : ℝ), (∀ e, 0 ≤ ω e) → ∑ e, ω e ≤ Ω → 0 < A →
    ∀ (Q : Fin N → Prop) (R : Fin N → Fin k → Prop),
    (∀ i, Q i → A ≤ ∑ e ∈ Finset.univ.filter (R i), ω e) →
    ∃ L : Finset (Fin k), (L.card : ℝ) ≤ C * (logScale N * Ω / A + 1) ∧
      ∀ i, Q i → ∃ e ∈ L, R i e := by
  obtain ⟨C, hC, hpick⟩ := S9.weighted_sampling_proof 1
  refine ⟨C, hC, ?_⟩
  intro N hN k ω Ω A hw hΩ hA Q R hR
  let hits (i : Fin N) := Finset.univ.filter (R i)
  let targets := Finset.univ.filter Q
  let family := targets.image hits
  have hfamily : (family.card : ℝ) ≤ (N : ℝ) ^ (1 : ℕ) := by
    have hc : family.card ≤ N := by
      calc
        _ ≤ targets.card := Finset.card_image_le
        _ ≤ N := by simpa only [Fintype.card_fin] using targets.card_le_univ
    simpa only [pow_one] using (show (family.card : ℝ) ≤ (N : ℝ) by exact_mod_cast hc)
  have hweight (S : Finset (Fin k)) (hS : S ∈ family) : A ≤ ∑ e ∈ S, ω e := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
    exact hR i (Finset.mem_filter.mp hi).2
  obtain ⟨L, hL, hhit⟩ := hpick N hN (Fin k) ω Ω A hw hΩ hA family hfamily hweight
  refine ⟨L, hL, fun i hi => ?_⟩
  obtain ⟨e, he, heL⟩ := hhit (hits i) (Finset.mem_image.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)
  exact ⟨e, heL, (Finset.mem_filter.mp he).2⟩

/-- Taking the image of a sampled list preserves its cardinality bound and every hit. -/
theorem lngC_target_sample_image : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    ∀ (k : ℕ) (ω : Fin k → ℝ) (Ω A : ℝ), (∀ e, 0 ≤ ω e) → ∑ e, ω e ≤ Ω → 0 < A →
    ∀ (Q : Fin N → Prop) (R : Fin N → Fin k → Prop),
    (∀ i, Q i → A ≤ ∑ e ∈ Finset.univ.filter (R i), ω e) →
    ∀ (τ : Fin k → VisitTest) (F : VisitTest → VisitTest),
    ∃ L : Finset VisitTest, (L.card : ℝ) ≤ C * (logScale N * Ω / A + 1) ∧
      (∀ σ ∈ L, ∃ e, σ = F (τ e)) ∧ ∀ i, Q i → ∃ e, F (τ e) ∈ L ∧ R i e := by
  obtain ⟨C, hC, hpick⟩ := lngC_target_sample
  refine ⟨C, hC, ?_⟩
  intro N hN k ω Ω A hw hΩ hA Q R hR τ F
  obtain ⟨L, hL, hhit⟩ := hpick N hN k ω Ω A hw hΩ hA Q R hR
  refine ⟨L.image (fun e => F (τ e)), ?_, ?_, ?_⟩
  · refine le_trans ?_ hL
    exact_mod_cast (Finset.card_image_le (s := L) (f := fun e => F (τ e)))
  · intro σ hσ
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp hσ
    exact ⟨e, he.symm⟩
  · intro i hi
    obtain ⟨e, he, heR⟩ := hhit i hi
    exact ⟨e, Finset.mem_image_of_mem _ he, heR⟩

end ChaosF.Proofs
