module
public import ChaosF.Section6.Proofs.CoarseDispEvent
public import ChaosF.Section6.Proofs.CoarsePositiveAssembly

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Exact frozen statement of S6.coarse_tests. The positive tests and
signed displacement event are independent estimates on the same iid law;
intersect their high-confidence events. -/
theorem coarse_tests_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) :
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ μ : Measure Phase, μ = F.hatLaw N s ∨ μ = RepulsiveChaos.markLaw F.E.f s → ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧ ∀ Zh ∈ G,
        ((F.canon s Zh A m₁)ᶜ.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∃ S ⊆ F.canon s Zh A m₁, F.Coarse s Zh A (C * logScale N ^ m) S := by
  refine ⟨2000,?_⟩
  intro m₁ hm₁ a ha
  obtain ⟨C,hC,m,N₁,hpos⟩ := coarse_positive_assembly P hP Bs T pad Cf cf A hA (a+1) (by positivity)
  obtain ⟨N₂,hdisp⟩ := coarse_disp_event P hP Bs T pad Cf cf (a+1) (by positivity)
  refine ⟨C,hC,m,max N₁ N₂,?_⟩
  intro F N s hN h μ hμ
  obtain ⟨G₁,hG₁,hP₁⟩ := hpos F N s (by omega) h μ hμ
  obtain ⟨G₂,hG₂,hP₂⟩ := hdisp F N s (by omega) h μ hμ
  have hp : 1 ≤ likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by have := h.two; omega)) (by norm_num [eta])
  refine ⟨G₁ ∩ G₂,⟨hG₁.1.inter hG₂.1,?_⟩,?_⟩
  · rw [compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add hG₁.2 hG₂.2).trans ?_)
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simp only [one_mul]
    have h2 : (2:ℝ) ≤ Real.exp (likelihoodScale N) := by linarith [Real.add_one_le_exp (likelihoodScale N)]
    have hc : Real.exp (-(a+1)*likelihoodScale N) = Real.exp (-a*likelihoodScale N)/Real.exp (likelihoodScale N) := by
      rw [←Real.exp_sub]; congr 1; ring
    rw [hc]
    have hh : 0 < Real.exp (likelihoodScale N) := Real.exp_pos _
    have hExp : 0 ≤ Real.exp (-a*likelihoodScale N) := (Real.exp_pos _).le
    exact (show Real.exp (-a*likelihoodScale N)/Real.exp (likelihoodScale N)+Real.exp (-a*likelihoodScale N)/Real.exp (likelihoodScale N) =
       Real.exp (-a*likelihoodScale N)*(2/Real.exp (likelihoodScale N)) by ring).le.trans
       (mul_le_of_le_one_right hExp ((div_le_one₀ hh).mpr h2))
  · intro Z hZ
    obtain ⟨S,hS,hcoarse⟩ := hP₁ Z hZ.1
    have hcanon : F.canon s Z A 2000 ⊆ F.canon s Z A m₁ := by
      intro i hi
      obtain ⟨_,hcomp,hvel⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_univ _,hcomp.trans hm₁,hvel⟩
    have hsub := hS.trans hcanon
    refine ⟨?_,S,hsub,coarsePositive_to_Coarse hcoarse (fun i _ j u₁ h₁ u₂ h₂ h12 => hP₂ Z hZ.2 i j u₁ h₁ u₂ h₂ h12)⟩
    have hcard : ((F.canon s Z A m₁)ᶜ.card:ℝ) ≤ (Sᶜ.card:ℝ) := by exact_mod_cast Finset.card_le_card (compl_subset_compl.mpr hsub)
    exact hcard.trans hcoarse.missing
end ChaosF.Proofs
