module
public import RepulsiveChaos.Likelihood.Outer.DistinctRows
public import RepulsiveChaos.Likelihood.Outer.DistinctFibre

/-! A07: fixed-source-set Bernstein tests and inclusion of the Gram diagonal. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

theorem outer_source_bad_bound {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (I : Finset (Fin N)) (g U Y : Phase → Phase → Pos) (m : Phase → Pos)
    (hY : Measurable (Function.uncurry Y))
    (hdecomp : ∀ z w, U z w = Y z w + m z)
    {b v bias bΓ mΓ s D K : ℝ}
    (hb : 0 < b) (hv : 0 ≤ v) (hbias : 0 ≤ bias) (hbΓ : 0 < bΓ) (hmΓ : 0 ≤ mΓ) (hs : 0 ≤ s)
    (hYcap : ∀ z w, ‖Y z w‖ ≤ b)
    (hvar : ∀ z, ∫ w, ‖Y z w‖^2 ∂μ ≤ v)
    (hzero : ∀ z, ∫ w, Y z w ∂μ = 0)
    (hmb : ∀ z, ‖m z‖ ≤ bias)
    (hGram : Measurable (Function.uncurry (outerGram μ g N)))
    (hΓcap : ∀ z w, outerGram μ g N z w ∈ Icc 0 bΓ)
    (hΓrow : ∀ z, ∫ w, outerGram μ g N z w ∂μ ≤ mΓ)
    (hD : Real.sqrt 3*(Real.sqrt (2*((N:ℝ)*v)*s)+2/3*b*s)+(N:ℝ)*bias ≤ D)
    (hK : 2*((N:ℝ)*mΓ+s*bΓ)+bΓ ≤ K) :
    (Measure.pi fun _ : Fin N => μ) {Z | ¬outerSourceGood I μ g U D K Z} ≤
      ENNReal.ofReal (7*(N:ℝ)*Real.exp (-s)) := by
  obtain ⟨G1,hG1,hP1,hrow1⟩ := outer_subset_row_good_variance μ I Y hY hb hv hs hYcap hvar hzero
  obtain ⟨G2,hG2,hP2,hrow2⟩ := outer_subset_row_good_nonneg μ I (outerGram μ g N) hGram hbΓ hmΓ hs hΓcap hΓrow
  have hgood (Z : Config N) (h1 : Z ∈ G1) (h2 : Z ∈ G2) : outerSourceGood I μ g U D K Z := by
    intro i hi
    constructor
    · unfold outerDelta
      simp_rw [hdecomp,Finset.sum_add_distrib]
      have hmb' : ‖∑ j ∈ I.erase i, m (Z i)‖ ≤ (N:ℝ)*bias := by
        calc
          _ ≤ ∑ _j ∈ I.erase i, ‖m (Z i)‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ I.erase i, bias := Finset.sum_le_sum fun _ _ => hmb _
          _ ≤ _ := by
            simp only [Finset.sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (I.erase i).card ≤ N from
              by simpa using Finset.card_le_univ (I.erase i))) hbias
      exact ((norm_add_le _ _).trans (add_le_add (hrow1 Z h1 i) hmb')).trans hD
    · rw [← Finset.sum_erase_add _ _ hi]
      exact (add_le_add (hrow2 Z h2 i) (hΓcap (Z i) (Z i)).2).trans hK
  have hsub : {Z | ¬outerSourceGood I μ g U D K Z} ⊆ G1ᶜ ∪ G2ᶜ := by
    intro Z hZ
    by_cases h1 : Z ∈ G1
    · by_cases h2 : Z ∈ G2
      · exact False.elim (hZ (hgood Z h1 h2))
      · exact Or.inr h2
    · exact Or.inl h1
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hP1 hP2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

end RepulsiveChaos
