module

public import RieszChaos.ProofsB.Cut.RowAssembly

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set MeasureTheory

/-- Exact exceptional-set input requested from the mixture good-event proof. -/
def cut_mix_good_at (D : CutTrial) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    (productLaw (D.F N) s N).real
      {Z : Config N | ¬ PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z} ≤
        (N:ℝ)^(-A)

theorem cut_mix_good_cases (hm : cut_forest_mixture cut_mix_good_at) :
    ∀ D, cut_mix_good_at D := by
  refine cut_forest_cases ?_ hm
  intro D hD A _
  obtain ⟨hf,hF⟩ := cut_forest_base hD
  filter_upwards [prediction_good_probability_row_uniform D.hα D.hrow D.hd hf
    D.frame D.hχ A] with N H
  intro s hs
  rw [hF]
  exact H s hs

def cut_row_single_at (D : CutTrial) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n → cut_row_moments D n N s

theorem cut_row_cases (hs : cut_signed_rows) (hreg : cut_forest_mixture cut_moving_regular_at)
    (hsingle : cut_forest_mixture cut_row_single_at)
    (ha : ∀ D, cut_forest_ordinary D → cut_tree_assignment_bound D)
    (hm : cut_forest_mixture cut_tree_incident_row_at)
    (hr : ∀ D, cut_row_positive_at D) : cut_E7 := by
  have hmom := cut_forest_cases (P := cut_row_single_at) cut_row_moments_ordinary hsingle
  have hi := cut_forest_cases (fun D hD => cut_tree_row_of_assignments D hD (ha D hD)) hm
  exact fun D => cut_row_assembly D (cut_moving_regular_cases hreg D)
    (cut_row_moment D (hs D) (hmom D) (hi D)) (hr D)

end RieszChaos.ProofsB
