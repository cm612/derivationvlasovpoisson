module

public import RieszChaos.ProofsB.Cut.PathTreeIncident
public import RieszChaos.ProofsB.Cut.PathTreeCharge
public import RieszChaos.ProofsB.Cut.MixEnvelope
public import RieszChaos.ProofsB.Cut.MixMarkedTail
public import RieszChaos.ProofsB.Cut.MixRadial
public import RieszChaos.ProofsB.Cut.RowCases

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter

def cut_path_tree_score_growth (D : CutTrial) : Prop :=
  ∀ {η : ℝ}, 0 < η →
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
      (∀ z, ‖D.a N t z‖ ≤ C*(N:ℝ)^η) ∧
      (∀ z w, ‖D.a N t z - D.a N t w‖ ≤ C*(N:ℝ)^η * ‖z-w‖)

theorem cut_path_tree_mixture_lip (D : CutTrial) (hgrowth : cut_path_tree_score_growth D) :
    cut_path_lip_at D := by
  intro η hη
  obtain ⟨C,hC,H⟩ := hgrowth hη
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with N H
  intro t ht z z'
  refine ((H t ht).2 z z').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [phaseDist,Prod.norm_def]
  refine max_le ?_ ?_
  · rw [← sq_le_sq₀ (norm_nonneg _) (phaseNorm_nonneg _),phaseNorm_sq,phaseNormSq_def]
    linarith only [sq_nonneg ‖(z-z').2‖]
  · rw [← sq_le_sq₀ (norm_nonneg _) (phaseNorm_nonneg _),phaseNorm_sq,phaseNormSq_def]
    linarith only [sq_nonneg ‖(z-z').1‖]

theorem cut_path_tree_mixture_amplitude (D : CutTrial) (hgrowth : cut_path_tree_score_growth D) :
    cut_path_amplitude_at D := by
  obtain ⟨L,hL,H⟩ := hgrowth (by norm_num : 0 < (1:ℝ))
  obtain ⟨C,hC,H'⟩ := cut_mix_raw_amplitude_of_bound D hL
    (H.mono fun _ h t ht => (h t ht).1)
  exact ⟨C,1+(D.row.a:ℝ)*D.α,hC,H'⟩

theorem cut_path_tree_mixture_local (D : CutTrial) (hgrowth : cut_path_tree_score_growth D) :
    cut_path_local_at D := by
  intro η hη
  obtain ⟨L,hL,H⟩ := hgrowth hη
  exact cut_mix_marked_local_of_bound D hη hL (H.mono fun _ h t ht => (h t ht).1)

theorem cut_path_tree_mixture_incident (hgood : ∀ D, cut_mix_good_at D)
    (hgrowth : cut_forest_mixture cut_path_tree_score_growth) :
    cut_forest_mixture cut_tree_incident_row_at := by
  intro D hm ha
  have H : cut_path_tree_score_growth D := hgrowth D hm ha
  exact cut_path_tree_incident D (cut_mix_forest_envelope D hm)
    (cut_path_tree_mixture_local D H) (cut_path_tree_mixture_lip D H)
    (cut_path_tree_mixture_amplitude D H)
    (cut_mix_marked_tail_probability D hm (hgood D))

theorem cut_path_tree_mixture_disjoint (hgood : ∀ D, cut_mix_good_at D)
    (hgrowth : cut_forest_mixture cut_path_tree_score_growth) :
    cut_forest_mixture cut_charge_disjoint_at := by
  intro D hm ha
  have H : cut_path_tree_score_growth D := hgrowth D hm ha
  exact cut_path_charge_disjoint D (cut_mix_forest_envelope D hm)
    (cut_path_tree_mixture_local D H)
    (cut_path_tree_mixture_amplitude D H)
    (cut_mix_marked_tail_probability D hm (hgood D))

end RieszChaos.ProofsB
