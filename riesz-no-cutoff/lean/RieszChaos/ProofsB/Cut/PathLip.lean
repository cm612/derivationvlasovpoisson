module

public import RieszChaos.ProofsB.Cut.PathBudget

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter

def cut_path_lip_at (D : CutTrial) : Prop :=
  ∀ {η : ℝ}, 0 < η → ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
    ∀ z z', ‖D.a N t z - D.a N t z'‖ ≤ C*(N:ℝ)^η * phaseDist z z'

theorem cut_path_rep_local (D : CutTrial) (hlip : cut_path_lip_at D)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∃ a : ℝ → Phase → Pos,
    (∀ t z z', ‖a t z - a t z'‖ ≤ C*(N:ℝ)^η * phaseDist z z') ∧
    ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ (i j k : Fin N) (Z : Config N), i ≠ j → (k = i ∨ k = j) →
    Z ∈ cut_tri_good_marks D s N δ → ∀ u ∈ Icc 0 (signH D.row N),
    let z := predictedPath D.α D.χ D.row D.flow.Φ n s N i j k u Z
    D.a N (flowClamp D.T (s+u)) z = a (s+u) z := by
  obtain ⟨C,hC,H⟩ := hlip hη
  refine ⟨η,hη,C,hC,?_⟩
  filter_upwards [H] with N H
  exact ⟨fun t => D.a N (flowClamp D.T t),fun t => H _ (flowClamp_mem D.hT t),by intros; rfl⟩

end RieszChaos.ProofsB
