module

public import RieszChaos.ProofsB.Cut.MixSymbolSup
public import RieszChaos.ProofsB.Cut.MixJetCanonical
public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetPrimitiveSup
public import RieszChaos.ProofsB.Cut.MixJetCanonical
public import RieszChaos.ProofsB.Cut.MixGrowth
public import RieszChaos.ProofsB.Cut.PathTrial
public import RieszChaos.ProofsB.IndCMom

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter RieszChaos CoulombCutoff
open scoped ENNReal

set_option maxHeartbeats 450000 in
theorem cut_mix_canonical_primitive_sup (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D) (hα : D.α ≤ 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ d : ℝ, 0 ≤ d → d ≤ 2-D.α → d < 1/2 →
      ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ H → s ∈ Icc 0 D.T →
      supNorm (cut_mix_p D h r N s) ≤
        ENNReal.ofReal (C*(N:ℝ)^η * r^(-1+d)) := by
  obtain ⟨Λ,hΛ,HΛ⟩ := (cut_path_trial D).field_boundedLipschitz.lipschitz
  have hlip (t : ℝ) (ht : t ∈ profileTimeInterval D.T) (x x' : Pos) :
      ‖rieszField D.α D.g t x - rieszField D.α D.g t x'‖ ≤ Λ*‖x-x'‖ := by
    simpa only [position,shl_phaseDist_pos] using HΛ t ht (x,0) (x',0)
  obtain ⟨S,hS,HS⟩ := cut_mix_canonical_score_jet D hm ha 3 hη
  obtain ⟨K,hK,HK⟩ := cut_mix_q_pointwise D hm (η := η) ⟨S,hS,HS⟩
  let H := min (1/4 : ℝ) (1/(8*(Λ+1)))
  let C := (27 * 2^D.α+1)*K
  refine ⟨H,by dsimp [H]; positivity,(min_le_left _ _).trans (by norm_num),
    C,by dsimp [C]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
  intro d hd had hd' r h s hr hrh hh hs
  have h := cut_mix_primitive_sup_of_pointwise (β := fun r => cut_mix_q D r N) D.hα.one_lt hα hd
    had hd' D.frame hΛ (show 0 ≤ K*(N:ℝ)^η by positivity) hlip
    (fun r hr t ht z z' => HK N hN r hr t ht z z') r h s hr hrh hh hs
  unfold supNorm
  refine iSup₂_le fun x y => ?_
  rw [Real.eNorm_eq_ofReal_abs]
  apply ENNReal.ofReal_le_ofReal
  exact (h x y).trans_eq (by dsimp [C]; ring)

end RieszChaos.ProofsB
