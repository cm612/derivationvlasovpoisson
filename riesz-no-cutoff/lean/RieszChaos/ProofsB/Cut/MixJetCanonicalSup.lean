module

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
    (ha : ∀ N, D.a N = velocityScore (D.F N)) (hα : D.α ≤ 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ d : ℝ, 0 ≤ d → d ≤ 2-D.α → d < 1/2 →
      ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ H → s ∈ Icc 0 D.T →
      supNorm (shlP D.T h D.α D.χ r (D.F N) D.flow.Φ s) ≤
        ENNReal.ofReal (C*(N:ℝ)^η * r^(-1+d)) := by
  obtain ⟨Λ,hΛ,HΛ⟩ := (cut_path_trial D).field_boundedLipschitz.lipschitz
  have hlip (t : ℝ) (ht : t ∈ profileTimeInterval D.T) (x x' : Pos) :
      ‖rieszField D.α D.g t x - rieszField D.α D.g t x'‖ ≤ Λ*‖x-x'‖ := by
    simpa only [position,shl_phaseDist_pos] using HΛ t ht (x,0) (x',0)
  obtain ⟨F,hF,HF⟩ := cut_mix_shell_field_jets D hm
  obtain ⟨L,hL,HL⟩ := cut_mix_score_phase_growth D hm ha hη
  let H := min (1/4 : ℝ) (1/(8*(Λ+1)))
  let C := (27 * 2^D.α+1)*(L+2*L*F)
  refine ⟨H,by dsimp [H]; positivity,(min_le_left _ _).trans (by norm_num),
    C,by dsimp [C]; positivity,?_⟩
  filter_upwards [HL,eventually_ge_atTop (1:ℕ)] with N hsco hN
  intro d hd had hd' r h s hr hrh hh hs
  let S := L*(N:ℝ)^η
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hb (t : ℝ) (ht : t ∈ profileTimeInterval D.T) (x : Phase) :
      ‖velocityScore (D.F N) t x‖ ≤ S := by
    simpa only [ha N] using (hsco t ht).1 x
  have hL' (t : ℝ) (ht : t ∈ profileTimeInterval D.T) (x y : Phase) :
      ‖velocityScore (D.F N) t x - velocityScore (D.F N) t y‖ ≤ S*phaseDist x y := by
    simpa only [ha N] using (hsco t ht).2 x y
  have hF' (r : ℝ) (hr : 0 < r) (t : ℝ) (ht : t ∈ profileTimeInterval D.T) (x : Pos) :
      ‖shellRieszField D.α D.χ r (D.F N) t x‖ ≤ F*r^(3-D.α) := by
    simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] using (HF N hN r hr t ht).2 0 (by omega) x
  have hpoint := cut_mix_shell_b_pointwise (zero_lt_one.trans D.hα.one_lt) D.hχ
    hS hS hF hb hL' hF'
  have h := cut_mix_primitive_sup_of_pointwise D.hα.one_lt hα hd had hd'
    D.frame hΛ (show 0 ≤ S+2*S*F by positivity) hlip hpoint r h s hr hrh hh hs
  unfold supNorm
  refine iSup₂_le fun x y => ?_
  rw [Real.eNorm_eq_ofReal_abs]
  apply ENNReal.ofReal_le_ofReal
  exact (h x y).trans_eq (by dsimp [C,S]; ring)

end RieszChaos.ProofsB
