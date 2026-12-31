module

public import RieszChaos.ProofsB.Cut.MixJetCanonical
public import RieszChaos.ProofsB.Cut.MixJetSquareCore

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped ENNReal

set_option maxHeartbeats 720000 in
theorem cut_sub_mix_hint_rows (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    {η : ℝ} (hη : 0 < η) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ ∃ C ≥ 0,
      ∀ N ≥ 2, ∀ d : ℝ, 0 ≤ d → d ≤ 2-D.α →
      ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ H → s ∈ Icc 0 D.T → ∀ x : Phase,
      (∫⁻ y, ENNReal.ofReal ((shlHint D.T h D.α D.χ r (D.F N) D.flow.Φ s x y)^2)
        ∂vlasovMeasure (D.F N) s) ≤ ENNReal.ofReal ((C*(N:ℝ)^η)^2*h*r^(2*d)) := by
  have hpush := cut_mix_canonical_measure_preserving D hm
  obtain ⟨Cv,hCv,H,hH,hH₁,hvisit⟩ := cut_mix_two_radius D hm hpush
  obtain ⟨C₁,hC₁,hrad⟩ := cut_mix_one_radius D hm hpush
  obtain ⟨B,hB,HB⟩ := cut_mix_flow_shell_jets D hm ha
    (cut_mix_canonical_field_jet D hm (m := 4) (by omega))
    (cut_mix_canonical_score_jet D hm ha 3 hη)
  let C := 10 * (B * (2:ℝ)^D.α + B) * (1+(C₁+Cv))
  refine ⟨H,hH,hH₁,C,by dsimp [C]; positivity,?_⟩
  intro N hN d hd had r h s hr hrh hh hs x
  have hN' : 1 ≤ N := by omega
  have hh₁ := hh.trans hH₁
  have hh₀ : 0 ≤ h := hr.le.trans hrh
  let K := B*(N:ℝ)^η
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let F := mthree_advected D.T D.α D.χ r (D.F N) D.flow.Φ s
  have hF (u : ℝ) (hu : u ∈ Ioc (0:ℝ) h) (z w : Phase) :
      |F u z w| ≤ K * (2:ℝ)^D.α * r^(-D.α) *
        (shgVis D.T D.flow.Φ s r z u).indicator (fun _ => (1:ℝ)) w +
        K * r^(3-D.α) := by
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2.trans hh₁⟩
    have ht : s+u ∈ profileTimeInterval D.T := ⟨add_nonneg hs.1 hu'.1,add_le_add hs.2 hu'.2⟩
    have hp := (HB N hN r hr s hs u hu' z.1 w.1).2 0 (by omega) (z.2,w.2)
    have he : |F u z w| ≤ K * (r^(-D.α) *
        (shgVis D.T D.flow.Φ s r z u).indicator (fun _ => (1:ℝ)) w + r^(3-D.α)) := by
      simpa only [F,mthree_advected,micClamp_of_mem ht,norm_iteratedFDeriv_zero,pow_zero,
        mul_one,Prod.mk.eta,Real.norm_eq_abs,Set.indicator_apply,shgVis,Set.mem_ofPred_eq,position,K] using hp
    refine he.trans ?_
    let I := (shgVis D.T D.flow.Φ s r z u).indicator (fun _ => (1:ℝ)) w
    have hI : 0 ≤ I := indicator_nonneg (fun _ _ => zero_le_one) _
    have h₂ : 1 ≤ (2:ℝ)^D.α := Real.one_le_rpow (by norm_num) ((zero_lt_one.trans D.hα.one_lt).le)
    change K * (r^(-D.α)*I + r^(3-D.α)) ≤ _
    rw [mul_add]
    have hn : 0 ≤ K * r^(-D.α) * I := by positivity
    have hmain : K * (r^(-D.α)*I) ≤ K*(2:ℝ)^D.α*r^(-D.α)*I := by
      convert mul_le_mul_of_nonneg_left h₂ hn using 1 <;> ring
    exact add_le_add hmain le_rfl
  have hcore := cut_mix_square_core D hN' hpush hK hC₁ hCv (hrad N hN') (hvisit N hN')
    hH₁ hd had hs hr (hrh.trans hh₁) hh₀ hh₁ hh F hF x
  have hscale : 10*(K*(2:ℝ)^D.α+K)*(1+(C₁+Cv)) = C*(N:ℝ)^η := by
    dsimp [C,K]
    ring
  rw [hscale] at hcore
  exact hcore

end RieszChaos.ProofsB
