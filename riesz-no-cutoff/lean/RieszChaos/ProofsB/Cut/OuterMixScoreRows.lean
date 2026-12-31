module

public import RieszChaos.ProofsB.Cut.OuterMixScorePoint
public import RieszChaos.ProofsB.Cut.MixJetSquareCore
public import RieszChaos.ProofsB.Cut.SubMixtureLaw

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 730000 in
theorem cut_outer_mix_soft_square_rows (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : D.α ≤ 2) {η : ℝ} (hη : 0 < η) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ ∃ C ≥ 0,
      ∀ N ≥ 1, ∀ d : ℝ, 0 ≤ d → d ≤ 2-D.α →
      ∀ a r h s : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ h → h ≤ H → s ∈ Icc 0 D.T →
      ∀ W : ℝ → ℝ, (∀ u ∈ Ioc (0:ℝ) h, |W u| ≤ 1) → ∀ z : Phase,
      (∫⁻ w, ENNReal.ofReal ((∫ u in (0:ℝ)..h,
        W u * bKernel (cut_outer_soft_pair D N a r) (micClamp D.T (s+u))
          (D.flow.Φ (micClamp D.T (s+u)) s z) (D.flow.Φ (micClamp D.T (s+u)) s w))^2) ∂vlasovMeasure (D.F N) s)
        ≤ ENNReal.ofReal ((C*r^(-η))^2*h*r^(2*d)) := by
  have hpush (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ profileTimeInterval D.T)
      (t : ℝ) (ht : t ∈ profileTimeInterval D.T) :=
    cut_sub_mix_law_transport D hm hN hs ht
  obtain ⟨Cv,hCv,H,hH,hH₁,hvisit⟩ := cut_mix_two_radius D hm hpush
  obtain ⟨C₁,hC₁,hrad⟩ := cut_mix_one_radius D hm hpush
  obtain ⟨B,hB,HB⟩ := cut_outer_mix_soft_point D hm ha hη
  let C := 10 * (B * (2:ℝ)^D.α + B) * (1+(C₁+Cv))
  refine ⟨H,hH,hH₁,C,by dsimp [C]; positivity,?_⟩
  intro N hN d hd had a r h s hA hAR hra hrh hh hs W hW z
  have hr := hA.trans_le hAR
  have hh₁ := hh.trans hH₁
  have hh₀ : 0 ≤ h := hr.le.trans hrh
  have hr₁ := hrh.trans hh₁
  let K := B*r^(-η)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let q := bKernel (cut_outer_soft_pair D N a r)
  let F (u : ℝ) (x y : Phase) := W u *
    q (micClamp D.T (s+u)) (D.flow.Φ (micClamp D.T (s+u)) s x) (D.flow.Φ (micClamp D.T (s+u)) s y)
  have hF (u : ℝ) (hu : u ∈ Ioc (0:ℝ) h) (x y : Phase) :
      |F u x y| ≤ K * (2:ℝ)^D.α * r^(-D.α) *
        (shgVis D.T D.flow.Φ s r x u).indicator (fun _ => (1:ℝ)) y +
        K * r^(3-D.α) := by
    let t := micClamp D.T (s+u)
    let x' := D.flow.Φ t s x
    let y' := D.flow.Φ t s y
    have ht := micClamp_mem D.hT (s+u)
    have hp := (HB N hN a r hA hAR hra hr₁ t ht x' y').1
    let I := (shgVis D.T D.flow.Φ s r x u).indicator (fun _ => (1:ℝ)) y
    have hI : 0 ≤ I := indicator_nonneg (fun _ _ => zero_le_one) _
    have hp' : ‖q t x' y'‖ ≤ K*r^(-D.α)*I+K*r^(3-D.α) := by
      simpa only [I,Set.indicator_apply,shgVis,Set.mem_ofPred_eq,K,q,x',y',t] using hp
    have h₂ : 1 ≤ (2:ℝ)^D.α := Real.one_le_rpow (by norm_num) ((zero_lt_one.trans D.hα.one_lt).le)
    have hn : 0 ≤ K*r^(-D.α)*I := by positivity
    have hmain : K*r^(-D.α)*I ≤ K*(2:ℝ)^D.α*r^(-D.α)*I := by
      convert mul_le_mul_of_nonneg_left h₂ hn using 1 <;> ring
    have hw : |F u x y| ≤ ‖q t x' y'‖ := by
      change |W u*q t x' y'| ≤ _
      rw [abs_mul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (hW u hu)
    exact hw.trans (hp'.trans (add_le_add hmain le_rfl))
  have hcore := cut_mix_square_core D hN hpush hK hC₁ hCv (hrad N hN) (hvisit N hN)
    hH₁ hd had hs hr hr₁ hh₀ hh₁ hh F hF z
  have he : 10*(K*(2:ℝ)^D.α+K)*(1+(C₁+Cv)) = C*r^(-η) := by dsimp [K,C]; ring
  rw [he] at hcore
  exact hcore

end RieszChaos.ProofsB
