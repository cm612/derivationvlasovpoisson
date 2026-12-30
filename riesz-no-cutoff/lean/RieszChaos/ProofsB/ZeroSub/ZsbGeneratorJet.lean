module

public import RieszChaos.ProofsB.ZeroSub.ZsbJetLocal
public import RieszChaos.ProofsB.ZeroSub.ZsbRegBound

/-! # Weighted generator jets in the common frame -/
@[expose] public section

open MeasureTheory Set RieszChaos.Proofs

namespace RieszChaos.ProofsB

attribute [local instance] zsb_pair_smul

variable {α T R : ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ}
  {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}

theorem zsb_gen_single (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hg : ZlgEnvelope f g) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hχ : SmoothCutoff χ) (hR : 0 < R) {l : ℝ} (hl : 0 < l) (hu : l < 1/8) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 1 ≤ n → ∀ t ∈ profileTimeInterval T,
      ∀ p : Phase × Phase,
      let K := regularisedPulledBackKernel α χ R (zsbF hα hf g n) Φ t
      |K p.1 p.2| + ‖fderiv ℝ (Function.uncurry K) p‖ ≤
        A * (zsbF hα hf g n 0 p.1)^(-(2*l)) := by
  let F := zsbF hα hf g
  have H : ZsbFamily α T f F (rieszField α f) := zsb_family hα hf hg
  obtain ⟨B,hB,hb⟩ := H.score (2*l) (by positivity) (by linarith)
  obtain ⟨L,hL,hs⟩ := zsb_score_jet H hl (by linarith)
  obtain ⟨D,hD,hd⟩ := rk_regKernel_fderiv_bound hα.one_lt hχ hR
  obtain ⟨M,hM,hm⟩ := zsb_rk_rkFlowPair_norm_le (zsb_slice hα hf hg (N := 1) le_rfl)
    (zsb_row_frame hα hf hg hΦ 1)
  let C := 2 * R ^ (-α)
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨B*C + (L*C+B*(2*D+D))*M, by positivity, fun n hn t ht p => ?_⟩
  let u := F n 0 p.1 ^ (-(2*l))
  let q := (Φ t 0 p.1, Φ t 0 p.2)
  have he : F n t q.1 = F n 0 p.1 := zsb_row_eq hα hf hΦ g _ ht _
  have hB' := (hb n hn t ht).1 q.1
  have hL' := hs n hn t ht q.1
  rw [he] at hB' hL'
  have hbase := zsb_slice hα hf hg hn
  have hv : |regularisedPulledBackKernel α χ R (F n) Φ t p.1 p.2| ≤ B*u*C :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hB' (zsb_reg_force hα hχ hR (H.prob n t ht) (H.meas n t ht) q.1 q.2)
        (norm_nonneg _) ((norm_nonneg _).trans hB'))
  have hj := zsb_phys_jet_le hα hbase hχ hR hD hd ht q hL' hB'
  have hd' := zsb_rk_family_hasFDerivAt hα hbase hχ hR (zsb_row_frame hα hf hg hΦ n) ht p
  dsimp only [Function.uncurry]
  erw [hd'.fderiv]
  refine (add_le_add hv ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hj (hm t ht p) (norm_nonneg _) ((norm_nonneg _).trans hj)))).trans ?_
  unfold C u F
  exact le_of_eq (by ring)

theorem zsb_gen_jets (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hg : ZlgEnvelope f g) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hχ : SmoothCutoff χ) (hR : 0 < R) {l : ℝ} (hl : 0 < l) (hu : l < 1/8) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 1 ≤ n → ∀ t ∈ profileTimeInterval T,
      ∀ p : Phase × Phase,
      let K := regularisedPulledBackKernel α χ R (zsbF hα hf g n) Φ t
      |K p.1 p.2| + ‖fderiv ℝ (Function.uncurry K) p‖ ≤
        A * (zsbF hα hf g n 0 p.1)^(-(2*l)) * (zsbF hα hf g n 0 p.2)^(-(2*l)) := by
  obtain ⟨A,hA,ha⟩ := zsb_gen_single hα hf hg hΦ hχ hR hl hu
  have H := zsb_family hα hf hg
  obtain ⟨M,hM,hm⟩ := H.decay 0
  refine ⟨A * M^(2*l), by positivity, fun n hn t ht p => ?_⟩
  have h0 := FlatM4.pr_zero_mem_interval hf
  have hp : ∀ z, 0 < zsbF hα hf g n 0 z := (H.trans n hn).positive 0 h0
  have hle : zsbF hα hf g n 0 p.2 ≤ M := by
    simpa only [zsbF, pow_zero, one_mul] using hm n hn 0 h0 p.2
  have hright : 1 ≤ M^(2*l) * zsbF hα hf g n 0 p.2 ^ (-(2*l)) := by
    rw [Real.rpow_neg (hp _).le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos (hp _) _)]
    exact Real.rpow_le_rpow (hp _).le hle (by positivity)
  refine (ha n hn t ht p).trans ?_
  rw [mul_right_comm A, mul_assoc]
  exact le_mul_of_one_le_right
    (mul_nonneg hA (Real.rpow_nonneg (hp _).le _)) hright

#print axioms zsb_gen_single
#print axioms zsb_gen_jets

end RieszChaos.ProofsB
