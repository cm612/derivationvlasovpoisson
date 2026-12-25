module
public import ChaosF.Section6.Proofs.FrozenMeanActualMap
public import ChaosF.Section6.Proofs.GuardScales

@[expose] public section
namespace ChaosF.S7
open Set Filter S6 ChaosF.Proofs

/-- The row bound available from the actual multiplier has exponent two.
It suffices for the same normalized near-identity geometry. -/
theorem signed_incr_row_map_scales (pad Cf C D : ℝ) (m : ℕ) (Bs : ℕ → ℝ) (H : ℝ)
    (hpad : 0<pad) (hCf : 0 ≤ Cf) (hD : 0 ≤ D) (hH : 0 ≤ H) :
    ∃ N₀ : ℕ, ∀ N≥N₀, 2 ≤ N →
      scTau N ≤ min 1 (pad/2) ∧
      frozenErrorConst Bs H*scRf N ≤ 1/16 ∧ D*scRf N ≤ 1/2 ∧ scBf N ≤ 1 ∧
      ∀ B : ℝ, B ≤ C*logScale N^m/gz 2 N →
        B ≤ 1 ∧ 2*scTau N+(frozenJetConst Bs 1*B+2*Cf*scTau N^2) ≤ 1/16 := by
  let J := frozenJetConst Bs 1
  let K := frozenErrorConst Bs H
  have hJ : 0 ≤ J := by unfold J frozenJetConst; positivity
  have hK : 0 ≤ K := by unfold K frozenErrorConst; positivity
  let d := 1/(64*(1+Cf+J))
  have hd : 0<d := by unfold d; positivity
  have hd1 : d ≤ 1 := by unfold d; rw [div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨N₁,h₁⟩ := cap_small_power (100194*eta) (min d (pad/2)) (by norm_num [eta]) (lt_min hd (by positivity))
  obtain ⟨N₂,h₂⟩ := cap_small_power (501919*eta) (1/(16*(1+K+D))) (by norm_num [eta]) (by positivity)
  obtain ⟨N₃,h₃⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small C (2*(eta/50)) d m (by norm_num [eta]) hd)
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro N hN hN2
  have hR : scRf N = (N:ℝ)^(-(501919*eta)) := by unfold scRf powScale; push_cast; ring_nf
  have hτ : scTau N = (N:ℝ)^(-(100194*eta)) := by unfold scTau powScale; push_cast; ring_nf
  have hLg : C*logScale N^m/gz 2 N = C*logScale N^m*(N:ℝ)^(-(2*(eta/50))) := by
    have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
    unfold gz
    rw [div_eq_mul_inv,←Real.rpow_neg hn.le]
  have hτB : scTau N ≤ min d (pad/2) := by rw [hτ]; exact h₁ N (by omega)
  have hτd := hτB.trans (min_le_left _ _)
  have hτ1 := hτd.trans hd1
  have hτ0 : 0 ≤ scTau N := by rw [hτ]; apply Real.rpow_nonneg; positivity
  have hR' := h₂ N (by omega)
  rw [←hR] at hR'
  have hRK : scRf N*(16*(1+K+D)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hR'
  have hR0 : 0 ≤ scRf N := by rw [hR]; apply Real.rpow_nonneg; positivity
  have hb : scBf N ≤ 1 := by
    unfold scBf powScale
    rw [←Real.rpow_zero (N:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  refine ⟨le_min hτ1 (hτB.trans (min_le_right _ _)),?_,?_,hb,?_⟩
  · change K*scRf N ≤ _
    nlinarith [mul_nonneg hR0 hD]
  · nlinarith [mul_nonneg hR0 hK]
  intro B hB
  have hB' := hB.trans (hLg ▸ h₃ N (by omega))
  refine ⟨hB'.trans hd1,?_⟩
  change _ + (J*B+_) ≤ _
  have hts : scTau N^2 ≤ d := ((by rw [pow_two]; exact mul_le_of_le_one_right hτ0 hτ1) : scTau N^2 ≤ scTau N).trans hτd
  have hle : 2*scTau N+(J*B+2*Cf*scTau N^2) ≤ (2+J+2*Cf)*d := by
    nlinarith [mul_le_mul_of_nonneg_left hB' hJ,mul_le_mul_of_nonneg_left hts hCf]
  refine hle.trans ?_
  dsimp [d]
  rw [mul_one_div,div_le_iff₀ (by positivity)]
  linarith

/-- The order-`R` offset-density and affine-probe errors fit inside
the fine-scale Taylor gain, even before its positive power of `gz`. -/
theorem signed_incr_radius_square_absorbs {N : ℕ} (hN : 1≤N) :
    scRf N ≤ (scRho N/scRf N)^2 := by
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn : 0 < (N:ℝ) := by linarith
  unfold scRho scRf powScale
  rw [←Real.rpow_sub hn, ←Real.rpow_mul_natCast hn.le]
  apply Real.rpow_le_rpow_of_exponent_le hN'
  norm_num [eta]

end ChaosF.S7
