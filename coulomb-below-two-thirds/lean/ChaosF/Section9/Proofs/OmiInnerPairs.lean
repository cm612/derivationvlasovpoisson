module

public import ChaosF.Section9.Proofs.OmiInnerIntegral
public import ChaosF.Section9.Proofs.OmiInnerPartition
public import ChaosF.Section9.Proofs.OmiInnerGain
public import ChaosF.Section9.Proofs.LngAReadyLen
public import ChaosF.Gen.EnvVel

/-! # The omitted contribution with both endpoints in the fixed set -/

@[expose] public section

namespace ChaosF.Proofs

open S9 Set

theorem omi_inner_pairs (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos)
    (hmacro : ∃ c : ℝ, 0 < c ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
        ∀ g : ℕ, |∑ l ∈ (Finset.range (nSteps (blockLen T N) te)).filter (fun l => l / ⌈powScale (-160558) N / blockLen T N⌉₊ = g), (∫ u in (startOf (blockLen E.T N) l)..(endOf (blockLen E.T N) te l), charge N * pairSum (R.U E Z te l) (pairS E.s (E.K N) u) (Z u))| ≤
          (N : ℝ) ^ (-c) * (likelihoodScale N * powScale (-160558) N)) :
    ∃ c : ℝ, 0 < c ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
        |∑ l ∈ Finset.range (nSteps (blockLen T N) te), ∫ u in (startOf (blockLen T N) l)..(endOf (blockLen T N) te l),
          charge N * ∑ i ∈ R.U E Z te l, ∑ i' ∈ (R.U E Z te l).filter (fun i' => i < i' ∧ ‖(Z u i).1 - (Z u i').1‖ < dm N), pairS E.s (E.K N) u (Z u i) (Z u i')| ≤ (N : ℝ) ^ (-c) * likelihoodScale N := by
  by_cases hpos : 0 < T ∧ 0 < Cf
  · obtain ⟨c,hc,mt,N₀,hM⟩ := hmacro
    obtain ⟨c',hc',N₁,hG⟩ := omi_inner_gain T r.CR Cf c hpos.1 hr.1 hpos.2 hc
    refine ⟨c',hc',mt,max N₀ N₁,?_⟩
    intro E hE hζE hT N hN hN₂
    obtain ⟨S,G,hS,hG₀,hall⟩ := hM E hE hζE hT N ((le_max_left _ _).trans hN) hN₂
    have hgain := hG N ((le_max_right _ _).trans hN) hN₂
    subst T
    refine ⟨S,G,hS,hG₀,?_⟩
    intro te hte Z hz hgood R hR
    have hgroup := hall te hte Z hz hgood R hR
    have hte' : 0 ≤ te ∧ te ≤ E.T := by
      obtain ⟨j,rfl⟩ := hte
      exact ⟨le_min hpos.1.le (by positivity),min_le_left _ _⟩
    have hb := (lngA_ready_len hpos.1 hN₂).1
    have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hL : 0 < powScale (-160558) N := powScale_pos _ (by omega)
    have hL₁ : powScale (-160558) N ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])
    have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hq : 0 ≤ charge N := by unfold charge; positivity
    have hf := hpos.2
    let b := blockLen E.T N
    let w := fun l => ∫ u in (startOf b l)..(endOf b te l), charge N *
      pairSum (R.U E Z te l) (pairS E.s (E.K N) u) (Z u)
    let f := fun l => ∫ u in (startOf b l)..(endOf b te l), omi_inner_near E (R.U E Z te l) u (Z u)
    let C := charge N * ((r.CR * likelihoodScale N) ^ 2 * (2 * Cf * (dm N ^ 2)⁻¹))
    have hC : 0 ≤ C := by unfold C; positivity
    refine le_trans (omi_inner_partition hb hte'.1 hte'.2 hC f w ?_) ?_
    · intro l hl ha hab hb'
      have hcard : ((R.U E Z te l).card : ℝ) ≤ r.CR * likelihoodScale N :=
        (hR l hl).2.2.1.trans (hR l hl).1.k_up
      refine (omi_inner_integral hN₂ E hE Z hz (R.U E Z te l) ha hab hb').trans ?_
      unfold C
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hab)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (by positivity)) hq
    · refine le_trans (add_le_add_left ?_ _) hgain
      refine omi_inner_grouped hb hte'.1 hte'.2 hL hL₁ (by positivity) w fun g => ?_
      rw [mul_assoc]
      exact hgroup g
  · refine ⟨1,one_pos,0,0,?_⟩
    intro E hE _ he
    exact (hpos ⟨he ▸ hE.data.T_pos,hE.data.C_pos⟩).elim

end ChaosF.Proofs
