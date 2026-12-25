module

public import ChaosF.Section9.Proofs.OmiRegularTotal
public import ChaosF.Section9.Proofs.OmiRegularAllowance

/-! # Total exterior input to the regular-pair estimate -/

@[expose] public section
namespace ChaosF.Proofs
open Set

theorem omi_regular_work_budget (T pad Cf cf : ℝ) (hT : 0 < T) (r : RunConst) (hr : r.Pos) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ Z : ℝ → Config N, E.Solution Z → ∀ te ∈ Icc 0 T,
      ∀ R : Run N, R.Valid E Z te pad Cf cf r →
      ∑ j ∈ Finset.range (nSteps (innerLen T N) te), (let I := R.inner E Z te j
        omi_regular_work E Z te R (j / (nOuter T N * nInner T N)) I.a I.b) ≤
      (4*T+2) * (N:ℝ)^(-c) * likelihoodScale N := by
  obtain ⟨N₁,h₁⟩ := partition_lengths_proof T hT
  obtain ⟨N₂,h₂⟩ := omi_regular_work_sum T hT
  obtain ⟨c,hc,N₃,h₃⟩ := omi_regular_work_block T pad Cf cf r hr
  refine ⟨c,hc,N₁+N₂+N₃,?_⟩
  intro E hE hET N hn hN Z hZ te ht R hR
  rw [h₂ N (by omega) hN E hET hE.cut Z hZ te ht.1 R]
  obtain ⟨_,_,_,hB,_⟩ := h₁ N (by omega)
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have hh : 0 < scBigH N := powScale_pos _ (by omega)
  have hh₁ : scBigH N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by norm_num [eta])
  have hw := omi_regular_ceil_bound ht.2 ht.1 hh hh₁ hB.1
  let M := 2 * (N:ℝ)^(-c) * (likelihoodScale N * scBigH N)
  have hm : 0 ≤ M := by unfold M likelihoodScale; positivity
  calc
    _ ≤ ∑ _l ∈ Finset.range (nSteps (blockLen T N) te), M :=
      Finset.sum_le_sum fun l hl => h₃ E hE hET N (by omega) hN Z hZ te ht R hR l (Finset.mem_range.mp hl)
    _ = (nSteps (blockLen T N) te : ℝ) * M := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _ ≤ (2*T+1)/scBigH N * M := mul_le_mul_of_nonneg_right hw hm
    _ = _ := by unfold M; field_simp; ring

end ChaosF.Proofs
