module

public import ChaosF.Section6.Proofs.PairCap

@[expose] public section
namespace ChaosF.S6

open Set Filter
open scoped Topology NNReal

theorem restore_profile_lipschitz {χ : ℝ → ℝ} (hχ : RepulsiveChaos.RadialCutoff χ) :
    ∃ C : ℝ≥0, LipschitzWith C χ := by
  have hD : Continuous (deriv χ) := hχ.smooth.continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn hD.continuousOn
  let L : ℝ≥0 := ⟨max 0 C,le_max_left _ _⟩
  refine ⟨L,lipschitzWith_of_nnNorm_deriv_le (hχ.smooth.differentiable (by simp)) ?_⟩
  intro x
  have hL : (L:ℝ) = max 0 C := rfl
  change ‖deriv χ x‖ ≤ (L:ℝ)
  by_cases hx : x ∈ Icc (1:ℝ) 2
  · rw [hL]
    exact (hC x hx).trans (le_max_right _ _)
  · by_cases h₁ : x < 1
    · have he : χ =ᶠ[𝓝 x] (fun _ : ℝ => 1) :=
        (eventually_lt_nhds h₁).mono fun y hy => hχ.inner y hy.le
      simp only [he.deriv_eq,deriv_const,norm_zero,NNReal.coe_nonneg]
    · have h₂ : 2 < x := lt_of_not_ge fun h => hx ⟨le_of_not_gt h₁,h⟩
      have he : χ =ᶠ[𝓝 x] (fun _ : ℝ => 0) :=
        (eventually_gt_nhds h₂).mono fun y hy => hχ.outer y hy.le
      simp only [he.deriv_eq,deriv_const,norm_zero,NNReal.coe_nonneg]

/-- Products of factors in the unit interval are stable in the sum
of the factorwise changes. -/
theorem restore_prod_diff {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ S, f i ∈ Icc (0:ℝ) 1)
    (hg : ∀ i ∈ S, g i ∈ Icc (0:ℝ) 1) :
    |(∏ i ∈ S, f i)-(∏ i ∈ S, g i)| ≤ ∑ i ∈ S, |f i-g i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hfi := hf i (Finset.mem_insert_self i S)
    have hgiG : ∀ j ∈ S, g j ∈ Icc (0:ℝ) 1 := fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hG₀ : 0 ≤ ∏ j ∈ S,g j := Finset.prod_nonneg fun j hj => (hgiG j hj).1
    have hG₁ : (∏ j ∈ S,g j) ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj => (hgiG j hj).1) (fun j hj => (hgiG j hj).2)
    obtain hIH := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) hgiG
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    let F := ∏ j ∈ S,f j
    let G := ∏ j ∈ S,g j
    change |f i*F-g i*G| ≤ |f i-g i| + _
    rw [show f i*F-g i*G=f i*(F-G)+(f i-g i)*G by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hfi.1,abs_mul,abs_of_nonneg hG₀]
    exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hfi.2).trans hIH)
      (mul_le_of_le_one_right (abs_nonneg _) hG₁)).trans_eq (add_comm _ _)

end ChaosF.S6
