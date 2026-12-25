module
public import ChaosF.Section7.Proofs.SignedIncrProdJets
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.S7
open Set
open scoped ContDiff

/-- A product of unit weights has first- and second-order jet bounds
in terms of sums over the factors, not the number of particles. -/
theorem signed_incr_prod_open_jets {X I : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [DecidableEq I]
    (S : Finset I) (f : I → X → ℝ) (U : Set X) (hU : IsOpen U)
    (x : X) (hx : x ∈ U) (B D : I → ℝ)
    (hf : ∀ k∈S, ContDiffOn ℝ 2 (f k) U)
    (h₀ : ∀ k∈S, |f k x|≤1)
    (h₁ : ∀ k∈S, ‖iteratedFDeriv ℝ 1 (f k) x‖≤B k)
    (h₂ : ∀ k∈S, ‖iteratedFDeriv ℝ 2 (f k) x‖≤D k) :
    let g := fun y => ∏ k∈S,f k y
    |g x|≤1 ∧ ‖iteratedFDeriv ℝ 1 g x‖≤∑ k∈S,B k ∧
      ‖iteratedFDeriv ℝ 2 g x‖≤(∑ k∈S,B k)^2+∑ k∈S,D k := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp [iteratedFDeriv_succ_const]
  | @insert k S hk IH =>
    let G := fun y => ∏ l∈S,f l y
    let M := ∑ l∈S,B l
    let J := ∑ l∈S,D l
    have hc : ContDiffOn ℝ 2 (f k) U := hf k (Finset.mem_insert_self ..)
    have hGc : ContDiffOn ℝ 2 G U := contDiffOn_prod (fun l hl => hf l (Finset.mem_insert_of_mem hl))
    obtain ⟨hG₀,hG₁,hG₂⟩ := IH
      (fun l hl => hf l (Finset.mem_insert_of_mem hl))
      (fun l hl => h₀ l (Finset.mem_insert_of_mem hl))
      (fun l hl => h₁ l (Finset.mem_insert_of_mem hl))
      (fun l hl => h₂ l (Finset.mem_insert_of_mem hl))
    have hk₀ := h₀ k (Finset.mem_insert_self ..)
    have hk₁ := h₁ k (Finset.mem_insert_self ..)
    have hk₂ := h₂ k (Finset.mem_insert_self ..)
    change |G x|≤1 at hG₀
    change ‖iteratedFDeriv ℝ 1 G x‖≤M at hG₁
    change ‖iteratedFDeriv ℝ 2 G x‖≤M^2+J at hG₂
    have hM : 0≤M := (norm_nonneg _).trans hG₁
    have hB : 0≤B k := (norm_nonneg _).trans hk₁
    rw [norm_iteratedFDeriv_one] at hG₁ hk₁
    simp only [Finset.prod_insert hk,Finset.sum_insert hk]
    change |f k x*G x|≤1 ∧
      ‖iteratedFDeriv ℝ 1 (fun y => f k y*G y) x‖≤B k+M ∧
      ‖iteratedFDeriv ℝ 2 (fun y => f k y*G y) x‖≤(B k+M)^2+(D k+J)
    refine ⟨by rw [abs_mul]; exact mul_le_one₀ hk₀ (abs_nonneg _) hG₀,?_,?_⟩
    · rw [norm_iteratedFDeriv_one]
      have hh := norm_iteratedFDerivWithin_mul_le hc hGc hU.uniqueDiffOn hx (by norm_num : (1:ℕ∞ω) ≤ 2)
      simp only [iteratedFDerivWithin_of_isOpen _ hU hx] at hh
      norm_num [Finset.sum_range_succ,Real.norm_eq_abs] at hh
      change ‖fderiv ℝ (fun y => f k y*G y) x‖ ≤
        |f k x| *‖iteratedFDeriv ℝ 1 G x‖+‖fderiv ℝ (f k) x‖*‖iteratedFDeriv ℝ 0 G x‖ at hh
      rw [norm_iteratedFDeriv_one,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hh
      refine hh.trans ?_
      exact (add_le_add (mul_le_mul hk₀ hG₁ (norm_nonneg _) zero_le_one)
        (mul_le_mul hk₁ hG₀ (abs_nonneg _) hB)).trans_eq (by simp [add_comm])
    · have hh := norm_iteratedFDerivWithin_mul_le hc hGc hU.uniqueDiffOn hx (by norm_num : (2:ℕ∞ω) ≤ 2)
      simp only [iteratedFDerivWithin_of_isOpen _ hU hx] at hh
      norm_num [Finset.sum_range_succ,Real.norm_eq_abs] at hh
      change ‖iteratedFDeriv ℝ 2 (fun y => f k y*G y) x‖ ≤
        |f k x| *‖iteratedFDeriv ℝ 2 G x‖+2*‖fderiv ℝ (f k) x‖*‖iteratedFDeriv ℝ 1 G x‖+
          ‖iteratedFDeriv ℝ 2 (f k) x‖*‖iteratedFDeriv ℝ 0 G x‖ at hh
      rw [norm_iteratedFDeriv_one,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hh
      refine hh.trans ?_
      have hterm₀ := mul_le_mul hk₀ hG₂ (norm_nonneg _) zero_le_one
      have hterm₁ := mul_le_mul hk₁ hG₁ (norm_nonneg _) hB
      have hterm₂ := mul_le_mul hk₂ hG₀ (abs_nonneg _) ((norm_nonneg _).trans hk₂)
      nlinarith [hterm₀,hterm₁,hterm₂,sq_nonneg (B k)]

end ChaosF.S7
