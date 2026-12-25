module

public import ChaosF.Section7.Proofs.SignedIncrScalarCutoff

@[expose] public section
namespace ChaosF.S7
open Set
open scoped ContDiff

/-- Derivatives of the selection product are controlled by sums of
row derivatives. There is no factor equal to the number of labels. -/
theorem signed_incr_multiplier_jets (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [DecidableEq I],
      ∀ (S : Finset I) (L : I → X → ℝ) (U : Set X) (hU : IsOpen U) (x : X) (hx : x∈U)
      (g : ℝ) (hg : 0 ≤ g) (B D : I → ℝ),
      (∀ k∈S, ContDiffOn ℝ 2 (L k) U) →
      (∀ k∈S, ‖iteratedFDeriv ℝ 1 (L k) x‖ ≤ B k) →
      (∀ k∈S, ‖iteratedFDeriv ℝ 2 (L k) x‖ ≤ D k) →
      let f := fun y => ∏ k∈S,χ (g*L k y)
      ContDiffOn ℝ 2 f U ∧ 0 ≤ f x ∧ f x≤1 ∧
      ‖iteratedFDeriv ℝ 1 f x‖ ≤ K*g*(∑ k∈S,B k) ∧
      ‖iteratedFDeriv ℝ 2 f x‖ ≤ (K*g*(∑ k∈S,B k))^2+
        K*(g^2*(∑ k∈S,(B k)^2)+g*(∑ k∈S,D k)) := by
  obtain ⟨K,hK,hχK⟩ := signed_incr_scalar_cutoff χ hχ
  refine ⟨K,hK,?_⟩
  intro X I _ _ _ S L U hU x hx g hg B D hL hB hD
  let A := fun k y => g*L k y
  let F := fun k y => χ (A k y)
  let f := fun y => ∏ k∈S,F k y
  have hA (k : I) (hk : k∈S) : ContDiffOn ℝ 2 (A k) U := contDiffOn_const.mul (hL k hk)
  have hAd (k : I) (hk : k∈S) (j : ℕ) (hj : j ≤ 2) :
      ‖iteratedFDeriv ℝ j (A k) x‖ =
        g*‖iteratedFDeriv ℝ j (L k) x‖ := by
    have hLc : ContDiffAt ℝ j (L k) x := ((hL k hk).of_le (by exact_mod_cast hj)).contDiffAt (hU.mem_nhds hx)
    change ‖iteratedFDeriv ℝ j (fun y => g • L k y) x‖ = _
    rw [iteratedFDeriv_const_smul_apply' hLc,norm_smul,Real.norm_of_nonneg hg]
  have hFk (k : I) (hk : k∈S) : ContDiffOn ℝ 2 (F k) U ∧
      ‖iteratedFDeriv ℝ 1 (F k) x‖ ≤ K*(g*B k) ∧
      ‖iteratedFDeriv ℝ 2 (F k) x‖ ≤ K*((g*B k)^2+g*D k) := by
    apply signed_incr_scalar_chain χ U hU (A k) (hχ.smooth.of_le (by norm_num)) (hA k hk) x hx
      K (g*B k) (g*D k) hK (mul_nonneg hg ((norm_nonneg _).trans (hB k hk)))
      (mul_nonneg hg ((norm_nonneg _).trans (hD k hk)))
      (hχK _).1.1 (hχK _).1.2
    · rw [←norm_iteratedFDeriv_one,hAd k hk 1 (by norm_num)]
      exact mul_le_mul_of_nonneg_left (hB k hk) hg
    · rw [hAd k hk 2 (by norm_num)]
      exact mul_le_mul_of_nonneg_left (hD k hk) hg
  obtain ⟨habs,h₁,h₂⟩ := signed_incr_prod_open_jets S F U hU x hx
    (fun k => K*(g*B k)) (fun k => K*((g*B k)^2+g*D k)) (fun k hk => (hFk k hk).1)
    (fun k _ => by rw [abs_of_nonneg (hχ.range _).1]; exact (hχ.range _).2)
    (fun k hk => (hFk k hk).2.1) (fun k hk => (hFk k hk).2.2)
  have h₀ : 0 ≤ f x := Finset.prod_nonneg (fun _ _ => (hχ.range _).1)
  have hs₁ : (∑ k∈S,K*(g*B k))=K*g*(∑ k∈S,B k) := by
    simp only [mul_assoc,Finset.mul_sum]
  have hs₂ : (∑ k∈S,K*((g*B k)^2+g*D k)) =
      K*(g^2*(∑ k∈S,(B k)^2)+g*(∑ k∈S,D k)) := by
    simp only [mul_pow,Finset.mul_sum,←Finset.sum_add_distrib]
  rw [hs₁] at h₁ h₂
  rw [hs₂] at h₂
  exact ⟨contDiffOn_prod (fun k hk => (hFk k hk).1),h₀,
    (le_abs_self (f x)).trans habs,h₁,h₂⟩

end ChaosF.S7
