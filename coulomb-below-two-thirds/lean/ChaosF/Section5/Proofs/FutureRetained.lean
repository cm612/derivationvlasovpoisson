module
public import ChaosF.Section5.Proofs.FutureComponentOmit
public import ChaosF.Section5.Proofs.FutureFinalScale

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

/-- Intersect the two input target lists, then delete all physical
components meeting either orientation's new omission set. -/
theorem future_retained {N : ℕ} (I : Step N) (Z : ℝ→Config N)
    (S₁ S₂ O₁ O₂ : Finset (Fin N)) (Λ₁ Λ₂ D₁ D₂ : ℝ) (m₁ m₂ : ℕ)
    (hP : 0≤I.P) (hS₁ : I.IsList Z Λ₁ m₁ S₁) (hS₂ : I.IsList Z Λ₂ m₂ S₂)
    (hO₁ : (O₁.card:ℝ)≤D₁*I.P) (hO₂ : (O₂.card:ℝ)≤D₂*I.P) :
    ∃ S', S'⊆S₁ ∧ S'⊆S₂ ∧ Disjoint S' O₁ ∧ Disjoint S' O₂ ∧
      I.IsList Z (Λ₁+Λ₂+(m₁:ℝ)*(D₁+D₂)) m₁ S' := by
  let S := S₁∩S₂
  let O := O₁∪O₂
  have hs₁ : S⊆S₁ := inter_subset_left
  have hs₂ : S⊆S₂ := inter_subset_right
  have hS : I.IsList Z (Λ₁+Λ₂) m₁ S := by
    refine ⟨?_,hS₁.avoid.mono_left hs₁,fun i hi=>hS₁.bounded i (hs₁ hi),fun i hi=>hS₁.speed i (hs₁ hi),?_⟩
    · intro i hi j hj
      exact mem_inter.mpr ⟨hS₁.closed i (hs₁ hi) hj,hS₂.closed i (hs₂ hi) hj⟩
    · have hc : Sᶜ=S₁ᶜ∪S₂ᶜ := by ext i; simp [S,not_and_or]
      rw [hc]
      have h := (show ((S₁ᶜ∪S₂ᶜ).card:ℝ)≤(S₁ᶜ.card:ℝ)+S₂ᶜ.card by exact_mod_cast card_union_le S₁ᶜ S₂ᶜ)
      exact h.trans ((add_le_add hS₁.missing hS₂.missing).trans_eq (by ring))
  obtain ⟨S',hsub,hO,hMiss,hClose,hAvoid,hBound,hSpeed⟩ := future_component_omit I Z (Λ₁+Λ₂) m₁ S O hS
  have hc : (O.card:ℝ)≤(O₁.card:ℝ)+O₂.card := by exact_mod_cast card_union_le O₁ O₂
  have hc' := hc.trans (add_le_add hO₁ hO₂)
  refine ⟨S',hsub.trans hs₁,hsub.trans hs₂,hO.mono_right subset_union_left,hO.mono_right subset_union_right,
    ⟨hClose,hAvoid,hBound,hSpeed,?_⟩⟩
  refine hMiss.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hc' (by positivity : 0≤(m₁:ℝ))) _).trans_eq ?_)
  ring

/-- Enlarge a polynomial-log coefficient uniformly over large N. -/
theorem future_coeff_le (N : ℕ) (hN : 2≤N) {a b : ℝ} {k l : ℕ}
    (ha : 0≤a) (hab : a≤b) (hkl : k≤l) :
    a*logScale N^k≤b*logScale N^l := by
  have hL := mid_logScale_one_le N hN
  exact mul_le_mul hab (pow_le_pow_right₀ hL hkl) (by positivity) (ha.trans hab)

/-- A nonnegative summand permits the unweighted estimate to be
reused after all additional omissions. -/
theorem future_fdiff_nonneg {N : ℕ} {E : Env} (I : Step N) (ht : I.InTime E.T)
    (Z : ℝ→Config N) (K : Pos→Pos) (back : Bool) (i j : Fin N) : 0≤I.fdiff E Z K back i j :=
  intervalIntegral.integral_nonneg ht.order (fun _ _=>mul_nonneg (by unfold charge; positivity) (norm_nonneg _))

end ChaosF.Proofs
