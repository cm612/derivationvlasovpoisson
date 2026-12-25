module
public import ChaosF.Section4.Proofs.FrameNearLists
public import ChaosF.Section4.Proofs.ContactListRemove

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

/-- The tested lists are intersected before the triple-test exceptions
are removed, so a later sublist remains admissible for every node. -/
theorem frame_step_list {N : ℕ} (I : Step N) (Z : ℝ → Config N)
    (S₁ S₂ S₃ D₁ D₂ : Finset (Fin N)) (Λ₁ Λ₂ Λ₃ Λq : ℝ)
    (m₁ m₂ m₃ : ℕ) (hΛq : 0≤Λq) (hp : likelihoodScale N≤I.P)
    (h₁ : I.IsList Z Λ₁ m₁ S₁) (h₂ : I.IsList Z Λ₂ m₂ S₂) (h₃ : I.IsList Z Λ₃ m₃ S₃)
    (hD₁ : (D₁.card:ℝ)≤Λq*likelihoodScale N) (hD₂ : (D₂.card:ℝ)≤Λq*likelihoodScale N) :
    let m := min (min m₁ m₂) m₃
    ∃ S : Finset (Fin N),S⊆S₁ ∧ S⊆S₂ ∧ S⊆S₃ ∧ S⊆D₁ᶜ ∧ S⊆D₂ᶜ ∧
      I.IsList Z (Λ₁+Λ₂+Λ₃+2*(m:ℝ)*Λq) m S := by
  intro m
  let S₀ := (S₁∩S₂)∩S₃
  let D := D₁∪D₂
  have hS₀ : I.IsList Z (Λ₁+Λ₂+Λ₃) m S₀ := frame_list_inter (frame_list_inter h₁ h₂) h₃
  have hDc : (D.card:ℝ)≤2*Λq*I.P := by
    have hcard : (D.card:ℝ)≤(D₁.card:ℝ)+D₂.card := by exact_mod_cast Finset.card_union_le D₁ D₂
    calc
      _ ≤ 2*Λq*likelihoodScale N := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  obtain ⟨S,hsub,hdis,hcard,hclose⟩ := contact_list_remove I Z S₀ D m hS₀.closed hS₀.bounded
  have hsub₁ : S⊆S₁ := hsub.trans (Finset.inter_subset_left.trans Finset.inter_subset_left)
  have hsub₂ : S⊆S₂ := hsub.trans (Finset.inter_subset_left.trans Finset.inter_subset_right)
  have hsub₃ : S⊆S₃ := hsub.trans Finset.inter_subset_right
  have hd₁ : S⊆D₁ᶜ := fun i hi=>mem_compl.mpr (fun h=>Finset.disjoint_left.mp hdis hi (mem_union_left _ h))
  have hd₂ : S⊆D₂ᶜ := fun i hi=>mem_compl.mpr (fun h=>Finset.disjoint_left.mp hdis hi (mem_union_right _ h))
  refine ⟨S,hsub₁,hsub₂,hsub₃,hd₁,hd₂,hclose,hS₀.avoid.mono_left hsub,
    fun i hi=>hS₀.bounded i (hsub hi),fun i hi u hu=>hS₀.speed i (hsub hi) u hu,?_⟩
  calc
    _ ≤ (S₀ᶜ.card:ℝ)+(m:ℝ)*D.card := by exact_mod_cast hcard
    _ ≤ (Λ₁+Λ₂+Λ₃)*I.P+(m:ℝ)*(2*Λq*I.P) :=
      add_le_add hS₀.missing (mul_le_mul_of_nonneg_left hDc (by positivity))
    _ = _ := by ring

/-- Any admissible sublist of a retained list meets a purely reference
omission budget, once the run-dependent allowance is bounded. -/
theorem frame_step_omission_bound {N : ℕ} (I : Step N) (Z : ℝ → Config N)
    (S : Finset (Fin N)) (C' CP : ℝ) (m' mp M : ℕ)
    (hP₀ : 0≤I.P) (hCP : 0≤CP) (hL : 1≤logScale N)
    (hP : I.P≤CP*logScale N^mp*pPlus (scH N) N)
    (hS : I.IsList Z (C'*logScale N^m') M S) :
    (Sᶜ.card:ℝ)≤(max 0 C'*CP)*logScale N^(m'+mp)*pPlus (scH N) N := by
  have hlog : 0≤logScale N := by linarith
  calc
    _ ≤ C'*logScale N^m'*I.P := hS.missing
    _ ≤ max 0 C'*logScale N^m'*I.P := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hlog _)) hP₀
    _ ≤ max 0 C'*logScale N^m'*(CP*logScale N^mp*pPlus (scH N) N) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    _ = _ := by rw [pow_add]; ring

end ChaosF.Proofs
