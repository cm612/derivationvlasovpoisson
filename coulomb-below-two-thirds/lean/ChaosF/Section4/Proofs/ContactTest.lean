module
public import ChaosF.Section3.WorkDefs
public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
open scoped ContDiff

/-- Partial spatial-phase derivatives of a jointly smooth test are jointly smooth. -/
theorem contact_joint_deriv (F : ℝ × Phase → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (n : ℕ) :
    ContDiff ℝ 1 (fun p : ℝ × Phase => iteratedFDeriv ℝ n (fun z => F (p.1,z)) p.2) := by
  let L := ContinuousLinearMap.inr ℝ ℝ Phase
  have hEq (p : ℝ × Phase) :
      iteratedFDeriv ℝ n (fun z => F (p.1,z)) p.2 =
        (iteratedFDeriv ℝ n F p).compContinuousLinearMap (fun _ => L) := by
    let F' : ℝ × Phase → ℝ := fun z => F ((p.1,0)+z)
    have hF' : ContDiff ℝ (⊤ : ℕ∞) F' := hF.comp (contDiff_const.add contDiff_id)
    have h := L.iteratedFDeriv_comp_right hF' p.2 (i := n) (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ by exact le_top))
    have h₁ : (fun z : Phase => F (p.1,z)) = F' ∘ L := by
      funext z; simp [F',L]
    rw [h₁,h]
    have he : iteratedFDeriv ℝ n F' (L p.2) = iteratedFDeriv ℝ n F p := by
      change iteratedFDeriv ℝ n (fun z : ℝ × Phase => F ((p.1,0)+z)) (L p.2) = _
      rw [iteratedFDeriv_comp_add_left]
      simp [L]
    rw [he]
  simp_rw [hEq]
  let A : (ℝ × Phase [×n]→L[ℝ] ℝ) →L[ℝ] (Phase [×n]→L[ℝ] ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin n => L)
  exact A.contDiff.comp (hF.iteratedFDeriv_right (by simp))

/-- A test is a finite sum of smooth functions switched on and off at prescribed times. -/
noncomputable def contact_test {ι : Type*} [Fintype ι] (s t : ι → ℝ)
    (F : ι → ℝ × Phase → ℝ) (u : ℝ) (z : Phase) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => s j ≤ u ∧ u < t j), F j (u,z)

theorem contact_test_regular {ι : Type*} [Fintype ι] (s t : ι → ℝ)
    (F : ι → ℝ × Phase → ℝ) (tf : ℝ)
    (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j))
    (hs : ∀ j, s j ∈ Icc 0 tf) (ht : ∀ j, t j ∈ Icc 0 tf) :
    Work.Test tf (contact_test s t F) ((Finset.univ.image s) ∪ (Finset.univ.image t)) := by
  classical
  let J := Finset.univ.image s ∪ Finset.univ.image t
  refine ⟨?_,?_,?_⟩
  · intro u
    unfold contact_test
    exact ContDiff.sum fun j _ => (hF j).comp (contDiff_const.prodMk contDiff_id)
  · intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h; exact hs j
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h; exact ht j
  · intro n hn a b ha hab hb hdis
    let w := (a+b)/2
    let A := Finset.univ.filter fun j => s j ≤ w ∧ w < t j
    let G : ℝ × Phase → ℝ := fun p => ∑ j ∈ A, F j p
    have hG : ContDiff ℝ (⊤ : ℕ∞) G := ContDiff.sum fun j _ => hF j
    refine ⟨fun p => iteratedFDeriv ℝ n (fun z => G (p.1,z)) p.2,
      (contact_joint_deriv G hG n).contDiffOn,?_⟩
    intro u hu z
    have hJ (j : ι) : s j ∉ Ioo a b ∧ t j ∉ Ioo a b := by
      constructor
      · intro hh
        exact Set.disjoint_left.mp hdis hh (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
      · intro hh
        exact Set.disjoint_left.mp hdis hh (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    have hA : (Finset.univ.filter fun j => s j ≤ u ∧ u < t j) = A := by
      ext j
      simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]
      have h₁ := (hJ j).1
      have h₂ := (hJ j).2
      simp only [mem_Ioo,not_and_or,not_lt] at h₁ h₂
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
        constructor <;> intro h <;> obtain ⟨h₃,h₄⟩ := h <;>
        exact ⟨by dsimp [w] at *; linarith [hu.1,hu.2],by dsimp [w] at *; linarith [hu.1,hu.2]⟩
    have he : (fun z => G (u,z)) = contact_test s t F u := by
      funext z; simp [G,contact_test,hA]
    change iteratedFDeriv ℝ n (fun z => G (u,z)) z = _
    rw [he]
end ChaosF.Proofs
