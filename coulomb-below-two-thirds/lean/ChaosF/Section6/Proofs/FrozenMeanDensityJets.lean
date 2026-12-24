module
public import ChaosF.Section6.Proofs.FrozenMeanInverseFunctionJets
public import ChaosF.Section6.Proofs.FrozenMeanCompactJets
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
namespace ChaosF.S6
open Set
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "T" => X →L[ℝ] X
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- In scaled coordinates, smooth bump densities transported by an
inverse map have uniformly bounded derivatives. The bound uses forward
derivatives through order n+1 and the half-ball constraint on Dφ. -/
theorem frozen_transported_density_jet_bound (n : ℕ) (M : ℝ) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ g : X → X) (b : X → ℝ) (U V : Set X),
      IsOpen U → IsOpen V → ContDiffOn ℝ ∞ₛ φ U → ContDiffOn ℝ ∞ₛ g V →
      ContDiffOn ℝ ∞ₛ b U → Set.MapsTo g V U →
      (∀ y ∈ V, ‖fderiv ℝ φ (g y)-ContinuousLinearMap.id ℝ X‖ ≤ 1/2) →
      (∀ y ∈ V, fderiv ℝ g y = ContinuousLinearMap.inverse (fderiv ℝ φ (g y))) →
      (∀ x ∈ U, ∀ j, 1 ≤ j → j ≤ n+1 → ‖iteratedFDeriv ℝ j φ x‖ ≤ M) →
      (∀ x ∈ U, ∀ j ≤ n, ‖iteratedFDeriv ℝ j b x‖ ≤ M) →
      let d (y : X) := b (g y) * frozenRecipJacobian (fderiv ℝ φ (g y))
      ContDiffOn ℝ ∞ₛ d V ∧ ∀ y ∈ V, ∀ j ≤ n, ‖iteratedFDeriv ℝ j d y‖ ≤ C := by
  obtain ⟨Cg,hCg,hgJet⟩ := @frozen_inverse_function_jet_bound X _ _ _ n M hM
  obtain ⟨Cr,hCr,hrJet⟩ := frozen_recip_jacobian_jet_bound n
  let Ca := (n.factorial : ℝ)*M*Cg^n
  let Cj := (n.factorial : ℝ)*Cr*Ca^n
  have hn1 : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hCa : 1 ≤ Ca := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hn1 hM) (one_le_pow₀ hCg)
  have hCa₀ : 0 ≤ Ca := zero_le_one.trans hCa
  have hCj : 0 ≤ Cj := by unfold Cj; positivity
  refine ⟨(2:ℝ)^n*Ca*Cj, by positivity,?_⟩
  intro φ g b U V hU hV hφ hg hb hgU hnear hRel hφj hbj
  let A (y : X) := fderiv ℝ φ (g y)
  let W : Set T := {A | A.det ≠ 0}
  let d₁ := b ∘ g
  let d₂ := frozenRecipJacobian ∘ A
  have hW : IsOpen W := by
    change IsOpen ((fun A : T => A.det) ⁻¹' ({0} : Set ℝ)ᶜ)
    exact isOpen_compl_singleton.preimage ContinuousLinearMap.continuous_det
  have hDφ : ContDiffOn ℝ ∞ₛ (fderiv ℝ φ) U :=
    hφ.fderiv_of_isOpen hU (by simp)
  have hA : ContDiffOn ℝ ∞ₛ A V := hDφ.comp hg hgU
  have hAW : MapsTo A V W := fun y hy => frozen_det_ne_zero_on_half_ball (A y) (hnear y hy)
  have hJ : ContDiffOn ℝ ∞ₛ frozenRecipJacobian W :=
    fun Z hZ => (frozen_recip_jacobian_contDiffAt hZ).contDiffWithinAt
  have hd₁ : ContDiffOn ℝ ∞ₛ d₁ V := hb.comp hg hgU
  have hd₂ : ContDiffOn ℝ ∞ₛ d₂ V := hJ.comp hA hAW
  have hG (y : X) (hy : y ∈ V) (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
      ‖iteratedFDeriv ℝ j g y‖ ≤ Cg^j :=
    (hgJet φ g U V hU hV hφ hg hgU hnear hRel
      (fun x hx i hi hin => hφj x hx i hi (by omega)) y hy j hj hjn).trans
      (le_self_pow₀ hCg (by omega))
  have hsimple (j : ℕ) (hj : j ≤ n) : (j.factorial : ℝ)*M*Cg^j ≤ Ca := by
    unfold Ca
    gcongr <;> omega
  have h₁ (y : X) (hy : y ∈ V) (k : ℕ) (hk : k ≤ n) :
      ‖iteratedFDeriv ℝ k d₁ y‖ ≤ Ca :=
    (frozen_norm_comp_on_open hV hU g b ∞ₛ hg hb hgU y hy k (by simp)
      M Cg (fun i hi => hbj (g y) (hgU hy) i (hi.trans hk))
      (fun i hi hik => hG y hy i hi (hik.trans hk))).trans (hsimple k hk)
  have hA' (y : X) (hy : y ∈ V) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
      ‖iteratedFDeriv ℝ k A y‖ ≤ Ca^k := by
    refine ((frozen_norm_comp_on_open hV hU g (fderiv ℝ φ) ∞ₛ hg hDφ hgU y hy k
      (by simp) M Cg ?_ (fun i hi hik => hG y hy i hi (hik.trans hkn))).trans
      (hsimple k hkn)).trans (le_self_pow₀ hCa (by omega))
    intro i hi
    rw [norm_iteratedFDeriv_fderiv]
    exact hφj (g y) (hgU hy) (i+1) (by omega) (by omega)
  have h₂ (y : X) (hy : y ∈ V) (k : ℕ) (hk : k ≤ n) :
      ‖iteratedFDeriv ℝ k d₂ y‖ ≤ Cj := by
    refine (frozen_norm_comp_on_open hV hW A frozenRecipJacobian ∞ₛ hA hJ hAW y hy k
      (by simp) Cr Ca (fun i hi => hrJet (A y) (hnear y hy) i (hi.trans hk))
      (fun i hi hik => hA' y hy i hi (hik.trans hk))).trans ?_
    unfold Cj
    gcongr <;> omega
  refine ⟨hd₁.mul hd₂,?_⟩
  intro y hy k hk
  have hh := norm_iteratedFDerivWithin_mul_le hd₁ hd₂ hV.uniqueDiffOn hy
    (show (k : WithTop ENat) ≤ ∞ₛ by simp)
  simp_rw [iteratedFDerivWithin_of_isOpen _ hV hy] at hh
  refine hh.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*Ca*Cj := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      gcongr
      · exact h₁ y hy i (hi'.trans hk)
      · exact h₂ y hy (k-i) (Nat.sub_le _ _ |>.trans hk)
    _ = (2:ℝ)^k*Ca*Cj := by
      rw [←Finset.sum_mul,←Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose k
    _ ≤ _ := by gcongr <;> norm_num

end ChaosF.S6
