module

public import ChaosF.Section6.Proofs.FrozenMeanDensityJets
public import ChaosF.Section7.Proofs.SignedIncrCollar

@[expose] public section
namespace ChaosF.S7
open Set Metric S6
open CoulombCutoff (Pos)

local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- A normalized smooth inverse transports an operator-valued amplitude
without losing its amplitude scale. Only two derivatives of that
amplitude are needed, together with three derivatives of the map. -/
theorem signed_incr_transported_operator_jets (M : ℝ) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ g : Pos → Pos) (T : Pos → Pos →L[ℝ] Pos)
    (U V : Set Pos) (hU : IsOpen U) (hV : IsOpen V),
    ContDiffOn ℝ ∞ₛ φ U → ContDiffOn ℝ ∞ₛ g V →
    ContDiffOn ℝ 2 T U → Set.MapsTo g V U →
    (∀ y ∈ V, ‖fderiv ℝ φ (g y)-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/2) →
    (∀ y ∈ V, fderiv ℝ g y=ContinuousLinearMap.inverse (fderiv ℝ φ (g y))) →
    (∀ x ∈ U, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j φ x‖ ≤ M) →
    ∀ A : ℝ, 0 ≤ A → (∀ x ∈ U, ∀ j  ≤  (2:ℕ), ‖iteratedFDeriv ℝ j T x‖ ≤ A) →
    let a := fun y => frozenRecipJacobian (fderiv ℝ φ (g y)) • T (g y)
    ContDiffOn ℝ 2 a V ∧ ∀ y ∈ V, ∀ j  ≤  (2:ℕ), ‖iteratedFDeriv ℝ j a y‖ ≤ C*A := by
  obtain ⟨Cj,hCj,hJ⟩ := frozen_transported_density_jet_bound 2 M hM
  obtain ⟨Ci,hCi,hI⟩ := frozen_inverse_function_jet_bound (X:=Pos) 2 M hM
  let Ct := 2*Ci^2
  refine ⟨4*Cj*Ct,by positivity,?_⟩
  intro φ g T U V hU hV hφ hg hT hgU hnear hRel hφj A hA hTa
  let J := fun y => frozenRecipJacobian (fderiv ℝ φ (g y))
  let B := T ∘ g
  have hh := hJ φ g (fun _ => (1:ℝ)) U V hU hV hφ hg contDiffOn_const hgU hnear hRel
    hφj (by
      intro x hx j hj
      cases j with
      | zero => simpa using hM
      | succ j => rw [iteratedFDeriv_succ_const]; simp only [Pi.zero_apply,norm_zero]; linarith)
  simp only [one_mul] at hh
  have hJc : ContDiffOn ℝ 2 J V := hh.1.of_le (by norm_num)
  have hB : ContDiffOn ℝ 2 B V := hT.comp (hg.of_le (by norm_num)) hgU
  refine ⟨hJc.smul hB,?_⟩
  intro y hy j hj
  have hBj (k : ℕ) (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k B y‖ ≤ Ct*A := by
    have hcomp := frozen_norm_comp_on_open hV hU g T 2 (hg.of_le (by norm_num)) hT hgU y hy k
      (by exact_mod_cast hk) A Ci
      (fun l hl => hTa (g y) (hgU hy) l (hl.trans hk))
      (fun l hl hlk => (hI φ g U V hU hV hφ hg hgU hnear hRel
        (fun x hx i hi hii => hφj x hx i hi (by omega)) y hy l hl (by omega)).trans
        (le_self_pow₀ hCi (by omega)))
    refine hcomp.trans ?_
    have hkf : (k.factorial:ℝ) ≤ 2 := by interval_cases k <;> norm_num [Nat.factorial]
    have hki := pow_le_pow_right₀ hCi hk
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hkf hA) hki (by positivity) (by positivity)).trans_eq
      (by unfold Ct; ring)
  have hd := norm_iteratedFDerivWithin_smul_le hJc hB hV.uniqueDiffOn hy
    (by exact_mod_cast hj : (j:WithTop ENat) ≤ 2)
  simp only [iteratedFDerivWithin_of_isOpen _ hV hy] at hd
  have hs : (∑ k ∈ Finset.range (j+1),(j.choose k:ℝ)*‖iteratedFDeriv ℝ k J y‖*
      ‖iteratedFDeriv ℝ (j-k) B y‖)  ≤  ∑ k ∈ Finset.range (j+1),(j.choose k:ℝ)*Cj*(Ct*A) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' : k ≤ 2 := by have := Finset.mem_range.mp hk; omega
    have hkj : j-k ≤ 2 := by omega
    gcongr
    · exact hh.2 y hy k hk'
    · exact hBj (j-k) hkj
  refine hd.trans (hs.trans ?_)
  interval_cases j <;> norm_num [Finset.sum_range_succ] <;> nlinarith [mul_nonneg hCj (mul_nonneg (show 0 ≤ Ct by unfold Ct; positivity) hA)]

end ChaosF.S7
