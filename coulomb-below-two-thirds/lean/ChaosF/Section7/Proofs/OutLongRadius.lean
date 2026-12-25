module

public import ChaosF.Section7.OuterDefs
public import ChaosF.Section4.Proofs.RatioPrefix

/-! # Exterior amplitudes for the long-step ratio bootstrap -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7

private lemma out_long_pr_nonneg {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) :
    0 ≤ I.pr E back z z' := by
  unfold Step.pr
  by_cases hab : I.a ≤ I.b
  · apply le_csInf ((nonempty_Icc.mpr hab).image _)
    rintro _ ⟨u, _, rfl⟩
    exact (norm_nonneg _).trans (le_max_right _ _)
  · simp [Icc_eq_empty hab, Real.sInf_empty]

/-- Use the largest exterior displacement of each retained label to
supply the two inputs of the relative displacement bootstrap. -/
theorem out_long_radius {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) (χ : ℝ → ℝ)
    (S : Finset (Fin N)) (back : Bool) (A : ℝ) (hh : 0 < I.h) (hA : 0 ≤ A)
    (hbig : 2 * A ≤ powScale (-30) N * scSigma N)
    (hsmall : 2 * powScale (-40) N ≤ powScale (-30) N)
    (hdisp : ∀ i ∈ S, ∀ t ∈ Icc I.a I.b, ‖extDisp E I χ back Z t i‖ ≤ A)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      S7.Small E I back (Z (I.from' back) i) (Z (I.from' back) j) →
      ∀ t ∈ Icc I.a I.b, ‖extDisp E I χ back Z t i‖ ≤
        powScale (-40) N * I.pr E back (Z (I.from' back) i) (Z (I.from' back) j)) :
    ∃ a₁ : Fin N → ℝ,
      (∀ l ∈ S, ∀ t ∈ Icc I.a I.b,
        ‖∫ u in (I.from' back)..t, (t - u) •
          (∑ k ∈ Finset.univ.erase l, charge N • outForce χ E.ζ (E.ε N) I.d
            ((Z u l).1 - (Z u k).1) - ChaosF.E E.f u (I.ref E Z back u l).1)‖ ≤ I.h ^ 2 * a₁ l) ∧
      (∀ l ∈ S, ∀ k ∈ S, l ≠ k → I.near E back (Z (I.from' back) l) (Z (I.from' back) k) →
        I.h ^ 2 * (a₁ l + a₁ k) ≤ powScale (-30) N *
          I.pr E back (Z (I.from' back) l) (Z (I.from' back) k)) := by
  let B := fun i : Fin N => insert (0 : ℝ) ((fun t => ‖extDisp E I χ back Z t i‖) '' Icc I.a I.b)
  have hupper (i : Fin N) (M : ℝ) (hM : 0 ≤ M)
      (h : ∀ t ∈ Icc I.a I.b, ‖extDisp E I χ back Z t i‖ ≤ M) : M ∈ upperBounds (B i) := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨t, ht, rfl⟩
    · exact hM
    · exact h t ht
  have hsup (i : Fin N) (M : ℝ) (hM : 0 ≤ M)
      (h : ∀ t ∈ Icc I.a I.b, ‖extDisp E I χ back Z t i‖ ≤ M) : sSup (B i) ≤ M :=
    csSup_le ⟨0, Set.mem_insert _ _⟩ (hupper i M hM h)
  let a₁ := fun i => sSup (B i) / I.h ^ 2
  have ha₁ (i : Fin N) : I.h ^ 2 * a₁ i = sSup (B i) := by
    dsimp only [a₁]
    field_simp [hh.ne']
  refine ⟨a₁, ?_, ?_⟩
  · intro i hi t ht
    change ‖extDisp E I χ back Z t i‖ ≤ I.h ^ 2 * a₁ i
    rw [ha₁]
    exact le_csSup ⟨A, hupper i A hA (hdisp i hi)⟩
      (Set.mem_insert_of_mem _ ⟨t, ht, rfl⟩)
  · intro i hi j hj hij _
    let z := Z (I.from' back) i
    let z' := Z (I.from' back) j
    let r := I.pr E back z z'
    have hr : 0 ≤ r := out_long_pr_nonneg I E back z z'
    have hsc (e : ℤ) : 0 ≤ powScale e N := by unfold powScale; positivity
    change I.h ^ 2 * (a₁ i + a₁ j) ≤ powScale (-30) N * r
    rw [mul_add, ha₁, ha₁]
    by_cases hp : S7.Small E I back z z'
    · have hsym := ratio_pr_symm I E back z' z
      have hp' : S7.Small E I back z' z := by
        unfold S7.Small at hp ⊢
        rwa [hsym]
      have hB (k : Fin N)
          (hk : ∀ t ∈ Icc I.a I.b, ‖extDisp E I χ back Z t k‖ ≤ powScale (-40) N * r) :
          sSup (B k) ≤ powScale (-40) N * r := hsup k _ (mul_nonneg (hsc _) hr) hk
      have hi' := hB i (hpair i hi j hj hij hp)
      have hj' := hB j (fun t ht => by
        change ‖extDisp E I χ back Z t j‖ ≤ powScale (-40) N * I.pr E back z z'
        rw [← hsym]
        exact hpair j hj i hi hij.symm hp' t ht)
      calc
        _ ≤ (2 * powScale (-40) N) * r := (add_le_add hi' hj').trans_eq (by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hr
    · have hlt : scSigma N < r := lt_of_not_ge hp
      calc
        _ ≤ 2 * A := (add_le_add (hsup i A hA (hdisp i hi)) (hsup j A hA (hdisp j hj))).trans_eq (by ring)
        _ ≤ _ := hbig.trans (mul_le_mul_of_nonneg_left hlt.le (hsc _))

end ChaosF.Proofs
