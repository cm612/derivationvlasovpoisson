module

public import RieszChaos.ProofsB.Lead.CltVar1
public import RieszChaos.ProofsB.Lead.CltFourth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB

universe u

variable {X : Type u} [MeasurableSpace X]

lemma clt_G2_nonneg {μ : Measure X} {H : X → X → ℝ} : 0 ≤ cltG2 μ H :=
  integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _

section Orth

variable {μ : Measure X} [IsProbabilityMeasure μ] {H : X → X → ℝ}

/-- Orthogonality: a centred pair term not sharing a coordinate with the other kills the product. -/
lemma clt_orth_zero (hm : Measurable (Function.uncurry H)) {L : ℝ} (hL0 : 0 ≤ L)
    (hb : ∀ x y, |H x y| ≤ L) (hc2 : ∀ w, ∫ x, H x w ∂μ = 0) {n : ℕ}
    (a b c d k : Fin (n + 1)) (hk : k = a ∨ k = b) (hkc : k ≠ c) (hkd : k ≠ d) :
    ∫ Z, cltF μ H a b Z * cltF μ H c d Z ∂(Measure.pi fun _ : Fin (n + 1) => μ) = 0 := by
  refine clt_zero_of_coord k (clt_F_meas hm a b) (clt_F_meas hm c d)
    (CA := 2 * L ^ 2) (CB := 2 * L ^ 2) (clt_F_abs hm hL0 hb a b)
    (clt_F_abs hm hL0 hb c d) ?_ (clt_F_coord_centre hm hL0 hb hc2 a b k hk)
  intro Z x
  unfold cltF
  simp only [Function.update_of_ne hkc.symm, Function.update_of_ne hkd.symm]

/-- The two-coordinate identity: `∫ G(Z a, Z b)² = ∬ G²` for distinct `a, b`. -/
lemma clt_pair_sq (hm : Measurable (Function.uncurry H)) {L : ℝ} (hL0 : 0 ≤ L)
    (hb : ∀ x y, |H x y| ≤ L) {n : ℕ} {a b : Fin (n + 1)} (hab : a ≠ b) :
    ∫ Z, cltG μ H (Z a) (Z b) ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ) = cltG2 μ H := by
  have hpair : Measurable (fun Z : Fin (n + 1) → X => (Z a, Z b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  have hF : Measurable (fun Z : Fin (n + 1) → X => cltG μ H (Z a) (Z b) ^ 2) :=
    ((clt_cltG_meas hm).comp hpair).pow_const 2
  have hFb : ∀ Z : Fin (n + 1) → X, |cltG μ H (Z a) (Z b) ^ 2| ≤ (L ^ 2) ^ 2 := fun Z => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (clt_cltG_abs (μ := μ) hm hL0 hb _ _) 2
  rw [clt_coord_eq a (fun Z => cltG μ H (Z a) (Z b) ^ 2) hF hFb]
  have hinner : ∀ Z : Fin (n + 1) → X,
      ∫ x, cltG μ H (Function.update Z a x a) (Function.update Z a x b) ^ 2 ∂μ =
        ∫ x, cltG μ H x (Z b) ^ 2 ∂μ := by
    intro Z
    simp only [Function.update_self, Function.update_of_ne (Ne.symm hab)]
  simp only [hinner]
  have hsw : Measurable (fun q : X × X => cltG μ H q.2 q.1) :=
    (clt_cltG_meas hm).comp measurable_swap
  have hf : StronglyMeasurable (fun q : X × X => cltG μ H q.2 q.1 ^ 2) :=
    (hsw.pow_const 2).stronglyMeasurable
  have hKm : Measurable (fun y : X => ∫ x, cltG μ H x y ^ 2 ∂μ) :=
    (hf.integral_prod_right' (ν := μ)).measurable
  have hKb : ∀ y : X, |∫ x, cltG μ H x y ^ 2 ∂μ| ≤ (L ^ 2) ^ 2 := fun y =>
    clt_abs_integral_le (ν := μ) (g := fun x => cltG μ H x y ^ 2)
      (((clt_cltG_meas hm).comp (measurable_id.prodMk measurable_const)).pow_const 2)
      (fun x => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (clt_cltG_abs (μ := μ) hm hL0 hb _ _) 2)
  rw [clt_marg (μ := μ) b (fun y : X => ∫ x, cltG μ H x y ^ 2 ∂μ) hKm hKb]
  have hint : Integrable (Function.uncurry (fun (x y : X) => cltG μ H x y ^ 2)) (μ.prod μ) :=
    clt_integrable_bdd (ν := μ.prod μ) ((clt_cltG_meas hm).pow_const 2) (C := (L ^ 2) ^ 2)
      (fun p => by
        show |cltG μ H p.1 p.2 ^ 2| ≤ (L ^ 2) ^ 2
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (clt_cltG_abs (μ := μ) hm hL0 hb _ _) 2)
  unfold cltG2
  exact (integral_integral_swap hint).symm

/-- The orthogonality bound for the centred pair terms. -/
lemma clt_orth_abs_le (hm : Measurable (Function.uncurry H)) {L : ℝ} (hL0 : 0 ≤ L)
    (hb : ∀ x y, |H x y| ≤ L) (hc2 : ∀ w, ∫ x, H x w ∂μ = 0) {R : ℝ}
    (hrow : ∀ x, ∫ y, H x y ^ 2 ∂μ ≤ R) {n : ℕ} (a b c d : Fin (n + 1)) :
    |∫ Z, cltF μ H a b Z * cltF μ H c d Z ∂(Measure.pi fun _ : Fin (n + 1) => μ)|
      ≤ cltBeta R (cltG2 μ H) a b c d := by
  have hβ : 0 ≤ cltBeta R (cltG2 μ H) a b c d := by
    unfold cltBeta
    have hg := @clt_G2_nonneg X _ μ H
    have h1 : 0 ≤ (if a = b ∧ c = a ∧ d = a then R ^ 2 else 0) := by
      split_ifs
      · positivity
      · exact le_refl 0
    have h2 : 0 ≤ (if a ≠ b ∧ ((c = a ∧ d = b) ∨ (c = b ∧ d = a)) then cltG2 μ H else 0) := by
      split_ifs
      · exact hg
      · exact le_refl 0
    linarith
  by_cases h1 : a ≠ c ∧ a ≠ d
  · rw [clt_orth_zero hm hL0 hb hc2 a b c d a (Or.inl rfl) h1.1 h1.2, abs_zero]
    exact hβ
  by_cases h2 : b ≠ c ∧ b ≠ d
  · rw [clt_orth_zero hm hL0 hb hc2 a b c d b (Or.inr rfl) h2.1 h2.2, abs_zero]
    exact hβ
  by_cases h3 : c ≠ a ∧ c ≠ b
  · have hswap : ∫ Z, cltF μ H a b Z * cltF μ H c d Z ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
        ∫ Z, cltF μ H c d Z * cltF μ H a b Z ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
      congr 1
      funext Z
      ring
    rw [hswap, clt_orth_zero hm hL0 hb hc2 c d a b c (Or.inl rfl) h3.1 h3.2, abs_zero]
    exact hβ
  by_cases h4 : d ≠ a ∧ d ≠ b
  · have hswap : ∫ Z, cltF μ H a b Z * cltF μ H c d Z ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
        ∫ Z, cltF μ H c d Z * cltF μ H a b Z ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
      congr 1
      funext Z
      ring
    rw [hswap, clt_orth_zero hm hL0 hb hc2 c d a b d (Or.inr rfl) h4.1 h4.2, abs_zero]
    exact hβ
  by_cases hab : a = b
  · have hc : c = a := by
      by_contra hca
      exact h3 ⟨hca, fun h => hca (h.trans hab.symm)⟩
    have hd : d = a := by
      by_contra hda
      exact h4 ⟨hda, fun h => hda (h.trans hab.symm)⟩
    have hF1 : ∀ Z, |cltF μ H a b Z| ≤ R := fun Z => by
      rw [hab]
      exact clt_F_diag_abs hm hrow b Z
    have hF2 : ∀ Z, |cltF μ H c d Z| ≤ R := fun Z => by
      rw [hc, hd]
      exact clt_F_diag_abs hm hrow a Z
    have hbound : ∀ Z, |cltF μ H a b Z * cltF μ H c d Z| ≤ R * R := fun Z => by
      rw [abs_mul]
      exact mul_le_mul (hF1 Z) (hF2 Z) (abs_nonneg _) ((abs_nonneg _).trans (hF1 Z))
    have hmeas : Measurable (fun Z => cltF μ H a b Z * cltF μ H c d Z) :=
      (clt_F_meas hm a b).mul (clt_F_meas hm c d)
    have hfin := clt_abs_integral_le (ν := Measure.pi fun _ : Fin (n + 1) => μ) hmeas hbound
    have hβv : cltBeta R (cltG2 μ H) a b c d = R ^ 2 := by
      unfold cltBeta
      rw [if_pos ⟨hab, hc, hd⟩, if_neg (fun h => h.1 hab), add_zero]
    rw [hβv]
    calc _ ≤ R * R := hfin
      _ = R ^ 2 := by ring
  · have hcd : (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
      by_cases hca : c = a
      · left
        refine ⟨hca, ?_⟩
        by_contra hdb
        exact h2 ⟨fun h => hab (hca.symm.trans h.symm), fun h => hdb h.symm⟩
      · right
        have hcb : c = b := by
          by_contra hcb
          exact h3 ⟨hca, hcb⟩
        refine ⟨hcb, ?_⟩
        by_contra hda
        exact h1 ⟨fun h => hab (h.trans hcb), fun h => hda h.symm⟩
    rcases hcd with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · have hF : ∀ Z, cltF μ H a b Z * cltF μ H c d Z = cltG μ H (Z a) (Z b) ^ 2 := by
        intro Z
        rw [hc, hd, clt_F_offdiag a b hab, sq]
      have hβv : cltBeta R (cltG2 μ H) a b c d = cltG2 μ H := by
        unfold cltBeta
        rw [if_neg (fun h => hab h.1), if_pos ⟨hab, Or.inl ⟨hc, hd⟩⟩, zero_add]
      rw [hβv]
      have hval : ∫ Z, cltF μ H a b Z * cltF μ H c d Z ∂(Measure.pi fun _ : Fin (n + 1) => μ)
          = cltG2 μ H := by
        simp only [hF]
        exact clt_pair_sq hm hL0 hb hab
      rw [hval, abs_of_nonneg clt_G2_nonneg]
    · have hF : ∀ Z, cltF μ H a b Z * cltF μ H c d Z = cltG μ H (Z a) (Z b) ^ 2 := by
        intro Z
        rw [hc, hd, clt_F_offdiag a b hab, clt_F_offdiag b a (Ne.symm hab),
          clt_cltG_symm (Z b) (Z a), sq]
      have hβv : cltBeta R (cltG2 μ H) a b c d = cltG2 μ H := by
        unfold cltBeta
        rw [if_neg (fun h => hab h.1), if_pos ⟨hab, Or.inr ⟨hc, hd⟩⟩, zero_add]
      rw [hβv]
      have hval : ∫ Z, cltF μ H a b Z * cltF μ H c d Z ∂(Measure.pi fun _ : Fin (n + 1) => μ)
          = cltG2 μ H := by
        simp only [hF]
        exact clt_pair_sq hm hL0 hb hab
      rw [hval, abs_of_nonneg clt_G2_nonneg]

end Orth

end RieszChaos.ProofsB
