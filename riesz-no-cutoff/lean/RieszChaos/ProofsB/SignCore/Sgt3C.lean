module

public import RieszChaos.ProofsB.SignCore.Sgt3B
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # T3, the bound for one forest (prefix `sgt3`). -/

@[expose] public section
open Finset MeasureTheory
open scoped Classical ENNReal

namespace RieszChaos.ProofsB

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {lam : ι → Finset (Fin N)}

/-- One choice of lifts for the edges of `T`, with the weights `wx`. -/
noncomputable def sgtTerm (lam : ι → Finset (Fin N)) (T : Finset (Sym2 (ι ⊕ SgtOut lam)))
    (σ : T → Sym2 (Fin N)) (wx : Sym2 (Fin N) → ℝ) : ℝ≥0∞ :=
  ∏ i : T, ENNReal.ofReal (if sgtPr lam (σ i) = i.1 then wx (σ i) else 0)

/-- The choice lifts every edge of `T`. -/
def sgtGood (lam : ι → Finset (Fin N)) (T : Finset (Sym2 (ι ⊕ SgtOut lam)))
    (σ : T → Sym2 (Fin N)) : Prop :=
  ∀ i : T, sgtPr lam (σ i) = i.1

theorem sgt_meas_ite {Ω : Type} [MeasurableSpace Ω] (P : Prop) [Decidable P] {f : Ω → ℝ}
    (hf : Measurable f) :
    Measurable (fun x => if P then f x else 0) := by
  by_cases h : P
  · simp only [h, if_true]
    exact hf
  · simp only [h, if_false]
    exact measurable_const

theorem sgt_term_meas {Ω : Type} [MeasurableSpace Ω] (T : Finset (Sym2 (ι ⊕ SgtOut lam)))
    (σ : T → Sym2 (Fin N)) {w : Ω → Sym2 (Fin N) → ℝ} (hw : ∀ e, Measurable fun x => w x e) :
    Measurable fun x => sgtTerm lam T σ (w x) := by
  unfold sgtTerm
  refine Finset.measurable_prod _ fun i _ => ?_
  exact ENNReal.measurable_ofReal.comp (sgt_meas_ite (sgtPr lam (σ i) = i.1) (hw (σ i)))

theorem sgt_term_zero {T : Finset (Sym2 (ι ⊕ SgtOut lam))} {σ : T → Sym2 (Fin N)}
    (hg : ¬ sgtGood lam T σ) (wx : Sym2 (Fin N) → ℝ) : sgtTerm lam T σ wx = 0 := by
  unfold sgtGood at hg
  simp only [not_forall] at hg
  obtain ⟨i, hi⟩ := hg
  unfold sgtTerm
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi]; simp)

theorem sgt_inj {T : Finset (Sym2 (ι ⊕ SgtOut lam))} {σ : T → Sym2 (Fin N)}
    (hg : sgtGood lam T σ) : Function.Injective σ := by
  intro i j h
  apply Subtype.ext
  rw [← hg i, ← hg j, h]

theorem sgt_term_eq_prod {T : Finset (Sym2 (ι ⊕ SgtOut lam))} {σ : T → Sym2 (Fin N)}
    (hg : sgtGood lam T σ) (wx : Sym2 (Fin N) → ℝ) :
    sgtTerm lam T σ wx = ∏ e ∈ Finset.univ.image σ, ENNReal.ofReal (wx e) := by
  unfold sgtTerm
  rw [Finset.prod_image (fun x _ y _ h => sgt_inj hg h)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [if_pos (hg i)]

theorem sgt_card9 (hd : ∀ e e', e ≠ e' → Disjoint (lam e) (lam e')) (hcard : ∀ e, (lam e).card ≤ 3)
    (x : Sym2 (ι ⊕ SgtOut lam)) (hx : ¬ x.IsDiag) :
    (Finset.univ.filter fun e' : Sym2 (Fin N) => sgtPr lam e' = x).card ≤ 9 := by
  induction x using Sym2.ind with
  | mk a b =>
    exact sgtF_card hd hcard (fun h => hx (Sym2.mk_isDiag_iff.2 h))

theorem sgt_good_card (hd : ∀ e e', e ≠ e' → Disjoint (lam e) (lam e'))
    (hcard : ∀ e, (lam e).card ≤ 3) (T : Finset (Sym2 (ι ⊕ SgtOut lam)))
    (hT : ∀ e ∈ T, ¬ e.IsDiag) :
    (Finset.univ.filter fun σ : T → Sym2 (Fin N) => sgtGood lam T σ).card ≤ 9 ^ T.card := by
  have hsub : (Finset.univ.filter fun σ : T → Sym2 (Fin N) => sgtGood lam T σ) ⊆
      Fintype.piFinset (fun i : T => Finset.univ.filter fun e' : Sym2 (Fin N) => sgtPr lam e' = i.1) := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hσ.2 i⟩
  calc _ ≤ (Fintype.piFinset (fun i : T => Finset.univ.filter fun e' : Sym2 (Fin N) =>
        sgtPr lam e' = i.1)).card := Finset.card_le_card hsub
    _ = ∏ i : T, (Finset.univ.filter fun e' : Sym2 (Fin N) => sgtPr lam e' = i.1).card :=
        Fintype.card_piFinset _
    _ ≤ ∏ _i : T, 9 := Finset.prod_le_prod' fun i _ =>
        sgt_card9 hd hcard i.1 (hT i.1 i.2)
    _ = 9 ^ T.card := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- The integral of one forest: at most `9^K` lifts, each bounded by the hypothesis. -/
theorem sgt3_forest_bound (hd : ∀ e e', e ≠ e' → Disjoint (lam e) (lam e'))
    (hcard : ∀ e, (lam e).card ≤ 3) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (K : ℕ)
    (seed : Finset (Sym2 (Fin N)))
    (hseed : ∀ x ∈ seed, ¬ x.IsDiag ∧ ∃ e, ∀ p ∈ x, p ∈ lam e)
    (hsa : (SimpleGraph.fromEdgeSet (seed : Set (Sym2 (Fin N)))).IsAcyclic)
    {T : Finset (Sym2 (ι ⊕ SgtOut lam))} (hT : ∀ e ∈ T, ¬ e.IsDiag)
    (hTa : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (ι ⊕ SgtOut lam)))).IsAcyclic)
    (hTK : T.card ≤ K) {w : Ω → Sym2 (Fin N) → ℝ} (hw0 : ∀ x e, 0 ≤ w x e)
    (hw : ∀ e, Measurable fun x => w x e) {Ψ : Ω → ℝ≥0∞} (hΨ : Measurable Ψ) (A : ℝ≥0∞) (c : ℝ)
    (H : ∀ T' : Finset (Sym2 (Fin N)), T'.card ≤ K → (∀ e ∈ T', ¬ e.IsDiag) →
      Disjoint T' seed → (SimpleGraph.fromEdgeSet ((T' ∪ seed : Finset (Sym2 (Fin N))) :
        Set (Sym2 (Fin N)))).IsAcyclic →
      (∫⁻ x, Ψ x * ∏ e ∈ T', ENNReal.ofReal (w x e) ∂μ) ≤ A * ENNReal.ofReal c ^ T'.card) :
    ∫⁻ x, Ψ x * ∏ e ∈ T, ENNReal.ofReal (sgtW lam (w x) e) ∂μ ≤
      9 ^ K * A * ENNReal.ofReal c ^ T.card := by
  have hexp : ∀ x, Ψ x * ∏ e ∈ T, ENNReal.ofReal (sgtW lam (w x) e) =
      ∑ σ : T → Sym2 (Fin N), Ψ x * sgtTerm lam T σ (w x) := fun x => by
    rw [sgt_expand hd hT (hw0 x), Finset.mul_sum]
    rfl
  rw [lintegral_congr hexp, lintegral_finsetSum (f := fun σ x => Ψ x * sgtTerm lam T σ (w x)) _
    (fun σ _ => hΨ.mul (sgt_term_meas T σ hw))]
  have hper : ∀ σ : T → Sym2 (Fin N), ∫⁻ x, Ψ x * sgtTerm lam T σ (w x) ∂μ ≤
      (if sgtGood lam T σ then A * ENNReal.ofReal c ^ T.card else 0) := by
    intro σ
    by_cases hg : sgtGood lam T σ
    · rw [if_pos hg]
      have hcongr : ∀ x, Ψ x * sgtTerm lam T σ (w x) =
          Ψ x * ∏ e ∈ Finset.univ.image σ, ENNReal.ofReal (w x e) :=
        fun x => by rw [sgt_term_eq_prod hg]
      rw [lintegral_congr hcongr]
      have hcardI : (Finset.univ.image σ).card = T.card := by
        rw [Finset.card_image_of_injective _ (sgt_inj hg), Finset.card_univ, Fintype.card_coe]
      obtain ⟨hac, hdis, hnd⟩ := sgt3_acyc hd seed hseed hsa hT hTa σ hg
      exact (H _ (by rw [hcardI]; exact hTK) hnd hdis hac).trans (le_of_eq (by rw [hcardI]))
    · rw [if_neg hg]
      have hz : ∀ x, Ψ x * sgtTerm lam T σ (w x) = 0 := fun x => by
        rw [sgt_term_zero hg, mul_zero]
      simp only [hz, lintegral_zero, le_refl]
  refine (Finset.sum_le_sum fun σ _ => hper σ).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc9 : (Finset.univ.filter fun σ : T → Sym2 (Fin N) => sgtGood lam T σ).card ≤ 9 ^ K :=
    (sgt_good_card hd hcard T hT).trans (Nat.pow_le_pow_right (by norm_num) hTK)
  have hc9' : ((Finset.univ.filter fun σ : T → Sym2 (Fin N) => sgtGood lam T σ).card : ℝ≥0∞) ≤
      ((9 ^ K : ℕ) : ℝ≥0∞) := Nat.cast_le.2 hc9
  push_cast at hc9'
  calc _ ≤ (9 : ℝ≥0∞) ^ K * (A * ENNReal.ofReal c ^ T.card) := by gcongr
    _ = 9 ^ K * A * ENNReal.ofReal c ^ T.card := by ring

end RieszChaos.ProofsB
