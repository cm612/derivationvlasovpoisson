module

public import RieszChaos.ProofsB.SignCore.Sgt3F
public import RieszChaos.ProofsB.SignCore.Sgt2

/-! # T3, the final counting bound `sgt_count` (prefix `sgt3`; the statement is that of SgtSkel). -/

@[expose] public section
open MeasureTheory
open scoped ENNReal

namespace RieszChaos.ProofsB

open scoped Classical in
/-- T3. The counting: from a bound for each forest on distinct labels to the sum over the
contracted forests. `seed` are the internal edges of the blocks. -/
theorem sgt_count (ι : Type) [Fintype ι] [DecidableEq ι] (K : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ {N : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (lam : ι → Finset (Fin N)),
      (∀ e e', e ≠ e' → Disjoint (lam e) (lam e')) → (∀ e, (lam e).card ≤ 3) →
      ∀ seed : Finset (Sym2 (Fin N)), (∀ x ∈ seed, ¬ x.IsDiag ∧ ∃ e, ∀ p ∈ x, p ∈ lam e) →
      (SimpleGraph.fromEdgeSet (seed : Set (Sym2 (Fin N)))).IsAcyclic →
      ∀ w : Ω → Sym2 (Fin N) → ℝ, (∀ x e, 0 ≤ w x e) → (∀ e, Measurable fun x => w x e) →
      ∀ Ψ : Ω → ℝ≥0∞, Measurable Ψ → ∀ (A : ℝ≥0∞) (c β : ℝ), 0 ≤ c → (N : ℝ) * c ≤ 1 →
      0 ≤ β → β ≤ 1 → c ≤ β ^ 2 →
      (∀ T' : Finset (Sym2 (Fin N)), T'.card ≤ K → (∀ e ∈ T', ¬ e.IsDiag) → Disjoint T' seed →
        (SimpleGraph.fromEdgeSet ((T' ∪ seed : Finset (Sym2 (Fin N))) :
          Set (Sym2 (Fin N)))).IsAcyclic →
        (∫⁻ x, Ψ x * ∏ e ∈ T', ENNReal.ofReal (w x e) ∂μ) ≤ A * ENNReal.ofReal c ^ T'.card) →
      ∀ Q : Finpartition (Finset.univ : Finset ι),
        (∫⁻ x, Ψ x * ENNReal.ofReal (∑ T : Finset (Sym2 (ι ⊕ SgtOut lam)),
            if SgwForest Q K T then ∏ e ∈ T, sgtW lam (w x) e else 0) ∂μ) ≤
          C * A * ENNReal.ofReal β ^ (∑ E ∈ Q.parts.filter (fun E => 2 ≤ E.card), E.card) := by
  refine ⟨9 ^ K * 2 ^ ((Fintype.card ι + K) ^ 2) * ((K : ℝ≥0∞) + 1), ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp))
      (ENNReal.pow_ne_top (by simp))) (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top K, by simp⟩)
  intro N Ω _ μ lam hd hcard seed hseed hsa w hw0 hw Ψ hΨ A c β hc hNc hβ0 hβ1 hcb H Q
  have hpt : ∀ x, Ψ x * ENNReal.ofReal (∑ T : Finset (Sym2 (ι ⊕ SgtOut lam)),
      if SgwForest Q K T then ∏ e ∈ T, sgtW lam (w x) e else 0) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Sym2 (ι ⊕ SgtOut lam)) => SgwForest Q K T),
        Ψ x * ∏ e ∈ T, ENNReal.ofReal (sgtW lam (w x) e) := by
    intro x
    have hnn : ∀ T : Finset (Sym2 (ι ⊕ SgtOut lam)), 0 ≤ (if SgwForest Q K T then
        ∏ e ∈ T, sgtW lam (w x) e else 0) := fun T => by
      split_ifs
      · exact Finset.prod_nonneg fun e _ => sgtW_nonneg hd (hw0 x) e
      · exact le_rfl
    rw [ENNReal.ofReal_sum_of_nonneg (fun T _ => hnn T), Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs with h
    · rw [ENNReal.ofReal_prod_of_nonneg (fun e _ => sgtW_nonneg hd (hw0 x) e)]
    · simp
  have hbound : ∀ T ∈ Finset.univ.filter (fun T : Finset (Sym2 (ι ⊕ SgtOut lam)) =>
      SgwForest Q K T), ∫⁻ x, Ψ x * ∏ e ∈ T, ENNReal.ofReal (sgtW lam (w x) e) ∂μ ≤
        (9 ^ K * A * ENNReal.ofReal β ^ (∑ E ∈ Q.parts.filter (fun E => 2 ≤ E.card), E.card)) *
          ENNReal.ofReal c ^ (sgtO lam T).card := by
    intro T hT
    have hTF : SgwForest Q K T := (Finset.mem_filter.1 hT).2
    have hb := sgt3_forest_bound hd hcard μ K seed hseed hsa hTF.2.1 hTF.2.2.1 hTF.1 hw0 hw hΨ A c H
    have h2 : 2 * (sgtO lam T).card + ∑ E ∈ Q.parts.filter (fun E => 2 ≤ E.card), E.card
        ≤ 2 * T.card := by
      unfold sgtO
      convert sgt_edges Q K T hTF
    have hp := sgt3_pow_le' hc hcb hβ0 hβ1 h2
    calc _ ≤ 9 ^ K * A * ENNReal.ofReal c ^ T.card := hb
      _ ≤ 9 ^ K * A * (ENNReal.ofReal c ^ (sgtO lam T).card *
            ENNReal.ofReal β ^ (∑ E ∈ Q.parts.filter (fun E => 2 ≤ E.card), E.card)) := by gcongr
      _ = _ := by ring
  calc ∫⁻ x, Ψ x * ENNReal.ofReal (∑ T : Finset (Sym2 (ι ⊕ SgtOut lam)),
          if SgwForest Q K T then ∏ e ∈ T, sgtW lam (w x) e else 0) ∂μ
      = ∫⁻ x, ∑ T ∈ Finset.univ.filter (fun T : Finset (Sym2 (ι ⊕ SgtOut lam)) => SgwForest Q K T),
          Ψ x * ∏ e ∈ T, ENNReal.ofReal (sgtW lam (w x) e) ∂μ := lintegral_congr hpt
    _ = ∑ T ∈ Finset.univ.filter (fun T : Finset (Sym2 (ι ⊕ SgtOut lam)) => SgwForest Q K T),
          ∫⁻ x, Ψ x * ∏ e ∈ T, ENNReal.ofReal (sgtW lam (w x) e) ∂μ :=
        lintegral_finsetSum _ (fun T _ => hΨ.mul (Finset.measurable_prod _ fun e _ =>
          ENNReal.measurable_ofReal.comp (sgt3_sgtW_meas hd hw e)))
    _ ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset (Sym2 (ι ⊕ SgtOut lam)) => SgwForest Q K T),
          (9 ^ K * A * ENNReal.ofReal β ^ (∑ E ∈ Q.parts.filter (fun E => 2 ≤ E.card), E.card)) *
            ENNReal.ofReal c ^ (sgtO lam T).card := Finset.sum_le_sum hbound
    _ = (9 ^ K * A * ENNReal.ofReal β ^ (∑ E ∈ Q.parts.filter (fun E => 2 ≤ E.card), E.card)) *
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Sym2 (ι ⊕ SgtOut lam)) => SgwForest Q K T),
            ENNReal.ofReal c ^ (sgtO lam T).card := by rw [Finset.mul_sum]
    _ ≤ (9 ^ K * A * ENNReal.ofReal β ^ (∑ E ∈ Q.parts.filter (fun E => 2 ≤ E.card), E.card)) *
          (2 ^ ((Fintype.card ι + K) ^ 2) * ((K : ℝ≥0∞) + 1)) := by
        gcongr
        exact sgt3_count_F Q K hc hNc
    _ = 9 ^ K * 2 ^ ((Fintype.card ι + K) ^ 2) * ((K : ℝ≥0∞) + 1) * A *
          ENNReal.ofReal β ^ (∑ E ∈ Q.parts.filter (fun E => 2 ≤ E.card), E.card) := by ring

end RieszChaos.ProofsB
