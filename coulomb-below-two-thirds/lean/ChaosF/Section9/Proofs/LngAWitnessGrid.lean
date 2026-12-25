module

public import ChaosF.Section9.Proofs.LngAWitnessCount
public import ChaosF.Section9.Proofs.LngATuple

/-! # Simultaneous source witness counts over a finite grid -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set S3 S9 Classical

lemma lngA_witness_grid {ι : Type} [Fintype ι] {N d : ℕ} (a : ℝ) (ha : 0 < a)
    (hN : 2 ≤ N) (hcard : Fintype.card ι ≤ (2*N)^d) (hd : 1 ≤ d) (hdN : (d:ℝ) ≤ logScale N)
    (P : Pm) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (ν : Measure Phase) [IsProbabilityMeasure ν]
    (S : ι → Set Phase) (B : ι → ℝ)
    (hμ : ∀ σ,
      (N:ℝ)^2 * (Measure.pi (fun _ : Fin 2 => ν) (lngA_wpairs φ t₀ N (P.Lv N) (S σ))).toReal ≤ B σ ∧
      (N:ℝ)^3 * (Measure.pi (fun _ : Fin 3 => ν) (lngA_wtriples φ t₀ N (P.Lv N) (S σ))).toReal ≤ B σ ∧
      (N:ℝ)^4 * (Measure.pi (fun _ : Fin 4 => ν) (lngA_wquads φ t₀ N P.m₀ (P.Lv N) (S σ))).toReal ≤ B σ) :
    ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => ν) G ∧
      ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ 9*((2*(a+2)+2)*likelihoodScale N) ∧
      ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z → O ⊆ D.O → Closed D D.O →
        (∀ j, j ∉ D.O → (grp D j).card ≤ P.m₀) →
        (∀ j, j ∉ D.O → ((Finset.univ.filter fun i =>
          (lngA_wgraph D P).Reachable j i).card : ℝ) ≤ P.m₀) →
        ∀ σ, ((live D.O fun i => ¬ Sec D i ∧ D.γ 0 i ∈ S σ ∧ lngA_wpred D P i).card : ℝ) ≤
          81*logScale N^4*(1+B σ)*((P.m₀:ℝ)*P.m₀) := by
  let A₂ σ := lngA_wpairs φ t₀ N (P.Lv N) (S σ)
  let A₃ σ := lngA_wtriples φ t₀ N (P.Lv N) (S σ)
  let A₄ σ := lngA_wquads φ t₀ N P.m₀ (P.Lv N) (S σ)
  obtain ⟨G₂, hG₂, h₂⟩ := lngA_witness_count (a+1+1) (by linarith)
    hN hcard hd hdN (by decide) ν A₂ B (fun σ => (hμ σ).1)
  obtain ⟨G₃, hG₃, h₃⟩ := lngA_witness_count (a+1+1) (by linarith)
    hN hcard hd hdN (by decide) ν A₃ B (fun σ => (hμ σ).2.1)
  obtain ⟨G₄, hG₄, h₄⟩ := lngA_witness_count (a+1) (by linarith)
    hN hcard hd hdN (by decide) ν A₄ B (fun σ => (hμ σ).2.2)
  refine ⟨(G₂ ∩ G₃) ∩ G₄, lngA_inter hN (lngA_inter hN hG₂ hG₃) hG₄, ?_⟩
  intro Z hZ
  obtain ⟨O₂, hO₂, hcount₂⟩ := h₂ Z hZ.1.1
  obtain ⟨O₃, hO₃, hcount₃⟩ := h₃ Z hZ.1.2
  obtain ⟨O₄, hO₄, hcount₄⟩ := h₄ Z hZ.2
  have card_union₃ (F H J : Finset (Fin N)) :
      (((F ∪ H) ∪ J).card : ℝ) ≤ (F.card : ℝ) + H.card + J.card := by
    exact_mod_cast (Finset.card_union_le (F ∪ H) J).trans
      (Nat.add_le_add_right (Finset.card_union_le F H) _)
  refine ⟨(O₂ ∪ O₃) ∪ O₄, ?_, ?_⟩
  · apply (card_union₃ _ _ _).trans
    have hL : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
    norm_num at hO₂ hO₃ hO₄
    linarith only [hO₂, hO₃, hO₄, hL]
  intro D hφ ht hDZ hO hcl hs hr σ
  let F₂ := Finset.univ.filter fun i => lngA_wemb D P i (A₂ σ)
  let F₃ := Finset.univ.filter fun i => lngA_wemb D P i (A₃ σ)
  let F₄ := Finset.univ.filter fun i => lngA_wemb D P i (A₄ σ)
  have hsub : (live D.O fun i => ¬ Sec D i ∧ D.γ 0 i ∈ S σ ∧ lngA_wpred D P i) ⊆
      (F₂ ∪ F₃) ∪ F₄ := by
    intro i hi
    simp only [live, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨hiout, ho, hiS, hw⟩ := hi
    have he := lngA_wembed (by omega) D P hcl hs i hiout ho hw (S σ) hiS
    rw [hφ, ht] at he
    rcases he with he | he | he
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  have hp₂ : O₂ ⊆ D.O := fun _ hi =>
    hO (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
  have hp₃ : O₃ ⊆ D.O := fun _ hi =>
    hO (Finset.mem_union_left _ (Finset.mem_union_right _ hi))
  have hp₄ : O₄ ⊆ D.O := fun _ hi => hO (Finset.mem_union_right _ hi)
  calc
    _ ≤ (((F₂ ∪ F₃) ∪ F₄).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ (F₂.card : ℝ) + F₃.card + F₄.card := card_union₃ _ _ _
    _ ≤ _ := by
      convert add_le_add (add_le_add (hcount₂ P D hDZ hp₂ hcl hs hr σ)
        (hcount₃ P D hDZ hp₃ hcl hs hr σ)) (hcount₄ P D hDZ hp₄ hcl hs hr σ) using 1
      norm_num
      ring

end ChaosF.Proofs
