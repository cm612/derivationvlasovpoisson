module

public import ChaosF.Section7.Proofs.ArrExtColour
public import ChaosF.Section7.RestartDefs

public import ChaosF.Section7.Proofs.HatPropExtJointGood
public import ChaosF.Section7.Proofs.ArrExtOmit

/-! # Run the existing palette argument on the exact joint launch law -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Finset Classical S6 S7
open scoped ENNReal

theorem w2_hat_ext_many {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {ι : Type} [Fintype ι] [Nonempty ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ) (hp : 1 ≤ likelihoodScale N)
    (G : ι → Set Ω) (hg : ∀ c, w2_hat_JointGood N (a+1024) μ (G c)) :
    ∃ H : Set Ω, w2_hat_JointGood N a μ H ∧ ∀ Z ∈ H,
      ((univ.filter fun c => Z ∉ G c).card:ℝ) ≤ (Fintype.card ι:ℝ)/1024 := by
  let B (c : ι) := (G c)ᶜ
  have hB (c) : MeasurableSet (B c) := (hg c).1.compl
  let f (Z : Ω) := ((univ.filter fun c => Z ∈ B c).card:ℝ)
  have hf : Measurable f := by
    have he : f = fun Z => ∑ c, (B c).indicator (fun _ => (1:ℝ)) Z := by
      funext Z
      simp_rw [Set.indicator_apply]
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [he]
    exact Finset.measurable_sum _ fun c _ => measurable_const.indicator (hB c)
  refine ⟨{Z | f Z < (1/1024)*(Fintype.card ι:ℝ)},⟨measurableSet_lt hf measurable_const,?_⟩,?_⟩
  · have he : {Z | f Z < (1/1024)*(Fintype.card ι:ℝ)}ᶜ =
        {Z | (1/1024)*(Fintype.card ι:ℝ) ≤ f Z} := by ext; simp
    rw [he]
    unfold f
    have hbc := RepulsiveChaos.bad_colour_fraction_proof μ B hB
      (Real.exp (-(a+1024)*likelihoodScale N)) (1/1024) (by positivity) (by norm_num)
      (fun c => by simpa only [one_mul] using (hg c).2)
    refine le_trans ?_ (hbc.trans (ENNReal.ofReal_le_ofReal ?_))
    · apply measure_mono
      intro z hz
      simp only [Set.mem_ofPred_eq] at hz ⊢
      refine le_trans hz ?_
      apply Nat.cast_le.mpr
      apply card_le_card
      have aux (P : ι → Prop) (d e : DecidablePred P) :
          @Finset.filter ι P d univ ⊆ @Finset.filter ι P e univ := by
        rw [Subsingleton.elim d e]
      exact aux (fun c => z ∈ B c) _ _
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<1/1024)]
    have h1 : 1024 ≤ Real.exp (1024*likelihoodScale N) := by
      linarith [Real.add_one_le_exp (1024*likelihoodScale N)]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(a+1024)*likelihoodScale N)).le
    rw [← Real.exp_add,show -(a+1024)*likelihoodScale N + 1024*likelihoodScale N =
      -a*likelihoodScale N by ring] at h2
    linarith
  intro Z hZ
  change f Z < (1/1024)*(Fintype.card ι:ℝ) at hZ
  exact hZ.le.trans_eq (by ring)

theorem w2_hat_ext_palette {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {ι : Type} [Fintype ι] [Nonempty ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ) (hp : 1 ≤ likelihoodScale N)
    (L : ℝ) (hL : 0 ≤ L) (P : ι → Ω → Finset (Fin N) → Prop)
    (h : ∀ c, ∃ G : Set Ω, w2_hat_JointGood N (a+1024) μ G ∧
      ∀ Z ∈ G, ∃ D : Finset (Fin N), (D.card:ℝ) ≤ L ∧ P c Z D) :
    ∃ H : Set Ω, w2_hat_JointGood N a μ H ∧ ∀ Z ∈ H,
      ∃ O : Finset (Fin N), (O.card:ℝ) ≤ 1024*L ∧
        ∃ (B : ι → Prop) (D : ι → Finset (Fin N)), (∀ c, ¬B c → P c Z (D c)) ∧
          ∀ i ∉ O, ∀ j ∉ O, ∀ k ∉ O, (∑ c, if B c ∨ i ∈ D c ∨ j ∈ D c ∨ k ∈ D c
            then (1:ℝ) else 0) ≤ (Fintype.card ι:ℝ)/256 := by
  choose G hg ht using h
  obtain ⟨H,hh,hm⟩ := w2_hat_ext_many μ a hp G hg
  refine ⟨H,hh,?_⟩
  intro Z hZ
  let B (c) := Z ∉ G c
  have hx (c) : ∃ D : Finset (Fin N), (D.card:ℝ) ≤ L ∧ (¬B c → P c Z D) := by
    by_cases hc : Z ∈ G c
    · obtain ⟨D,hd,he⟩ := ht c Z hc
      exact ⟨D,hd,fun _ => he⟩
    exact ⟨∅,by simpa using hL,fun h => (h hc).elim⟩
  choose D hd he using hx
  obtain ⟨O,ho,hf⟩ := arr_ext_frequent D L hd
  refine ⟨O,ho,B,D,he,?_⟩
  intro i hi j hj k hk
  have hb : (∑ c, if B c then (1:ℝ) else 0) ≤ (Fintype.card ι:ℝ)/1024 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact hm Z hZ
  let w (i : Fin N) (c : ι) := if i ∈ D c then (1:ℝ) else 0
  refine le_trans (b := ∑ c, ((if B c then (1:ℝ) else 0) + w i c + w j c + w k c)) ?_ ?_
  · apply sum_le_sum
    intro c _
    unfold w
    by_cases h₀ : B c <;> by_cases h₁ : i ∈ D c <;> by_cases h₂ : j ∈ D c <;>
      by_cases h₃ : k ∈ D c <;> norm_num [h₀,h₁,h₂,h₃]
  simp only [sum_add_distrib,w]
  linarith [hf i hi,hf j hj,hf k hk]

end ChaosF.Proofs
