module

public import ChaosF.Section7.Proofs.ArrExtColour
public import ChaosF.Section7.RestartDefs

/-! # One exceptional list for all prescribed triples -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Finset Classical S6 S7
open scoped ENNReal

theorem arr_ext_many {N : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (μ : Measure (Config N)) [IsProbabilityMeasure μ] (a : ℝ) (hp : 1 ≤ likelihoodScale N)
    (G : ι → Set (Config N)) (hg : ∀ c, SampleGood (a+1024) 1 μ (G c)) :
    ∃ H : Set (Config N), SampleGood a 1 μ H ∧ ∀ Z ∈ H,
      ((univ.filter fun c => Z ∉ G c).card:ℝ) ≤ (Fintype.card ι:ℝ)/1024 := by
  let B (c : ι) := (G c)ᶜ
  have hB (c) : MeasurableSet (B c) := (hg c).1.compl
  let f (Z : Config N) := ((univ.filter fun c => Z ∈ B c).card:ℝ)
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
    rw [he,one_mul]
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

theorem arr_ext_frequent {N : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (D : ι → Finset (Fin N)) (L : ℝ) (hd : ∀ c, ((D c).card:ℝ) ≤ L) :
    ∃ O : Finset (Fin N), (O.card:ℝ) ≤ 1024*L ∧ ∀ i ∉ O,
      (∑ c, if i ∈ D c then (1:ℝ) else 0) ≤ (Fintype.card ι:ℝ)/1024 := by
  let n := (Fintype.card ι:ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let w (i : Fin N) := ∑ c, if i ∈ D c then (1:ℝ) else 0
  let O := univ.filter fun i => n/1024 < w i
  refine ⟨O,?_,fun i hi => le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))⟩
  have ht : (O.card:ℝ)*(n/1024) ≤ n*L := by
    calc
      _ = ∑ _i ∈ O, n/1024 := by simp
      _ ≤ ∑ i ∈ O, w i := sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
      _ ≤ ∑ i, w i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        sum_nonneg fun _ _ => by split <;> norm_num)
      _ = ∑ c, ((D c).card:ℝ) := by
        unfold w
        rw [sum_comm]
        apply sum_congr rfl
        intro c _
        rw [← sum_filter]
        simp
      _ ≤ ∑ _c : ι, L := sum_le_sum fun c _ => hd c
      _ = _ := by simp [n]
  apply le_of_mul_le_mul_right _ hn
  linarith

theorem arr_ext_palette {N : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (μ : Measure (Config N)) [IsProbabilityMeasure μ] (a : ℝ) (hp : 1 ≤ likelihoodScale N)
    (L : ℝ) (hL : 0 ≤ L) (P : ι → Config N → Finset (Fin N) → Prop)
    (h : ∀ c, ∃ G : Set (Config N), SampleGood (a+1024) 1 μ G ∧
      ∀ Z ∈ G, ∃ D : Finset (Fin N), (D.card:ℝ) ≤ L ∧ P c Z D) :
    ∃ H : Set (Config N), SampleGood a 1 μ H ∧ ∀ Z ∈ H,
      ∃ O : Finset (Fin N), (O.card:ℝ) ≤ 1024*L ∧
        ∃ (B : ι → Prop) (D : ι → Finset (Fin N)), (∀ c, ¬B c → P c Z (D c)) ∧
          ∀ i ∉ O, ∀ j ∉ O, ∀ k ∉ O, (∑ c, if B c ∨ i ∈ D c ∨ j ∈ D c ∨ k ∈ D c
            then (1:ℝ) else 0) ≤ (Fintype.card ι:ℝ)/256 := by
  choose G hg ht using h
  obtain ⟨H,hh,hm⟩ := arr_ext_many μ a hp G hg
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
