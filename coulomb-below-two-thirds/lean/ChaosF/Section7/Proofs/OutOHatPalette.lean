module

public import ChaosF.Section7.Proofs.ArrExtOmit

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical S6
open scoped ENNReal

private theorem out_o_hat_palette_fraction {N : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ) (hp : 1 ≤ likelihoodScale N)
    (B : ι → Set Ω) (hB : ∀ c, MeasurableSet (B c))
    (hb : ∀ c, μ (B c) ≤ ENNReal.ofReal (Real.exp (-(a+2048)*likelihoodScale N))) :
    let Good : Set Ω := {x | (∑ c, if x ∈ B c then (1 : ℝ) else 0) < (Fintype.card ι : ℝ)/2048}
    MeasurableSet Good ∧ μ Goodᶜ ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) := by
  intro Good
  have hf : Measurable (fun x : Ω => ∑ c, if x ∈ B c then (1 : ℝ) else 0) := by
    apply Finset.measurable_sum
    intro c _
    exact Measurable.ite (hB c) measurable_const measurable_const
  refine ⟨measurableSet_lt hf measurable_const, ?_⟩
  have he : Goodᶜ = {x | (1/2048)*(Fintype.card ι:ℝ) ≤
      ((univ.filter fun c => x ∈ B c).card:ℝ)} := by
    ext x
    simp only [Good, mem_compl_iff, mem_setOf_eq, not_lt]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [div_eq_mul_inv]
    ring_nf
  rw [he]
  have hbc := RepulsiveChaos.bad_colour_fraction_proof μ B hB
    (Real.exp (-(a+2048)*likelihoodScale N)) (1/2048) (by positivity) (by norm_num) hb
  refine le_trans ?_ (hbc.trans (ENNReal.ofReal_le_ofReal ?_))
  · apply measure_mono
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    refine hx.trans ?_
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    have aux (P : ι → Prop) (d e : DecidablePred P) :
        @Finset.filter ι P d univ ⊆ @Finset.filter ι P e univ := by
      rw [Subsingleton.elim d e]
    exact aux (fun c => x ∈ B c) _ _
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<1/2048)]
  have h₁ : 2048 ≤ Real.exp (2048*likelihoodScale N) := by
    linarith [Real.add_one_le_exp (2048*likelihoodScale N)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-(a+2048)*likelihoodScale N)).le
  rw [← Real.exp_add,show -(a+2048)*likelihoodScale N + 2048*likelihoodScale N =
    -a*likelihoodScale N by ring] at h₂
  linarith

theorem out_o_hat_palette {N : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    {F : Pred} {s : ℝ} (a : ℝ) (hp : 1 ≤ likelihoodScale N)
    (hhat : IsProbabilityMeasure (F.hatLaw N s)) (hprob : ∀ z, IsProbabilityMeasure (F.offLaw N s z))
    (L : ℝ) (hL : 0 ≤ L) (P : ι → Config N → (Fin N → Pos) → Finset (Fin N) → Prop)
    (h : ∀ c, F.OffGood N s (a+2048) fun Z ξ => ∃ D : Finset (Fin N), (D.card:ℝ) ≤ L ∧ P c Z ξ D) :
    F.OffGood N s a fun Z ξ => ∃ O : Finset (Fin N), (O.card:ℝ) ≤ 1024*L ∧
      ∃ (B : ι → Prop) (D : ι → Finset (Fin N)), (∀ c, ¬B c → P c Z ξ (D c)) ∧
        ∀ i ∉ O, ∀ j ∉ O, ∀ k ∉ O, (∑ c, if B c ∨ i ∈ D c ∨ j ∈ D c ∨ k ∈ D c
          then (1:ℝ) else 0) ≤ (Fintype.card ι:ℝ)/256 := by
  choose G hG hPG H hH hHb hHo using h
  let n := (Fintype.card ι : ℝ)
  let Ch := {Z : Config N | (∑ c, @ite ℝ (Z ∈ (H c)ᶜ) (Classical.propDecidable _) 1 0) < n/2048}
  let C := {x : Config N × (Fin N → Pos) |
    (∑ c, if x.1 ∉ H c ∨ x ∉ G c then (1 : ℝ) else 0) ≤ n/1024}
  letI : IsProbabilityMeasure (F.hatLaw N s) := hhat
  have hCh := out_o_hat_palette_fraction (N := N) (Measure.pi fun _ : Fin N => F.hatLaw N s)
    a hp (fun c => (H c)ᶜ) (fun c => (hH c).compl) hHb
  have hC : MeasurableSet C := by
    refine measurableSet_le (Finset.measurable_sum _ fun c _ => ?_) measurable_const
    have hU : MeasurableSet ((Prod.fst ⁻¹' (H c)ᶜ) ∪ (G c)ᶜ) :=
      ((hH c).compl.preimage measurable_fst).union (hG c).compl
    have he : ((Prod.fst ⁻¹' (H c)ᶜ) ∪ (G c)ᶜ) =
        {x : Config N × (Fin N → Pos) | x.1 ∉ H c ∨ x ∉ G c} := by
      ext x
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]
    rw [he] at hU
    exact Measurable.ite hU measurable_const measurable_const
  refine ⟨C, hC, ?_, Ch, hCh.1, hCh.2, ?_⟩
  · intro x hx
    let B (c : ι) := x.1 ∉ H c ∨ x ∉ G c
    have hx' (c) : ∃ D : Finset (Fin N), (D.card:ℝ) ≤ L ∧ (¬ B c → P c x.1 x.2 D) := by
      by_cases hc : B c
      · exact ⟨∅,by simpa using hL, fun hh => (hh hc).elim⟩
      · obtain ⟨D, hd, hD⟩ := hPG c x (not_not.mp (not_or.mp hc).2)
        exact ⟨D, hd, fun _ => hD⟩
    choose D hd he using hx'
    obtain ⟨O, ho, hf⟩ := arr_ext_frequent D L hd
    refine ⟨O, ho, B, D, he, ?_⟩
    intro i hi j hj k hk
    have hb : (∑ c, if B c then (1 : ℝ) else 0) ≤ n/1024 := hx
    let w (i : Fin N) (c : ι) := if i ∈ D c then (1:ℝ) else 0
    refine le_trans (b := ∑ c, ((if B c then (1:ℝ) else 0) + w i c + w j c + w k c)) ?_ ?_
    · apply sum_le_sum
      intro c _
      unfold w
      by_cases h₀ : B c <;> by_cases h₁ : i ∈ D c <;> by_cases h₂ : j ∈ D c <;>
        by_cases h₃ : k ∈ D c <;> norm_num [h₀,h₁,h₂,h₃]
    simp only [sum_add_distrib,w]
    linarith [hf i hi,hf j hj,hf k hk]
  · intro Z hZ
    letI (i : Fin N) : IsProbabilityMeasure (F.offLaw N s (Z i)) := hprob _
    let μ := Measure.pi fun i => F.offLaw N s (Z i)
    let B (c : ι) : Set (Fin N → Pos) := {ξ | Z ∈ H c ∧ (Z, ξ) ∉ G c}
    have hB (c : ι) : MeasurableSet (B c) := by
      by_cases hc : Z ∈ H c
      · simpa only [B, hc, true_and, Set.preimage, id, mem_compl_iff] using (hG c).compl.preimage (measurable_const.prodMk measurable_id)
      · simp [B, hc]
    have hb (c : ι) : μ (B c) ≤ ENNReal.ofReal (Real.exp (-(a+2048)*likelihoodScale N)) := by
      by_cases hc : Z ∈ H c
      · simpa only [B, hc, true_and] using hHo c Z hc
      · simp [B, hc]
    have hoff := (out_o_hat_palette_fraction (N := N) μ a hp B hB hb).2
    apply le_trans (measure_mono ?_) hoff
    intro ξ hξ
    simp only [mem_setOf_eq, mem_compl_iff, not_lt] at hξ ⊢
    change ¬ ((∑ c, if Z ∉ H c ∨ (Z, ξ) ∉ G c then (1 : ℝ) else 0) ≤ n/1024) at hξ

    have hsplit : (∑ c, if Z ∉ H c ∨ (Z, ξ) ∉ G c then (1 : ℝ) else 0) =
        (∑ c, if Z ∉ H c then (1 : ℝ) else 0) + (∑ c, @ite ℝ (ξ ∈ B c) (Classical.propDecidable _) 1 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro c _
      by_cases h₀ : Z ∈ H c <;> by_cases h₁ : (Z, ξ) ∈ G c <;> simp [B, h₀, h₁]
    simp only [Ch, mem_ofPred_eq, mem_compl_iff] at hZ
    linarith only [hξ, hsplit, hZ]

end ChaosF.Proofs
