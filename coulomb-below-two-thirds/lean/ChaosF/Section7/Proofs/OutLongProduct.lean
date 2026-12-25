module

public import ChaosF.Section7.Proofs.OutLongInputs
public import ChaosF.Section7.Proofs.OutLongOn
public import ChaosF.Section7.Proofs.OutLongImpulse
public import ChaosF.Section7.Proofs.OutFarRef
public import ChaosF.Section4.Proofs.PointwisePairCosts

/-! # Combining the longer-step product tests at one launch time -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Finset S7

private lemma out_long_product_inter {N : ℕ} (μ : Measure (Config N)) {s : ℝ}
    (hp : 1 ≤ likelihoodScale N) {G H : Set (Config N)}
    (hG : SampleGood (s + 1) 1 μ G) (hH : SampleGood (s + 1) 1 μ H) :
    SampleGood s 1 μ (G ∩ H) := by
  refine ⟨hG.1.inter hH.1, ?_⟩
  rw [Set.compl_inter]
  exact (measure_union_le _ _).trans ((add_le_add hG.2 hH.2).trans
    (by simpa only [one_mul] using confidence_two (a := s) le_rfl hp))

private lemma out_long_product_card {N : ℕ} (D₁ D₂ D₃ D₄ D₅ : Finset (Fin N)) (P : ℝ)
    (h₁ : (D₁.card : ℝ) ≤ P) (h₂ : (D₂.card : ℝ) ≤ P) (h₃ : (D₃.card : ℝ) ≤ P)
    (h₄ : (D₄.card : ℝ) ≤ P) (h₅ : (D₅.card : ℝ) ≤ P) :
    ((D₁ ∪ D₂ ∪ D₃ ∪ D₄ ∪ D₅).card : ℝ) ≤ 5 * P := by
  have hU (D F : Finset (Fin N)) : ((D ∪ F).card : ℝ) ≤ (D.card : ℝ) + F.card := by
    exact_mod_cast card_union_le D F
  linarith only [h₁, h₂, h₃, h₄, h₅, hU D₁ D₂, hU (D₁ ∪ D₂) D₃,
    hU (D₁ ∪ D₂ ∪ D₃) D₄, hU (D₁ ∪ D₂ ∪ D₃ ∪ D₄) D₅]

private lemma out_long_capr_restrict {N : ℕ} (hN : 2 ≤ N) (I : Step N) (E : Env)
    (b : Bool) (z : Config N) {L : ℝ} (ht : I.InTime E.T) (hh : 0 < I.h)
    (D S : Finset (Fin N)) (hS : S ⊆ Dᶜ)
    (h : ∀ i ∈ Dᶜ, (∑ l ∈ univ.erase i, min 1 (I.Bker E b (scrr N) (z i) (z l))) ≤ L ∧
      ∑ l ∈ Dᶜ.erase i, min 1 (I.Bker E b (scrr N) (z l) (z i)) ≤ L) :
    ∀ i ∈ S, ∑ l ∈ S.erase i, (min 1 (I.Bker E b (scrr N) (z i) (z l)) +
      min 1 (I.Bker E b (scrr N) (z l) (z i))) ≤ 2 * L := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr : 0 < scrr N := by unfold scrr dPlus sch1 scLam powScale; positivity
  have ht' : ({I with d := scrr N} : Step N).InTime E.T :=
    ⟨ht.start, ht.order, ht.stop, ht.length⟩
  have hrow (i l : Fin N) : 0 ≤ min 1 (I.Bker E b (scrr N) (z i) (z l)) :=
    le_min zero_le_one (pointwise_Bker_nonneg (E := E) { I with d := scrr N } ht' hh hr b _ _)
  intro i hi
  obtain ⟨h₁, h₂⟩ := h i (hS hi)
  rw [sum_add_distrib, two_mul]
  exact add_le_add
    ((sum_le_sum_of_subset_of_nonneg (erase_subset_erase i (subset_univ S))
      (fun l _ _ => hrow i l)).trans h₁)
    ((sum_le_sum_of_subset_of_nonneg (erase_subset_erase i hS)
      (fun l _ _ => hrow l i)).trans h₂)

/-- The launch test records all the needed bounds on every sublist of the
complement of a single omitted set. -/
theorem out_long_product (hNear : ContactNearPricesInput) (hSmall : out_Input_small_pair_tests)
    (hGap : out_Input_gap_tests) (hFar : out_Input_far_impulse_test)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, (I.h = sch1 N ∨ I.h = scHm N) → I.d = scd1 N →
        I.InTime T → ∀ b, ∃ G : Set (Config N),
          SampleGood a 1 (productLaw E.f (I.from' b) N) G ∧
            ∀ z ∈ G, out_LongData I E χ b z B (B * logScale N ^ m) := by
  classical
  let a₃ := a + 1 + 1 + 1
  have ha₃ : 0 < a₃ := by dsimp [a₃]; linarith only [ha]
  obtain ⟨Cs, hCs, ms, Ns, hsTest⟩ := hSmall T pad Cf cf a₃ ha₃
  obtain ⟨Cf', hCf', mf, Nf, hfTest⟩ := hFar χ hχ T pad Cf cf a₃ Cs ha₃ ms
  obtain ⟨Cp, hCp, mp, Np, hpTest⟩ := hNear T pad Cf cf a₃ ha₃
  obtain ⟨Cc, hCc, mc, Nc, hcTest⟩ := capped_kernel_rows_proof T pad Cf cf a₃ ha₃
  obtain ⟨Ce, hCe, me, Ne, heTest⟩ := out_long_impulse χ hχ T pad Cf cf a₃ ha₃
  obtain ⟨Cr, hCr, Nr, hrTest⟩ := out_far_centred_ref χ hχ T pad Cf cf a₃ ha₃
  obtain ⟨Cg, hCg, mg, Ng, hgTest⟩ := hGap T pad Cf cf a₃ ha₃
  let B := Cs + Cf' + Cp + Cc + Ce + Cr + 2 * Cg
  let m := ms + mf + mp + mc + me + mg
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, m, Ns + Nf + Np + Nc + Ne + Nr + Ng, ?_⟩
  intro E hE hET N hN hN2 I hh hd ht b
  have hI : I.Scales := Or.inr (hh.elim (fun h => Or.inl ⟨h, hd⟩) (fun h => Or.inr ⟨h, hd⟩))
  have htE : I.InTime E.T := hET.symm ▸ ht
  obtain ⟨hH, _, hD, _, _⟩ := miss_step_scales I hN2 hI
  let μ := productLaw E.f (I.from' b) N
  obtain ⟨Gs, hs, hs'⟩ := hsTest E hE hET N (by omega) hN2 I hI hd ht b
  obtain ⟨Gp, hp, hp'⟩ := hpTest E hE hET N (by omega) hN2 I hI ht b
  obtain ⟨Gc, hc, hc'⟩ := hcTest E hE hET N (by omega) hN2 I hI ht b
  obtain ⟨Ge, he, he'⟩ := heTest E hE hET N (by omega) hN2 I hh hd ht b
  obtain ⟨Gr, hr, hr'⟩ := hrTest E hE hET N (by omega) hN2 I hI ht b
  obtain ⟨Gf, hf, hf'⟩ : ∃ G : Set (Config N), SampleGood a₃ 1 μ G ∧
      ∀ z ∈ G, I.h = sch1 N → ∀ S, SmallTests E I b (Cs * logScale N ^ ms) S z →
        ∀ i ∈ S, (∀ k, k ∉ S → ∀ u ∈ Icc I.a I.b,
          I.h ≤ ‖(I.path E b u (z i)).1 - (I.path E b u (z k)).1‖) →
        ∀ t ∈ Icc I.a I.b, ‖farImp E I χ (scD N) b z t i‖ ≤ Cf' * logScale N ^ mf * (I.h * scD N) := by
    by_cases heq : I.h = sch1 N
    · obtain ⟨G, ht, hf⟩ := hfTest E hE hET N (by omega) hN2 I heq hd ht b
      exact ⟨G, ht, fun z hz _ => hf z hz⟩
    · exact ⟨univ, ⟨MeasurableSet.univ, by simp⟩, fun _ _ hh => (heq hh).elim⟩
  obtain ⟨Gg, hg, hg'⟩ : ∃ G : Set (Config N), SampleGood a₃ 1 μ G ∧
      ∀ z ∈ G, ∃ D : Finset (Fin N), (D.card : ℝ) ≤ Cg * logScale N ^ mg * likelihoodScale N ∧
        (I.h = sch1 N → ∀ i ∈ Dᶜ, ∀ l ∈ Dᶜ, i ≠ l → ∀ y, scrr N ≤ y →
          I.pr E b (z i) (z l) ≤ y → scZ0 N ≤ y * max (y / I.h) ‖(z i).2 - (z l).2‖) ∧
        (I.h = sch1 N → ∀ i ∈ Dᶜ, (∑ l ∈ univ.erase i, min 1 (I.Bker E b (scrr N) (z i) (z l))) ≤
          Cg * logScale N ^ mg ∧ ∑ l ∈ Dᶜ.erase i, min 1 (I.Bker E b (scrr N) (z l) (z i)) ≤ Cg * logScale N ^ mg) := by
    by_cases heq : I.h = sch1 N
    · obtain ⟨G, hG, hgap⟩ := hgTest E hE hET N (by omega) hN2 I heq hd ht b
      refine ⟨G, hG, fun z hz => ?_⟩
      obtain ⟨D, hcard, hgap, hcap⟩ := hgap z hz
      exact ⟨D, hcard, fun _ => hgap, fun _ => hcap⟩
    · refine ⟨univ, ⟨MeasurableSet.univ, by simp⟩, fun z hz => ⟨∅, ?_, ?_, ?_⟩⟩
      · have hlog := mid_logScale_one_le N hN2
        simp only [Finset.card_empty, Nat.cast_zero]
        unfold likelihoodScale
        positivity
      · exact fun hh => (heq hh).elim
      · exact fun hh => (heq hh).elim
  have hL := mid_logScale_one_le N hN2
  have hp1 : 1 ≤ likelihoodScale N :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  have hUniv : SampleGood a₃ 1 μ univ := ⟨MeasurableSet.univ, by simp⟩
  refine ⟨((Gs ∩ Gp) ∩ (Gc ∩ Ge)) ∩ ((Gr ∩ Gf) ∩ (Gg ∩ univ)),
    out_long_product_inter μ hp1
      (out_long_product_inter μ hp1 (out_long_product_inter μ hp1 hs hp) (out_long_product_inter μ hp1 hc he))
      (out_long_product_inter μ hp1 (out_long_product_inter μ hp1 hr hf) (out_long_product_inter μ hp1 hg hUniv)), ?_⟩
  intro z hz
  obtain ⟨⟨⟨hzs, hzp⟩, hzc, hze⟩, ⟨hzr, hzf⟩, hzg, _⟩ := hz
  let Λ := B * logScale N ^ m
  let P := likelihoodScale N * (I.h / scH N)
  have hP := out_long_base hN2 I.h hh
  have hP0 : 0 ≤ P := (zero_le_one.trans hp1).trans hP
  have hmono (C : ℝ) (n : ℕ) (hC : C ≤ B) (hn : n ≤ m) : C * logScale N ^ n ≤ Λ :=
    mul_le_mul hC (pow_le_pow_right₀ hL hn) (pow_nonneg (zero_le_one.trans hL) _) hB.le
  have hmS := hmono Cs ms (by dsimp [B]; linarith only [hCf', hCp, hCc, hCe, hCr, hCg]) (by dsimp [m]; omega)
  have hmP := hmono Cp mp (by dsimp [B]; linarith only [hCs, hCf', hCc, hCe, hCr, hCg]) (by dsimp [m]; omega)
  have hmC := hmono Cc mc (by dsimp [B]; linarith only [hCs, hCf', hCp, hCe, hCr, hCg]) (by dsimp [m]; omega)
  have hmE := hmono Ce me (by dsimp [B]; linarith only [hCs, hCf', hCp, hCc, hCr, hCg]) (by dsimp [m]; omega)
  have hmF := hmono Cf' mf (by dsimp [B]; linarith only [hCs, hCp, hCc, hCe, hCr, hCg]) (by dsimp [m]; omega)
  have hmG2 := hmono (2 * Cg) mg (by dsimp [B]; linarith only [hCs, hCf', hCp, hCc, hCe, hCr]) (by dsimp [m]; omega)
  have hmG := hmono Cg mg (by dsimp [B]; linarith only [hCs, hCf', hCp, hCc, hCe, hCr, hCg]) (by dsimp [m]; omega)
  obtain ⟨Ds, hDs, hSmall⟩ := hs' z hzs
  obtain ⟨Dp, hDp, hPrice⟩ := hp' z hzp
  obtain ⟨Dc, hDc, hCap⟩ := hc' z hzc
  have hExt := he' z hze
  obtain ⟨s, hsBound, _, _, De, hDe, hSharp⟩ := hExt
  obtain ⟨Dg, hDg, hGap, hCapr⟩ := hg' z hzg
  let D := Ds ∪ Dp ∪ Dc ∪ De ∪ Dg
  have hcMono {C : ℝ} (hC : 0 ≤ C) (hm : C ≤ Λ) : C * likelihoodScale N ≤ Λ * P :=
    mul_le_mul hm hP (zero_le_one.trans hp1) (hC.trans hm)
  have hNonneg (C : ℝ) (hC : 0 ≤ C) (n : ℕ) : 0 ≤ C * logScale N ^ n :=
    mul_nonneg hC (pow_nonneg (zero_le_one.trans hL) _)
  have hcard := out_long_product_card Ds Dp Dc De Dg (Λ * P)
    (hDs.trans (mul_le_mul_of_nonneg_right hmS hP0)) (hDp.trans (mul_le_mul_of_nonneg_right hmP hP0))
    (hDc.trans (hcMono (hNonneg Cc hCc.le mc) hmC)) (hDe.trans (hcMono (hNonneg Ce hCe.le me) hmE))
    (hDg.trans (hcMono (hNonneg Cg hCg.le mg) hmG))
  refine ⟨D, hcard.trans_eq (by ring), ?_⟩
  intro S hS
  have hsub (Q : Finset (Fin N)) (hQ : Q ⊆ D) : S ⊆ Qᶜ :=
    fun i hi => mem_compl.mpr fun hq => mem_compl.mp (hS hi) (hQ hq)
  have hSs := hsub Ds (by intro i hi; simp [D, hi])
  have hSp := hsub Dp (by intro i hi; simp [D, hi])
  have hSc := hsub Dc (by intro i hi; simp [D, hi])
  have hSe := hsub De (by intro i hi; simp [D, hi])
  have hSg := hsub Dg (by intro i hi; simp [D, hi])
  have hSmallS := out_long_small_mono E I b z Dsᶜ S _ _ hSs le_rfl hH.le hSmall
  have hD0 : 0 ≤ scD N := by unfold scD; positivity
  have ha0 : 0 ≤ a0 I.d N := by unfold a0 charge likelihoodScale; positivity
  refine ⟨out_long_small_mono E I b z S S _ _ subset_rfl hmS hH.le hSmallS,
    contact_prices_restrict I E hE htE hN2 hH b z _ _ hSp _ _ hmP hPrice,
    ?_, inl_ext_mono hmE hH.le (he' z hze), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ((sum_le_sum_of_subset_of_nonneg (erase_subset_erase i hSc)
      (fun l _ _ => le_min zero_le_one (pointwise_Bker_nonneg I htE hH hD b (z i) (z l)))).trans
      (hCap i)).trans hmC
  · intro i hi t hu
    have hu' : t ∈ uIcc (I.from' b) (I.to' b) := by rwa [(price_step_ends ht b).2.2.1]
    exact ((hsBound i t hu').trans (hSharp i (mem_compl.mp (hSe hi)))).trans
      (mul_le_mul_of_nonneg_right hmE (mul_nonneg hH.le ha0))
  · intro u hu i
    exact (hr' z hzr u hu i).trans (mul_le_mul_of_nonneg_right
      (by dsimp [B]; linarith only [hCs, hCf', hCp, hCc, hCe, hCg])
      (mul_nonneg hD0 (Real.rpow_nonneg (zero_le_one.trans hp1) _)))
  · intro hh i hi his t ht
    exact (hf' z hzf hh S hSmallS i hi his t ht).trans (mul_le_mul_of_nonneg_right hmF (mul_nonneg hH.le hD0))
  · exact fun hh i hi l hl => hGap hh i (hSg hi) l (hSg hl)
  · intro hh i hi
    exact (out_long_capr_restrict hN2 I E b z htE hH Dg S hSg (hCapr hh) i hi).trans
      ((by ring : 2 * (Cg * logScale N ^ mg) = (2 * Cg) * logScale N ^ mg).le.trans hmG2)

end ChaosF.Proofs
