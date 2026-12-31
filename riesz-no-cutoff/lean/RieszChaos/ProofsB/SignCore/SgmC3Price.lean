module

public import RieszChaos.ProofsB.SignCore.SgmC3PriceA
public import RieszChaos.ProofsB.SignCore.SgmC3Part

/-! # C3.1, the price and the count (`sgmc3_price`) -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- C3.1 The price and the count, at fixed `N`. -/
theorem sgmc3_price (r m : ℕ) : ∃ (K : ℕ) (C : ℝ≥0∞), C ≠ ⊤ ∧
    ∀ (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 D.T)
      (blocks : Fin r → SignBlock N) (hd : SignBlocksDisjoint blocks) (hM : SgmcMult D blocks)
      (u : Fin r → ℝ) (κ δ₀ : ℝ) (A : ℝ≥0∞) (c : ℝ),
      let β : ℝ := (N : ℝ) ^ κ * (signBPrime D.row N / signH D.row N)
      0 ≤ c → (N : ℝ) * c ≤ 1 → β ≤ 1 → c ≤ β ^ 2 →
      (∀ T' : Finset (Sym2 (Fin N)), T'.card ≤ K → (∀ e ∈ T', ¬ e.IsDiag) →
        Disjoint T' (sgmc3_seed blocks) →
        (SimpleGraph.fromEdgeSet ((T' ∪ sgmc3_seed blocks : Finset (Sym2 (Fin N))) :
          Set (Sym2 (Fin N)))).IsAcyclic →
        (∫⁻ Z, (sgmcSet D κ δ₀ blocks s).indicator
            (fun Z => ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z)) Z *
            ∏ e ∈ T', ENNReal.ofReal (sgmLink D N s κ Z e) ∂productLaw (D.F N) s N) ≤
          A * ENNReal.ofReal c ^ T'.card) →
      (∫⁻ Z in sgmcSet D κ δ₀ blocks s, ENNReal.ofReal
          (sgmcT blocks Z * sgmcV D n blocks s u Z * sgmcP D κ m blocks s Z)
            ∂productLaw (D.F N) s N) ≤ C * A * ENNReal.ofReal β ^ r := by
  obtain ⟨K, C₁, hC₁, hprice⟩ := sgw_price (Fin r) m
  obtain ⟨C₂, hC₂, hcount⟩ := sgt_count (Fin r) K
  refine ⟨K, ENNReal.ofReal C₁ * C₂ *
    (Fintype.card (Finpartition (Finset.univ : Finset (Fin r))) : ℝ≥0∞),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC₂)
      (ENNReal.natCast_ne_top _), ?_⟩
  intro D N hN n s hs blocks hd hM u κ δ₀ A c β hc0 hNc hβ1 hcb hH
  have hβ0 : 0 ≤ β := sgmc3p_beta_nonneg D hN κ
  have hSm : MeasurableSet (sgmcSet D κ δ₀ blocks s) := sgmm_sgmcSet D hN n hs blocks κ δ₀
  have hΨm : Measurable (fun Z : Config N => (sgmcSet D κ δ₀ blocks s).indicator
      (fun Z => ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z)) Z) :=
    Measurable.indicator
      (ENNReal.measurable_ofReal.comp ((sgmm_T blocks hM.1).mul (sgmm_V (s := s) D hN n blocks u)))
      hSm
  -- pointwise bound on the good set
  have hpoint : ∀ Z ∈ sgmcSet D κ δ₀ blocks s,
      ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z * sgmcP D κ m blocks s Z) ≤
        ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z) *
          (ENNReal.ofReal C₁ * ∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
            ENNReal.ofReal β ^ (Q.parts.filter fun E => E.card = 1).card *
              ENNReal.ofReal (sgmc3p_I D K Q blocks κ s Z)) := by
    intro Z hZ
    have hP : sgmcP D κ m blocks s Z ≤ C₁ * ∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
        β ^ (Q.parts.filter fun E => E.card = 1).card * sgmc3p_I D K Q blocks κ s Z := by
      have h := hprice (L := SgtOut fun e => (blocks e).indices)
        (ω := sgmcW₀ D κ blocks s Z) hZ.2 β hβ0
      unfold sgmcP sgmc3p_I
      exact h
    have hC₁' : 0 ≤ C₁ := hC₁
    rw [ENNReal.ofReal_mul (sgmc3p_TV_nonneg D n s blocks u Z)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    calc ENNReal.ofReal (sgmcP D κ m blocks s Z)
        ≤ ENNReal.ofReal (C₁ * ∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
            β ^ (Q.parts.filter fun E => E.card = 1).card * sgmc3p_I D K Q blocks κ s Z) :=
          ENNReal.ofReal_le_ofReal hP
      _ = ENNReal.ofReal C₁ * ENNReal.ofReal (∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
            β ^ (Q.parts.filter fun E => E.card = 1).card * sgmc3p_I D K Q blocks κ s Z) :=
          ENNReal.ofReal_mul hC₁'
      _ = ENNReal.ofReal C₁ * ∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
            ENNReal.ofReal (β ^ (Q.parts.filter fun E => E.card = 1).card *
              sgmc3p_I D K Q blocks κ s Z) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun Q _ =>
            mul_nonneg (pow_nonneg hβ0 _) (sgmc3p_I_nonneg D hN K Q blocks κ s Z)]
      _ = ENNReal.ofReal C₁ * ∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
            ENNReal.ofReal β ^ (Q.parts.filter fun E => E.card = 1).card *
              ENNReal.ofReal (sgmc3p_I D K Q blocks κ s Z) := by
          congr 1
          refine Finset.sum_congr rfl fun Q _ => ?_
          rw [ENNReal.ofReal_mul (pow_nonneg hβ0 _), ENNReal.ofReal_pow hβ0]
  -- the integral over the good set, bounded by the integral of the indicator
  have hmain : ∫⁻ Z in sgmcSet D κ δ₀ blocks s, ENNReal.ofReal
          (sgmcT blocks Z * sgmcV D n blocks s u Z * sgmcP D κ m blocks s Z) ∂productLaw (D.F N) s N ≤
      ∫⁻ Z, (sgmcSet D κ δ₀ blocks s).indicator
          (fun Z => ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z)) Z *
        (ENNReal.ofReal C₁ * ∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
            ENNReal.ofReal β ^ (Q.parts.filter fun E => E.card = 1).card *
              ENNReal.ofReal (sgmc3p_I D K Q blocks κ s Z)) ∂productLaw (D.F N) s N := by
    rw [← lintegral_indicator hSm]
    refine lintegral_mono fun Z => ?_
    by_cases hZ : Z ∈ sgmcSet D κ δ₀ blocks s
    · simp only [Set.indicator_of_mem hZ]
      exact hpoint Z hZ
    · simp [hZ]
  -- the sum over the partitions, by the counting lemma
  have hcnt := hcount (productLaw (D.F N) s N) (fun e => (blocks e).indices)
    (sgmc3p_lam_disj hd) (fun e => sgmc3p_card_le (blocks e)) (sgmc3_seed blocks)
    (sgmc3p_seed_prop blocks) (sgmc3_seed_acyclic blocks hd)
    (fun Z q => sgmLink D N s κ Z q) (fun Z q => sgmc_link_nonneg hN s κ Z q)
    (fun q => sgmm_link D s κ q)
    (fun Z => (sgmcSet D κ δ₀ blocks s).indicator
      (fun Z => ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z)) Z) hΨm A c β
    hc0 hNc hβ0 hβ1 hcb hH
  have hcntQ : ∀ Q : Finpartition (Finset.univ : Finset (Fin r)),
      ∫⁻ Z, (sgmcSet D κ δ₀ blocks s).indicator
          (fun Z => ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z)) Z *
        ENNReal.ofReal (sgmc3p_I D K Q blocks κ s Z) ∂productLaw (D.F N) s N ≤
      C₂ * A * ENNReal.ofReal β ^ (∑ E ∈ Q.parts.filter (fun E => 2 ≤ E.card), E.card) := by
    intro Q
    have h := hcnt Q
    unfold sgmc3p_I
    convert h
    rfl
  have hint : ∫⁻ Z, (sgmcSet D κ δ₀ blocks s).indicator
          (fun Z => ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z)) Z *
        (∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
            ENNReal.ofReal β ^ (Q.parts.filter fun E => E.card = 1).card *
              ENNReal.ofReal (sgmc3p_I D K Q blocks κ s Z)) ∂productLaw (D.F N) s N ≤
      ∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
        ENNReal.ofReal β ^ (Q.parts.filter fun E => E.card = 1).card *
          (C₂ * A * ENNReal.ofReal β ^ (∑ E ∈ Q.parts.filter (fun E => 2 ≤ E.card), E.card)) := by
    calc _ = ∫⁻ Z, ∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
          ENNReal.ofReal β ^ (Q.parts.filter fun E => E.card = 1).card *
            ((sgmcSet D κ δ₀ blocks s).indicator
              (fun Z => ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z)) Z *
              ENNReal.ofReal (sgmc3p_I D K Q blocks κ s Z)) ∂productLaw (D.F N) s N := by
          refine lintegral_congr fun Z => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun Q _ => by ring
      _ = ∑ Q : Finpartition (Finset.univ : Finset (Fin r)), ∫⁻ Z,
          ENNReal.ofReal β ^ (Q.parts.filter fun E => E.card = 1).card *
            ((sgmcSet D κ δ₀ blocks s).indicator
              (fun Z => ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z)) Z *
              ENNReal.ofReal (sgmc3p_I D K Q blocks κ s Z)) ∂productLaw (D.F N) s N := by
          refine lintegral_finsetSum _ fun Q _ => ?_
          exact measurable_const.mul (hΨm.mul
            (ENNReal.measurable_ofReal.comp (sgmc3p_I_meas D K Q blocks κ s)))
      _ = ∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
          ENNReal.ofReal β ^ (Q.parts.filter fun E => E.card = 1).card *
            ∫⁻ Z, (sgmcSet D κ δ₀ blocks s).indicator
              (fun Z => ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z)) Z *
              ENNReal.ofReal (sgmc3p_I D K Q blocks κ s Z) ∂productLaw (D.F N) s N := by
          refine Finset.sum_congr rfl fun Q _ => ?_
          exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      _ ≤ _ := Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left (hcntQ Q) zero_le
  -- assemble
  have hQ : ∀ Q : Finpartition (Finset.univ : Finset (Fin r)),
      ENNReal.ofReal β ^ (Q.parts.filter fun E => E.card = 1).card *
          (C₂ * A * ENNReal.ofReal β ^ (∑ E ∈ Q.parts.filter (fun E => 2 ≤ E.card), E.card))
        = C₂ * A * ENNReal.ofReal β ^ r := by
    intro Q
    calc _ = C₂ * A * (ENNReal.ofReal β ^ (Q.parts.filter fun E => E.card = 1).card *
          ENNReal.ofReal β ^ (∑ E ∈ Q.parts.filter (fun E => 2 ≤ E.card), E.card)) := by ring
      _ = C₂ * A * ENNReal.ofReal β ^
          ((Q.parts.filter fun E => E.card = 1).card +
            ∑ E ∈ Q.parts.filter (fun E => 2 ≤ E.card), E.card) := by rw [pow_add]
      _ = C₂ * A * ENNReal.ofReal β ^ r := by
          rw [sgmc3_part_exp Q, Fintype.card_fin]
  calc ∫⁻ Z in sgmcSet D κ δ₀ blocks s, ENNReal.ofReal
          (sgmcT blocks Z * sgmcV D n blocks s u Z * sgmcP D κ m blocks s Z) ∂productLaw (D.F N) s N
      ≤ ∫⁻ Z, (sgmcSet D κ δ₀ blocks s).indicator
          (fun Z => ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z)) Z *
        (ENNReal.ofReal C₁ * ∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
            ENNReal.ofReal β ^ (Q.parts.filter fun E => E.card = 1).card *
              ENNReal.ofReal (sgmc3p_I D K Q blocks κ s Z)) ∂productLaw (D.F N) s N := hmain
    _ = ENNReal.ofReal C₁ * ∫⁻ Z, (sgmcSet D κ δ₀ blocks s).indicator
          (fun Z => ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z)) Z *
        (∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
            ENNReal.ofReal β ^ (Q.parts.filter fun E => E.card = 1).card *
              ENNReal.ofReal (sgmc3p_I D K Q blocks κ s Z)) ∂productLaw (D.F N) s N := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun Z => by ring
    _ ≤ ENNReal.ofReal C₁ * ∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
          ENNReal.ofReal β ^ (Q.parts.filter fun E => E.card = 1).card *
            (C₂ * A * ENNReal.ofReal β ^ (∑ E ∈ Q.parts.filter (fun E => 2 ≤ E.card), E.card)) :=
          mul_le_mul_of_nonneg_left hint zero_le
    _ = (ENNReal.ofReal C₁ * C₂ *
          (Fintype.card (Finpartition (Finset.univ : Finset (Fin r))) : ℝ≥0∞)) * A *
          ENNReal.ofReal β ^ r := by
          rw [Finset.sum_congr rfl fun Q _ => hQ Q, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          ring

end RieszChaos.ProofsB
