module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.TrpCtr
public import ChaosF.Section4.Proofs.TrpCtrU
public import ChaosF.Section4.Proofs.TrpCtrV
public import ChaosF.Section4.Proofs.TrpMeanKerA
public import ChaosF.Section4.Proofs.TrpTop
public import ChaosF.Section4.Proofs.TrpPassTop
public import ChaosF.Section4.Proofs.PriceExteriorUniformFinal
public import ChaosF.Section4.Proofs.TrpCtrW
public import ChaosF.Section4.Proofs.TrpCtrX
public import ChaosF.Section4.Proofs.TrpCtrY

/-! # `triple_sum_test`, the centred part: assembly of `TrpCentredStmt` (helper lemmas in `TrpCtrW`, `TrpCtrX`, `TrpCtrY`) -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal

/-- **The centred part**: the statement `TrpCentredStmt`, assembled from (a)…(f) and the cited pieces. -/
theorem trp_centred_stmt (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a CK : ℝ) (ha : 0 < a) (hC : 0 ≤ CK) :
    TrpCentredStmt χ T pad Cf cf a CK := by
  obtain ⟨η, hηpos, N₀c, hcenN⟩ := trp_cen (a + 2) (20000 * eta) (100315 * eta) (by linarith)
    (by unfold eta; norm_num) (by unfold eta; norm_num)
  obtain ⟨η₁, hη₁def⟩ : ∃ η₁ : ℝ, η₁ = min η 1 := ⟨_, rfl⟩
  have hη₁pos : 0 < η₁ := by rw [hη₁def]; exact lt_min hηpos one_pos
  have hη₁le : η₁ ≤ η := by rw [hη₁def]; exact min_le_left _ _
  have hη₁1 : η₁ ≤ 1 := by rw [hη₁def]; exact min_le_right _ _
  obtain ⟨Ct, hCt, mt, N₀t, ht⟩ := trp_tests χ hχ T pad Cf cf (a + 1 + 1) CK (by linarith) hC
  obtain ⟨Ce, hCe, me, N₀e, he⟩ := trp_ext χ hχ T pad Cf cf (a + 1 + 1) (by linarith)
  obtain ⟨C3, hC3, m3, N₀3, h3⟩ := trp_ext χ hχ T pad Cf cf (a + 3) (by linarith)
  obtain ⟨Cs, hCs, ms, N₀s, hs⟩ := trp_sup χ hχ T pad Cf cf CK hC
  obtain ⟨Cm, hCm, N₀m, hm⟩ := trp_meanK χ hχ T pad Cf cf CK hC
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = max (max mt me) (max m3 ms) := ⟨_, rfl⟩
  obtain ⟨Cb, hCb_def⟩ : ∃ Cb : ℝ, Cb = Ct + Ce + C3 + Cs + Cm + 1 := ⟨_, rfl⟩
  have hCb1 : 1 ≤ Cb := by rw [hCb_def]; linarith
  have hCbt : Ct ≤ Cb := by rw [hCb_def]; linarith
  have hCbe : Ce ≤ Cb := by rw [hCb_def]; linarith
  have hCb3 : C3 + Ce ≤ Cb := by rw [hCb_def]; linarith
  have hCbm : Cm ≤ Cb := by rw [hCb_def]; linarith
  have hmt : mt ≤ m := by rw [hm_def]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hme : me ≤ m := by rw [hm_def]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hm3 : m3 ≤ m := by rw [hm_def]; exact (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨Ct + Ce, by linarith, m, ?_⟩
  intro C' m'
  obtain ⟨N₀A, hA⟩ := ctr_c a η₁ ha.le hη₁pos hη₁1 C' m'
  obtain ⟨N₀z, hz⟩ := ctr_z η₁ hη₁pos hη₁1
  obtain ⟨N₀L, hL⟩ := trp_num_final ms Cs
  obtain ⟨N₀num, hnum⟩ := ctr_num Cb m
  refine ⟨η₁ / 2, half_pos hη₁pos, N₀c + N₀t + N₀e + N₀3 + N₀s + N₀m + N₀num + N₀A + N₀z + N₀L
    + ⌈Cm⌉₊ + ⌈32 + 2 * Cf⌉₊ + 2, ?_⟩
  intro E hE hT N hN hN2 I back K g H
  have hNc : N₀c ≤ N := by omega
  have hNt : N₀t ≤ N := by omega
  have hNe : N₀e ≤ N := by omega
  have hN3 : N₀3 ≤ N := by omega
  have hNs : N₀s ≤ N := by omega
  have hNm : N₀m ≤ N := by omega
  have hNnum : N₀num ≤ N := by omega
  have hNA : N₀A ≤ N := by omega
  have hNz : N₀z ≤ N := by omega
  have hNL : N₀L ≤ N := by omega
  have hceilm : ⌈Cm⌉₊ ≤ N := by omega
  have hceilb : ⌈32 + 2 * Cf⌉₊ ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hβ := hE.beta
  have hβ1 : 2 / 5 < E.β := by have := hβ.1; linarith
  have hβ2 : E.β ≤ 739 / 1000 := hβ.2
  have htE : I.InTime E.T := by rw [hT]; exact H.time
  have hεf := trp_eps_facts hβ (by omega : 1 ≤ N)
  have hI : I.h = scH N := H.inner.1
  have hscpos : 0 < scH N := by rw [trp_scH_eq]; exact Real.rpow_pos_of_pos (by linarith) _
  have hh : 0 < I.h := by rw [hI]; exact hscpos
  have hbig : 32 + 2 * Cf ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceilb)
  have hCmN : Cm ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceilm)
  have hp1 : 1 ≤ likelihoodScale N := by
    rw [trp_LS_eq]; exact Real.one_le_rpow hN1 (by unfold eta; norm_num)
  have hL1 : (1 : ℝ) ≤ logScale N := (trp_logScale_bounds hN2).1
  have hLm : (1 : ℝ) ≤ logScale N ^ m := one_le_pow₀ hL1
  have hLm0 : 0 ≤ logScale N ^ m := by linarith
  have hLmt : logScale N ^ mt ≤ logScale N ^ m := pow_le_pow_right₀ hL1 hmt
  have hLme : logScale N ^ me ≤ logScale N ^ m := pow_le_pow_right₀ hL1 hme
  have hL3 : logScale N ^ m3 ≤ logScale N ^ m := pow_le_pow_right₀ hL1 hm3
  have hLs : Cs * logScale N ^ ms ≤ N := by
    have h1 := hL N hNL hN2
    have h2 : (N : ℝ) ^ (3825 * eta) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by unfold eta; norm_num)
    rw [Real.rpow_one] at h2
    linarith
  -- the constant `L` of the colour bounds
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, L = Cb * logScale N ^ m := ⟨_, rfl⟩
  have hC3b : C3 ≤ Cb := by linarith
  have hL1' : 1 ≤ L := by rw [hL_def]; exact one_le_mul_of_one_le_of_one_le hCb1 hLm
  have hL0 : 0 ≤ L := by linarith
  have hCt_L : Ct * logScale N ^ mt ≤ L := by
    rw [hL_def]; exact mul_le_mul hCbt hLmt (pow_nonneg (by linarith) _) (by linarith)
  have hCe_L : Ce * logScale N ^ me ≤ L := by
    rw [hL_def]; exact mul_le_mul hCbe hLme (pow_nonneg (by linarith) _) (by linarith)
  have hC3_L : C3 * logScale N ^ m3 ≤ L := by
    rw [hL_def]; exact mul_le_mul hC3b hL3 (pow_nonneg (by linarith) _) (by linarith)
  have hCm_L : Cm ≤ L := by
    rw [hL_def]; exact hCbm.trans (le_mul_of_one_le_right (by linarith) hLm)
  have hC3e_L : C3 * logScale N ^ m3 + Ce * logScale N ^ me ≤ L := by
    have e1 : C3 * logScale N ^ m3 ≤ C3 * logScale N ^ m := mul_le_mul_of_nonneg_left hL3 hC3.le
    have e2 : Ce * logScale N ^ me ≤ Ce * logScale N ^ m := mul_le_mul_of_nonneg_left hLme hCe.le
    have e3 : (C3 + Ce) * logScale N ^ m ≤ Cb * logScale N ^ m := mul_le_mul_of_nonneg_right hCb3 hLm0
    have e4 : (C3 + Ce) * logScale N ^ m = C3 * logScale N ^ m + Ce * logScale N ^ m := by ring
    rw [hL_def]; linarith
  -- the tests and the exterior bounds
  obtain ⟨Gt, hGt, hZt⟩ := ht E hE hT N hNt hN2 I back K g H
  obtain ⟨Ge, hGe, hZe⟩ := he E hE hT N hNe hN2 I H.inner H.time back Finset.univ
  have hext : ∀ c : Fin N → Bool, ∃ G : Set (Config N),
      SampleGood (a + 3) 1 (RepulsiveChaos.productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G,
        (∑ i, priceExtS I E χ (Step.dFlat N) back (priceFirst c) Z i ^ 2 ≤ C3 * logScale N ^ m3 * I.h) ∧
        (∀ i, priceExtS I E χ (iv_r N) back (priceFirst c) Z i ≤
          C3 * logScale N ^ m3 * I.h * a0 (Step.dFlat N) N) := by
    intro c
    obtain ⟨G, hG, hZ⟩ := h3 E hE hT N hN3 hN2 I H.inner H.time back (priceFirst c)
    exact ⟨G, hG, fun Z hZG => ⟨(hZ Z hZG).1, (hZ Z hZG).2.1⟩⟩
  have hprob : IsProbabilityMeasure (RepulsiveChaos.productLaw E.f (I.from' back) N) := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N => RepulsiveChaos.markLaw E.f (I.from' back))
    haveI := (dns_markLaw_facts hE.data.toDensData _ (trp_from_padded hE I htE back)).1
    infer_instance
  obtain ⟨Gev, hGev, hZev⟩ := ctr_event I E χ K back g a η₁ (20000 * eta) (100315 * eta)
    ((N : ℝ) ^ (100315 * eta + η₁)) (C3 * logScale N ^ m3 * I.h)
    (C3 * logScale N ^ m3 * I.h * a0 (Step.dFlat N) N)
    ⌊|C'| * logScale N ^ m' * likelihoodScale N⌋₊ hp1 hprob (hA N hNA hN2)
    (fun c D => ctr_a hη₁pos hη₁le ha (hcenN N hNc) hE hT H hχ hN2 hbig c D) hext
  have hGte : SampleGood (a + 1) 1 (RepulsiveChaos.productLaw E.f (I.from' back) N) (Gt ∩ Ge) :=
    trp_sample_inter (a + 1) hGt hGe hp1
  refine ⟨Gev ∩ (Gt ∩ Ge), trp_sample_inter a hGev hGte hp1, ?_⟩
  intro Z hZ
  obtain ⟨hZev1, hZte⟩ := hZ
  obtain ⟨hZt1, hZe1⟩ := hZte
  obtain ⟨Dt, hDt_card, hDt⟩ := hZt Z hZt1
  obtain ⟨_, _, De, hDe_card, hDe⟩ := hZe Z hZe1
  obtain ⟨Bd, hBd_card, hBd⟩ := hZev Z hZev1
  refine ⟨Dt ∪ De, ?_, ?_⟩
  · have hC1 : Ct * logScale N ^ mt * likelihoodScale N ≤ Ct * logScale N ^ m * likelihoodScale N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLmt hCt.le) (by linarith)
    have hC2 : Ce * logScale N ^ me * likelihoodScale N ≤ Ce * logScale N ^ m * likelihoodScale N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLme hCe.le) (by linarith)
    have hcard : ((Dt ∪ De).card : ℝ) ≤ (Dt.card : ℝ) + (De.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Dt De
    have hsplit : (Ct + Ce) * logScale N ^ m * likelihoodScale N
        = Ct * logScale N ^ m * likelihoodScale N + Ce * logScale N ^ m * likelihoodScale N := by ring
    calc ((Dt ∪ De).card : ℝ) ≤ (Dt.card : ℝ) + (De.card : ℝ) := hcard
      _ ≤ Ct * logScale N ^ mt * likelihoodScale N + Ce * logScale N ^ me * likelihoodScale N :=
          add_le_add hDt_card hDe_card
      _ ≤ Ct * logScale N ^ m * likelihoodScale N + Ce * logScale N ^ m * likelihoodScale N :=
          add_le_add hC1 hC2
      _ = (Ct + Ce) * logScale N ^ m * likelihoodScale N := hsplit.symm
  · intro D hD hDc
    have hDt' : Dt ⊆ D := subset_trans Finset.subset_union_left hD
    have hDe' : De ⊆ D := subset_trans Finset.subset_union_right hD
    have hdcard : D.card ≤ ⌊|C'| * logScale N ^ m' * likelihoodScale N⌋₊ := by
      apply Nat.le_floor
      have hC'abs : C' ≤ |C'| := le_abs_self C'
      have hp0 : 0 ≤ likelihoodScale N := by linarith
      have hLm'0 : 0 ≤ logScale N ^ m' := pow_nonneg (by linarith) _
      have h1 : C' * logScale N ^ m' * likelihoodScale N ≤ |C'| * logScale N ^ m' * likelihoodScale N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC'abs hLm'0) hp0
      have h2 : (D.card : ℝ) ≤ C' * logScale N ^ m' * likelihoodScale N := hDc
      linarith
    set D₀ : Finset (Fin N) := Dt ∪ De with hD₀def
    have hD₀ : D₀ ⊆ D := Finset.union_subset hDt' hDe'
    have hDt₀ : Dt ⊆ D₀ := Finset.subset_union_left
    have hDe₀ : De ⊆ D₀ := Finset.subset_union_right
    have hW0 : 0 ≤ trpW I E := trp_W_nonneg hβ (by omega) I hh.le
    have hV0 : ∀ z z', 0 ≤ trpV I E χ K back g z z' := fun z z' => trp_V_nonneg hh.le z z'
    have hG0 : ∀ z z', 0 ≤ trpGram I E χ K back g z z' := by
      intro z z'
      unfold trpGram
      exact mul_nonneg (by positivity) (integral_nonneg fun u => mul_nonneg (hV0 _ _) (hV0 _ _))
    have hq0 : 0 ≤ |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) :=
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hεf.1.le _)
    obtain ⟨D₁, hD1⟩ : ∃ D₁ : ℝ, D₁ = L * |charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) :=
      ⟨_, rfl⟩
    obtain ⟨W₂, hW2⟩ : ∃ W₂ : ℝ, W₂ = L * N * trpW I E * D₁ := ⟨_, rfl⟩
    have hν := ctr_nu I htE
    have hDm : ∀ z, I.h * ∫ t, (∫ w, ‖trpM I E χ K back g t z w‖ ∂(RepulsiveChaos.markLaw E.f (I.from' back)))
        ∂(trpNu I) ≤ D₁ := by
      intro z
      rw [hD1]
      exact ctr_d0 Cm L hCm.le hCm_L hh.le hq0
        (fun t z => hm E hE hT N hNm hN2 I back K g H t z) hν z
    have hrow : ∀ i, ∑ l ∈ (Finset.univ \ D₀).erase i, trpV I E χ K back g (Z i) (Z l) ≤ L * trpW I E := by
      intro i
      have hsub : (Finset.univ \ D₀).erase i ⊆ (Finset.univ \ Dt).erase i :=
        Finset.erase_subset_erase i (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hDt₀)
      calc ∑ l ∈ (Finset.univ \ D₀).erase i, trpV I E χ K back g (Z i) (Z l)
          ≤ ∑ l ∈ (Finset.univ \ Dt).erase i, trpV I E χ K back g (Z i) (Z l) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => hV0 _ _)
        _ ≤ Ct * logScale N ^ mt * trpW I E := (hDt i).1
        _ ≤ L * trpW I E := mul_le_mul_of_nonneg_right hCt_L hW0
    have hgram : ∀ i, ∑ l ∈ D₀ᶜ, trpGram I E χ K back g (Z i) (Z l) ≤ W₂ := by
      intro i
      have hsub : D₀ᶜ ⊆ Dtᶜ := Finset.compl_subset_compl.2 hDt₀
      have hstep : ∑ l ∈ D₀ᶜ, trpGram I E χ K back g (Z i) (Z l)
          ≤ ∑ l ∈ Dtᶜ, trpGram I E χ K back g (Z i) (Z l) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => hG0 _ _)
      have hK : 0 ≤ (N : ℝ) * trpW I E * (|charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ))) := by
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hW0)
          (mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (Real.rpow_nonneg hεf.1.le _))
      have hk : Ct * logScale N ^ mt ≤ L * L := hCt_L.trans (le_mul_of_one_le_right hL0 hL1')
      have hc : Ct * logScale N ^ mt * N * trpW I E * (|charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)))
          ≤ L * N * trpW I E * D₁ := by
        rw [hD1]
        calc Ct * logScale N ^ mt * N * trpW I E * (|charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)))
            = (Ct * logScale N ^ mt) * ((N : ℝ) * trpW I E * (|charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)))) := by
              ring
          _ ≤ (L * L) * ((N : ℝ) * trpW I E * (|charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)))) :=
              mul_le_mul_of_nonneg_right hk hK
          _ = L * N * trpW I E * (L * |charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ))) := by ring
      rw [hW2]
      exact hstep.trans ((hDt i).2.trans hc)
    -- the colourings
    have hgood : ∀ c ∉ Bd, |∑ j ∈ Dᶜ.filter (fun j => c j = false), ctrX I E χ K back g c Dᶜ Z j|
        ≤ I.h * (N : ℝ) ^ (100315 * eta - η₁) := by
      intro c hc
      obtain ⟨hcI, hsq, hA0⟩ := hBd c hc
      have hEe : ∀ i, i ∉ D₀ → priceExtS I E χ (Step.dFlat N) back (priceFirst c) Z i ≤
          priceExtS I E χ (iv_r N) back (priceFirst c) Z i +
            Ce * logScale N ^ me * I.h * a0 (Step.dFlat N) N :=
        fun i hi => hDe i (fun h => hi (hDe₀ h)) (priceFirst c)
      have ha0 : 0 ≤ a0 (Step.dFlat N) N := trp_a0_nonneg hN2
      have hQ0 : C3 * logScale N ^ m3 * I.h ≤ L * I.h :=
        mul_le_mul_of_nonneg_right hC3_L hh.le
      have hV : C3 * logScale N ^ m3 * I.h * a0 (Step.dFlat N) N
          + Ce * logScale N ^ me * I.h * a0 (Step.dFlat N) N ≤ L * I.h * a0 (Step.dFlat N) N := by
        have := mul_le_mul_of_nonneg_right hC3e_L (mul_nonneg hh.le ha0)
        calc _ = (C3 * logScale N ^ m3 + Ce * logScale N ^ me) * (I.h * a0 (Step.dFlat N) N) := by ring
          _ ≤ L * (I.h * a0 (Step.dFlat N) N) := this
          _ = L * I.h * a0 (Step.dFlat N) N := by ring
      obtain ⟨hn1, hn2⟩ := hnum E N hNnum (rfl) hβ1 hβ2 I hI
      have hn1' : (L * I.h * a0 (Step.dFlat N) N) * (L * trpW I E + N * D₁)
          ≤ I.h * (N : ℝ) ^ (-(20000 * eta)) := by
        rw [hD1, hL_def]; exact hn1
      have hn2' : (L * I.h) * (L * N * trpW I E * D₁ + 3 * (N : ℝ) ^ 2 * D₁ ^ 2)
          ≤ (N : ℝ) ^ (100315 * eta - 20000 * eta) * I.h ^ 2 := by
        rw [hD1, hL_def]; exact hn2
      have hpre := ctr_d hE hT H hN2 hbig hχ c D D₀ hD₀ Z L
        (C3 * logScale N ^ m3 * I.h * a0 (Step.dFlat N) N)
        (Ce * logScale N ^ me * I.h * a0 (Step.dFlat N) N) (C3 * logScale N ^ m3 * I.h) D₁ W₂
        hQ0 hV hD1 hW2 hrow hgram hDm hsq hA0 hEe hn1' hn2'
      have hdc : D.card ≤ ⌊|C'| * logScale N ^ m' * likelihoodScale N⌋₊ := hdcard
      exact (hcI D hdc hpre.1 hpre.2).le
    -- the average over the colourings
    have hall : ∀ c, |∑ j ∈ Dᶜ.filter (fun j => c j = false), ctrX I E χ K back g c Dᶜ Z j|
        ≤ I.h * (N : ℝ) ^ 40 := by
      intro c
      have hCq : Cm * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) ≤ N := by
        calc Cm * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))
            = Cm * (|charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) := by ring
          _ ≤ Cm * 1 := mul_le_mul_of_nonneg_left (ctr_qeps hβ hN2) hCm.le
          _ ≤ N := by linarith
      exact ctr_f hE hT H hN2 hbig hχ Cs Cm ms hCs.le hCm.le
        (fun z z' => hs E hE hT N hNs hN2 I back K g H z z') hLs
        (fun t z => hm E hE hT N hNm hN2 I back K g H t z) hCq Dᶜ c Z
    have he' := ctr_e (back := back) hE hT H hN2 hbig hχ Dᶜ Z
    rw [he']
    have hfin := ctr_average (fun c => ∑ j ∈ Dᶜ.filter (fun j => c j = false), ctrX I E χ K back g c Dᶜ Z j)
      Bd (I.h * (N : ℝ) ^ (100315 * eta - η₁)) (I.h * (N : ℝ) ^ 40) (2 * Real.exp (-likelihoodScale N))
      (mul_nonneg hh.le (Real.rpow_nonneg (by linarith) _))
      (mul_nonneg hh.le (pow_nonneg (by linarith) _))
      hgood hall hBd_card
    rw [← hI]
    exact hfin.trans (hz N hNz I.h hh.le)

end ChaosF.Proofs
