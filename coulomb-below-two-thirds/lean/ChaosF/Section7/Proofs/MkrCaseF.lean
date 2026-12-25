module

public import ChaosF.Section7.Proofs.MkrCaseE
public import ChaosF.Section6.Proofs.OffsetsToProduct

/-! # Probability assembly of the marker case (J5c, part F)

`mkr_case_assemble`: for one `A` and one `m₁`, with the matching data of `marker_matchings` at radius `A + 4`,
the marker difference is bounded outside probability `exp(-a L)` under the product law. -/

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set S6
open scoped ENNReal

theorem mkr_case_assemble (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ)
    (hA : 20 ≤ A) (m₁ : ℕ) (hA4 : 20 ≤ A + 4)
    (H1 : ∀ (C : ℝ) (m : ℕ), MarkerMeanInput P Bs T pad Cf cf hP (A+4) hA4 C m)
    (H2 : ∀ (C : ℝ) (m : ℕ), MarkerRestoreInput P Bs T pad Cf cf hP (A+4) hA4 C m)
    (H3 : ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
        ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => F.hatLaw N s) G ∧ ∀ Zh ∈ G,
          ∃ S ⊆ F.canon s Zh (A+4) m₁, F.Coarse s Zh (A+4) (C * logScale N ^ m) S ∧
          ∃ K : ℕ, (K : ℝ) ≤ C * logScale N ^ m ∧ ∃ (n : Fin K → ℕ) (M : ∀ r, Fin (n r) → Fin N × Fin N)
            (w : ∀ r, Fin (n r) → Fin N), (∀ r, MarkMatch F s (A+4) (C * logScale N ^ m) Zh S t₁ t₂ a' h' (M r) (w r)) ∧
            ∀ i ∈ S, ∀ j ∈ S, i < j → F.Cand s Zh (A+4) (Icc t₁ t₂) i j →
              (∃ k, k ≠ i ∧ k ≠ j ∧ (MarkEnc F s Zh h' i k ∨ MarkEnc F s Zh h' j k)) →
              ∃! p : (r : Fin K) × Fin (n r), M p.1 p.2 = (i, j) ∨ M p.1 p.2 = (j, i)) :
    ∀ a₀ : ℝ, 0 < a₀ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
        ∃ G : Set (Config N), SampleGood a₀ 1 (productLaw F.E.f s N) G ∧ ∀ Z ∈ G,
          |F.PiC A m₁ s Z E₁ (Icc t₁ t₂) - F.PiC A m₁ s Z E₂ (Icc t₁ t₂)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * h₀) := by
  by_cases hpad : 0 < pad
  swap
  · intro a₀ _
    exact ⟨1, one_pos, 0, fun F N s _ h => (hpad h.env.data.pad_pos).elim⟩
  intro a₀ ha₀
  obtain ⟨C, hC, m, N₁, hH⟩ := H3 (a₀ + 2) (by linarith)
  obtain ⟨c₁, hc₁, N₂, hT⟩ := mkr_match_tail P hP Bs T pad Cf cf (A+4) hA4 C m (a₀ + 2 + 1) (by linarith)
    (H1 C m) (H2 C m)
  obtain ⟨Co, hCo, N₃, hdet⟩ := mkr_det P hP Bs T pad Cf cf A hA m₁
  obtain ⟨c', hc', _, N₄, hmar⟩ := mkr_margin Co C hCo hC m c₁ hc₁
  obtain ⟨N₅, hoff⟩ := ChaosF.Proofs.offsets_to_product_proof P hP Bs T pad Cf cf
  obtain ⟨_, _, N₆, hden⟩ := ChaosF.Proofs.offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨N₇, _⟩ := mkr_scales_small Cf
  obtain ⟨N₈, hpadN⟩ := ChaosF.Proofs.cap_small_power (100194*eta) (pad/2) (by unfold eta; norm_num)
    (half_pos hpad)
  refine ⟨c', hc', max (max (max (max N₁ N₂) (max N₃ N₄)) (max (max N₅ N₆) (max N₇ N₈))) 1, ?_⟩
  intro F N s hN h E₁ E₂ t₁ t₂ a' h' α h₀ hcase
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨⟨hNa, hNb⟩, ⟨hNc, hNd⟩⟩, ⟨⟨hNe, hNf⟩, ⟨hNg, hNh⟩⟩⟩, hN1⟩ := hN
  have hx1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN1
  have hx0 : (0:ℝ) < (N:ℝ) := by linarith
  have hFP : F.P.Ok := h.prof ▸ hP
  have hβ := h.env.beta
  obtain ⟨Gh, hGhS, hGhW⟩ := hH F N s hNa h E₁ E₂ t₁ t₂ a' h' α h₀ hcase
  obtain ⟨_, hprob, hunit, _⟩ := hden F N s hNf h
  have hpadN' : scTau N ≤ pad/2 := by
    have hh := hpadN N hNh
    unfold scTau powScale; convert hh using 1; congr 1; push_cast; ring
  obtain ⟨⟨h₁, _, h₃⟩, hE₁, hE₂⟩ := mkr_case_bounds P hP h.mem.2 hcase
  have hLpos : 0 < likelihoodScale N := by
    unfold likelihoodScale eta; exact Real.rpow_pos_of_pos hx0 _
  have hh0 := mkr_h0_lower hcase hN1
  have hh0pos : 0 < h₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hh0
  have hLh : 0 < likelihoodScale N * h₀ := mul_pos hLpos hh0pos
  have hS0 := mkr_sstar F.E N hN1 hβ
  obtain ⟨Qt, hQt⟩ : ∃ Qt : Config N → Prop, ∀ Z, Qt Z ↔
      |F.PiC A m₁ s Z E₁ (Icc t₁ t₂) - F.PiC A m₁ s Z E₂ (Icc t₁ t₂)| ≤ (N : ℝ) ^ (-c') * (likelihoodScale N * h₀) :=
    ⟨_, fun _ => Iff.rfl⟩
  have hm1 := mkr_pi_meas P hP Bs T pad Cf cf A s h hpadN' m₁ E₁ hE₁ t₁ t₂ h₁ h₃
  have hm2 := mkr_pi_meas P hP Bs T pad Cf cf A s h hpadN' m₁ E₂ hE₂ t₁ t₂ h₁ h₃
  have hQset : {Z : Config N | Qt Z} = {Z : Config N |
      |F.PiC A m₁ s Z E₁ (Icc t₁ t₂) - F.PiC A m₁ s Z E₂ (Icc t₁ t₂)| ≤ (N : ℝ) ^ (-c') * (likelihoodScale N * h₀)} := by
    ext Z; exact hQt Z
  have hQ : MeasurableSet {Z : Config N | Qt Z} := by
    rw [hQset]
    exact measurableSet_le ((hm1.sub hm2).abs) measurable_const
  have hshift : Measurable (fun x : Config N × (Fin N → Pos) => shift x.1 x.2) := by
    apply Measurable.of_eval
    intro l
    have e1 := (measurable_pi_apply l).comp (measurable_fst : Measurable (Prod.fst : Config N × (Fin N → Pos) → Config N))
    have e2 := (measurable_pi_apply l).comp (measurable_snd : Measurable (Prod.snd : Config N × (Fin N → Pos) → Fin N → Pos))
    exact ((measurable_fst.comp e1).sub ((measurable_const (a := scRf N)).smul e2)).prodMk (measurable_snd.comp e1)
  have hOff : F.OffGood N s (a₀ + 2) (fun Zh ξ => Qt (shift Zh ξ)) := by
    refine ⟨{x | Qt (shift x.1 x.2)}, hshift hQ, fun _ hx => hx, Gh, hGhS.1, ?_, ?_⟩
    · simpa only [one_mul] using hGhS.2
    · intro Zh hZh
      obtain ⟨S, hS, hCr, K, hK, n, M, w, hM, hcov⟩ := hGhW Zh hZh
      letI : ∀ l : Fin N, IsProbabilityMeasure (F.offLaw N s (Zh l)) := fun l => hprob (Zh l)
      let μ := Measure.pi (fun l : Fin N => F.offLaw N s (Zh l))
      have hD : μ {ξ : Fin N → Pos | ¬ ∀ l, ‖ξ l‖ ≤ 1} = 0 := by
        apply ae_iff.mp
        rw [ae_all_iff]
        intro l
        have hmap := measurePreserving_eval (fun l : Fin N => F.offLaw N s (Zh l)) l
        rw [← ae_map_iff hmap.measurable.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const),
          hmap.map_eq, ae_iff]
        simpa only [not_le] using hunit (Zh l)
      obtain ⟨B, hB⟩ : ∃ B : Fin K → Set (Fin N → Pos), ∀ r, B r = {ξ : Fin N → Pos |
          (N:ℝ) ^ (-c₁) * (likelihoodScale N * h₀) <
            |∑ e, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) (M r) ξ {e} (mkrOm (M r) ξ) e|} := ⟨_, fun _ => rfl⟩
      have hsub : {ξ : Fin N → Pos | (Zh, ξ) ∉ {x : Config N × (Fin N → Pos) | Qt (shift x.1 x.2)}} ⊆
          {ξ : Fin N → Pos | ¬ ∀ l, ‖ξ l‖ ≤ 1} ∪ ⋃ r : Fin K, B r := by
        intro ξ hξ
        change ¬ Qt (shift Zh ξ) at hξ
        by_contra hcon
        have hu : ∀ l, ‖ξ l‖ ≤ 1 := by
          by_contra hcontra
          exact hcon (Or.inl hcontra)
        have hr : ∀ r : Fin K, |∑ e, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) (M r) ξ {e} (mkrOm (M r) ξ) e| ≤
            (N:ℝ) ^ (-c₁) * (likelihoodScale N * h₀) := by
          intro r
          by_contra hr
          exact hcon (Or.inr (mem_iUnion.mpr ⟨r, by rw [hB r]; exact not_le.mp hr⟩))
        apply hξ
        rw [hQt]
        have hdt := hdet F N s hNc h Zh ξ hu E₁ E₂ t₁ t₂ a' h' α h₀ hcase (C * logScale N ^ m) S hS hCr K n M w hM hcov
        have hτ0 : 0 ≤ (N:ℝ) ^ (-c₁) * (likelihoodScale N * h₀) :=
          mul_nonneg (Real.rpow_nonneg hx0.le _) hLh.le
        have hsumK : ∑ r : Fin K, |∑ e, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) (M r) ξ {e} (mkrOm (M r) ξ) e| ≤
            (K:ℝ) * ((N:ℝ) ^ (-c₁) * (likelihoodScale N * h₀)) := by
          calc _ ≤ ∑ r : Fin K, ((N:ℝ) ^ (-c₁) * (likelihoodScale N * h₀)) := Finset.sum_le_sum fun r _ => hr r
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        obtain ⟨hA1, hA2, hA3⟩ := hmar N hNd
        have hΛ0 : 0 ≤ C * logScale N ^ m := le_trans (Nat.cast_nonneg K) hK
        have e2 : 2 * Co * (C * logScale N ^ m) * sStar2 F.E N ≤
            2 * Co * (C * logScale N ^ m) * (N:ℝ) ^ (-0.261:ℝ) :=
          mul_le_mul_of_nonneg_left hS0 (mul_nonneg (by linarith) hΛ0)
        have e4 : (1/2) * (N:ℝ) ^ (-c') * (N:ℝ) ^ (-0.26088:ℝ) ≤ (1/2) * (N:ℝ) ^ (-c') * h₀ :=
          mul_le_mul_of_nonneg_left hh0 (by positivity)
        have hdetN : 2 * Co * ((C * logScale N ^ m) * likelihoodScale N) * sStar2 F.E N ≤
            (1/2) * (N:ℝ) ^ (-c') * (likelihoodScale N * h₀) := by
          calc 2 * Co * ((C * logScale N ^ m) * likelihoodScale N) * sStar2 F.E N
              = likelihoodScale N * (2 * Co * (C * logScale N ^ m) * sStar2 F.E N) := by ring
            _ ≤ likelihoodScale N * ((1/2) * (N:ℝ) ^ (-c') * h₀) :=
                mul_le_mul_of_nonneg_left (e2.trans (hA2.trans e4)) hLpos.le
            _ = (1/2) * (N:ℝ) ^ (-c') * (likelihoodScale N * h₀) := by ring
        have hKτ : (K:ℝ) * ((N:ℝ) ^ (-c₁) * (likelihoodScale N * h₀)) ≤
            (1/2) * (N:ℝ) ^ (-c') * (likelihoodScale N * h₀) := by
          calc (K:ℝ) * ((N:ℝ) ^ (-c₁) * (likelihoodScale N * h₀))
              ≤ (C * logScale N ^ m) * ((N:ℝ) ^ (-c₁) * (likelihoodScale N * h₀)) :=
                mul_le_mul_of_nonneg_right hK hτ0
            _ = (C * logScale N ^ m * (N:ℝ) ^ (-c₁)) * (likelihoodScale N * h₀) := by ring
            _ ≤ (1/2) * (N:ℝ) ^ (-c') * (likelihoodScale N * h₀) :=
                mul_le_mul_of_nonneg_right hA3 hLh.le
        linarith [hdt, hsumK, hdetN, hKτ]
      have hT' : ∀ r : Fin K, μ (B r) ≤ ENNReal.ofReal (Real.exp (-(a₀ + 2 + 1) * likelihoodScale N)) := by
        intro r
        rw [hB r]
        exact hT F N s hNb h E₁ E₂ t₁ t₂ a' h' α h₀ hcase Zh S hCr (n r) (M r) (w r) (hM r)
      obtain ⟨hA1, _, _⟩ := hmar N hNd
      have hKexp : (K:ℝ) ≤ Real.exp (likelihoodScale N) := hK.trans hA1
      have hexpE : Real.exp (likelihoodScale N) * Real.exp (-(a₀ + 2 + 1) * likelihoodScale N) =
          Real.exp (-(a₀ + 2) * likelihoodScale N) := by
        rw [← Real.exp_add]; congr 1; ring
      calc μ {ξ : Fin N → Pos | (Zh, ξ) ∉ {x : Config N × (Fin N → Pos) | Qt (shift x.1 x.2)}}
          ≤ μ ({ξ : Fin N → Pos | ¬ ∀ l, ‖ξ l‖ ≤ 1} ∪ ⋃ r : Fin K, B r) := measure_mono hsub
        _ ≤ μ {ξ : Fin N → Pos | ¬ ∀ l, ‖ξ l‖ ≤ 1} + μ (⋃ r : Fin K, B r) := measure_union_le _ _
        _ ≤ 0 + ∑ r : Fin K, μ (B r) := add_le_add (le_of_eq hD) (measure_iUnion_fintype_le _ _)
        _ ≤ 0 + ∑ r : Fin K, ENNReal.ofReal (Real.exp (-(a₀ + 2 + 1) * likelihoodScale N)) :=
            add_le_add le_rfl (Finset.sum_le_sum fun r _ => hT' r)
        _ = ENNReal.ofReal ((K:ℝ) * Real.exp (-(a₀ + 2 + 1) * likelihoodScale N)) := by
            rw [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (Real.exp (-(a₀ + 2) * likelihoodScale N)) := by
            apply ENNReal.ofReal_le_ofReal
            calc (K:ℝ) * Real.exp (-(a₀ + 2 + 1) * likelihoodScale N)
                ≤ Real.exp (likelihoodScale N) * Real.exp (-(a₀ + 2 + 1) * likelihoodScale N) :=
                  mul_le_mul_of_nonneg_right hKexp (Real.exp_pos _).le
              _ = Real.exp (-(a₀ + 2) * likelihoodScale N) := hexpE
  have hfinal := hoff F N s hNe h (a₀ + 2) (fun Zh ξ => Qt (shift Zh ξ)) hOff Qt (fun _ _ _ hx => hx) hQ
  refine ⟨{Z : Config N | Qt Z}, ⟨hQ, ?_⟩, fun Z hZ => (hQt Z).1 hZ⟩
  have habs := ChaosF.Proofs.initial_confidence_absorb N hN1 a₀ 2 (by norm_num)
  calc (productLaw F.E.f s N) {Z : Config N | Qt Z}ᶜ
      ≤ ENNReal.ofReal (2 * Real.exp (-(a₀ + 2) * likelihoodScale N)) := hfinal.2
    _ = ENNReal.ofReal 2 * ENNReal.ofReal (Real.exp (-(a₀ + 2) * likelihoodScale N)) :=
        ENNReal.ofReal_mul (by norm_num)
    _ ≤ ENNReal.ofReal (Real.exp (-a₀ * likelihoodScale N)) := habs
    _ = ENNReal.ofReal (1 * Real.exp (-a₀ * likelihoodScale N)) := by rw [one_mul]

end ChaosF.S7
