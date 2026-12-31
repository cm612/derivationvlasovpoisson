module

public import ChaosF.Section3.Proofs.PeFinB

/-! # Part F, Section 3: the assembly `push_entries_of` of `push_entries` (prefix `pe_`), file Final

`push_entries_of` takes the hypotheses `rch_MixedStmt`, `rch_VelStmt`, `rch_WeightedStmt` and `PeDispStmt`
(the statement of `displaced_recipients`), and proves the statement of `push_entries` (Mixed.lean, not imported).
The bad labels `K` are the non-omitted labels of the bad groups (`pe_count_sec`, `pe_count_med`, the set of
`displaced_recipients`, `Bd` of `pe_bd_sized`, the family of `pe_fast`); `Ex` is the union of their groups.
All helper lemmas are proved (no `sorry` in this file).
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

variable {N : ℕ}

/-- `v1 EStar * eP ≥ 0` (numerical constants). -/
lemma pe_v1_eP_nonneg : 0 ≤ v1 EStar * eP := by
  norm_num [v1, affineLevel, EStar, cStar, eP, eta]

/-- The exponent of the velocity scale at `E_*` is nonpositive, so the scale is at most one. -/
lemma pe_sc_v1_le_one {N : ℕ} (hN : 1 ≤ N) : sc (-(v1 EStar) * eP) N ≤ 1 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  apply Real.rpow_le_one_of_one_le_of_nonpos hN'
  have := pe_v1_eP_nonneg
  linarith [neg_mul (v1 EStar) eP]

/-- A velocity within `Ks` of a box-bounded velocity: at most `N^5` (for `N ≥ 2`, `Ks ≤ N`). -/
lemma pe_norm_of_qual {N : ℕ} (x : Phase) (v : Pos) (Ks s : ℝ) (hN : 2 ≤ N) (hKs : Ks ≤ N) (hs0 : 0 ≤ s) (hs : s ≤ 1)
    (hx : ‖x‖ ≤ (N : ℝ) ^ 2) (hd : ‖x.2 - v‖ ≤ Ks * s) (hKs0 : 0 ≤ Ks) :
    ‖v‖ ≤ (N : ℝ) ^ 5 := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hv : ‖v‖ ≤ ‖x.2‖ + ‖x.2 - v‖ := by
    have e : ‖v‖ = ‖x.2 - (x.2 - v)‖ := by rw [sub_sub_cancel]
    rw [e]
    exact norm_sub_le _ _
  have hks : Ks * s ≤ N := le_trans (mul_le_of_le_one_right hKs0 hs) hKs
  have h2 : ‖x.2‖ ≤ (N : ℝ) ^ 2 := le_trans (norm_snd_le x) hx
  have h4 : (2 : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ N) (by linarith : (0 : ℝ) ≤ N)]
  have h5 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h6 : 2 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 5 := by
    have := mul_nonneg (sq_nonneg (N : ℝ)) (sub_nonneg.2 h4)
    nlinarith
  linarith

/-- The constants of `pe_Ex_const` are positive: `eP > 0` (numerical constant). -/
lemma pe_eP_pos : 0 < eP := by
  norm_num [eP, eta]

/-- The bound of the fast family: `(C₁ L + 1)² (Cs LS e) ≤ (C₁+1)² Cs L² k e` for `LS ≤ k`, `L ≥ 1`. -/
lemma pe_fam_le (C₁ Cs L LS k e : ℝ) (hC₁ : 1 ≤ C₁) (hCs : 0 ≤ Cs) (hL : 1 ≤ L) (hLS : 0 ≤ LS)
    (hLSk : LS ≤ k) (he : 0 ≤ e) :
    (C₁ * L + 1) ^ 2 * (Cs * LS * e) ≤ (C₁ + 1) ^ 2 * Cs * L ^ 2 * k * e := by
  have h1 : C₁ * L + 1 ≤ (C₁ + 1) * L := by nlinarith
  have h2 : (C₁ * L + 1) ^ 2 ≤ ((C₁ + 1) * L) ^ 2 :=
    pow_le_pow_left₀ (by nlinarith) h1 2
  have hk : 0 ≤ k := le_trans hLS hLSk
  have h3 : (C₁ * L + 1) ^ 2 * (Cs * LS * e) ≤ ((C₁ + 1) * L) ^ 2 * (Cs * k * e) := by
    apply mul_le_mul h2 _ (by positivity) (by positivity)
    have : Cs * LS * e ≤ Cs * k * e := by
      apply mul_le_mul_of_nonneg_right _ he
      exact mul_le_mul_of_nonneg_left hLSk hCs
    exact this
  calc (C₁ * L + 1) ^ 2 * (Cs * LS * e) ≤ ((C₁ + 1) * L) ^ 2 * (Cs * k * e) := h3
    _ = (C₁ + 1) ^ 2 * Cs * L ^ 2 * k * e := by ring

/-- `ForestLists` is monotone in the constant `Λ` (the list size is `Λ` times a nonnegative factor). -/
lemma pe_forestLists_mono (β k : ℝ) (m : ℕ) (K : ℝ) {Λ Λ' : ℝ} (hk : 0 ≤ k) (hΛ : Λ ≤ Λ')
    (lists : ℕ → Finset VisitTest) (hF : ForestLists N β k m K Λ lists) :
    ForestLists N β k m K Λ' lists := by
  intro l
  obtain ⟨h1, h2, h3⟩ := hF l
  refine ⟨h1, h2, le_trans h3 ?_⟩
  unfold forestListSize
  refine mul_le_mul_of_nonneg_right hΛ (div_nonneg ?_ ?_)
  · exact mul_nonneg (mul_nonneg hk (sq_nonneg _)) (by unfold sc; positivity)
  · refine mul_nonneg (by unfold sc; positivity) (le_min zero_le_one ?_)
    unfold sc; positivity

/-- The Ex-card absorption: the five count terms (`m₀` factors included) are `N^{-c} k` for large `N`. -/
lemma pe_Ex_const (m₀ : ℕ) (A₁ A₂ A₃ A₄ A₅ δ₁ δ₂ δ₃ δ₄ δ₅ : ℝ) (M₁ M₂ M₅ : ℕ)
    (hA : 0 ≤ A₁ ∧ 0 ≤ A₂ ∧ 0 ≤ A₃ ∧ 0 ≤ A₄ ∧ 0 ≤ A₅) (hδ : 0 < δ₁ ∧ 0 < δ₂ ∧ 0 < δ₃ ∧ 0 < δ₄ ∧ 0 < δ₅) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N → ∀ k : ℝ, 0 ≤ k → ∀ x : ℝ,
      x ≤ (m₀ : ℝ) * (A₁ * logScale N ^ M₁ * k * (N : ℝ) ^ (-δ₁) + A₂ * logScale N ^ M₂ * k * (N : ℝ) ^ (-δ₂)
        + A₃ * k * (N : ℝ) ^ (-δ₃) + A₄ * k * (N : ℝ) ^ (-δ₄) + A₅ * logScale N ^ M₅ * k * (N : ℝ) ^ (-δ₅)) →
      x ≤ (N : ℝ) ^ (-c) * k := by
  obtain ⟨hA1, hA2, hA3, hA4, hA5⟩ := hA
  obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := hδ
  obtain ⟨Na, ta⟩ := pe_term_absorb A₁ hA1 M₁ hd1
  obtain ⟨Nb, tb⟩ := pe_term_absorb A₂ hA2 M₂ hd2
  obtain ⟨Nc, tc⟩ := pe_term_absorb A₃ hA3 0 hd3
  obtain ⟨Nd, td⟩ := pe_term_absorb A₄ hA4 0 hd4
  obtain ⟨Ne, te⟩ := pe_term_absorb A₅ hA5 M₅ hd5
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ,
      d = min (min (min (min (δ₁ / 4) (δ₂ / 4)) (δ₃ / 4)) (δ₄ / 4)) (δ₅ / 4) := ⟨_, rfl⟩
  have hdpos : 0 < d := by
    rw [hd_def]
    exact lt_min (lt_min (lt_min (lt_min (by linarith) (by linarith)) (by linarith)) (by linarith))
      (by linarith)
  have hle1 : d ≤ δ₁ / 4 := by
    rw [hd_def]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hle2 : d ≤ δ₂ / 4 := by
    rw [hd_def]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hle3 : d ≤ δ₃ / 4 := by
    rw [hd_def]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hle4 : d ≤ δ₄ / 4 := by
    rw [hd_def]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hle5 : d ≤ δ₅ / 4 := by
    rw [hd_def]
    exact min_le_right _ _
  obtain ⟨Nf, tf⟩ := pe_absorb (5 * (m₀ : ℝ)) (a := d) (b := d / 2) (by linarith)
  refine ⟨d / 2, by linarith, max (max (max (max (max Na Nb) Nc) Nd) Ne) Nf,
    fun N hN hN2 k hk x hx => ?_⟩
  simp only [max_le_iff, and_assoc] at hN
  obtain ⟨hNa, hNb, hNc, hNd, hNe, hNf⟩ := hN
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have e1 : A₁ * logScale N ^ M₁ * k * (N : ℝ) ^ (-δ₁) ≤ (N : ℝ) ^ (-d) * k := by
    have h := ta N hNa hN2
    have h' : (N : ℝ) ^ (-(δ₁ / 4)) ≤ (N : ℝ) ^ (-d) :=
      Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
    calc A₁ * logScale N ^ M₁ * k * (N : ℝ) ^ (-δ₁)
        = (A₁ * logScale N ^ M₁ * (N : ℝ) ^ (-δ₁)) * k := by ring
      _ ≤ (N : ℝ) ^ (-(δ₁ / 4)) * k := mul_le_mul_of_nonneg_right h hk
      _ ≤ (N : ℝ) ^ (-d) * k := mul_le_mul_of_nonneg_right h' hk
  have e2 : A₂ * logScale N ^ M₂ * k * (N : ℝ) ^ (-δ₂) ≤ (N : ℝ) ^ (-d) * k := by
    have h := tb N hNb hN2
    have h' : (N : ℝ) ^ (-(δ₂ / 4)) ≤ (N : ℝ) ^ (-d) :=
      Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
    calc A₂ * logScale N ^ M₂ * k * (N : ℝ) ^ (-δ₂)
        = (A₂ * logScale N ^ M₂ * (N : ℝ) ^ (-δ₂)) * k := by ring
      _ ≤ (N : ℝ) ^ (-(δ₂ / 4)) * k := mul_le_mul_of_nonneg_right h hk
      _ ≤ (N : ℝ) ^ (-d) * k := mul_le_mul_of_nonneg_right h' hk
  have e3 : A₃ * k * (N : ℝ) ^ (-δ₃) ≤ (N : ℝ) ^ (-d) * k := by
    have h := tc N hNc hN2
    have h' : (N : ℝ) ^ (-(δ₃ / 4)) ≤ (N : ℝ) ^ (-d) :=
      Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
    calc A₃ * k * (N : ℝ) ^ (-δ₃)
        = (A₃ * logScale N ^ 0 * (N : ℝ) ^ (-δ₃)) * k := by ring
      _ ≤ (N : ℝ) ^ (-(δ₃ / 4)) * k := mul_le_mul_of_nonneg_right h hk
      _ ≤ (N : ℝ) ^ (-d) * k := mul_le_mul_of_nonneg_right h' hk
  have e4 : A₄ * k * (N : ℝ) ^ (-δ₄) ≤ (N : ℝ) ^ (-d) * k := by
    have h := td N hNd hN2
    have h' : (N : ℝ) ^ (-(δ₄ / 4)) ≤ (N : ℝ) ^ (-d) :=
      Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
    calc A₄ * k * (N : ℝ) ^ (-δ₄)
        = (A₄ * logScale N ^ 0 * (N : ℝ) ^ (-δ₄)) * k := by ring
      _ ≤ (N : ℝ) ^ (-(δ₄ / 4)) * k := mul_le_mul_of_nonneg_right h hk
      _ ≤ (N : ℝ) ^ (-d) * k := mul_le_mul_of_nonneg_right h' hk
  have e5 : A₅ * logScale N ^ M₅ * k * (N : ℝ) ^ (-δ₅) ≤ (N : ℝ) ^ (-d) * k := by
    have h := te N hNe hN2
    have h' : (N : ℝ) ^ (-(δ₅ / 4)) ≤ (N : ℝ) ^ (-d) :=
      Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
    calc A₅ * logScale N ^ M₅ * k * (N : ℝ) ^ (-δ₅)
        = (A₅ * logScale N ^ M₅ * (N : ℝ) ^ (-δ₅)) * k := by ring
      _ ≤ (N : ℝ) ^ (-(δ₅ / 4)) * k := mul_le_mul_of_nonneg_right h hk
      _ ≤ (N : ℝ) ^ (-d) * k := mul_le_mul_of_nonneg_right h' hk
  have hsum : x ≤ (m₀ : ℝ) * (5 * ((N : ℝ) ^ (-d) * k)) := by
    refine le_trans hx (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    linarith [e1, e2, e3, e4, e5]
  have hfin := tf N hNf hN2
  calc x ≤ (m₀ : ℝ) * (5 * ((N : ℝ) ^ (-d) * k)) := hsum
    _ = (5 * (m₀ : ℝ) * (N : ℝ) ^ (-d)) * k := by ring
    _ ≤ (N : ℝ) ^ (-(d / 2)) * k := mul_le_mul_of_nonneg_right hfin hk

set_option maxHeartbeats 400000 in
theorem push_entries_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ)
    (hM : rch_MixedStmt ζ hζ T pad Cf cf m₀ m₁) (hV : rch_VelStmt ζ hζ T pad Cf cf m₀ m₁)
    (hW : rch_WeightedStmt ζ hζ T pad Cf cf m₀ m₁) (hD : PeDispStmt ζ T pad Cf cf m₀ m₁) :
    ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ Ks c₁ Λ₀ : ℝ, 0 < Ks ∧ 0 < c₁ ∧ 0 < Λ₀ ∧ ∃ 𝒦 : Finset ℝ, (∀ x ∈ 𝒦, 0 < x ∧ x ≤ 1) ∧ ∃ 𝒵 : Finset ℝ, (∀ x ∈ 𝒵, 0 < x) ∧ ∀ Cs γ : ℝ, 0 < Cs → 0 < γ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
      ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f → SampleTests D m m₀ Ks c₁ (Λ₀ * logScale N ^ m) Cs γ 𝒦 𝒵 →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        ∃ (Ex : Finset (Fin N)) (Aux : Finset Pos) (lists : ℕ → Finset VisitTest), (Ex.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧ (Aux.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧
          (∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ m) ∧ ForestLists N D.β D.k m Ks (Λ₀ * logScale N ^ m) lists ∧
          ∀ i < H.len, i ≤ n → H.time i ≤ t → H.ByPush D i → D.grp (H.rep i) ⊆ Ex ∨
            ∃ l v, Qualifies D.φ D.t₀ (D.γ 0) EStar Ks (lists l) (D.grp (H.rep i)) v ∧ (v ∈ Aux ∨ ∃ j ∈ H.before D i, v = (D.γ 0 j).2)
  := by
  unfold PeDispStmt at hD
  obtain ⟨mD, hDm⟩ := hD
  obtain ⟨m₂f, hm₂f, hfast⟩ := pe_fast ζ hζ T pad Cf cf m₀ m₁ hW
  obtain ⟨m₂l, hm₂l, hlists⟩ := pe_lists ζ hζ T pad Cf cf m₀ m₁ hW
  obtain ⟨N_small, hsmall⟩ := pe_small
  by_cases hpad : 0 < pad
  swap
  · exact ⟨0, fun K CR _ _ => ⟨1, 1, 1, one_pos, one_pos, one_pos, ∅, by simp, ∅, by simp,
      fun Cs γ _ _ => ⟨1, one_pos, 0, fun f N _ _ D _ hR _ H _ n t _ => absurd hR.data.pad_pos hpad⟩⟩⟩
  set m : ℕ := max (max m₂f m₂l) (max mD 5) with hm_def
  have h5m : 5 ≤ m := le_trans (le_max_right mD 5) (le_max_right _ _)
  have hmD : mD ≤ m := le_trans (le_max_left mD 5) (le_max_right _ _)
  have hm₂f' : m₂f ≤ m := le_trans (le_max_left m₂f m₂l) (le_max_left _ _)
  have hm₂l' : m₂l ≤ m := le_trans (le_max_right m₂f m₂l) (le_max_left _ _)
  refine ⟨m, fun K CR hK hCR => ?_⟩
  obtain ⟨C₁, hC₁, c_bd, hc_bd, m_bd, N_bd, hbd⟩ := pe_bd_sized ζ hζ T pad Cf cf m₀ m₁ hpad hM K CR hK hCR
  obtain ⟨C_sec, hC_sec, m_sec, N_sec, hsec⟩ := pe_count_sec ζ hζ T pad Cf cf m₀ m₁ K CR hM hK hCR
  obtain ⟨C_med, hC_med, m_med, N_med, hmed⟩ := pe_count_med ζ hζ T pad Cf cf m₀ m₁ hM K CR hK hCR
  obtain ⟨Ks_sl, hKs_sl, c_sl, hc_sl, m_sl, N_sl, hsl⟩ := pe_slow_one ζ hζ T pad Cf cf m₀ m₁ hpad hV K CR hK hCR
  obtain ⟨Ks_D, c₁_D, Λ_D, hKs_D, hc₁_D, hΛ_D, 𝒦_D, h𝒦_D, 𝒵_D, h𝒵_D, hDfin⟩ := hDm K CR hK hCR
  obtain ⟨Ks₀f, hKs₀f, hfastK⟩ := hfast K CR hK hCR C₁ hC₁
  obtain ⟨Ks₀l, hKs₀l, Λ_pl, hΛ_pl, hlistsK⟩ := hlists K CR hK hCR C₁ hC₁
  obtain ⟨Cr, cr, hCr, hcr, mr, Nr, hRBk⟩ := hK m₀ m₁ CR (by linarith)
  set Ks : ℝ := max (max Ks₀f Ks₀l) (max Ks_sl Ks_D) with hKs_def
  have hKs_f : Ks₀f ≤ Ks := le_trans (le_max_left Ks₀f Ks₀l) (le_max_left _ _)
  have hKs_l : Ks₀l ≤ Ks := le_trans (le_max_right Ks₀f Ks₀l) (le_max_left _ _)
  have hKs_sl' : Ks_sl ≤ Ks := le_trans (le_max_left Ks_sl Ks_D) (le_max_right _ _)
  have hKs_D' : Ks_D ≤ Ks := le_trans (le_max_right Ks_sl Ks_D) (le_max_right _ _)
  have hKs_pos : 0 < Ks := lt_of_lt_of_le hKs₀f hKs_f
  have hΛ_pos : 0 < max Λ_pl Λ_D := lt_of_lt_of_le hΛ_pl (le_max_left _ _)
  refine ⟨Ks, min c₁_D rch_delta, max Λ_pl Λ_D, hKs_pos, lt_min hc₁_D (by unfold rch_delta; norm_num),
    hΛ_pos, insert (1 / 10000 : ℝ) 𝒦_D, ?_, 𝒵_D, h𝒵_D, fun Cs γ hCs hγ => ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · norm_num
    · exact h𝒦_D x hx
  obtain ⟨c_D, hc_D, N_D, hND⟩ := hDfin Cs γ hCs hγ
  obtain ⟨N_f, hNf⟩ := hfastK m hm₂f' Ks hKs_f Cs hCs
  obtain ⟨N_l, hNl⟩ := hlistsK m hm₂l' Ks hKs_l
  obtain ⟨c_E, hc_E, N_E, hNE⟩ := pe_Ex_const m₀ C_sec (m₀ * C_med) 1 (m₀ : ℝ) (m₀ * ((C₁ + 1) ^ 2 * Cs))
    (rch_delta / 2) rch_delta c_D c_bd ((1 / 10000) * eP) m_sec m_med 2
    ⟨hC_sec.le, by positivity, zero_le_one, by positivity, by positivity⟩
    ⟨by unfold rch_delta; norm_num, by unfold rch_delta; norm_num, hc_D, hc_bd, by
      have := pe_eP_pos; positivity⟩
  refine ⟨min c_E c_sl, lt_min hc_E hc_sl, max (max (max N_D N_E) (max N_sec N_med))
    (max (max N_bd N_sl) (max (max N_f N_l) (max (max ⌈Ks⌉₊ N_small) Nr))), fun f N hN hN2 D hζD hR hSD H hH n t hP => ?_⟩
  simp only [max_le_iff, and_assoc] at hN
  obtain ⟨hND_N, hNE_N, hNsec, hNmed, hNbd, hNsl, hNf', hNl', hNK, hNs, hNr⟩ := hN
  have hRBD := hRBk f hR.data N hNr hN2 D hR.physical hR.m₀_eq hR.k_low hR.k_up hR.ref hR.force H hH
  have hN1 : 1 ≤ N := by omega
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hL1 : 1 ≤ logScale N := pe_one_le_L hN2
  have hk0 : 0 ≤ D.k := le_trans (by unfold likelihoodScale; positivity) hR.k_low
  have hKsN : Ks ≤ (N : ℝ) := Nat.ceil_le.1 hNK
  have hSDD := pe_sampleTests_mono D hN1 hk0 hmD hKs_D' (min_le_left c₁_D rch_delta)
    (mul_le_mul (le_max_right Λ_pl Λ_D) (pow_le_pow_right₀ hL1 hmD) (pow_nonneg (by linarith) _)
      (le_trans hΛ_D.le (le_max_right _ _)))
    (fun x hx => Finset.mem_insert_of_mem hx) (fun x hx => hx) hSD
  have hSD1 : Entries.SampleTests D m m₀ Ks (min c₁_D rch_delta) (max Λ_pl Λ_D * logScale N ^ m) Cs γ
      (insert (1 / 10000 : ℝ) 𝒦_D) 𝒵_D := hSD
  have hListOK := pe_listOK_of_sampleTests D hN1 hSD1 (Finset.mem_insert_self _ _) (min_le_right _ _)
  have hDc := hND f N hND_N hN2 D hζD hR hSDD H hH n t hP
  have hsecD := hsec f N hNsec hN2 D hζD hR H hH n t hP
  have hmedD := hmed f N hNmed hN2 D hζD hR H hH n t hP
  have hfamD := hNf f N hNf' hN2 D hζD hR H hH n t hP hListOK
  obtain ⟨Bd, hBdc, hBdsz, hBdalt⟩ := hbd f N hNbd hN2 D hζD hR H hH n t hP
  obtain ⟨lists, hFL, hLh⟩ := hNl f N hNl' hN2 D hζD hR H hH n t hP
  obtain ⟨Q, hQc, -, hSlow⟩ := hsl f N hNsl hN2 D hζD hR H hH n t hP
  have hsize : ∀ k, k ∉ D.O → (D.grp k).card ≤ m₀ := fun k hk => hR.ref.size k hk
  have hfam_sub : ∀ S ∈ pe_famSet D H t C₁, ∃ j', S = D.grp j' := by
    intro S hS
    obtain ⟨j', -, hj'⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hS).1
    exact ⟨j', hj'.symm⟩
  set sS : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => D.kind k = .secondary ∧
    ∃ u ∈ Icc 0 t, u ≤ H.entry D k ∧ sc eds N / 2 ≤ ‖(D.γ u k).2 - (D.bar u k).2‖) with hsS
  set sM : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => D.kind k = .medium ∧
    sc (eD aStar) N ≤ H.Amax D t k) with hsM
  set sD : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => D.kind k ≠ .secondary ∧
    ∃ u ∈ Icc 0 t, u ≤ H.entry D k ∧ D.δ₀ k + H.Amax D u k ≤ H.Cimp D u k) with hsD
  set sB : Finset (Fin N) := (Bd.biUnion id).filter (fun k => k ∉ D.O) with hsB
  set sF : Finset (Fin N) := ((pe_famSet D H t C₁).biUnion id).filter (fun k => k ∉ D.O) with hsF
  obtain ⟨K, hKdef⟩ : ∃ K : Finset (Fin N), K = Finset.univ.filter (fun k : Fin N => k ∉ D.O ∧
      ((D.kind k = .secondary ∧ ∃ u ∈ Icc 0 t, u ≤ H.entry D k ∧ sc eds N / 2 ≤ ‖(D.γ u k).2 - (D.bar u k).2‖) ∨
       (D.kind k = .medium ∧ sc (eD aStar) N ≤ H.Amax D t k) ∨
       (D.kind k ≠ .secondary ∧ ∃ u ∈ Icc 0 t, u ≤ H.entry D k ∧ D.δ₀ k + H.Amax D u k ≤ H.Cimp D u k) ∨
       (∃ S ∈ Bd, k ∈ S) ∨ (∃ S ∈ pe_famSet D H t C₁, k ∈ S))) := ⟨_, rfl⟩
  have hKmem : ∀ k, k ∈ K ↔ (k ∉ D.O ∧
      ((D.kind k = .secondary ∧ ∃ u ∈ Icc 0 t, u ≤ H.entry D k ∧ sc eds N / 2 ≤ ‖(D.γ u k).2 - (D.bar u k).2‖) ∨
       (D.kind k = .medium ∧ sc (eD aStar) N ≤ H.Amax D t k) ∨
       (D.kind k ≠ .secondary ∧ ∃ u ∈ Icc 0 t, u ≤ H.entry D k ∧ D.δ₀ k + H.Amax D u k ≤ H.Cimp D u k) ∨
       (∃ S ∈ Bd, k ∈ S) ∨ (∃ S ∈ pe_famSet D H t C₁, k ∈ S))) := by
    intro k
    rw [hKdef, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  have hKnonO : ∀ k ∈ K, k ∉ D.O := fun k hk => ((hKmem k).1 hk).1
  have hKnat : K.card ≤ sS.card + sM.card + sD.card + sB.card + sF.card := by
    have hsub : K ⊆ (((sS ∪ sM) ∪ sD) ∪ sB) ∪ sF := by
      intro k hk
      obtain ⟨hkO, hc⟩ := (hKmem k).1 hk
      have hcases : k ∈ sS ∨ k ∈ sM ∨ k ∈ sD ∨ k ∈ sB ∨ k ∈ sF := by
        rcases hc with h1 | h2 | h3 | ⟨S, hS, hkS⟩ | ⟨S, hS, hkS⟩
        · exact Or.inl (by rw [hsS]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
        · exact Or.inr (Or.inl (by rw [hsM]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩))
        · exact Or.inr (Or.inr (Or.inl (by rw [hsD]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by
            rw [hsB]; exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨S, hS, hkS⟩, hkO⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by
            rw [hsF]; exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨S, hS, hkS⟩, hkO⟩))))
      rcases hcases with h | h | h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · exact Finset.mem_union_right _ h
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_union_le (((sS ∪ sM) ∪ sD) ∪ sB) sF
    have c3 := Finset.card_union_le ((sS ∪ sM) ∪ sD) sB
    have c4 := Finset.card_union_le (sS ∪ sM) sD
    have c5 := Finset.card_union_le sS sM
    omega
  have hKR : (K.card : ℝ) ≤ (sS.card : ℝ) + sM.card + sD.card + sB.card + sF.card := by
    exact_mod_cast hKnat
  have hsecR : (sS.card : ℝ) ≤ C_sec * logScale N ^ m_sec * D.k * (N : ℝ) ^ (-(rch_delta / 2)) := hsecD
  have hmedR : (sM.card : ℝ) ≤ ((m₀ : ℝ) * C_med) * logScale N ^ m_med * D.k * (N : ℝ) ^ (-rch_delta) := by
    calc (sM.card : ℝ) ≤ (m₀ : ℝ) * (C_med * logScale N ^ m_med * D.k * (N : ℝ) ^ (-rch_delta)) := hmedD
      _ = _ := by ring
  have hdispR : (sD.card : ℝ) ≤ 1 * D.k * (N : ℝ) ^ (-c_D) := by
    calc (sD.card : ℝ) ≤ (N : ℝ) ^ (-c_D) * D.k := hDc
      _ = _ := by ring
  have hBdR : (sB.card : ℝ) ≤ (m₀ : ℝ) * (Bd.card : ℝ) := by
    exact_mod_cast pe_card_labels D m₀ Bd hBdsz
  have hBdR2 : (m₀ : ℝ) * (Bd.card : ℝ) ≤ (m₀ : ℝ) * D.k * (N : ℝ) ^ (-c_bd) := by
    calc (m₀ : ℝ) * (Bd.card : ℝ) ≤ (m₀ : ℝ) * ((N : ℝ) ^ (-c_bd) * D.k) :=
          mul_le_mul_of_nonneg_left hBdc (Nat.cast_nonneg _)
      _ = _ := by ring
  have hFfR : (sF.card : ℝ) ≤ (m₀ : ℝ) * ((pe_famSet D H t C₁).card : ℝ) := by
    exact_mod_cast pe_card_fam_labels D m₀ hsize _ hfam_sub
  have e5 : -(1 / 10000 : ℝ) * eP = -((1 / 10000) * eP) := by ring
  have hsc5 : sc (-(1 / 10000) * eP) N = (N : ℝ) ^ (-((1 / 10000) * eP)) := by
    unfold sc; rw [e5]
  have hfamR : ((pe_famSet D H t C₁).card : ℝ) ≤
      (C₁ * logScale N + 1) ^ 2 * (Cs * likelihoodScale N * (N : ℝ) ^ (-((1 / 10000) * eP))) := by
    have h := hfamD
    rw [hsc5] at h
    exact h
  have hfamR2 : ((pe_famSet D H t C₁).card : ℝ) ≤
      (C₁ + 1) ^ 2 * Cs * logScale N ^ 2 * D.k * (N : ℝ) ^ (-((1 / 10000) * eP)) := by
    have hLS : likelihoodScale N ≤ D.k := hR.k_low
    have hpos : 0 ≤ (N : ℝ) ^ (-((1 / 10000) * eP)) := Real.rpow_nonneg (by linarith) _
    have hle := pe_fam_le C₁ Cs (logScale N) (likelihoodScale N) D.k _ hC₁ hCs.le hL1
      (by unfold likelihoodScale; positivity) hLS hpos
    exact le_trans hfamR hle
  have hfamR3 : (m₀ : ℝ) * ((pe_famSet D H t C₁).card : ℝ) ≤
      ((m₀ : ℝ) * ((C₁ + 1) ^ 2 * Cs)) * logScale N ^ 2 * D.k * (N : ℝ) ^ (-((1 / 10000) * eP)) := by
    calc (m₀ : ℝ) * ((pe_famSet D H t C₁).card : ℝ)
        ≤ (m₀ : ℝ) * ((C₁ + 1) ^ 2 * Cs * logScale N ^ 2 * D.k * (N : ℝ) ^ (-((1 / 10000) * eP))) :=
          mul_le_mul_of_nonneg_left hfamR2 (Nat.cast_nonneg _)
      _ = _ := by ring
  have hExcard : ((K.biUnion D.grp).card : ℝ) ≤ (m₀ : ℝ) * (K.card : ℝ) := by
    exact_mod_cast pe_card_grp_biUnion D m₀ hsize K hKnonO
  have hx : ((K.biUnion D.grp).card : ℝ) ≤ (m₀ : ℝ) * ((C_sec * logScale N ^ m_sec * D.k * (N : ℝ) ^ (-(rch_delta / 2)))
      + ((m₀ : ℝ) * C_med) * logScale N ^ m_med * D.k * (N : ℝ) ^ (-rch_delta) + 1 * D.k * (N : ℝ) ^ (-c_D)
      + (m₀ : ℝ) * D.k * (N : ℝ) ^ (-c_bd)
      + ((m₀ : ℝ) * ((C₁ + 1) ^ 2 * Cs)) * logScale N ^ 2 * D.k * (N : ℝ) ^ (-((1 / 10000) * eP))) :=
    le_trans hExcard (mul_le_mul_of_nonneg_left
      (le_trans hKR (by linarith [hsecR, hmedR, hdispR, hBdR, hBdR2, hFfR, hfamR3]))
      (Nat.cast_nonneg _))
  have hEx := hNE N hNE_N hN2 D.k hk0 _ hx
  have hEx' : ((K.biUnion D.grp).card : ℝ) ≤ (N : ℝ) ^ (-min c_E c_sl) * D.k :=
    le_trans hEx (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hNR (by linarith [min_le_left c_E c_sl])) hk0)
  have hAux : ((Q.filter (fun v => ‖v‖ ≤ (N : ℝ) ^ m)).card : ℝ) ≤ (N : ℝ) ^ (-min c_E c_sl) * D.k := by
    have h1 : ((Q.filter (fun v => ‖v‖ ≤ (N : ℝ) ^ m)).card : ℝ) ≤ (Q.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    exact le_trans (le_trans h1 hQc) (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hNR (by linarith [min_le_right c_E c_sl])) hk0)
  refine ⟨K.biUnion D.grp, Q.filter (fun v => ‖v‖ ≤ (N : ℝ) ^ m), lists, hEx', hAux,
    fun v hv => (Finset.mem_filter.1 hv).2,
    pe_forestLists_mono D.β D.k m Ks hk0 (mul_le_mul_of_nonneg_right (le_max_left Λ_pl Λ_D)
      (pow_nonneg (by linarith) _)) lists hFL, ?_⟩
  intro i hi hin htime hBP
  have hBP' := hBP
  obtain ⟨-, j, hjG, hr⟩ := hBP
  have hjO : j ∉ D.O := pe_grp_notO D hR.physical H hH hi hjG
  have hGeq : D.grp j = D.grp (H.rep i) := pe_grp_eq_of_mem D hjG
  have hτ0 : 0 ≤ H.time i := (hH.range i hi).1
  have htf : t ≤ D.tf := by
    obtain ⟨-, -, h, -, -⟩ := hP.1
    exact h
  have hentry : H.entry D j = H.time i := pe_entry_eq D hR.physical H hH hi hjG
  have hleft : j ∈ K → D.grp (H.rep i) ⊆ K.biUnion D.grp := fun hjK x hx' =>
    Finset.mem_biUnion.2 ⟨j, hjK, by rw [hGeq]; exact hx'⟩
  have hpc := pe_class D H (H.time i) j (fun hk => hsmall N hNs hN2 D j hk)
    (fun hk => pe_dev_wit D hR H hH hP hi hin htime hBP' hRBD j hjG hk hr) hr
  rcases hpc with ⟨hsec', hvel⟩ | ⟨hnsec, hrest⟩
  · have hvel' : guard N (D.kind j) ≤ ‖(D.γ (H.time i) j).2 - (D.bar (H.time i) j).2‖ := hvel
    rw [hsec'] at hvel'
    have hg : guard N Cls.secondary = sc eds N := rfl
    rw [hg] at hvel'
    have hsc0 : 0 ≤ sc eds N := by unfold sc; positivity
    have hjK : j ∈ K := (hKmem j).2 ⟨hjO, Or.inl ⟨hsec', H.time i, ⟨hτ0, htime⟩,
      le_of_eq hentry.symm, by linarith⟩⟩
    exact Or.inl (hleft hjK)
  · rcases hrest with hA | hB
    · by_cases hpr : D.kind j = .primary
      · rw [pe_g0_primary D hpr] at hA
        have hAt : sc (eD EStar) N ≤ H.Amax D t j :=
          le_trans hA (pe_Amax_mono D hR.physical H hH hN2 hτ0 htime htf j)
        by_cases hBdG : D.grp j ∈ Bd
        · exact Or.inl (hleft ((hKmem j).2 ⟨hjO, Or.inr (Or.inr (Or.inr (Or.inl
            ⟨D.grp (H.rep i), by rw [← hGeq]; exact hBdG, hjG⟩)))⟩))
        · have hbdAlt := hBdalt j hpr hjO hAt hBdG
          rcases pe_entry_primary D hR H hH hP hi hin htime hN2 C₁ Ks Ks_sl hKs_sl' lists Q j hjG hpr hAt
            hbdAlt hLh hSlow with hfamG | ⟨a, v, hQual, hvQ⟩
          · have hfamG' : D.grp (H.rep i) ∈ pe_famSet D H t C₁ := by rw [← hGeq]; exact hfamG
            exact Or.inl (hleft ((hKmem j).2 ⟨hjO, Or.inr (Or.inr (Or.inr (Or.inr
              ⟨D.grp (H.rep i), hfamG', hjG⟩)))⟩))
          · right
            refine ⟨a, v, ?_, ?_⟩
            · rw [← hGeq]; exact hQual
            · rcases hvQ with hvQ | hvb
              · left
                obtain ⟨⟨j', -, hd⟩, -⟩ := hQual
                have hnorm := pe_norm_of_qual (D.γ 0 j') v Ks (sc (-(v1 EStar) * eP) N) hN2 hKsN
                  (by unfold sc; positivity) (pe_sc_v1_le_one hN1) (hR.box j') hd hKs_pos.le
                exact Finset.mem_filter.2 ⟨hvQ, le_trans hnorm (pow_le_pow_right₀ hNR h5m)⟩
              · exact Or.inr hvb
      · have hmed' : D.kind j = .medium := by
          match hk : D.kind j with
          | .primary => exact absurd hk hpr
          | .medium => rfl
          | .secondary => exact absurd hk hnsec
        rw [pe_g0_medium D hmed'] at hA
        have hAt : sc (eD aStar) N ≤ H.Amax D t j :=
          le_trans hA (pe_Amax_mono D hR.physical H hH hN2 hτ0 htime htf j)
        exact Or.inl (hleft ((hKmem j).2 ⟨hjO, Or.inr (Or.inl ⟨hmed', hAt⟩)⟩))
    · exact Or.inl (hleft ((hKmem j).2 ⟨hjO, Or.inr (Or.inr (Or.inl
        ⟨hnsec, H.time i, ⟨hτ0, htime⟩, le_of_eq hentry.symm, hB⟩))⟩))

end ChaosF.Proofs
