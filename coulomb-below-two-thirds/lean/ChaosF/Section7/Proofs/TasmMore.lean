module

public import ChaosF.Section7.Proofs.TasmBase
public import ChaosF.Section7.Proofs.TutAux
public import ChaosF.Section7.Proofs.ArrProbeWindow

/-! # Assembly lemmas, part 3 (prefix `tasm_`)

* `tasm_onArray2`: as `tasm_onArray`, but the threshold `Λ = Ct L^mt` is fixed, the constants may depend on `Ct, mt`,
  and the statement chooses its own exponent `c`.
* `tasm_pairs_card`: pairs covered by the first two marks of families of triples.
* `tasm_deg3`: degree of a family of triples whose pairs `(0,1)` and `(0,2)` lie in two neighbourhood systems. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical

/-- **Assembly** with fixed thresholds: `Λ = Ct L^mt`, result for every `Λ₁ ≥ C L^m`, own exponent `c`. -/
theorem tasm_onArray2 (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a)
    (Q : ∀ {N : ℕ}, Pred → Restart N → Bool → Config N → (Λ Λ₁ c : ℝ) → (S₀ S : Finset (Fin N)) → Prop)
    (H : ∀ (Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ) (C₀ : ℝ) (m₀ : ℕ), 0 < C₀ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ,
      ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N → F.Setup (L.I.from' back) P Bs T pad Cf cf N →
        L.Ok F (Cl * logScale N ^ ml) →
        ∃ G : Set (Config N), SampleGood (a + 1) 1 (productLaw F.E.f (L.I.from' back) N) G ∧ ∀ Z ∈ G,
          ∀ S₀ : Finset (Fin N), L.I.Prices F.E back (Cl * logScale N ^ ml) S₀ Z →
          (∀ i, ∑ l ∈ S₀.erase i, min 1 (L.I.Bker F.E back L.I.d (Z i) (Z l)) ≤ Cl * logScale N ^ ml) →
          ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
            ∀ S S' : Finset (Fin N), S ⊆ S₀ → (∀ i ∈ S, i ∉ O) → S ⊆ S' →
              F.Coarse (L.I.from' back) Z 20 (C₀ * logScale N ^ m₀) S' →
              ∀ Λ₁ : ℝ, C * logScale N ^ m ≤ Λ₁ → Q F L back Z (Ct * logScale N ^ mt) Λ₁ c S₀ S) :
    OnArray P Bs T pad Cf cf a Q := by
  intro Cl ml Ct mt
  obtain ⟨C₀, c₀, hC₀, _, m₀, N₁, hco⟩ := arr_coarse P hP Bs T pad Cf cf (a + 1) (by linarith) Cl ml Ct mt
  obtain ⟨C, c, hC, hc, m, N₂, h⟩ := H Cl ml Ct mt C₀ m₀ hC₀
  refine ⟨C + C₀, c, by positivity, hc, m + m₀, max N₁ (max N₂ 3), fun F N L back hN hS hL => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := ((le_max_left N₂ 3).trans (le_max_right _ _)).trans hN
  have h3 : 3 ≤ N := ((le_max_right N₂ 3).trans (le_max_right _ _)).trans hN
  have hp1 : 1 ≤ likelihoodScale N := (tut_log_le_p N (by omega)).2
  have hL1 := (tasm_logScale N h3).1
  obtain ⟨G₁, hG₁, h1⟩ := hco F N L back hN1 hS hL
  obtain ⟨G₂, hG₂, h2⟩ := h F N L back hN2 hS hL
  refine ⟨G₁ ∩ G₂, tasm_sampleGood_inter a hp1 _ _ _ hG₁ hG₂, fun Z hZ S₀ hpr hB => ?_⟩
  obtain ⟨O₁, hO₁, hco'⟩ := h1 Z hZ.1 S₀ hpr hB
  obtain ⟨O₂, hO₂, hq⟩ := h2 Z hZ.2 S₀ hpr hB
  have hm1 : C * logScale N ^ m ≤ C * logScale N ^ (m + m₀) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) hC.le
  have hm0 : C₀ * logScale N ^ m₀ ≤ C₀ * logScale N ^ (m + m₀) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) hC₀.le
  have hsum : C * logScale N ^ (m + m₀) + C₀ * logScale N ^ (m + m₀) = (C + C₀) * logScale N ^ (m + m₀) := by ring
  refine ⟨O₁ ∪ O₂, ?_, fun S hS' => ?_⟩
  · have hu : ((O₁ ∪ O₂).card : ℝ) ≤ (O₁.card : ℝ) + O₂.card := by exact_mod_cast Finset.card_union_le O₁ O₂
    have e1 := mul_le_mul_of_nonneg_right hm1 (zero_le_one.trans hp1)
    have e0 := mul_le_mul_of_nonneg_right hm0 (zero_le_one.trans hp1)
    rw [← hsum]
    linarith [add_mul (C * logScale N ^ (m + m₀)) (C₀ * logScale N ^ (m + m₀)) (likelihoodScale N)]
  · have hsub1 : S ⊆ S₀ \ O₁ := fun i hi => by
      have := Finset.mem_sdiff.1 (hS' hi)
      exact Finset.mem_sdiff.2 ⟨this.1, fun h => this.2 (Finset.mem_union_left _ h)⟩
    obtain ⟨S', hSS', hcoarse⟩ := hco' S hsub1
    refine hq S S' (fun i hi => (Finset.mem_sdiff.1 (hS' hi)).1)
      (fun i hi h => (Finset.mem_sdiff.1 (hS' hi)).2 (Finset.mem_union_right _ h)) hSS' hcoarse _ ?_
    exact hm1.trans (by
      have := mul_nonneg hC₀.le (pow_nonneg (zero_le_one.trans hL1) (m + m₀))
      linarith [hsum])

/-! ## Logarithms and drifts along the reference paths -/

/-- A power of the logarithm is eventually below any positive power of `N`. -/
theorem tasm_log_le (C : ℝ) (hC : 0 < C) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C * logScale N ^ m ≤ (N : ℝ) ^ ε := by
  refine Filter.eventually_atTop.1 ?_
  have hlo := isLittleO_log_rpow_rpow_atTop (m : ℝ) hε
  have hb := hlo.def (show (0 : ℝ) < 1 / (C * 2 ^ m) by positivity)
  have hT : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [hT.eventually hb, Filter.eventually_ge_atTop 2] with N hbN hN2
  have hx2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hbN' : Real.log N ^ m ≤ 1 / (C * 2 ^ m) * (N : ℝ) ^ ε := by
    have h1 := hbN
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogN _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
    rwa [Real.rpow_natCast] at h1
  have hlog2 : Real.log (2 * N) ≤ 2 * Real.log N := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hx2
    linarith
  have hL2 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have h2 : logScale N ^ m ≤ (2 * Real.log N) ^ m := by
    change Real.log (2 * N) ^ m ≤ _
    gcongr
  have hCpos : 0 < C * 2 ^ m := by positivity
  calc C * logScale N ^ m ≤ C * (2 * Real.log N) ^ m := mul_le_mul_of_nonneg_left h2 hC.le
    _ = (C * 2 ^ m) * Real.log N ^ m := by rw [mul_pow]; ring
    _ ≤ (C * 2 ^ m) * (1 / (C * 2 ^ m) * (N : ℝ) ^ ε) := mul_le_mul_of_nonneg_left hbN' hCpos.le
    _ = (N : ℝ) ^ ε := by rw [← mul_assoc, mul_one_div_cancel hCpos.ne', one_mul]

/-- `|v_w(t) - v_w(s)| ≤ C |t - s|` on `[α, α + τ]`. -/
theorem tasm_vel_drift {N : ℕ} {F : Pred} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (w : Phase) (hτpad : scTau N ≤ pad / 2)
    (t₀ t : ℝ) (ht₀ : t₀ ∈ Icc F.α (F.α + scTau N)) (ht : t ∈ Icc F.α (F.α + scTau N)) :
    ‖(F.E.φ t s w).2 - (F.E.φ t₀ s w).2‖ ≤ Cf * |t - t₀| := by
  have hp := h.env.data.pad_pos
  have hwin (u : ℝ) (hu : u ∈ Icc F.α (F.α + scTau N)) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start, hu.1], by linarith [h.ok.order, h.ok.stop, hu.2]⟩
  have hs : s ∈ Icc F.α (F.α + scTau N) := ⟨h.mem.1, by linarith [h.mem.2, h.ok.length]⟩
  have hd (u : ℝ) (hu : u ∈ Icc F.α (F.α + scTau N)) :
      HasDerivAt (fun u => (F.E.φ u s w).2) (E F.E.f u (F.E.φ u s w).1) u :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
      (h.env.flow.deriv s (hwin s hs) u (hwin u hu) _)
  have he (u : ℝ) (hu : u ∈ Icc F.α (F.α + scTau N)) (x : Pos) : ‖E F.E.f u x‖ ≤ Cf := by
    have hh := h.env.data.field_score_derivatives u (hwin u hu) (x, 0) 0 (by omega)
    simp only [norm_iteratedFDeriv_zero] at hh
    linarith [norm_nonneg (score F.E.f u (x, 0))]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => (F.E.φ u s w).2) (s := Icc F.α (F.α + scTau N)) (fun u hu => (hd u hu).hasDerivWithinAt)
    (fun u hu => he u hu _) (convex_Icc _ _) ht₀ ht
  rwa [Real.norm_eq_abs] at hmv

/-- `|x_w(t) - x_w(t₀)| ≤ V |t - t₀|` if `|w.2| + C τ ≤ V`. -/
theorem tasm_pos_drift {N : ℕ} {F : Pred} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (w : Phase) (hτpad : scTau N ≤ pad / 2) (V : ℝ)
    (hV : ‖w.2‖ + Cf * scTau N ≤ V) (t₀ t : ℝ) (ht₀ : t₀ ∈ Icc F.α (F.α + scTau N))
    (ht : t ∈ Icc F.α (F.α + scTau N)) :
    ‖(F.E.φ t s w).1 - (F.E.φ t₀ s w).1‖ ≤ V * |t - t₀| := by
  have hp := h.env.data.pad_pos
  have hwin (u : ℝ) (hu : u ∈ Icc F.α (F.α + scTau N)) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start, hu.1], by linarith [h.ok.order, h.ok.stop, hu.2]⟩
  have hs : s ∈ Icc F.α (F.α + scTau N) := ⟨h.mem.1, by linarith [h.mem.2, h.ok.length]⟩
  have hd (u : ℝ) (hu : u ∈ Icc F.α (F.α + scTau N)) :
      HasDerivAt (fun u => (F.E.φ u s w).1) (F.E.φ u s w).2 u :=
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
      (h.env.flow.deriv s (hwin s hs) u (hwin u hu) _)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => (F.E.φ u s w).1) (s := Icc F.α (F.α + scTau N)) (fun u hu => (hd u hu).hasDerivWithinAt)
    (fun u hu => (tasm_speed s P Bs T pad Cf cf h w u hu hτpad).trans hV) (convex_Icc _ _) ht₀ ht
  rwa [Real.norm_eq_abs] at hmv

/-- Change of the relative velocity of two paths which stay within `M` of each other between `t₀` and `t`. -/
theorem tasm_vel_diff {N : ℕ} {F : Pred} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (w w' : Phase) (hτpad : scTau N ≤ pad / 2) (M t₀ t : ℝ) (ht₀ : t₀ ∈ Icc F.α (F.α + scTau N))
    (ht : t ∈ Icc F.α (F.α + scTau N))
    (hM : ∀ u ∈ uIcc t₀ t, ‖(F.E.φ u s w).1 - (F.E.φ u s w').1‖ ≤ M) :
    ‖((F.E.φ t s w).2 - (F.E.φ t s w').2) - ((F.E.φ t₀ s w).2 - (F.E.φ t₀ s w').2)‖ ≤ Cf * M * |t - t₀| := by
  have hp := h.env.data.pad_pos
  have hC := h.env.data.C_pos.le
  have hwin (u : ℝ) (hu : u ∈ Icc F.α (F.α + scTau N)) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start, hu.1], by linarith [h.ok.order, h.ok.stop, hu.2]⟩
  have hs : s ∈ Icc F.α (F.α + scTau N) := ⟨h.mem.1, by linarith [h.mem.2, h.ok.length]⟩
  have hI : uIcc t₀ t ⊆ Icc F.α (F.α + scTau N) := uIcc_subset_Icc ht₀ ht
  have hd (z : Phase) (u : ℝ) (hu : u ∈ uIcc t₀ t) :
      HasDerivAt (fun u => (F.E.φ u s z).2) (E F.E.f u (F.E.φ u s z).1) u :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
      (h.env.flow.deriv s (hwin s hs) u (hwin u (hI hu)) z)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => (F.E.φ u s w).2 - (F.E.φ u s w').2) (s := uIcc t₀ t)
    (f' := fun u => E F.E.f u (F.E.φ u s w).1 - E F.E.f u (F.E.φ u s w').1) (C := Cf * M)
    (fun u hu => ((hd w u hu).sub (hd w' u hu)).hasDerivWithinAt)
    (fun u hu => (sp_E_lip F.E.T pad Cf cf F.E.f h.env.data u (hwin u (hI hu)) _ _).trans
      (mul_le_mul_of_nonneg_left (hM u hu) hC)) (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  rwa [Real.norm_eq_abs] at hmv

/-- Pairs which are the first two marks of a member of one of the families: at most the total number of members. -/
theorem tasm_pairs_card {N n : ℕ} {ι : Type*} (E : Finset ι) (𝒯 : ι → Finset (Fin (n + 2) → Fin N))
    (P : Finset (Fin N × Fin N)) (h : ∀ p ∈ P, ∃ e ∈ E, ∃ τ ∈ 𝒯 e, τ 0 = p.1 ∧ τ 1 = p.2) :
    P.card ≤ ∑ e ∈ E, (𝒯 e).card := by
  classical
  have hsub : P ⊆ (E.biUnion 𝒯).image fun τ => (τ 0, τ 1) := by
    intro p hp
    obtain ⟨e, he, τ, hτ, h0, h1⟩ := h p hp
    refine Finset.mem_image.2 ⟨τ, Finset.mem_biUnion.2 ⟨e, he, hτ⟩, ?_⟩
    rw [h0, h1]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans Finset.card_biUnion_le)

/-- **Degree of triples**: `τ 1` is an `A`-neighbour of `τ 0` (symmetric), `τ 2` a `B`-neighbour of `τ 0` (symmetric);
if the neighbourhoods which occur have at most `a` resp. `b` elements, every label is in at most `3 a b` triples. -/
theorem tasm_deg3 {N : ℕ} (A B : Fin N → Finset (Fin N)) (a b : ℕ) (𝒯 : Finset (Fin 3 → Fin N))
    (h : ∀ τ ∈ 𝒯, τ 1 ∈ A (τ 0) ∧ τ 0 ∈ A (τ 1) ∧ τ 2 ∈ B (τ 0) ∧ τ 0 ∈ B (τ 2))
    (hA : ∀ τ ∈ 𝒯, (A (τ 0)).card ≤ a ∧ (A (τ 1)).card ≤ a)
    (hB : ∀ τ ∈ 𝒯, (B (τ 0)).card ≤ b ∧ (B (τ 2)).card ≤ b) (v : Fin N) :
    (𝒯.filter fun τ => ∃ i, τ i = v).card ≤ 3 * (a * b) := by
  classical
  have key : ∀ i : Fin 3, (𝒯.filter fun τ => τ i = v).card ≤ a * b := by
    intro i
    rcases (𝒯.filter fun τ => τ i = v).eq_empty_or_nonempty with he | ⟨τ₀, hτ₀⟩
    · rw [he]; simp
    obtain ⟨hτ₀T, hv⟩ := Finset.mem_filter.1 hτ₀
    have hext : ∀ τ τ' : Fin 3 → Fin N, τ 0 = τ' 0 → τ 1 = τ' 1 → τ 2 = τ' 2 → τ = τ' := by
      intro τ τ' h0 h1 h2
      funext q
      fin_cases q
      exacts [h0, h1, h2]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · have hv : τ₀ 0 = v := hv
      have hsub : (𝒯.filter fun τ => τ 0 = v).card ≤ (A v ×ˢ B v).card := by
        refine Finset.card_le_card_of_injOn (fun τ => (τ 1, τ 2)) (fun τ hτ => ?_) (fun τ hτ τ' hτ' he => ?_)
        · obtain ⟨hτ, h0⟩ := Finset.mem_filter.1 hτ
          have := h τ hτ
          rw [h0] at this
          exact Finset.mem_product.2 ⟨this.1, this.2.2.1⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Prod.mk.injEq] at hτ hτ' he
          exact hext _ _ (hτ.2.trans hτ'.2.symm) he.1 he.2
      refine hsub.trans ?_
      rw [Finset.card_product]
      exact Nat.mul_le_mul (hv ▸ (hA _ hτ₀T).1) (hv ▸ (hB _ hτ₀T).1)
    · have hv : τ₀ 1 = v := hv
      refine le_trans (Finset.card_le_card_of_injOn (fun τ => (⟨τ 0, τ 2⟩ : Σ _ : Fin N, Fin N))
        (t := (A v).sigma fun x => (𝒯.filter fun τ => τ 0 = x ∧ τ 1 = v).image fun τ => τ 2)
        (fun τ hτ => ?_) (fun τ hτ τ' hτ' he => ?_)) ?_
      · obtain ⟨hτ, h1⟩ := Finset.mem_filter.1 hτ
        have := h τ hτ
        rw [h1] at this
        refine Finset.mem_sigma.2 ⟨this.2.1, Finset.mem_image.2 ⟨τ, Finset.mem_filter.2 ⟨hτ, rfl, h1⟩, rfl⟩⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Sigma.mk.injEq, heq_eq_eq] at hτ hτ' he
        exact hext _ _ he.1 (hτ.2.trans hτ'.2.symm) he.2
      · rw [Finset.card_sigma]
        refine (Finset.sum_le_card_nsmul _ _ b fun x _ => ?_).trans ?_
        · rcases (𝒯.filter fun τ => τ 0 = x ∧ τ 1 = v).eq_empty_or_nonempty with he | ⟨τ, hτ⟩
          · rw [he]; simp
          obtain ⟨hτ, h0, -⟩ := Finset.mem_filter.1 hτ
          refine le_trans (Finset.card_le_card (fun z hz => ?_)) (h0 ▸ (hB _ hτ).1)
          obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hz
          obtain ⟨hσ, hσ0, -⟩ := Finset.mem_filter.1 hσ
          exact hσ0 ▸ (h σ hσ).2.2.1
        · rw [smul_eq_mul]
          exact Nat.mul_le_mul_right b (hv ▸ (hA _ hτ₀T).2)
    · have hv : τ₀ 2 = v := hv
      refine le_trans (Finset.card_le_card_of_injOn (fun τ => (⟨τ 0, τ 1⟩ : Σ _ : Fin N, Fin N))
        (t := (B v).sigma fun x => (𝒯.filter fun τ => τ 0 = x ∧ τ 2 = v).image fun τ => τ 1)
        (fun τ hτ => ?_) (fun τ hτ τ' hτ' he => ?_)) ?_
      · obtain ⟨hτ, h2⟩ := Finset.mem_filter.1 hτ
        have := h τ hτ
        rw [h2] at this
        refine Finset.mem_sigma.2 ⟨this.2.2.2, Finset.mem_image.2 ⟨τ, Finset.mem_filter.2 ⟨hτ, rfl, h2⟩, rfl⟩⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Sigma.mk.injEq, heq_eq_eq] at hτ hτ' he
        exact hext _ _ he.1 he.2 (hτ.2.trans hτ'.2.symm)
      · rw [Finset.card_sigma, mul_comm]
        refine (Finset.sum_le_card_nsmul _ _ a fun x _ => ?_).trans ?_
        · rcases (𝒯.filter fun τ => τ 0 = x ∧ τ 2 = v).eq_empty_or_nonempty with he | ⟨τ, hτ⟩
          · rw [he]; simp
          obtain ⟨hτ, h0, -⟩ := Finset.mem_filter.1 hτ
          refine le_trans (Finset.card_le_card (fun z hz => ?_)) (h0 ▸ (hA _ hτ).1)
          obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hz
          obtain ⟨hσ, hσ0, -⟩ := Finset.mem_filter.1 hσ
          exact hσ0 ▸ (h σ hσ).1
        · rw [smul_eq_mul]
          exact Nat.mul_le_mul_right a (hv ▸ (hB _ hτ₀T).2)
  have hsplit : (𝒯.filter fun τ => ∃ i, τ i = v) ⊆
      ((𝒯.filter fun τ => τ 0 = v) ∪ (𝒯.filter fun τ => τ 1 = v)) ∪ (𝒯.filter fun τ => τ 2 = v) := by
    intro τ hτ
    obtain ⟨hτT, i, hi⟩ := Finset.mem_filter.1 hτ
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hτT, hi⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hτT, hi⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hτT, hi⟩)
  have h1 := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  have h2 := h1.trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  omega

/-- A fine pair of a coarse list lies in one component: the partners of `i` are in `ccomp i`, symmetrically. -/
theorem tasm_fine_adj {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf κ z Λ : ℝ) (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hκ : 0 ≤ κ) (hκρ : κ * scRho N ≤ scRf N) (hzρ : z ≤ scRho N) (i j : Fin N)
    (hf : Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j) :
    j ∈ F.ccomp (L.I.from' back) Z 20 i ∧ i ∈ F.ccomp (L.I.from' back) Z 20 j := by
  have hsb : L.I.from' back ≤ L.I.b := by
    unfold Step.from'
    split_ifs
    exacts [le_rfl, hL.order]
  have hne : i ≠ j := hf.1
  have h := tcl_fine_near F L back Z P Bs T pad Cf cf κ z hS hκ hκρ hzρ
    ⟨hL.start, (hL.order.trans hL.suffix).trans hL.stop⟩ hL.order hsb hL.suffix hL.stop i j hf
  have hadj : (F.cgraph (L.I.from' back) Z 20).Adj i j := (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl h⟩
  exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj.reachable⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj.reachable.symm⟩⟩

end ChaosF.Proofs
