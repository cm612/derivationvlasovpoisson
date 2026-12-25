module

public import ChaosF.Section7.Proofs.StgClauses
public import ChaosF.Section7.Proofs.TasmMore

/-! # Common facts for the clauses `partner` and `direct`: speeds, distances and degrees of fine pairs. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical

/-- The smallness conditions used for fine pairs, for large `N`. -/
theorem stg_pair_scales (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      scTau N ≤ pad / 2 ∧ 32 * Cf * scTau N ≤ scBf N ∧ 10 ≤ Real.log N ∧ κ * scRho N ≤ scRf N := by
  obtain ⟨N₁, h1⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₂, h2⟩ := tasm_pow_le (32 * Cf) (-100194) (-90000) (by norm_num)
  obtain ⟨N₃, h3⟩ := tasm_pow_le κ (-565751) (-501919) (by norm_num)
  obtain ⟨N₄, h4⟩ := Filter.eventually_atTop.1
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 10)
  refine ⟨N₁ + N₂ + N₃ + N₄, fun F N s hN hS => ?_⟩
  exact ⟨(h1 F N s (by omega) hS).1, h2 N (by omega), h4 N (by omega), h3 N (by omega)⟩

/-- Speeds and positions of a pair of marks with bounded velocities. -/
theorem stg_pair_motion {N : ℕ} (F : Pred) (s : ℝ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (hτpad : scTau N ≤ pad / 2) (w w' : Phase)
    (t : ℝ) (ht : t ∈ Icc F.α (F.α + scTau N)) :
    ‖((F.E.φ t s w).2 - (F.E.φ t s w').2) - (w.2 - w'.2)‖ ≤ 2 * (Cf * scTau N) := by
  have hs : s ∈ Icc F.α (F.α + scTau N) := ⟨h.mem.1, by linarith [h.mem.2, h.ok.length]⟩
  have hp := h.env.data.pad_pos
  have hsw : s ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start, h.mem.1], by linarith [h.ok.stop, h.mem.2]⟩
  have hCf := h.env.data.C_pos.le
  have hd : ∀ z : Phase, ‖(F.E.φ t s z).2 - z.2‖ ≤ Cf * scTau N := fun z => by
    have h1 := tasm_vel_drift s P Bs T pad Cf cf h z hτpad s t hs ht
    rw [h.env.flow.self s hsw z] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hCf)
    exact abs_le.2 ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have e : ((F.E.φ t s w).2 - (F.E.φ t s w').2) - (w.2 - w'.2)
      = ((F.E.φ t s w).2 - w.2) - ((F.E.φ t s w').2 - w'.2) := by abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith [hd w, hd w']

/-- The speed of a fine pair with bounded velocities, and its launch velocities. -/
theorem stg_pair_speed {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf κ z : ℝ) (h : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hτpad : scTau N ≤ pad / 2)
    (hsm : 32 * Cf * scTau N ≤ scBf N) (hlog : 10 ≤ Real.log N) (y : Fin N → Fin N → ℝ → Pos) (J : Set ℝ)
    (i j : Fin N) (hi : ‖(Z i).2‖ ≤ logScale N ^ 2) (hj : ‖(Z j).2‖ ≤ logScale N ^ 2)
    (hf : Fine F L back Z y κ z J i j) (hN3 : 3 ≤ N) :
    scBf N / 2 ≤ spd F L back Z i j ∧ spd F L back Z i j ≤ 4 * Real.log N ^ 2 ∧
      ∀ u : ℝ, scBf N / 4 ≤ u → u ≤ spd F L back Z i j → spd F L back Z i j ≤ 2 * u →
        u / 2 ≤ ‖(Z i).2 - (Z j).2‖ ∧ ‖(Z i).2 - (Z j).2‖ ≤ 4 * u := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hN0.le _
  have hbf1 : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hα : F.α ∈ Icc F.α (F.α + scTau N) := ⟨le_rfl, by linarith⟩
  have hm := stg_pair_motion F (L.I.from' back) P Bs T pad Cf cf h hτpad (Z i) (Z j) F.α hα
  have he : spd F L back Z i j = ‖(F.E.φ F.α (L.I.from' back) (Z i)).2 - (F.E.φ F.α (L.I.from' back) (Z j)).2‖ := rfl
  have h1 : spd F L back Z i j ≤ ‖(Z i).2 - (Z j).2‖ + 2 * (Cf * scTau N) := by
    rw [he]
    have := norm_le_norm_add_norm_sub' ((F.E.φ F.α (L.I.from' back) (Z i)).2 -
      (F.E.φ F.α (L.I.from' back) (Z j)).2) ((Z i).2 - (Z j).2)
    linarith
  have h2 : ‖(Z i).2 - (Z j).2‖ ≤ spd F L back Z i j + 2 * (Cf * scTau N) := by
    rw [he]
    have := norm_le_norm_add_norm_sub ((F.E.φ F.α (L.I.from' back) (Z i)).2 -
      (F.E.φ F.α (L.I.from' back) (Z j)).2) ((Z i).2 - (Z j).2)
    linarith
  have hv := (norm_sub_le (Z i).2 (Z j).2).trans (add_le_add hi hj)
  have hlogS := (tasm_logScale N hN3).2.2
  have hL0 : 0 ≤ logScale N := zero_le_one.trans (tasm_logScale N hN3).1
  have hl : logScale N ≤ Real.log N + 1 := by
    have e : logScale N = Real.log 2 + Real.log N := by
      change Real.log (2 * (N : ℝ)) = _
      exact Real.log_mul (by norm_num) (by positivity)
    have := Real.log_two_lt_d9
    linarith
  have hsq : logScale N ^ 2 ≤ (Real.log N + 1) ^ 2 := pow_le_pow_left₀ hL0 hl 2
  have hfast := hf.2.1
  refine ⟨hfast, ?_, fun u hu hu1 hu2 => ⟨?_, ?_⟩⟩
  · nlinarith
  · linarith
  · linarith

/-- The predictor distance of a fine pair is polynomially bounded. -/
theorem stg_pair_pr {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf κ z Λ : ℝ) (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hτpad : scTau N ≤ pad / 2) (hκ : 0 ≤ κ) (hκρ : κ * scRho N ≤ scRf N) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (hsm : 32 * Cf * scTau N ≤ scBf N) (hlog : 10 ≤ Real.log N)
    (i j : Fin N) (hi : ‖(Z i).2‖ ≤ logScale N ^ 2) (hj : ‖(Z j).2‖ ≤ logScale N ^ 2)
    (hf : Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j) (hN3 : 3 ≤ N) :
    0 < L.I.pr F.E back (Z i) (Z j) ∧ L.I.pr F.E back (Z i) (Z j) ≤ (N : ℝ) ^ 3 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hsb : L.I.from' back ≤ L.I.b := by
    unfold Step.from'
    split_ifs
    exacts [le_rfl, hL.order]
  have hab := hL.order
  have hε : 0 < F.E.ε N := by
    change 0 < coreRadius F.E.β N
    unfold coreRadius
    exact Real.rpow_pos_of_pos hN0 _
  have hR1 : scRf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hρ1 : scRho N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hN0.le _
  have hτ1 : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hbf1 : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have ha1 : L.I.a ∈ Icc F.α F.θ := ⟨hL.start, (hab.trans hL.suffix).trans hL.stop⟩
  obtain ⟨t, ht, hx⟩ := tcl_fine_near F L back Z P Bs T pad Cf cf κ z hS hκ hκρ hz.2 ha1 hab hsb hL.suffix
    hL.stop i j hf
  have hwin : Icc F.α F.θ ⊆ Icc F.α (F.α + scTau N) := fun _ hu => ⟨hu.1, by linarith [hu.2, hS.ok.length]⟩
  have hrel : ∀ v : ℝ, (F.rel (L.I.from' back) Z i j v).1 =
      (F.E.φ v (L.I.from' back) (Z i)).1 - (F.E.φ v (L.I.from' back) (Z j)).1 := fun _ => rfl
  rw [hrel] at hx
  -- drift of the positions
  have hV : ∀ w : Phase, ‖w.2‖ ≤ logScale N ^ 2 →
      ‖(F.E.φ L.I.a (L.I.from' back) w).1 - (F.E.φ t (L.I.from' back) w).1‖ ≤
        (logScale N ^ 2 + Cf * scTau N) * 1 := by
    intro w hw
    have h1 := tasm_pos_drift (L.I.from' back) P Bs T pad Cf cf hS w hτpad (logScale N ^ 2 + Cf * scTau N)
      (by linarith) t L.I.a (hwin ht) (hwin ha1)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · have h2 := hwin ht
      have h3 := hwin ha1
      exact (abs_le.2 ⟨by linarith [h2.2, h3.1], by linarith [h2.1, h3.2]⟩).trans hτ1
    · have := mul_nonneg hS.env.data.C_pos.le hτ
      positivity
  have hdist : ‖(F.E.φ L.I.a (L.I.from' back) (Z i)).1 - (F.E.φ L.I.a (L.I.from' back) (Z j)).1‖ ≤
      20 + 2 * (logScale N ^ 2 + 1) := by
    have e : (F.E.φ L.I.a (L.I.from' back) (Z i)).1 - (F.E.φ L.I.a (L.I.from' back) (Z j)).1 =
        ((F.E.φ t (L.I.from' back) (Z i)).1 - (F.E.φ t (L.I.from' back) (Z j)).1) +
        (((F.E.φ L.I.a (L.I.from' back) (Z i)).1 - (F.E.φ t (L.I.from' back) (Z i)).1) -
        ((F.E.φ L.I.a (L.I.from' back) (Z j)).1 - (F.E.φ t (L.I.from' back) (Z j)).1)) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := (norm_sub_le _ _).trans (add_le_add (hV (Z i) hi) (hV (Z j) hj))
    have h2 : Cf * scTau N ≤ 1 := by linarith
    linarith
  have hL0 : 0 ≤ logScale N := zero_le_one.trans (tasm_logScale N hN3).1
  have hLN : logScale N ≤ (N : ℝ) := by
    change Real.log (2 * (N : ℝ)) ≤ _
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < N / 2 by positivity)
    have e : Real.log (2 * (N : ℝ)) = Real.log (N / 2) + Real.log 4 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      congr 1
      ring
    have h4 : Real.log 4 ≤ 1.4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith
    linarith
  have hN10 : (100 : ℝ) ≤ N := by
    have h1 := (Real.le_log_iff_exp_le hN0).1 hlog
    have h2 : (100 : ℝ) ≤ Real.exp 10 := by
      have h3 := Real.pow_div_factorial_le_exp (x := 10) (by norm_num) 3
      norm_num [Nat.factorial] at h3
      linarith
    linarith
  have hbdd : BddBelow ((fun u => max (F.E.ε N) ‖(L.I.path F.E back u (Z i)).1 -
      (L.I.path F.E back u (Z j)).1‖) '' Icc L.I.a L.I.b) := by
    refine ⟨F.E.ε N, ?_⟩
    rintro v ⟨u, -, rfl⟩
    exact le_max_left _ _
  refine ⟨?_, ?_⟩
  · refine hε.trans_le (le_csInf ((nonempty_Icc.2 hab).image _) ?_)
    rintro v ⟨u, -, rfl⟩
    exact le_max_left _ _
  · refine (csInf_le hbdd ⟨L.I.a, left_mem_Icc.2 hab, rfl⟩).trans (max_le ?_ ?_)
    · exact (hz.1.trans (hz.2.trans hρ1)).trans (one_le_pow₀ hN1)
    · change ‖(F.E.φ L.I.a (L.I.from' back) (Z i)).1 - (F.E.φ L.I.a (L.I.from' back) (Z j)).1‖ ≤ _
      refine hdist.trans ?_
      have h1 : logScale N ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hL0 hLN 2
      have h2 : 100 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
        rw [show (N : ℝ) ^ 3 = N * N ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hN10 (sq_nonneg _)
      have h3 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
      linarith

/-- A family of pairs as tuples, and its degree on a coarse list. -/
theorem stg_pair_degree {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf κ z Λ C₀ : ℝ) (m₀ : ℕ) (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hκ : 0 ≤ κ) (hκρ : κ * scRho N ≤ scRf N) (hzρ : z ≤ scRho N) (S S' : Finset (Fin N)) (hSS : S ⊆ S')
    (hCo : F.Coarse (L.I.from' back) Z 20 (C₀ * logScale N ^ m₀) S') (𝒮 : Finset (Fin 2 → Fin N))
    (h𝒮 : ∀ τ ∈ 𝒮, τ 0 ∈ S ∧ τ 1 ∈ S ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1))
    (v : Fin N) : (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ 2 * ⌈C₀ * logScale N ^ m₀⌉₊ := by
  have hc : ∀ x ∈ S, (F.ccomp (L.I.from' back) Z 20 x).card ≤ ⌈C₀ * logScale N ^ m₀⌉₊ := fun x hx => by
    have : ((F.ccomp (L.I.from' back) Z 20 x).card : ℝ) ≤ (⌈C₀ * logScale N ^ m₀⌉₊ : ℝ) :=
      (hCo.comp x (hSS hx)).trans (Nat.le_ceil _)
    exact_mod_cast this
  have hadj := fun τ (hτ : τ ∈ 𝒮) =>
    tasm_fine_adj F L back Z P Bs T pad Cf cf κ z Λ hS hL hκ hκρ hzρ _ _ (h𝒮 τ hτ).2.2
  have h1 : ∀ k k' : Fin 2, (∀ τ ∈ 𝒮, τ k = v → τ k' ∈ F.ccomp (L.I.from' back) Z 20 v ∧ v ∈ S) →
      (∀ a b : Fin 2 → Fin N, a k = v → b k = v → a k' = b k' → a = b) →
      (𝒮.filter fun τ => τ k = v).card ≤ ⌈C₀ * logScale N ^ m₀⌉₊ := by
    intro k k' hm hinj
    by_cases hv : v ∈ S
    · refine le_trans (Finset.card_le_card_of_injOn (fun τ => τ k') (fun τ hτ => ?_) (fun a ha b hb hab => ?_))
        (hc v hv)
      · have := Finset.mem_filter.1 hτ
        exact (hm τ this.1 this.2).1
      · exact hinj a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2 hab
    · have : (𝒮.filter fun τ => τ k = v) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun τ hτ h => hv (hm τ hτ h).2
      rw [this]; simp
  have h0 := h1 0 1 (fun τ hτ h => ⟨h ▸ (hadj τ hτ).1, h ▸ (h𝒮 τ hτ).1⟩) (fun a b ha hb hab => by
    funext i
    fin_cases i
    exacts [ha.trans hb.symm, hab])
  have h2 := h1 1 0 (fun τ hτ h => ⟨h ▸ (hadj τ hτ).2, h ▸ (h𝒮 τ hτ).2.1⟩) (fun a b ha hb hab => by
    funext i
    fin_cases i
    exacts [hab, ha.trans hb.symm])
  have hsub : (𝒮.filter fun τ => ∃ i, τ i = v) ⊆ (𝒮.filter fun τ => τ 0 = v) ∪ (𝒮.filter fun τ => τ 1 = v) := by
    intro τ hτ
    obtain ⟨hτ, i, hi⟩ := Finset.mem_filter.1 hτ
    refine Finset.mem_union.2 ?_
    fin_cases i
    · exact Or.inl (Finset.mem_filter.2 ⟨hτ, hi⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨hτ, hi⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- A sum over pairs is at most the sum over classes of the cardinals of families of pairs. -/
theorem stg_pair_sum {N : ℕ} {ι : Type*} [Fintype ι] (S : Finset (Fin N)) (p : Fin N → Fin N → Prop)
    (f : Fin N → Fin N → ℝ) (𝒯 : ι → Finset (Fin 2 → Fin N)) (W : ι → ℝ) (hW : ∀ e, 0 ≤ W e)
    (h : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → p i j → ∃ e, ![i, j] ∈ 𝒯 e ∧ f i j ≤ W e)
    (h0 : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → ¬ p i j → f i j = 0) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, f i j ≤ ∑ e, W e * ((𝒯 e).card : ℝ) := by
  have h1 : ∀ i ∈ S, ∀ j ∈ S.erase i, f i j ≤ ∑ e, if ![i, j] ∈ 𝒯 e then W e else 0 := by
    intro i hi j hj
    obtain ⟨hne, hjS⟩ := Finset.mem_erase.1 hj
    have hnn : ∀ e ∈ Finset.univ, (0 : ℝ) ≤ if ![i, j] ∈ 𝒯 e then W e else 0 := fun e _ => by
      split_ifs
      exacts [hW e, le_rfl]
    by_cases hp : p i j
    · obtain ⟨e, he, hf⟩ := h i hi j hjS hne hp
      refine hf.trans (le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_univ e)))
      rw [ite_eq_left he]
    · rw [h0 i hi j hjS hne hp]
      exact Finset.sum_nonneg hnn
  refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum (h1 i hi)).trans ?_
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [Finset.sum_sigma', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hW e)
  refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun x => ![x.1, x.2]) (fun x hx => ?_) ?_)
  · exact (Finset.mem_filter.1 hx).2
  · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ hxy
    have h0 : i = i' := congrFun hxy 0
    have h1 : j = j' := congrFun hxy 1
    subst h0 h1
    rfl

end ChaosF.Proofs
