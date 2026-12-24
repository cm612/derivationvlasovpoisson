module
public import RepulsiveChaos.Blocks.Launch.Batch
public import RepulsiveChaos.Blocks.Launch.Large
public import RepulsiveChaos.Blocks.Launch.Cap
public import RepulsiveChaos.Blocks.Launch.Omit

/-! Assembly of `launch_group_test` (LG8). Upstream of `Blocks/Selection.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical Filter
open scoped ENNReal

/-- Asymptotics of the scales: eventually `L^3 ≤ c p`, `2 ≤ p` and `5 ≤ L`, with
`L = logScale N`, `p = likelihoodScale δ N`. -/
lemma eventually_scale (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (logScale N)^3 ≤ c * likelihoodScale δ N ∧
      2 ≤ likelihoodScale δ N ∧ 5 ≤ logScale N := by
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1/6 - δ/8 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεdef]; linarith
  have hε1 : ε ≤ 1 := by rw [hεdef]; linarith
  have hT : Tendsto (fun N : ℕ => 2 * (N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hpow : ∀ x : ℝ, Real.log x ^ (3:ℝ) = (Real.log x)^3 := fun x => by
    rw [← Real.rpow_natCast]; norm_num
  have hO : (fun N : ℕ => Real.log (2 * (N:ℝ)) ^ 3) =o[atTop] (fun N : ℕ => (2 * (N:ℝ))^ε) := by
    have h := (isLittleO_log_rpow_rpow_atTop (s := ε) 3 hε0).comp_tendsto hT
    simpa only [Function.comp_def, hpow] using h
  have hev := hO.def (show (0:ℝ) < c/2 by linarith)
  have hpN : ∀ N : ℕ, 1 ≤ N → (2 * (N:ℝ))^ε ≤ 2 * likelihoodScale δ N := by
    intro N hN
    have hN0 : (0:ℝ) ≤ (N:ℝ)^ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h2 : (2:ℝ)^ε ≤ 2 := by
      calc (2:ℝ)^ε ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
        _ = 2 := Real.rpow_one 2
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    have hLS : likelihoodScale δ N = (N:ℝ)^ε := by unfold likelihoodScale; rw [hεdef]
    rw [hLS]
    nlinarith
  have hp2 : ∀ᶠ N : ℕ in atTop, 2 ≤ likelihoodScale δ N := by
    have hT2 : Tendsto (fun N : ℕ => (N:ℝ)^ε) atTop atTop :=
      (tendsto_rpow_atTop hε0).comp tendsto_natCast_atTop_atTop
    filter_upwards [hT2.eventually_ge_atTop 2] with N hN
    have hLS : likelihoodScale δ N = (N:ℝ)^ε := by unfold likelihoodScale; rw [hεdef]
    rw [hLS]; exact hN
  have hL5 : ∀ᶠ N : ℕ in atTop, 5 ≤ logScale N := by
    have hT3 : Tendsto (fun N : ℕ => logScale N) atTop atTop :=
      Real.tendsto_log_atTop.comp hT
    exact hT3.eventually_ge_atTop 5
  filter_upwards [hev, eventually_ge_atTop 1, hp2, hL5] with N hN hN1 hp2N hL5N
  refine ⟨?_, hp2N, hL5N⟩
  have hlog0 : 0 ≤ Real.log (2 * (N:ℝ)) := by
    apply Real.log_nonneg; have : (1:ℝ) ≤ N := by exact_mod_cast hN1
    linarith
  rw [Real.norm_of_nonneg (pow_nonneg hlog0 3),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hN
  have hLc : (logScale N)^3 ≤ c/2 * (2 * (N:ℝ))^ε := by
    unfold logScale; exact hN
  have := hpN N hN1
  nlinarith

/-- Deterministic bound on the initial exceptional set: the large groups, together with the
groups of size at most `m₀` meeting `omitted`, which lie in the groups of the omitted labels. -/
lemma init_exc_card_le {N : ℕ} (δ : ℝ) (Z : Config N) (m₀ : ℕ) (omitted : Finset (Fin N)) (p : ℝ)
    (hlarge : ((Finset.univ.filter (fun i : Fin N => m₀ < (launchGroup δ Z i).card)).card : ℝ) ≤ p)
    (homit : (omitted.card : ℝ) ≤ p) :
    ((initialExceptional δ Z m₀ omitted).card : ℝ) ≤ ((1 + m₀ : ℕ) : ℝ) * p := by
  set Lg := Finset.univ.filter (fun i : Fin N => m₀ < (launchGroup δ Z i).card) with hLg
  set T := omitted.filter (fun j : Fin N => (launchGroup δ Z j).card ≤ m₀) with hT
  have hsub : initialExceptional δ Z m₀ omitted ⊆ Lg ∪ T.biUnion (fun j => launchGroup δ Z j) := by
    intro i hi
    unfold initialExceptional at hi
    rw [Finset.mem_filter] at hi
    obtain ⟨-, hi⟩ := hi
    rw [Finset.mem_union]
    by_cases hL : m₀ < (launchGroup δ Z i).card
    · left
      rw [hLg, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hL⟩
    · right
      have hcard : (launchGroup δ Z i).card ≤ m₀ := not_lt.1 hL
      rcases hi with hL' | ⟨j, hj⟩
      · exact absurd hL' hL
      · rw [Finset.mem_inter] at hj
        obtain ⟨hj1, hj2⟩ := hj
        have hsame : sameLaunchGroup δ Z i j := (mem_launchGroup_iff δ Z i j).1 hj1
        have heq : launchGroup δ Z i = launchGroup δ Z j := forest_launchGroup_eq_of_same δ Z hsame
        have hjcard : (launchGroup δ Z j).card ≤ m₀ := by rw [← heq]; exact hcard
        rw [Finset.mem_biUnion]
        refine ⟨j, ?_, ?_⟩
        · rw [hT, Finset.mem_filter]
          exact ⟨hj2, hjcard⟩
        · rw [← heq]
          exact self_mem_launchGroup δ Z i
  have hcardU : (initialExceptional δ Z m₀ omitted).card ≤
      Lg.card + ∑ j ∈ T, (launchGroup δ Z j).card := by
    calc (initialExceptional δ Z m₀ omitted).card ≤ (Lg ∪ T.biUnion (fun j => launchGroup δ Z j)).card :=
          Finset.card_le_card hsub
      _ ≤ Lg.card + (T.biUnion (fun j => launchGroup δ Z j)).card := Finset.card_union_le _ _
      _ ≤ Lg.card + ∑ j ∈ T, (launchGroup δ Z j).card := by
          gcongr
          exact Finset.card_biUnion_le
  have hTsum : ∑ j ∈ T, (launchGroup δ Z j).card ≤ T.card * m₀ := by
    calc ∑ j ∈ T, (launchGroup δ Z j).card ≤ ∑ _j ∈ T, m₀ :=
          Finset.sum_le_sum fun j hj => (Finset.mem_filter.1 hj).2
      _ = T.card * m₀ := by rw [Finset.sum_const, smul_eq_mul]
  have hTc : T.card ≤ omitted.card := Finset.card_filter_le _ _
  have hnat : (initialExceptional δ Z m₀ omitted).card ≤ Lg.card + T.card * m₀ :=
    le_trans hcardU (Nat.add_le_add_left hTsum _)
  have hreal : ((initialExceptional δ Z m₀ omitted).card : ℝ) ≤ (Lg.card : ℝ) + (T.card : ℝ) * m₀ := by
    exact_mod_cast hnat
  have hTp : (T.card : ℝ) ≤ p := le_trans (Nat.cast_le.2 hTc) homit
  have hm0 : (0:ℝ) ≤ m₀ := Nat.cast_nonneg _
  calc ((initialExceptional δ Z m₀ omitted).card : ℝ) ≤ (Lg.card : ℝ) + (T.card : ℝ) * m₀ := hreal
    _ ≤ p + p * m₀ := add_le_add hlarge (mul_le_mul_of_nonneg_right hTp hm0)
    _ = ((1 + m₀ : ℕ) : ℝ) * p := by push_cast; ring

/-- (LG8) Assembly of `launch_group_test`: the good set is the complement of the measurable hull
of the bad events (large groups, heavy phase, heavy grid batches). -/
theorem launch_group_test_assembly (δ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ a : ℝ, 1 ≤ a →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t₀ N) G ∧
      ∀ Z ∈ G, ∃ omitted : Finset (Fin N),
        (omitted.card:ℝ) ≤ likelihoodScale δ N ∧
        ((initialExceptional δ Z m₀ omitted).card:ℝ) ≤ (1+m₀:ℕ)*likelihoodScale δ N ∧
        (∀ i, ‖(Z i).1‖+‖(Z i).2‖ ≤ N) ∧
        ∀ u ∈ Icc 0 (blockH N), ∀ x : Pos,
          ((Finset.univ.filter (fun i => i ∉ omitted ∧
            ‖freePosition Z u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ C*(logScale N)^3 := by
  obtain ⟨m₀, hm₀, hLarge⟩ := large_group_tail δ T pad Cdata cdata hδ hδ'
  refine ⟨m₀, hm₀, fun a ha => ?_⟩
  obtain ⟨N3, hN3⟩ := hLarge a ha
  obtain ⟨N4, hN4⟩ := phase_cap_tail δ T pad Cdata cdata hδ.le (a+1)
  obtain ⟨K, hK1, hK⟩ := grid_exp_factor (κ := ballConst Cdata cdata) (ballConst_nonneg _ _)
    (2*(a+1))
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK1
  have hKpos : (0:ℝ) < K := by linarith
  obtain ⟨N5, hN5⟩ := Filter.eventually_atTop.1
    (eventually_scale δ hδ hδ' (1/(4*K)) (div_pos one_pos (by linarith)))
  refine ⟨2*(K:ℝ), by linarith, max (max N3 N4) N5, ?_⟩
  intro f hf N hN hN2 t₀ ht₀
  have hN3' : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN4' : N4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN5' : N5 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨hpc, hp2, hL5⟩ := hN5 N hN5'
  set p := likelihoodScale δ N with hp
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = K * ⌈(logScale N)^3⌉₊ := ⟨_, rfl⟩
  have hLge1 : 1 ≤ (logScale N)^3 := one_le_pow₀ (by linarith)
  have hcpos : 0 < ⌈(logScale N)^3⌉₊ := Nat.ceil_pos.2 (by linarith)
  have hs1 : 1 ≤ s := by rw [hs]; exact Nat.mul_pos (by omega) hcpos
  have hsR : (0:ℝ) < s := by exact_mod_cast hs1
  have hs2 : (s:ℝ) ≤ 2*K*(logScale N)^3 := by
    rw [hs]; push_cast
    have h2 : (⌈(logScale N)^3⌉₊ : ℝ) ≤ 2*(logScale N)^3 := by
      have := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ (logScale N)^3)
      linarith
    have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg K : (0:ℝ) ≤ K)
    linarith [this]
  have hsp : (s:ℝ) ≤ p/2 := by
    have h3 : (logScale N)^3 ≤ (1/(4*K)) * p := hpc
    calc (s:ℝ) ≤ 2*K*(logScale N)^3 := hs2
      _ ≤ 2*K*((1/(4*K)) * p) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = p/2 := by field_simp; ring
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊p / s⌋₊ := ⟨_, rfl⟩
  have hms : (m:ℝ) * s ≤ p := by
    have h1 : (m:ℝ) ≤ p / s := by rw [hm]; exact Nat.floor_le (div_nonneg (by linarith) hsR.le)
    calc (m:ℝ) * s ≤ (p / s) * s := mul_le_mul_of_nonneg_right h1 hsR.le
      _ = p := div_mul_cancel₀ p hsR.ne'
  have hms' : p - s ≤ (m:ℝ) * s := by
    have h1 : p / s < (m:ℝ) + 1 := by rw [hm]; exact Nat.lt_floor_add_one _
    have h2 : p < ((m:ℝ) + 1) * s := by
      have := mul_lt_mul_of_pos_right h1 hsR
      rwa [div_mul_cancel₀ p hsR.ne'] at this
    have h3 : ((m:ℝ) + 1) * s = (m:ℝ) * s + s := by ring
    linarith
  have hexp : Real.exp (-(2*(a+1)) * s * m) ≤ Real.exp (-(a+1)*p) := by
    apply Real.exp_le_exp.2
    have h2 : p ≤ 2*((m:ℝ)*s) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ a+1)
    nlinarith [h4]
  -- the grid
  obtain ⟨Gg, hGcard, hGprop⟩ := ball_grid_fixed hN2 δ
  have hr : 0 ≤ 11 * groupRadius N := by
    unfold groupRadius
    have hL0 : 0 ≤ logScale N := by linarith
    have hsp0 : 0 ≤ spacingD N := by unfold spacingD; positivity
    exact mul_nonneg (by norm_num) (mul_nonneg hL0 hsp0)
  -- the bad events
  obtain ⟨Aset, hA⟩ : ∃ A : Set (Config N), A = {Z : Config N |
      p < ((Finset.univ.filter (fun i => m₀ < (launchGroup δ Z i).card)).card:ℝ)} := ⟨_, rfl⟩
  obtain ⟨Bset, hB⟩ : ∃ B : Set (Config N), B = {Z : Config N | ∃ i, (N:ℝ) < ‖(Z i).1‖+‖(Z i).2‖} :=
    ⟨_, rfl⟩
  obtain ⟨Cset, hC⟩ : ∃ C : Set (Config N), C = {Z : Config N | ∃ batches : Finset (Finset (Fin N)),
      batches.card = m ∧
      (∀ S ∈ batches, S.card = s ∧ ∃ g ∈ Gg, ∀ i ∈ S, ‖freePosition Z g.1 i - g.2‖ ≤ 11*groupRadius N) ∧
      (batches : Set (Finset (Fin N))).PairwiseDisjoint id} := ⟨_, rfl⟩
  set μ := productLaw f t₀ N with hμ
  have hPA : μ Aset ≤ ENNReal.ofReal (Real.exp (-(a+1)*p)) := by
    rw [hA]; exact hN3 f hf N hN3' t₀ ht₀
  have hPB : μ Bset ≤ ENNReal.ofReal (Real.exp (-(a+1)*p)) := by
    rw [hB]; exact hN4 f hf N hN4' t₀ ht₀
  have hPC : μ Cset ≤ ENNReal.ofReal (Real.exp (-(a+1)*p)) := by
    have hC1 := grid_batch_bad_le (hf := hf) (ht := ht₀) N s m Gg hr
    have hC2 := hK N hN2 hL5 s Gg hs hGcard m
    rw [hC]
    exact le_trans hC1 (ENNReal.ofReal_le_ofReal (le_trans hC2 hexp))
  have h3 : 3 * Real.exp (-(a+1)*p) ≤ Real.exp (-a*p) := by
    have e1 : Real.exp (-a*p) = Real.exp (-(a+1)*p) * Real.exp p := by
      rw [← Real.exp_add]; congr 1; ring
    have hep : (3:ℝ) ≤ Real.exp p := by
      have h1 := Real.add_one_le_exp (2:ℝ)
      have h2 := Real.exp_le_exp.2 hp2
      linarith
    rw [e1]
    nlinarith [Real.exp_pos (-(a+1)*p)]
  have hsum : μ (Aset ∪ Bset ∪ Cset) ≤ ENNReal.ofReal (Real.exp (-a*p)) := by
    have he : 0 ≤ Real.exp (-(a+1)*p) := (Real.exp_pos _).le
    calc μ (Aset ∪ Bset ∪ Cset) ≤ μ (Aset ∪ Bset) + μ Cset := measure_union_le _ _
      _ ≤ μ Aset + μ Bset + μ Cset := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ENNReal.ofReal (Real.exp (-(a+1)*p)) + ENNReal.ofReal (Real.exp (-(a+1)*p))
            + ENNReal.ofReal (Real.exp (-(a+1)*p)) := add_le_add (add_le_add hPA hPB) hPC
      _ = ENNReal.ofReal (Real.exp (-(a+1)*p) + Real.exp (-(a+1)*p) + Real.exp (-(a+1)*p)) := by
            rw [← ENNReal.ofReal_add he he, ← ENNReal.ofReal_add (by positivity) he]
      _ ≤ ENNReal.ofReal (Real.exp (-a*p)) := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨(toMeasurable μ (Aset ∪ Bset ∪ Cset))ᶜ, ⟨(measurableSet_toMeasurable μ _).compl, ?_⟩, ?_⟩
  · rw [compl_compl, measure_toMeasurable]
    simpa [one_mul] using hsum
  · intro Z hZ
    have hZBad : Z ∉ Aset ∪ Bset ∪ Cset := fun h => hZ (subset_toMeasurable μ _ h)
    have hZA : Z ∉ Aset := fun h => hZBad (Or.inl (Or.inl h))
    have hZB : Z ∉ Bset := fun h => hZBad (Or.inl (Or.inr h))
    have hZC : Z ∉ Cset := fun h => hZBad (Or.inr h)
    have hlarge : ((Finset.univ.filter (fun i : Fin N => m₀ < (launchGroup δ Z i).card)).card : ℝ) ≤ p := by
      rw [hA] at hZA
      simp only [Set.mem_setOf_eq, not_lt] at hZA
      exact hZA
    have hBall : ∀ i, ‖(Z i).1‖+‖(Z i).2‖ ≤ N := by
      rw [hB] at hZB
      simp only [Set.mem_setOf_eq, not_exists, not_lt] at hZB
      exact hZB
    have hfew : ¬ ∃ batches : Finset (Finset (Fin N)), batches.card = m ∧
        (∀ S ∈ batches, S.card = s ∧ ∃ g ∈ Gg, ∀ i ∈ S, ‖freePosition Z g.1 i - g.2‖ ≤ 11*groupRadius N) ∧
        (batches : Set (Finset (Fin N))).PairwiseDisjoint id := by
      rw [hC] at hZC
      exact hZC
    obtain ⟨omitted, homit_card, homit_prop⟩ := heavy_batches_omit hN2 Z Gg s m hs1 hfew
    have homit : (omitted.card : ℝ) ≤ p := by
      have h1 : (omitted.card : ℝ) ≤ (m * s : ℕ) := by exact_mod_cast homit_card
      push_cast at h1
      linarith
    refine ⟨omitted, homit, init_exc_card_le δ Z m₀ omitted p hlarge homit, hBall, ?_⟩
    intro u hu x
    obtain ⟨g, hg, -, hgS⟩ := hGprop Z hBall u hu x
    have hT1 : Finset.univ.filter (fun i => i ∉ omitted ∧ ‖freePosition Z u i-x‖ ≤ 10*groupRadius N) ⊆
        Finset.univ.filter (fun i => i ∉ omitted ∧ ‖freePosition Z g.1 i-g.2‖ ≤ 11*groupRadius N) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, hi.2.1, ?_⟩
      exact hgS (Finset.univ.filter (fun j => j ∉ omitted ∧ ‖freePosition Z u j-x‖ ≤ 10*groupRadius N))
        (fun j hj => (Finset.mem_filter.1 hj).2.2) i
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.2.1, hi.2.2⟩)
    have hcardT := Finset.card_le_card hT1
    have hlt := homit_prop g hg
    have hle : ((Finset.univ.filter (fun i => i ∉ omitted ∧
        ‖freePosition Z u i-x‖ ≤ 10*groupRadius N)).card : ℝ) ≤ s := by
      exact_mod_cast (le_trans hcardT hlt.le)
    linarith [hs2]

end RepulsiveChaos
