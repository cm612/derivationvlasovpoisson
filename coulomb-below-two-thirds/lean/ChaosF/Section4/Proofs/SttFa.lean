module

public import ChaosF.Section4.Proofs.PrcFin

/-! # `signed_to_triple`, P7 (first part): the row degrees of the pairs

`stt_stars` is the union bound over disjoint stars for a random graph on independent marks; `stt_star_cell` applies it to the pairs with
`pr ≤ R`, `pu ≤ U`: after removing `8 (a+2) p` labels all the row degrees are `C L^m (N h R² U⁴ + 1)`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset Classical
open ChaosF
open scoped ENNReal

/-- **Stars.**  `A` is a relation between marks whose sections have measure at most `π`.  Outside an event of probability `M^b`, a set `O` of
`(b-1)(K+1)` labels meets all stars with `K` leaves. -/
theorem stt_stars {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (N : ℕ)
    (A : Set (α × α)) (hA : MeasurableSet A) (π : ℝ) (hπ0 : 0 ≤ π) (hπ : ∀ z, μ (Prod.mk z ⁻¹' A) ≤ ENNReal.ofReal π)
    (K b : ℕ) (M : ℝ) (hM : (N : ℝ) * (N.choose K) * π ^ K ≤ M) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧ Measure.pi (fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (M ^ b) ∧
      ∀ Z ∈ G, ∃ O : Finset (Fin N), O.card ≤ (b - 1) * (K + 1) ∧
        ∀ i ∉ O, (univ.filter fun j => j ∉ O ∧ j ≠ i ∧ (Z i, Z j) ∈ A).card < K := by
  classical
  let Star : Finset (Fin N × Finset (Fin N)) := univ.filter fun s => s.2.card = K ∧ s.1 ∉ s.2
  let supp : Fin N × Finset (Fin N) → Finset (Fin N) := fun s => insert s.1 s.2
  let Sat : (Fin N → α) → Fin N × Finset (Fin N) → Prop := fun Z s => ∀ j ∈ s.2, (Z s.1, Z j) ∈ A
  let Fam : Finset (Finset (Fin N × Finset (Fin N))) :=
    (Star.powersetCard b).filter fun F => (F : Set (Fin N × Finset (Fin N))).PairwiseDisjoint supp
  let bad : Set (Fin N → α) := ⋃ F ∈ Fam, {Z | ∀ s ∈ F, Sat Z s}
  have hmeas (F : Finset (Fin N × Finset (Fin N))) : MeasurableSet {Z : Fin N → α | ∀ s ∈ F, Sat Z s} := by
    have e : {Z : Fin N → α | ∀ s ∈ F, Sat Z s} =
        ⋂ s ∈ F, ⋂ j ∈ s.2, (fun Z : Fin N → α => (Z s.1, Z j)) ⁻¹' A := by
      ext Z; simp [Sat]
    rw [e]
    refine F.measurableSet_biInter fun s _ => s.2.measurableSet_biInter fun j _ => ?_
    exact hA.preimage ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hbad : MeasurableSet bad := Fam.measurableSet_biUnion fun F _ => hmeas F
  -- one family
  have hone : ∀ F ∈ Fam, Measure.pi (fun _ : Fin N => μ) {Z | ∀ s ∈ F, Sat Z s} ≤ ENNReal.ofReal π ^ (K * b) := by
    intro F hF
    obtain ⟨hFp, hdis⟩ := mem_filter.1 hF
    obtain ⟨hFS, hFc⟩ := mem_powersetCard.1 hFp
    have hstar (s) (hs : s ∈ F) : s.2.card = K ∧ s.1 ∉ s.2 := (mem_filter.1 (hFS hs)).2
    let C : Finset (Fin N) := F.image Prod.fst
    let p : Fin N → Prop := fun i => i ∈ C
    let Lv : Finset (Fin N) := F.biUnion Prod.snd
    have hleaf (j : Fin N) (hj : j ∈ Lv) : ¬ p j := by
      intro hjC
      obtain ⟨s, hs, hjs⟩ := mem_biUnion.1 hj
      obtain ⟨s', hs', hs'j⟩ := mem_image.1 hjC
      rcases eq_or_ne s s' with h | h
      · subst h
        exact (hstar s hs).2 (hs'j ▸ hjs)
      · exact Finset.disjoint_left.1 (hdis hs hs' h) (mem_insert_of_mem hjs) (hs'j ▸ mem_insert_self _ _)
    have hcen (s) (hs : s ∈ F) : p s.1 := mem_image_of_mem _ hs
    have hsnd (s) (hs : s ∈ F) (j) (hj : j ∈ s.2) : ¬ p j := hleaf j (mem_biUnion.2 ⟨s, hs, hj⟩)
    have hLv : Lv.card = K * b := by
      rw [card_biUnion, sum_congr rfl fun s hs => (hstar s hs).1, sum_const, hFc, smul_eq_mul, mul_comm]
      intro s hs s' hs' h
      exact (hdis hs hs' h).mono (subset_insert _ _) (subset_insert _ _)
    let T : Set (({i // p i} → α) × ({i // ¬ p i} → α)) :=
      {q | ∀ s, ∀ hs : s ∈ F, ∀ j, ∀ hj : j ∈ s.2, (q.1 ⟨s.1, hcen s hs⟩, q.2 ⟨j, hsnd s hs j hj⟩) ∈ A}
    have hT : MeasurableSet T := by
      have e : T = ⋂ s, ⋂ hs : s ∈ F, ⋂ j, ⋂ hj : j ∈ s.2,
          (fun q : ({i // p i} → α) × ({i // ¬ p i} → α) => (q.1 ⟨s.1, hcen s hs⟩, q.2 ⟨j, hsnd s hs j hj⟩)) ⁻¹' A := by
        ext q; simp [T]
      rw [e]
      refine .iInter fun s => .iInter fun hs => .iInter fun j => .iInter fun hj => ?_
      exact hA.preimage (((measurable_pi_apply _).comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_snd))
    have hpre : {Z : Fin N → α | ∀ s ∈ F, Sat Z s} =
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => α) p) ⁻¹' T := by
      ext Z; rfl
    have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => μ) p
    rw [hpre, hmp.measure_preimage_equiv T, Measure.prod_apply hT]
    refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal π ^ (K * b)) fun x => ?_) ?_
    swap
    · rw [lintegral_const, measure_univ, mul_one]
    let B : {i // ¬ p i} → Set α := fun j =>
      if h : ∃ s ∈ F, j.1 ∈ s.2 then Prod.mk (x ⟨(Classical.choose h).1, hcen _ (Classical.choose_spec h).1⟩) ⁻¹' A
      else Set.univ
    have hsub : Prod.mk x ⁻¹' T ⊆ Set.univ.pi B := by
      intro y hy j _
      simp only [B]
      split_ifs with h
      · exact hy _ (Classical.choose_spec h).1 j.1 (Classical.choose_spec h).2
      · trivial
    refine (measure_mono hsub).trans ?_
    rw [Measure.pi_pi]
    have hle (j : {i // ¬ p i}) : μ (B j) ≤ if j.1 ∈ Lv then ENNReal.ofReal π else 1 := by
      simp only [B]
      by_cases h : ∃ s ∈ F, j.1 ∈ s.2
      · rw [dif_pos h, if_pos (mem_biUnion.2 h)]
        exact hπ _
      · rw [dif_neg h, if_neg (fun h' => h (mem_biUnion.1 h')), measure_univ]
    refine (prod_le_prod' fun j _ => hle j).trans (le_of_eq ?_)
    rw [prod_ite, prod_const_one, mul_one, prod_const]
    congr 1
    rw [← hLv]
    refine card_bij (fun j _ => j.1) (fun j hj => (mem_filter.1 hj).2) (fun _ _ _ _ h => Subtype.ext h) fun j hj => ?_
    exact ⟨⟨j, hleaf j hj⟩, mem_filter.2 ⟨mem_univ _, hj⟩, rfl⟩
  have hcard : Fam.card ≤ (N * N.choose K) ^ b := by
    refine (card_filter_le _ _).trans ?_
    rw [card_powersetCard]
    refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ _)
    have h : Star ⊆ (univ : Finset (Fin N)) ×ˢ (univ : Finset (Fin N)).powersetCard K := by
      intro s hs
      exact mem_product.2 ⟨mem_univ _, mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hs).2.1⟩⟩
    refine (Finset.card_le_card h).trans_eq ?_
    rw [card_product, card_powersetCard, card_univ, Fintype.card_fin]
  refine ⟨badᶜ, hbad.compl, ?_, fun Z hZ => ?_⟩
  · rw [compl_compl]
    refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum hone).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    have h0 : (0:ℝ) ≤ (N : ℝ) * (N.choose K) * π ^ K := by positivity
    calc (Fam.card : ℝ≥0∞) * ENNReal.ofReal π ^ (K * b)
        ≤ (((N * N.choose K) ^ b : ℕ) : ℝ≥0∞) * ENNReal.ofReal π ^ (K * b) := by
          exact mul_le_mul' (by exact_mod_cast hcard) le_rfl
      _ = ENNReal.ofReal (((N : ℝ) * (N.choose K) * π ^ K) ^ b) := by
          rw [← ENNReal.ofReal_pow hπ0, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          push_cast
          rw [mul_pow (((N:ℝ)) * (N.choose K)), pow_mul]
      _ ≤ ENNReal.ofReal (M ^ b) := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0 hM _)
  · let Good : Finset (Finset (Fin N × Finset (Fin N))) := (univ : Finset (Finset (Fin N × Finset (Fin N)))).filter
      fun F => F ⊆ Star ∧ (F : Set (Fin N × Finset (Fin N))).PairwiseDisjoint supp ∧ ∀ s ∈ F, Sat Z s
    have hne : (∅ : Finset (Fin N × Finset (Fin N))) ∈ Good := by simp [Good]
    obtain ⟨F₀, hF₀, hmax⟩ := exists_max_image Good card ⟨∅, hne⟩
    obtain ⟨_, h1, h2, h3⟩ := mem_filter.1 hF₀
    have hsmall : F₀.card < b ∨ b = 0 := by
      by_contra h
      rw [not_or, not_lt] at h
      obtain ⟨F, hFs, hFc⟩ := exists_subset_card_eq h.1
      refine hZ (mem_iUnion₂.2 ⟨F, mem_filter.2 ⟨mem_powersetCard.2 ⟨hFs.trans h1, hFc⟩,
        h2.subset (by exact_mod_cast hFs)⟩, fun s hs => h3 s (hFs hs)⟩)
    have hb0 : b ≠ 0 := by
      intro hb
      refine hZ (mem_iUnion₂.2 ⟨∅, mem_filter.2 ⟨?_, by simp⟩, by simp⟩)
      rw [hb, powersetCard_zero]
      exact mem_singleton_self _
    have hFlt : F₀.card < b := hsmall.resolve_right hb0
    refine ⟨F₀.biUnion supp, ?_, fun i hi => ?_⟩
    · refine card_biUnion_le.trans ?_
      have h : ∑ s ∈ F₀, (supp s).card ≤ ∑ _s ∈ F₀, (K + 1) := by
        refine sum_le_sum fun s hs => (card_insert_le _ _).trans ?_
        rw [(mem_filter.1 (h1 hs)).2.1]
      refine h.trans ?_
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    · by_contra h
      rw [not_lt] at h
      obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq h
      have hTmem (j) (hj : j ∈ T) : j ∉ F₀.biUnion supp ∧ j ≠ i ∧ (Z i, Z j) ∈ A := (mem_filter.1 (hTs hj)).2
      have hiT : i ∉ T := fun hiT => (hTmem i hiT).2.1 rfl
      have hdisj : Disjoint (supp (i, T)) (F₀.biUnion supp) := by
        refine Finset.disjoint_left.2 fun j hj => ?_
        rcases mem_insert.1 hj with h | h
        · exact h ▸ hi
        · exact (hTmem j h).1
      have hnew : (i, T) ∉ F₀ := by
        intro hm
        exact hi (mem_biUnion.2 ⟨_, hm, mem_insert_self _ _⟩)
      have hgood : insert (i, T) F₀ ∈ Good := by
        refine mem_filter.2 ⟨mem_univ _, insert_subset (mem_filter.2 ⟨mem_univ _, hTc, hiT⟩) h1, ?_, ?_⟩
        · rw [coe_insert]
          refine h2.insert fun s hs _ => ?_
          exact hdisj.mono_right (subset_biUnion_of_mem supp hs)
        · intro s hs
          rcases mem_insert.1 hs with h | h
          · subst h
            exact fun j hj => (hTmem j hj).2.2
          · exact h3 s h
      have := hmax _ hgood
      rw [card_insert_of_notMem hnew] at this
      omega

/-- The count of stars with `K ≥ e² N π + 4 L` leaves is at most `e^{-K/2}`. -/
lemma stt_star_count {N K : ℕ} (hN : 1 ≤ N) {π l : ℝ} (hπ : 0 ≤ π) (hl : Real.log N ≤ l)
    (hK : Real.exp 2 * ((N : ℝ) * π) + 4 * l ≤ K) (hK0 : 0 < K) :
    (N : ℝ) * (N.choose K) * π ^ K ≤ Real.exp (-(K : ℝ) / 2) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hln : 0 ≤ Real.log N := Real.log_nonneg hn1
  have hKr : (0:ℝ) < K := by exact_mod_cast hK0
  have h1 : (N.choose K : ℝ) * π ^ K ≤ Real.exp (-(K:ℝ)) := by
    have hc : (N.choose K : ℝ) ≤ (N:ℝ) ^ K / K.factorial := Nat.choose_le_pow_div K N
    have hf : (K:ℝ) ^ K / K.factorial ≤ Real.exp K := Real.pow_div_factorial_le_exp _ hKr.le K
    have hfac : (0:ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
    have hx : (N:ℝ) * π ≤ Real.exp (-2) * K := by
      have h := mul_le_mul_of_nonneg_left (show Real.exp 2 * ((N:ℝ) * π) ≤ K by nlinarith only [hK, hln, hl])
        (Real.exp_pos (-2)).le
      rwa [← mul_assoc, ← Real.exp_add, show (-2:ℝ) + 2 = 0 by norm_num, Real.exp_zero, one_mul] at h
    calc (N.choose K : ℝ) * π ^ K ≤ (N:ℝ) ^ K / K.factorial * π ^ K :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg hπ _)
      _ = ((N:ℝ) * π) ^ K / K.factorial := by rw [mul_pow]; ring
      _ ≤ (Real.exp (-2) * K) ^ K / K.factorial :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx _) hfac.le
      _ = Real.exp (-2) ^ K * ((K:ℝ) ^ K / K.factorial) := by rw [mul_pow]; ring
      _ ≤ Real.exp (-2) ^ K * Real.exp K := mul_le_mul_of_nonneg_left hf (by positivity)
      _ = Real.exp (-(K:ℝ)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have h2 : (N:ℝ) ≤ Real.exp ((K:ℝ) / 2) := by
    conv_lhs => rw [← Real.exp_log hn]
    apply Real.exp_le_exp.2
    have h0 : 0 ≤ Real.exp 2 * ((N:ℝ) * π) := by positivity
    linarith
  rw [mul_assoc]
  refine (mul_le_mul h2 h1 (by positivity) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]; congr 1; ring

/-- **Row degrees of one cell.**  Removing `8 (a+2) p` labels, every row has fewer than `e² N π + 5 L` neighbours. -/
theorem stt_star_cell {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N)
    (A : Set (α × α)) (hA : MeasurableSet A) (π : ℝ) (hπ0 : 0 ≤ π) (hπ : ∀ z, μ (Prod.mk z ⁻¹' A) ≤ ENNReal.ofReal π)
    {a p l : ℝ} (ha : 0 < a) (hp : 1 ≤ p) (hl1 : 1 ≤ l) (hl : Real.log N ≤ l) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧ Measure.pi (fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (-(a + 2) * p)) ∧
      ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ 8 * (a + 2) * p ∧
        ∀ i ∉ O, ((univ.filter fun j => j ∉ O ∧ j ≠ i ∧ (Z i, Z j) ∈ A).card : ℝ) ≤ Real.exp 2 * ((N : ℝ) * π) + 5 * l := by
  set K := ⌈Real.exp 2 * ((N : ℝ) * π) + 4 * l⌉₊ with hKd
  have h0 : 0 ≤ Real.exp 2 * ((N : ℝ) * π) := by positivity
  have hK : Real.exp 2 * ((N : ℝ) * π) + 4 * l ≤ K := Nat.le_ceil _
  have hKu : (K:ℝ) ≤ Real.exp 2 * ((N : ℝ) * π) + 5 * l := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Real.exp 2 * ((N : ℝ) * π) + 4 * l by linarith)
    rw [← hKd] at this
    linarith
  have hK1r : (1:ℝ) ≤ K := by linarith
  have hK0 : 0 < K := by exact_mod_cast (show (0:ℝ) < K by linarith)
  have hKr : (0:ℝ) < K := by linarith
  set P := 2 * (a + 2) * p with hPd
  have hP4 : 1 ≤ P := by
    have := mul_le_mul (show (2:ℝ) ≤ a + 2 by linarith) hp zero_le_one (by linarith)
    rw [hPd]; linarith
  set b := if P ≤ (K:ℝ) then 1 else ⌈P / K⌉₊ + 1 with hbd
  have hb : P ≤ (K:ℝ) * b := by
    by_cases h : P ≤ (K:ℝ)
    · rw [hbd, if_pos h]; simpa using h
    · rw [hbd, if_neg h]
      push_cast
      have := (div_le_iff₀ hKr).1 (Nat.le_ceil (P / K))
      nlinarith
  have hcard : (((b - 1) * (K + 1) : ℕ) : ℝ) ≤ 8 * (a + 2) * p := by
    have e : 8 * (a + 2) * p = 4 * P := by rw [hPd]; ring
    rw [e]
    by_cases h : P ≤ (K:ℝ)
    · rw [hbd, if_pos h]
      simp only [Nat.sub_self, zero_mul, Nat.cast_zero]
      linarith
    · rw [hbd, if_neg h, Nat.add_sub_cancel]
      push_cast
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ P / K by positivity)
      have h2 : P / K ≤ P := div_le_self (by linarith) hK1r
      have h3 : P / K * K = P := div_mul_cancel₀ _ hKr.ne'
      have h4 := mul_le_mul_of_nonneg_right h1.le (show (0:ℝ) ≤ K + 1 by positivity)
      nlinarith
  obtain ⟨G, hGm, hGb, hGO⟩ := stt_stars μ N A hA π hπ0 hπ K b (Real.exp (-(K:ℝ) / 2))
    (stt_star_count hN hπ0 hl hK hK0)
  refine ⟨G, hGm, hGb.trans (ENNReal.ofReal_le_ofReal ?_), fun Z hZ => ?_⟩
  · rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have e : (a + 2) * p = P / 2 := by rw [hPd]; ring
    rw [neg_mul, e]
    linarith
  · obtain ⟨O, hOc, hOd⟩ := hGO Z hZ
    refine ⟨O, (Nat.cast_le.2 hOc).trans hcard, fun i hi => ?_⟩
    exact (Nat.cast_le.2 (hOd i hi).le).trans hKu

end ChaosF.Proofs
