module

public import ChaosF.Section7.Proofs.ArrProbeIndependent
public import ChaosF.Section7.Proofs.TutAux

/-! # Job S1: stars in a pair event (`tcl_star`)

A "star" of depth `m` is an injective tuple `τ : Fin (m+2) → Fin N` whose pairs `(τ 0, τ r.succ)` lie in the pair event `E`.
A product-measure estimate gives `P(star) ≤ b^(m+1)` for a fibre bound `b`; disjoint stars are independent
(`arr_probe_count_of_mean`), so a bounded number of pairwise disjoint stars occurs with small probability.
A maximal disjoint family of stars then gives a label set `O` meeting every star (`tcs_cover`).
-/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal
open Classical

/-- The product estimate for a star: the first coordinate is shared, the others are conditionally independent. -/
theorem tcs_pi_star {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (E : Set (α × α)) (hE : MeasurableSet E) (b : ℝ≥0∞) (hb : ∀ w : α, μ {w' | (w, w') ∈ E} ≤ b) (m : ℕ) :
    (Measure.pi fun _ : Fin (m + 1) => μ) {w | ∀ r : Fin m, (w 0, w r.succ) ∈ E} ≤ b ^ m := by
  set A := {w : Fin (m + 1) → α | ∀ r : Fin m, (w 0, w r.succ) ∈ E} with hAdef
  have hA : MeasurableSet A := by
    have : A = ⋂ r : Fin m, (fun w : Fin (m + 1) → α => (w 0, w r.succ)) ⁻¹' E := by
      ext w; simp [hAdef]
    rw [this]
    exact MeasurableSet.iInter fun r =>
      hE.preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply _))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) 0
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
  have hpre : e ⁻¹' (e.symm ⁻¹' A) = A := by
    ext w; simp
  have h1 := hmp.measure_preimage_equiv (e.symm ⁻¹' A)
  rw [hpre] at h1
  rw [h1]
  have hset : ∀ x : α, Prod.mk x ⁻¹' (e.symm ⁻¹' A) = Set.pi univ (fun _ : Fin m => {w' | (x, w') ∈ E}) := by
    intro x
    ext v
    simp [hAdef, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Set.mem_pi]
  calc (μ.prod (Measure.pi fun _ : Fin m => μ)) (e.symm ⁻¹' A)
      = ∫⁻ x, (Measure.pi fun _ : Fin m => μ) (Prod.mk x ⁻¹' (e.symm ⁻¹' A)) ∂μ :=
        Measure.prod_apply (e.symm.measurable hA)
    _ ≤ ∫⁻ _x, b ^ m ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [hset x, Measure.pi_pi]
        calc ∏ _j : Fin m, μ {w' | (x, w') ∈ E}
            ≤ ∏ _j : Fin m, b := Finset.prod_le_prod' fun j _ => hb x
          _ = b ^ m := by simp
    _ = b ^ m := by simp

/-- Measurability of the star event. -/
theorem tcs_meas {α : Type*} [MeasurableSpace α] (E : Set (α × α)) (hE : MeasurableSet E) (m : ℕ) :
    MeasurableSet {w : Fin (m + 1) → α | ∀ r : Fin m, (w 0, w r.succ) ∈ E} := by
  have : {w : Fin (m + 1) → α | ∀ r : Fin m, (w 0, w r.succ) ∈ E} =
      ⋂ r : Fin m, (fun w : Fin (m + 1) → α => (w 0, w r.succ)) ⁻¹' E := by
    ext w; simp
  rw [this]
  exact MeasurableSet.iInter fun r =>
    hE.preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply _))

/-- Deterministic cover: if no `K` pairwise disjoint stars exist, a set `O` of at most `K (n+2)` labels meets every star. -/
theorem tcs_cover {α : Type*} {N n K : ℕ} (E : Set (α × α)) (Z : Fin N → α)
    (hZ : ¬ ∃ M : Fin K → Fin (n + 2) → Fin N, Function.Injective (Function.uncurry M) ∧
      ∀ e, ∀ r : Fin (n + 1), (Z (M e 0), Z (M e r.succ)) ∈ E) :
    ∃ O : Finset (Fin N), O.card ≤ K * (n + 2) ∧
      ∀ τ : Fin (n + 2) → Fin N, Function.Injective τ → (∀ r : Fin (n + 1), (Z (τ 0), Z (τ r.succ)) ∈ E) →
        ∃ i, τ i ∈ O := by
  classical
  let T : Finset (Fin (n + 2) → Fin N) :=
    Finset.univ.filter fun τ => Function.Injective τ ∧ ∀ r : Fin (n + 1), (Z (τ 0), Z (τ r.succ)) ∈ E
  let ℱ : Finset (Finset (Fin (n + 2) → Fin N)) :=
    T.powerset.filter fun 𝒮 => ∀ τ ∈ 𝒮, ∀ τ' ∈ 𝒮, τ ≠ τ' → ∀ i j, τ i ≠ τ' j
  obtain ⟨𝒮, h𝒮, hmax⟩ := Finset.exists_max_image ℱ Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  have hsub : 𝒮 ⊆ T := Finset.mem_powerset.1 (Finset.mem_filter.1 h𝒮).1
  have hpair := (Finset.mem_filter.1 h𝒮).2
  have hT : ∀ τ ∈ 𝒮, Function.Injective τ ∧ ∀ r : Fin (n + 1), (Z (τ 0), Z (τ r.succ)) ∈ E :=
    fun τ hτ => (Finset.mem_filter.1 (hsub hτ)).2
  have hcard : 𝒮.card < K := by
    by_contra hlt
    obtain ⟨𝒮', hsub', hcard'⟩ := Finset.exists_subset_card_eq (not_lt.1 hlt)
    let g : Fin K → (Fin (n + 2) → Fin N) := fun e => (𝒮'.equivFin.symm (Fin.cast hcard'.symm e)).1
    have hgmem : ∀ e, g e ∈ 𝒮' := fun e => (𝒮'.equivFin.symm (Fin.cast hcard'.symm e)).2
    have ginj : Function.Injective g := by
      intro e e' h
      have h2 := congrArg Fin.val (𝒮'.equivFin.symm.injective (Subtype.ext h))
      exact Fin.ext (by simpa using h2)
    apply hZ
    refine ⟨g, ?_, fun e r => (hT (g e) (hsub' (hgmem e))).2 r⟩
    rintro ⟨e, r⟩ ⟨e', r'⟩ h
    by_cases hee : e = e'
    · subst hee
      have hr : r = r' := (hT (g e) (hsub' (hgmem e))).1 h
      rw [hr]
    · exfalso
      have hne : g e ≠ g e' := fun h' => hee (ginj h')
      exact hpair (g e) (hsub' (hgmem e)) (g e') (hsub' (hgmem e')) hne r r' h
  let O : Finset (Fin N) := 𝒮.biUnion fun τ => Finset.univ.image τ
  refine ⟨O, ?_, ?_⟩
  · calc (𝒮.biUnion fun τ => Finset.univ.image τ).card ≤ 𝒮.card * (n + 2) := by
          refine Finset.card_biUnion_le_card_mul _ _ _ fun τ _ => ?_
          exact (Finset.card_image_le).trans (by simp)
      _ ≤ K * (n + 2) := Nat.mul_le_mul_right _ hcard.le
  · intro τ hτ hstar
    by_contra hno
    have hno' : ∀ i, τ i ∉ O := fun i h => hno ⟨i, h⟩
    have hτ𝒮 : τ ∉ 𝒮 := fun h => hno' 0 (Finset.mem_biUnion.2 ⟨τ, h, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩)
    have hout : ∀ σ ∈ 𝒮, ∀ i j, τ i ≠ σ j := fun σ hσ i j h =>
      hno' i (by rw [h]; exact Finset.mem_biUnion.2 ⟨σ, hσ, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    have hins : insert τ 𝒮 ∈ ℱ := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_⟩
      · exact Finset.insert_subset (Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ, hstar⟩) hsub
      · intro σ hσ σ' hσ' hne i j
        rcases Finset.mem_insert.1 hσ with h1 | h1 <;> rcases Finset.mem_insert.1 hσ' with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · rw [h1]; exact hout σ' h2 i j
        · rw [h2]; exact fun h => hout σ h1 j i h.symm
        · exact hpair σ h1 σ' h2 hne i j
    have hle := hmax _ hins
    rw [Finset.card_insert_of_notMem hτ𝒮] at hle
    omega

/-- **Job S1 `tcl_star`**: for a fixed `c`, `D`, `a`, the constant `C = (n+2)(2a+7)` (with `D = n+1`) does not depend on `N`:
for every `N ≥ 1` and every pair event `E` with fibre bound `N^(-1-c)` and `1 ≤ c D`, stars of `E` are removed by a set `O`
of size `≤ C p` (`p = likelihoodScale N`), outside which every label has fewer than `D` partners. -/
theorem tcl_star (c : ℝ) (D : ℕ) (hD : 1 ≤ c * D) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ (f : ℝ → Phase → ℝ) (t : ℝ) (E : Set (Phase × Phase)), MeasurableSet E →
      (∀ w : Phase, RepulsiveChaos.markLaw f t {w' | (w, w') ∈ E} ≤ ENNReal.ofReal ((N : ℝ) ^ (-1 - c))) →
      IsProbabilityMeasure (RepulsiveChaos.markLaw f t) →
      ∃ G : Set (Fin N → Phase), SampleGood a 1 (RepulsiveChaos.productLaw f t N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * likelihoodScale N ∧
          ∀ i ∉ O, (Finset.univ.filter fun k => k ∉ O ∧ k ≠ i ∧ (Z i, Z k) ∈ E).card < D := by
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; norm_num at hD
    · exact ⟨D - 1, by omega⟩
  refine ⟨((n : ℝ) + 2) * (2 * a + 7), mul_pos (by positivity) (by linarith), fun N hN f t E hE hfib hprob => ?_⟩
  have hN1 : 1 ≤ N := hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hp1 : 1 ≤ likelihoodScale N := (tut_log_le_p N hN1).2
  set p := likelihoodScale N with hpdef
  have hp0 : 0 ≤ p := by linarith
  have hap : 0 ≤ a * p := mul_nonneg ha.le hp0
  set K : ℕ := ⌈2 * a * p⌉₊ + 6 with hKdef
  have hK6 : 6 ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  have hKle : 2 * a * p ≤ (K : ℝ) := by
    have := Nat.le_ceil (2 * a * p)
    rw [hKdef]; push_cast; linarith
  have hKup : (K : ℝ) ≤ 2 * a * p + 7 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * a * p by linarith)
    rw [hKdef]; push_cast; linarith
  have hμeq : RepulsiveChaos.productLaw f t N = Measure.pi fun _ : Fin N => RepulsiveChaos.markLaw f t := rfl
  have : IsProbabilityMeasure (RepulsiveChaos.productLaw f t N) := by rw [hμeq]; infer_instance
  set W : (Fin (n + 2) → Fin N) → Set (Fin N → Phase) :=
    fun τ => {Z | ∀ r : Fin (n + 1), (Z (τ 0), Z (τ r.succ)) ∈ E} with hWdef
  set q : ℝ≥0∞ := (ENNReal.ofReal ((N : ℝ) ^ (-1 - c))) ^ (n + 1) with hqdef
  have hstar_fixed : ∀ M : Fin K → Fin (n + 2) → Fin N, Function.Injective (Function.uncurry M) →
      RepulsiveChaos.productLaw f t N (⋂ e, W (M e)) ≤ (ENNReal.ofReal 1 * q) ^ K := by
    intro M hM
    have hset : (⋂ e, W (M e)) = {Z : Fin N → Phase | ∀ e, (fun r => Z (M e r)) ∈
        {w : Fin (n + 2) → Phase | ∀ r : Fin (n + 1), (w 0, w r.succ) ∈ E}} := by
      ext Z; simp [hWdef]
    have hA := tcs_meas (E) (hE) (n + 1)
    have hpi := tcs_pi_star (RepulsiveChaos.markLaw f t) (E) (hE)
      (ENNReal.ofReal ((N : ℝ) ^ (-1 - c))) (hfib) (n + 1)
    calc RepulsiveChaos.productLaw f t N (⋂ e, W (M e))
        = (Measure.pi fun _ : Fin (n + 2) => RepulsiveChaos.markLaw f t)
            {w : Fin (n + 2) → Phase | ∀ r : Fin (n + 1), (w 0, w r.succ) ∈ E} ^ K := by
          rw [hμeq, hset]
          exact arr_coarse_family (RepulsiveChaos.markLaw f t) _ hA M hM
      _ ≤ q ^ K := pow_le_pow_left₀ (by simp) hpi K
      _ = (ENNReal.ofReal 1 * q) ^ K := by rw [ENNReal.ofReal_one, one_mul]
  have hmean : (N : ℝ≥0∞) ^ (n + 2) * q ≤ ENNReal.ofReal 1 := by
    rw [hqdef]
    have hx : (0 : ℝ) ≤ (N : ℝ) ^ (-1 - c) := Real.rpow_nonneg hNpos.le _
    rw [← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hNpos.le,
      ← ENNReal.ofReal_mul (pow_nonneg hNpos.le _)]
    apply ENNReal.ofReal_le_ofReal
    have key : (N : ℝ) ^ (n + 2) * ((N : ℝ) ^ (-1 - c)) ^ (n + 1) = (N : ℝ) ^ (1 - c * ((n : ℝ) + 1)) := by
      have e1 : ((N : ℝ) ^ (-1 - c)) ^ (n + 1) = (N : ℝ) ^ ((-1 - c) * ((n : ℝ) + 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
      have e2 : (N : ℝ) ^ (n + 2) = (N : ℝ) ^ ((n : ℝ) + 2) := by
        rw [← Real.rpow_natCast]; congr 1; push_cast; ring
      rw [e1, e2, ← Real.rpow_add hNpos]; congr 1; ring
    have hD' : 1 ≤ c * ((n : ℝ) + 1) := by have := hD; push_cast at this; linarith
    rw [key]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) (by linarith)
  set B : Set (Fin N → Phase) := {Z | ∃ M : Fin K → Fin (n + 2) → Fin N,
    Function.Injective (Function.uncurry M) ∧ ∀ e, Z ∈ W (M e)} with hBdef
  have hB := arr_probe_count_of_mean (RepulsiveChaos.productLaw f t N) W q 1 1 zero_le_one zero_le_one
    hmean hstar_fixed
  have hfac : ((1 : ℝ) * 1) ^ K / (K.factorial : ℝ) ≤ Real.exp (-(a * p)) := by
    rw [one_mul]
    have h6 : (6 : ℝ) * 1 ≤ K := by have : (6 : ℝ) ≤ K := by exact_mod_cast hK6
                                    linarith
    have h1 := tut_pow_div_fact_le 1 zero_le_one K h6 hK1
    have h2 := tut_half_pow_le K (2 * a * p) hKle
    refine h1.trans (h2.trans (Real.exp_le_exp.2 ?_))
    have hl : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
    nlinarith [mul_nonneg hap (by linarith : (0 : ℝ) ≤ 2 * Real.log 2 - 1)]
  refine ⟨(toMeasurable (RepulsiveChaos.productLaw f t N) B)ᶜ, ?_, ?_⟩
  · unfold SampleGood
    refine ⟨(measurableSet_toMeasurable _ _).compl, ?_⟩
    rw [compl_compl, measure_toMeasurable, one_mul, neg_mul]
    exact hB.trans (ENNReal.ofReal_le_ofReal hfac)
  · intro Z hZ
    have hZB : Z ∉ B := fun h => hZ (subset_toMeasurable _ _ h)
    obtain ⟨O, hOcard, hcov⟩ := tcs_cover (E) Z (fun ⟨M, hM, h⟩ => hZB ⟨M, hM, h⟩)
    refine ⟨O, ?_, ?_⟩
    · have hc : (O.card : ℝ) ≤ (K : ℝ) * ((n : ℝ) + 2) := by
        have : (O.card : ℝ) ≤ ((K * (n + 2) : ℕ) : ℝ) := by exact_mod_cast hOcard
        push_cast at this; linarith
      have hn2 : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
      calc (O.card : ℝ) ≤ (K : ℝ) * ((n : ℝ) + 2) := hc
        _ ≤ (2 * a * p + 7) * ((n : ℝ) + 2) := mul_le_mul_of_nonneg_right hKup hn2
        _ ≤ ((n : ℝ) + 2) * (2 * a + 7) * p := by nlinarith [mul_nonneg hn2 (sub_nonneg.2 hp1)]
    · intro i hi
      by_contra hge
      obtain ⟨T', hsub', hcard'⟩ := Finset.exists_subset_card_eq (not_lt.1 hge)
      let g : Fin (n + 1) → Fin N := fun r => (T'.equivFin.symm (Fin.cast hcard'.symm r)).1
      have hgmem : ∀ r, g r ∈ T' := fun r => (T'.equivFin.symm (Fin.cast hcard'.symm r)).2
      have ginj : Function.Injective g := by
        intro e e' h
        have h2 := congrArg Fin.val (T'.equivFin.symm.injective (Subtype.ext h))
        exact Fin.ext (by simpa using h2)
      have hF : ∀ r, g r ∈ Finset.univ.filter (fun k => k ∉ O ∧ k ≠ i ∧ (Z i, Z k) ∈ E) :=
        fun r => hsub' (hgmem r)
      let τ : Fin (n + 2) → Fin N := Fin.cons i g
      have hτ0 : τ 0 = i := Fin.cons_zero _ _
      have hτs : ∀ r : Fin (n + 1), τ r.succ = g r := fun r => Fin.cons_succ _ _ _
      have hinj : Function.Injective τ := by
        intro a' b' hab
        rcases Fin.eq_zero_or_eq_succ a' with rfl | ⟨r, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ b' with rfl | ⟨r', rfl⟩
        · rfl
        · exfalso
          rw [hτ0, hτs] at hab
          exact (Finset.mem_filter.1 (hF r')).2.2.1 hab.symm
        · exfalso
          rw [hτ0, hτs] at hab
          exact (Finset.mem_filter.1 (hF r)).2.2.1 hab
        · rw [hτs, hτs] at hab
          rw [ginj hab]
      have hpair : ∀ r : Fin (n + 1), (Z (τ 0), Z (τ r.succ)) ∈ E := fun r => by
        rw [hτ0, hτs]; exact (Finset.mem_filter.1 (hF r)).2.2.2
      obtain ⟨j, hj⟩ := hcov τ hinj hpair
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨r, rfl⟩
      · rw [hτ0] at hj; exact hi hj
      · rw [hτs] at hj; exact (Finset.mem_filter.1 (hF r)).2.1 hj

end ChaosF.Proofs
