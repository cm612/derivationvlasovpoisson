module

public import ChaosF.Section7.Proofs.TclClassRef

/-! # Point B3 (Z-level): the abstract class lemma for predicates on configurations (Job STG, bdybrief B3)

`stg_class_z` is `stg_class_abs` with the class predicate `W e τ Z` allowed to depend on the whole configuration
`Z` (the fine visits use the predictor `dz`, which depends on `Z`). The only probabilistic input is
`μ {Z | ∃ k label-disjoint tuples τ with W e τ Z} ≤ (M e)^k / k!` for every `k`.
-/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Classical S6 S7
open scoped ENNReal

/-- The event that `k` label-disjoint tuples all satisfy the configuration-level predicate `W`. -/
def stg_zbad {N n : ℕ} (W : (Fin (n + 2) → Fin N) → Config N → Prop) (k : ℕ) : Set (Config N) :=
  {Z | ∃ Mm : Fin k → Fin (n + 2) → Fin N, Function.Injective (Function.uncurry Mm) ∧ ∀ j, W (Mm j) Z}

/-- **Class lemma, configuration level** (Job STG, point B3 Z-level). -/
theorem stg_class_z (n : ℕ) (a : ℝ) (ha : 0 < a) (q₀ : ℕ) (C₁ : ℝ) (m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ N₀ : ℕ, ∀ (N : ℕ) (μ : Measure (Config N)) [IsProbabilityMeasure μ], N₀ ≤ N →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ q₀ → (Fintype.card ι : ℝ) ≤ C₁ * (Real.log N) ^ m₁ →
      ∀ (W : ι → (Fin (n + 2) → Fin N) → Config N → Prop) (M : ι → ℝ),
        (∀ e, 0 ≤ M e ∧ ∀ k : ℕ, μ (stg_zbad (W e) k) ≤ ENNReal.ofReal ((M e) ^ k / (k.factorial : ℝ))) →
        ∃ G : Set (Config N), SampleGood a 1 μ G ∧ ∀ Z ∈ G, ∃ O : Finset (Fin N),
          (O.card : ℝ) ≤ C * (Real.log N) ^ m * likelihoodScale N ∧
          (∀ e, ∀ 𝒮 : Finset (Fin (n + 2) → Fin N), (∀ τ ∈ 𝒮, ∀ i, τ i ∉ O) →
            (∀ τ ∈ 𝒮, Function.Injective τ ∧ W e τ Z) →
            ∀ D : ℕ, (∀ v : Fin N, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ D) → (𝒮.card : ℝ) ≤ C * M e * D) ∧
          (∀ e, M e ≤ likelihoodScale N → ∀ τ : Fin (n + 2) → Fin N, Function.Injective τ →
            W e τ Z → ∃ i, τ i ∈ O) := by
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 6 + 2 * (10 * (q₀ : ℝ) + |a| + 1) := ⟨_, rfl⟩
  have hq0 : (0 : ℝ) ≤ q₀ := Nat.cast_nonneg _
  have habs := abs_nonneg a
  have hA6 : 6 ≤ A := by rw [hAdef]; linarith
  have hA0 : 0 ≤ A := by linarith
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hAlog : 10 * (q₀ : ℝ) + |a| + 1 ≤ A * Real.log 2 := by
    have h1 : A * 0.69 ≤ A * Real.log 2 := mul_le_mul_of_nonneg_left hl2.le hA0
    linarith
  have hAlog' : 10 * (q₀ : ℝ) + a ≤ A * Real.log 2 := by linarith [le_abs_self a]
  refine ⟨((n : ℝ) + 2) * (2 * A + 2) * (|C₁| + 1), ?_, m₁, 3, ?_⟩
  · exact mul_pos (mul_pos (by positivity) (by linarith)) (by positivity)
  intro N μ _ hN ι _ hι hιlog W M hQ
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hlogp, hp1⟩ := tut_log_le_p N hN1
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hL0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hB0 : (0 : ℝ) ≤ ((n : ℝ) + 2) * (2 * A + 2) := mul_nonneg (by positivity) (by linarith)
  have hcι : (Fintype.card ι : ℝ) ≤ Real.exp (10 * (q₀ : ℝ) * likelihoodScale N) := by
    refine hι.trans ?_
    have e1 : Real.exp ((q₀ : ℝ) * Real.log N) = (N : ℝ) ^ q₀ := by
      rw [Real.exp_natCast_mul, Real.exp_log hNpos]
    rw [← e1]
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_left hlogp hq0]
  -- each class: the bad event has probability at most `exp (-(A p log 2))`
  have hbad_le : ∀ e, μ (stg_zbad (W e) (tcl_ref_k A (likelihoodScale N) (M e))) ≤
      ENNReal.ofReal (Real.exp (-(A * likelihoodScale N * Real.log 2))) := by
    intro e
    have hM0 := (hQ e).1
    have hk := tcl_ref_k_ge A (likelihoodScale N) (M e)
    have hk6 : 6 * M e ≤ (tcl_ref_k A (likelihoodScale N) (M e) : ℝ) := by
      have h1 : 6 * M e ≤ A * M e := mul_le_mul_of_nonneg_right hA6 hM0
      have h2 : A * M e ≤ A * (likelihoodScale N + M e) := mul_le_mul_of_nonneg_left (by linarith) hA0
      linarith
    have hAp : A * likelihoodScale N ≤ (tcl_ref_k A (likelihoodScale N) (M e) : ℝ) := by
      have h2 : A * likelihoodScale N ≤ A * (likelihoodScale N + M e) :=
        mul_le_mul_of_nonneg_left (by linarith) hA0
      linarith
    have hk1 := tcl_ref_k_pos A (likelihoodScale N) (M e)
    refine ((hQ e).2 (tcl_ref_k A (likelihoodScale N) (M e))).trans ?_
    refine (ENNReal.ofReal_le_ofReal (tut_pow_div_fact_le (M e) hM0 _ hk6 hk1)).trans ?_
    exact ENNReal.ofReal_le_ofReal (tut_half_pow_le _ _ hAp)
  have hfin : (Fintype.card ι : ℝ) * Real.exp (-(A * likelihoodScale N * Real.log 2))
      ≤ Real.exp (-(a * likelihoodScale N)) := by
    calc (Fintype.card ι : ℝ) * Real.exp (-(A * likelihoodScale N * Real.log 2))
        ≤ Real.exp (10 * (q₀ : ℝ) * likelihoodScale N) * Real.exp (-(A * likelihoodScale N * Real.log 2)) :=
          mul_le_mul_of_nonneg_right hcι (Real.exp_pos _).le
      _ = Real.exp (10 * (q₀ : ℝ) * likelihoodScale N + -(A * likelihoodScale N * Real.log 2)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(a * likelihoodScale N)) :=
          Real.exp_le_exp.2 (by nlinarith [mul_nonneg hp0 (sub_nonneg.2 hAlog')])
  have hB : μ
      (⋃ e ∈ (Finset.univ : Finset ι), stg_zbad (W e) (tcl_ref_k A (likelihoodScale N) (M e)))
      ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * Real.exp (-(A * likelihoodScale N * Real.log 2))) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun e _ => hbad_le e).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  refine ⟨(toMeasurable μ
    (⋃ e ∈ (Finset.univ : Finset ι), stg_zbad (W e) (tcl_ref_k A (likelihoodScale N) (M e))))ᶜ, ?_, ?_⟩
  · unfold SampleGood
    refine ⟨(measurableSet_toMeasurable _ _).compl, ?_⟩
    rw [compl_compl, measure_toMeasurable, one_mul, neg_mul]
    exact hB.trans (ENNReal.ofReal_le_ofReal hfin)
  intro Z hZ
  have hZB : Z ∉ (⋃ e ∈ (Finset.univ : Finset ι), stg_zbad (W e) (tcl_ref_k A (likelihoodScale N) (M e))) :=
    fun h => hZ (subset_toMeasurable _ _ h)
  have hZb : ∀ e, Z ∉ stg_zbad (W e) (tcl_ref_k A (likelihoodScale N) (M e)) := fun e h =>
    hZB (Set.mem_iUnion₂.2 ⟨e, Finset.mem_univ e, h⟩)
  -- no `k` label-disjoint tuples of one class: a pairwise label-disjoint family has at most `k` members
  have hK : ∀ e, ∀ 𝒟 : Finset (Fin (n + 2) → Fin N),
      (∀ τ ∈ 𝒟, Function.Injective τ ∧ W e τ Z) →
      (∀ τ ∈ 𝒟, ∀ τ' ∈ 𝒟, τ ≠ τ' → ∀ i j, τ i ≠ τ' j) →
      𝒟.card ≤ tcl_ref_k A (likelihoodScale N) (M e) := by
    intro e 𝒟 hcl hdis
    by_contra hlt
    have hk : tcl_ref_k A (likelihoodScale N) (M e) ≤ 𝒟.card := by
      have := not_le.1 hlt; omega
    obtain ⟨𝒟', hsub, hcard'⟩ := Finset.exists_subset_card_eq hk
    let eqv := 𝒟'.equivFin
    let σ : Fin (tcl_ref_k A (likelihoodScale N) (M e)) → 𝒟' :=
      fun j => eqv.symm (Fin.cast hcard'.symm j)
    have hσ : Function.Injective σ := by
      intro j j' h
      have h3 := eqv.symm.injective h
      exact Fin.ext (by simpa using congrArg Fin.val h3)
    have hmem : ∀ j, (σ j).1 ∈ 𝒟 := fun j => hsub (σ j).2
    have hcl' : ∀ j, Function.Injective (σ j).1 ∧ W e (σ j).1 Z :=
      fun j => hcl (σ j).1 (hmem j)
    apply hZb e
    unfold stg_zbad
    refine ⟨fun j => (σ j).1, ?_, fun j => (hcl' j).2⟩
    rintro ⟨j, r⟩ ⟨j', r'⟩ h
    have h' : (σ j).1 r = (σ j').1 r' := h
    by_cases hs : (σ j).1 = (σ j').1
    · have hjj : j = j' := by
        have h2 : σ j = σ j' := Subtype.ext hs
        have h3 := eqv.symm.injective h2
        exact Fin.ext (by simpa using congrArg Fin.val h3)
      subst hjj
      have hrr : r = r' := (hcl' j).1 h'
      rw [hrr]
    · exact absurd h' (hdis _ (hmem j) _ (hmem j') hs r r')
  -- the label-trimming lemma for each class
  let 𝒯 : ι → Finset (Fin (n + 2) → Fin N) :=
    fun e => Finset.univ.filter fun τ => Function.Injective τ ∧ W e τ Z
  have hmem𝒯 : ∀ e τ, τ ∈ 𝒯 e ↔ (Function.Injective τ ∧ W e τ Z) := fun e τ => by
    simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and]
  have hOe : ∀ e, ∃ O : Finset (Fin N), O.card ≤ (n + 2) * tcl_ref_k A (likelihoodScale N) (M e) ∧
      ∀ τ ∈ 𝒯 e, ∃ i, τ i ∈ O := fun e =>
    (tuple_trim_proof (n + 2) _ (𝒯 e) (by omega)
      (fun 𝒟 hsub hdis => hK e 𝒟 (fun τ hτ => (hmem𝒯 e τ).1 (hsub hτ)) hdis)).1
  choose Oe hOe using hOe
  obtain ⟨O, hOdef⟩ : ∃ O : Finset (Fin N),
      O = Finset.univ.biUnion (fun e => if M e ≤ likelihoodScale N then Oe e else ∅) := ⟨_, rfl⟩
  have hOsub : ∀ e, M e ≤ likelihoodScale N → Oe e ⊆ O := by
    intro e h x hx
    rw [hOdef]
    exact Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, by rw [if_pos h]; exact hx⟩
  have hterm : ∀ e, ((if M e ≤ likelihoodScale N then Oe e else ∅ : Finset (Fin N)).card : ℝ)
      ≤ ((n : ℝ) + 2) * (2 * A + 2) * likelihoodScale N := by
    intro e
    split_ifs with h
    · have h1 := (hOe e).1
      have h2 : ((Oe e).card : ℝ) ≤ ((n : ℝ) + 2) * (tcl_ref_k A (likelihoodScale N) (M e) : ℝ) := by
        exact_mod_cast h1
      have h3 := tcl_ref_k_le A (likelihoodScale N) (M e) hA0 hp0 (hQ e).1
      have h4 : (tcl_ref_k A (likelihoodScale N) (M e) : ℝ) ≤ (2 * A + 2) * likelihoodScale N := by
        nlinarith [mul_le_mul_of_nonneg_left h hA0]
      calc ((Oe e).card : ℝ) ≤ ((n : ℝ) + 2) * (tcl_ref_k A (likelihoodScale N) (M e) : ℝ) := h2
        _ ≤ ((n : ℝ) + 2) * ((2 * A + 2) * likelihoodScale N) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = ((n : ℝ) + 2) * (2 * A + 2) * likelihoodScale N := by ring
    · rw [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hB0 hp0
  have hcardO : (O.card : ℝ) ≤ (Fintype.card ι : ℝ) * (((n : ℝ) + 2) * (2 * A + 2) * likelihoodScale N) := by
    have h1 : O.card ≤ ∑ e ∈ (Finset.univ : Finset ι),
        (if M e ≤ likelihoodScale N then Oe e else ∅).card := by
      rw [hOdef]; exact Finset.card_biUnion_le
    have h2 : (O.card : ℝ) ≤ ∑ e ∈ (Finset.univ : Finset ι),
        (((if M e ≤ likelihoodScale N then Oe e else ∅ : Finset (Fin N)).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    refine h2.trans ?_
    refine (Finset.sum_le_sum fun e _ => hterm e).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_refl]
  have hY : 0 ≤ ((n : ℝ) + 2) * (2 * A + 2) * likelihoodScale N := mul_nonneg hB0 hp0
  have hX : 0 ≤ (Real.log N) ^ m₁ * (((n : ℝ) + 2) * (2 * A + 2) * likelihoodScale N) :=
    mul_nonneg (pow_nonneg hL0 _) hY
  have hcardO' : (O.card : ℝ) ≤
      ((n : ℝ) + 2) * (2 * A + 2) * (|C₁| + 1) * (Real.log N) ^ m₁ * likelihoodScale N := by
    have h2 : (Fintype.card ι : ℝ) * (((n : ℝ) + 2) * (2 * A + 2) * likelihoodScale N)
        ≤ C₁ * ((Real.log N) ^ m₁ * (((n : ℝ) + 2) * (2 * A + 2) * likelihoodScale N)) :=
      (mul_le_mul_of_nonneg_right hιlog hY).trans (le_of_eq (mul_assoc _ _ _))
    have h3 := mul_le_mul_of_nonneg_right (show C₁ ≤ |C₁| + 1 by linarith [le_abs_self C₁]) hX
    have h4 : (|C₁| + 1) * ((Real.log N) ^ m₁ * (((n : ℝ) + 2) * (2 * A + 2) * likelihoodScale N))
        = ((n : ℝ) + 2) * (2 * A + 2) * (|C₁| + 1) * (Real.log N) ^ m₁ * likelihoodScale N := by ring
    exact hcardO.trans (h2.trans (h3.trans (le_of_eq h4)))
  refine ⟨O, hcardO', ?_, ?_⟩
  · intro e 𝒮 hlab hmem D hD
    have hM0 := (hQ e).1
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have hCpos : 0 ≤ ((n : ℝ) + 2) * (2 * A + 2) * (|C₁| + 1) :=
      mul_nonneg hB0 (by linarith [abs_nonneg C₁])
    by_cases h : M e ≤ likelihoodScale N
    · have h𝒮 : 𝒮 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro τ hτ
        obtain ⟨hinj, hq⟩ := hmem τ hτ
        obtain ⟨i, hi⟩ := (hOe e).2 τ ((hmem𝒯 e τ).2 ⟨hinj, hq⟩)
        exact hlab τ hτ i (hOsub e h hi)
      rw [h𝒮, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg hCpos hM0) hD0
    · have hK𝒮 : ∀ 𝒟 ⊆ 𝒮, (∀ τ ∈ 𝒟, ∀ τ' ∈ 𝒟, τ ≠ τ' → ∀ i j, τ i ≠ τ' j) →
          𝒟.card ≤ tcl_ref_k A (likelihoodScale N) (M e) :=
        fun 𝒟 hsub hdis => hK e 𝒟 (fun τ hτ => hmem τ (hsub hτ)) hdis
      have hcount := (tuple_trim_proof (n + 2) _ 𝒮 (by omega) hK𝒮).2 D (fun v => by convert hD v)
      have hcount' : (𝒮.card : ℝ) ≤ ((n : ℝ) + 2) * (tcl_ref_k A (likelihoodScale N) (M e) : ℝ) * D := by
        exact_mod_cast hcount
      have hKM : (tcl_ref_k A (likelihoodScale N) (M e) : ℝ) ≤ (2 * A + 2) * M e := by
        have h3 := tcl_ref_k_le A (likelihoodScale N) (M e) hA0 hp0 hM0
        have h1 : A * (likelihoodScale N + M e) ≤ A * (2 * M e) :=
          mul_le_mul_of_nonneg_left (by linarith [not_le.1 h]) hA0
        nlinarith
      have hW : 0 ≤ ((n : ℝ) + 2) * (2 * A + 2) * M e * D := by
        have : 0 ≤ ((n : ℝ) + 2) * (2 * A + 2) := hB0
        exact mul_nonneg (mul_nonneg this hM0) hD0
      calc (𝒮.card : ℝ) ≤ ((n : ℝ) + 2) * (tcl_ref_k A (likelihoodScale N) (M e) : ℝ) * D := hcount'
        _ ≤ ((n : ℝ) + 2) * ((2 * A + 2) * M e) * D :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKM (by positivity)) hD0
        _ ≤ ((n : ℝ) + 2) * (2 * A + 2) * (|C₁| + 1) * M e * D := by
            nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ |C₁| + 1 by linarith [abs_nonneg C₁]) hW]
  · intro e hMe τ hinj hq
    obtain ⟨i, hi⟩ := (hOe e).2 τ ((hmem𝒯 e τ).2 ⟨hinj, hq⟩)
    exact ⟨i, hOsub e hMe hi⟩



end ChaosF.Proofs
