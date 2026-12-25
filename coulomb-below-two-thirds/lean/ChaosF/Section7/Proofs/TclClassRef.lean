module

public import ChaosF.Section7.Proofs.ArrProbeIndependent
public import ChaosF.Section7.Proofs.ArrProbeDensity
public import ChaosF.Section7.Proofs.TupleTrim
public import ChaosF.Section7.Proofs.TutAux

/-! # Job REF: the class lemma with independent marks only (no fine visit)

`tcl_class_ref`: for one family of classes `Q e` of `n+2`-tuples with coarse masses `M e`, there is a good event
on which the labels of a set `O` of size `C (log N)^m p` (`p = likelihoodScale N`) meet every class-`e` tuple
family whose masses are at most `p`, and on which every class-`e` family of tuples avoiding `O` with degree
bound `D` has at most `C M e D` members.  Only the independence of the marks enters (`arr_coarse_family`,
`arr_probe_count_of_mean`), so the probability bound is `(M e)^k / k!` per family of `k` disjoint tuples.

`tcl_ref_empty`: the corollary, namely that no injective tuple of class `e` avoids `O` when `M e ≤ p`.
-/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Classical S6 S7
open scoped ENNReal

/-- The number of disjoint tuples of one class that forces a bad event (Job REF). -/
noncomputable def tcl_ref_k (A p M : ℝ) : ℕ := ⌈A * (p + M)⌉₊ + 1

/-- The event that `k` disjoint tuples (labels pairwise distinct) all belong to the class `Q`. -/
def tcl_ref_bad {N n : ℕ} (Q : (Fin (n + 2) → Phase) → Prop) (k : ℕ) : Set (Config N) :=
  {Z | ∃ Mm : Fin k → Fin (n + 2) → Fin N, Function.Injective (Function.uncurry Mm) ∧
    ∀ j, Q (fun r => Z (Mm j r))}

theorem tcl_ref_k_ge (A p M : ℝ) : A * (p + M) ≤ (tcl_ref_k A p M : ℝ) := by
  unfold tcl_ref_k; push_cast
  have := Nat.le_ceil (A * (p + M)); linarith

theorem tcl_ref_k_le (A p M : ℝ) (hA : 0 ≤ A) (hp : 0 ≤ p) (hM : 0 ≤ M) :
    (tcl_ref_k A p M : ℝ) ≤ A * (p + M) + 2 := by
  unfold tcl_ref_k; push_cast
  have := Nat.ceil_lt_add_one (mul_nonneg hA (add_nonneg hp hM))
  linarith

theorem tcl_ref_k_pos (A p M : ℝ) : 1 ≤ tcl_ref_k A p M := by
  unfold tcl_ref_k; omega

/-- Coarse-mass bound for `k` disjoint tuples of one class, from the independence of the marks. -/
theorem tcl_ref_bad_le {N n : ℕ} (ν : Measure Phase) [IsProbabilityMeasure ν]
    (A : Set (Fin (n + 2) → Phase)) (hA : MeasurableSet A) (m : ℝ) (hm : 0 ≤ m)
    (hmean : (N : ℝ≥0∞) ^ (n + 2) * (Measure.pi fun _ : Fin (n + 2) => ν) A ≤ ENNReal.ofReal m) (k : ℕ) :
    (Measure.pi fun _ : Fin N => ν) {Z : Fin N → Phase | ∃ Mm : Fin k → Fin (n + 2) → Fin N,
        Function.Injective (Function.uncurry Mm) ∧ ∀ j, (fun r => Z (Mm j r)) ∈ A} ≤
      ENNReal.ofReal ((1 * m) ^ k / (k.factorial : ℝ)) := by
  have h := arr_probe_count_of_mean (k := k) (Measure.pi fun _ : Fin N => ν)
    (fun τ : Fin (n + 2) → Fin N => {Z : Fin N → Phase | (fun r => Z (τ r)) ∈ A})
    ((Measure.pi fun _ : Fin (n + 2) => ν) A) 1 m zero_le_one hm hmean ?_
  · exact h
  · intro Mm hMm
    show (Measure.pi fun _ : Fin N => ν) (⋂ j, {Z : Fin N → Phase | (fun r => Z (Mm j r)) ∈ A}) ≤ _
    have hset : (⋂ j, {Z : Fin N → Phase | (fun r => Z (Mm j r)) ∈ A}) =
        {Z : Fin N → Phase | ∀ j, (fun r => Z (Mm j r)) ∈ A} := by
      ext Z; simp only [Set.mem_iInter, Set.mem_setOf_eq]
    rw [hset, arr_coarse_family ν A hA Mm hMm, ENNReal.ofReal_one, one_mul]

/-- Core statement: the class lemma together with the covering property (used for the corollary). -/
theorem tcl_ref_core (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (n : ℕ) (a : ℝ) (ha : 0 < a)
    (q₀ : ℕ) (C₁ : ℝ) (m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ q₀ → (Fintype.card ι : ℝ) ≤ C₁ * (Real.log N) ^ m₁ →
      ∀ (Q : ι → (Fin (n + 2) → Phase) → Prop) (M : ι → ℝ),
        (∀ e, MeasurableSet {w | Q e w} ∧ 0 ≤ M e ∧
          (N : ℝ≥0∞) ^ (n + 2) * (Measure.pi fun _ : Fin (n + 2) => RepulsiveChaos.markLaw F.E.f s) {w | Q e w}
            ≤ ENNReal.ofReal (M e)) →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f s N) G ∧ ∀ Z ∈ G, ∃ O : Finset (Fin N),
          (O.card : ℝ) ≤ C * (Real.log N) ^ m * likelihoodScale N ∧
          (∀ e, ∀ 𝒮 : Finset (Fin (n + 2) → Fin N), (∀ τ ∈ 𝒮, ∀ i, τ i ∉ O) →
            (∀ τ ∈ 𝒮, Function.Injective τ ∧ Q e fun r => Z (τ r)) →
            ∀ D : ℕ, (∀ v : Fin N, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ D) → (𝒮.card : ℝ) ≤ C * M e * D) ∧
          (∀ e, M e ≤ likelihoodScale N → ∀ τ : Fin (n + 2) → Fin N, Function.Injective τ →
            Q e (fun r => Z (τ r)) → ∃ i, τ i ∈ O) := by
  have hdens := (arr_probe_density P Bs T pad Cf cf).choose_spec.2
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
  intro F N s hN hS ι _ hι hιlog Q M hQ
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hlogp, hp1⟩ := tut_log_le_p N hN1
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hL0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  obtain ⟨-, -, -, hprob⟩ := hdens F N s hS
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f s) := hprob
  have hpl : productLaw F.E.f s N = Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw F.E.f s) := rfl
  have hB0 : (0 : ℝ) ≤ ((n : ℝ) + 2) * (2 * A + 2) := mul_nonneg (by positivity) (by linarith)
  have hcι : (Fintype.card ι : ℝ) ≤ Real.exp (10 * (q₀ : ℝ) * likelihoodScale N) := by
    refine hι.trans ?_
    have e1 : Real.exp ((q₀ : ℝ) * Real.log N) = (N : ℝ) ^ q₀ := by
      rw [Real.exp_natCast_mul, Real.exp_log hNpos]
    rw [← e1]
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_left hlogp hq0]
  -- each class: the bad event has probability at most `exp (-(A p log 2))`
  have hbad_le : ∀ e, productLaw F.E.f s N (tcl_ref_bad (Q e) (tcl_ref_k A (likelihoodScale N) (M e))) ≤
      ENNReal.ofReal (Real.exp (-(A * likelihoodScale N * Real.log 2))) := by
    intro e
    have hM0 := (hQ e).2.1
    have hk := tcl_ref_k_ge A (likelihoodScale N) (M e)
    have hk6 : 6 * (1 * M e) ≤ (tcl_ref_k A (likelihoodScale N) (M e) : ℝ) := by
      have h1 : 6 * M e ≤ A * M e := mul_le_mul_of_nonneg_right hA6 hM0
      have h2 : A * M e ≤ A * (likelihoodScale N + M e) := mul_le_mul_of_nonneg_left (by linarith) hA0
      linarith
    have hAp : A * likelihoodScale N ≤ (tcl_ref_k A (likelihoodScale N) (M e) : ℝ) := by
      have h2 : A * likelihoodScale N ≤ A * (likelihoodScale N + M e) :=
        mul_le_mul_of_nonneg_left (by linarith) hA0
      linarith
    have hk1 := tcl_ref_k_pos A (likelihoodScale N) (M e)
    rw [hpl]
    refine (tcl_ref_bad_le (RepulsiveChaos.markLaw F.E.f s) {w | Q e w} (hQ e).1 (M e) hM0 (hQ e).2.2 _).trans ?_
    refine (ENNReal.ofReal_le_ofReal (tut_pow_div_fact_le (1 * M e) (by linarith) _ hk6 hk1)).trans ?_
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
  have hB : productLaw F.E.f s N
      (⋃ e ∈ (Finset.univ : Finset ι), tcl_ref_bad (Q e) (tcl_ref_k A (likelihoodScale N) (M e)))
      ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * Real.exp (-(A * likelihoodScale N * Real.log 2))) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun e _ => hbad_le e).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  refine ⟨(toMeasurable (productLaw F.E.f s N)
    (⋃ e ∈ (Finset.univ : Finset ι), tcl_ref_bad (Q e) (tcl_ref_k A (likelihoodScale N) (M e))))ᶜ, ?_, ?_⟩
  · unfold SampleGood
    refine ⟨(measurableSet_toMeasurable _ _).compl, ?_⟩
    rw [compl_compl, measure_toMeasurable, one_mul, neg_mul]
    exact hB.trans (ENNReal.ofReal_le_ofReal hfin)
  intro Z hZ
  have hZB : Z ∉ (⋃ e ∈ (Finset.univ : Finset ι), tcl_ref_bad (Q e) (tcl_ref_k A (likelihoodScale N) (M e))) :=
    fun h => hZ (subset_toMeasurable _ _ h)
  have hZb : ∀ e, Z ∉ tcl_ref_bad (Q e) (tcl_ref_k A (likelihoodScale N) (M e)) := fun e h =>
    hZB (Set.mem_iUnion₂.2 ⟨e, Finset.mem_univ e, h⟩)
  -- no `k` label-disjoint tuples of one class: a pairwise label-disjoint family has at most `k` members
  have hK : ∀ e, ∀ 𝒟 : Finset (Fin (n + 2) → Fin N),
      (∀ τ ∈ 𝒟, Function.Injective τ ∧ Q e fun r => Z (τ r)) →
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
    have hcl' : ∀ j, Function.Injective (σ j).1 ∧ Q e fun r => Z ((σ j).1 r) :=
      fun j => hcl (σ j).1 (hmem j)
    apply hZb e
    unfold tcl_ref_bad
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
    fun e => Finset.univ.filter fun τ => Function.Injective τ ∧ Q e fun r => Z (τ r)
  have hmem𝒯 : ∀ e τ, τ ∈ 𝒯 e ↔ (Function.Injective τ ∧ Q e fun r => Z (τ r)) := fun e τ => by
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
      have h3 := tcl_ref_k_le A (likelihoodScale N) (M e) hA0 hp0 (hQ e).2.1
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
    have hM0 := (hQ e).2.1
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

/-- **Class lemma without fine visits** (Job REF, `tcl_class_ref`). -/
theorem tcl_class_ref (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (n : ℕ) (a : ℝ) (ha : 0 < a)
    (q₀ : ℕ) (C₁ : ℝ) (m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ q₀ → (Fintype.card ι : ℝ) ≤ C₁ * (Real.log N) ^ m₁ →
      ∀ (Q : ι → (Fin (n + 2) → Phase) → Prop) (M : ι → ℝ),
        (∀ e, MeasurableSet {w | Q e w} ∧ 0 ≤ M e ∧
          (N : ℝ≥0∞) ^ (n + 2) * (Measure.pi fun _ : Fin (n + 2) => RepulsiveChaos.markLaw F.E.f s) {w | Q e w}
            ≤ ENNReal.ofReal (M e)) →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f s N) G ∧ ∀ Z ∈ G, ∃ O : Finset (Fin N),
          (O.card : ℝ) ≤ C * (Real.log N) ^ m * likelihoodScale N ∧
          ∀ e, ∀ 𝒮 : Finset (Fin (n + 2) → Fin N), (∀ τ ∈ 𝒮, ∀ i, τ i ∉ O) →
            (∀ τ ∈ 𝒮, Function.Injective τ ∧ Q e fun r => Z (τ r)) →
            ∀ D : ℕ, (∀ v : Fin N, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ D) → (𝒮.card : ℝ) ≤ C * M e * D := by
  obtain ⟨C, hC, m, N₀, h⟩ := tcl_ref_core P hP Bs T pad Cf cf n a ha q₀ C₁ m₁
  refine ⟨C, hC, m, N₀, fun F N s hN hS ι _ h1 h2 Q M hQ => ?_⟩
  obtain ⟨G, hG, hZ⟩ := h F N s hN hS ι h1 h2 Q M hQ
  refine ⟨G, hG, fun Z hZ' => ?_⟩
  obtain ⟨O, hO, h𝒮, -⟩ := hZ Z hZ'
  exact ⟨O, hO, h𝒮⟩

/-- **Corollary** (Job REF, `tcl_ref_empty`): if `M e ≤ likelihoodScale N`, no injective tuple of class `e`
avoids the set `O`. -/
theorem tcl_ref_empty (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (n : ℕ) (a : ℝ) (ha : 0 < a)
    (q₀ : ℕ) (C₁ : ℝ) (m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ q₀ → (Fintype.card ι : ℝ) ≤ C₁ * (Real.log N) ^ m₁ →
      ∀ (Q : ι → (Fin (n + 2) → Phase) → Prop) (M : ι → ℝ),
        (∀ e, MeasurableSet {w | Q e w} ∧ 0 ≤ M e ∧
          (N : ℝ≥0∞) ^ (n + 2) * (Measure.pi fun _ : Fin (n + 2) => RepulsiveChaos.markLaw F.E.f s) {w | Q e w}
            ≤ ENNReal.ofReal (M e)) →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f s N) G ∧ ∀ Z ∈ G, ∃ O : Finset (Fin N),
          (O.card : ℝ) ≤ C * (Real.log N) ^ m * likelihoodScale N ∧
          ∀ e, M e ≤ likelihoodScale N → ∀ τ : Fin (n + 2) → Fin N, Function.Injective τ →
            Q e (fun r => Z (τ r)) → ∃ i, τ i ∈ O := by
  obtain ⟨C, hC, m, N₀, h⟩ := tcl_ref_core P hP Bs T pad Cf cf n a ha q₀ C₁ m₁
  refine ⟨C, hC, m, N₀, fun F N s hN hS ι _ h1 h2 Q M hQ => ?_⟩
  obtain ⟨G, hG, hZ⟩ := h F N s hN hS ι h1 h2 Q M hQ
  refine ⟨G, hG, fun Z hZ' => ?_⟩
  obtain ⟨O, hO, -, hc⟩ := hZ Z hZ'
  exact ⟨O, hO, hc⟩

end ChaosF.Proofs
