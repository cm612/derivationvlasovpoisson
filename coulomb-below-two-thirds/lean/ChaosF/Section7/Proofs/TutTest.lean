module

public import ChaosF.Section7.Proofs.ArrProbeDisjoint
public import ChaosF.Section7.Proofs.TupleTrim
public import ChaosF.Section7.Proofs.TutAux

/-! # Job TT: the general positive test on one array

Statements (fixed; they are used by other writers):
* `tut_tuple_test`: for a family of classes `Q e` of `n+2`-tuples with coarse masses `M e`, for all `z` in the shells,
  there is a good event on which every class has at most `C (p + (z/R)^2 M e)` pairwise disjoint tuples.
* `tut_remove`, `tut_count`: the two consequences of `tuple_trim` (removal of labels, and counting with bounded degree).
* `tut_shell`: the shells are a `2`-net of `[ε, ρ]`, and `Fine` and `Uw` pass to them.

Notation: `p = likelihoodScale N`, `R = scRf N`, `q = charge N`.  No statement here is known to be false.
-/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Classical S6 S7
open scoped ENNReal

/-- The index `k = ⌈A (p + (z/R)² M)⌉ + 1` of the bad family (Job TT). -/
noncomputable def tut_k (A p R M z : ℝ) : ℕ := ⌈A * (p + (z / R) ^ 2 * M)⌉₊ + 1

/-- The event of the probe lemma: `k` tuples of one class at scale `z` with labels in general position. -/
noncomputable def tut_bad (F : Pred) {N : ℕ} (L : Restart N) (back : Bool) (κ : ℝ) (n : ℕ) (Q : (Fin (n + 2) → Phase) → Prop) (k : ℕ) (z : ℝ) : Set (Config N) :=
  {Z | ∃ Mm : Fin k → Fin (n + 2) → Fin N, Function.Injective (Function.uncurry Mm) ∧
    ∀ j, Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (Mm j 0) (Mm j 1) ∧ Q fun r => Z (Mm j r)}

/-- **General test** (Job TT): the disjoint tuples of each class are few on a good event. -/
theorem tut_tuple_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (hκ : 0 < κ) (n : ℕ) (a : ℝ) (ha : 0 < a) (q₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N →
      F.Setup (L.I.from' back) P Bs T pad Cf cf N → L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' → L.T' ≤ F.θ →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ q₀ →
      ∀ (Q Q' : ι → (Fin (n + 2) → Phase) → Prop) (M : ι → ℝ),
        (∀ e, MeasurableSet {w | Q' e w} ∧
          (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → Q e w → Q' e (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) ∧
          0 ≤ M e ∧
          (N : ℝ≥0∞) ^ (n + 2) * (Measure.pi fun _ : Fin (n + 2) => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
            {w | Q' e w ∧ scBf N / 4 ≤ ‖(F.E.φ F.α (L.I.from' back) (w 0) - F.E.φ F.α (L.I.from' back) (w 1)).2‖ ∧
              ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
              ‖(F.E.φ t (L.I.from' back) (w 0) - F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 20 * scRf N} ≤ ENNReal.ofReal (M e)) →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' back) N) G ∧
          ∀ Z ∈ G, ∀ e, ∀ z ∈ shells F.E N, ∃ K : ℕ, (K : ℝ) ≤ C * (likelihoodScale N + (z / scRf N) ^ 2 * M e) ∧
            ∀ 𝒟 : Finset (Fin (n + 2) → Fin N),
              (∀ τ ∈ 𝒟, Function.Injective τ ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧ Q e fun r => Z (τ r)) →
              (∀ τ ∈ 𝒟, ∀ τ' ∈ 𝒟, τ ≠ τ' → ∀ i j, τ i ≠ τ' j) → 𝒟.card ≤ K := by
  obtain ⟨C₀, hC₀, N₀, hprobe⟩ := arr_probe_disjoint P hP Bs T pad Cf cf κ hκ n
  have hq0 : (0 : ℝ) ≤ q₀ := Nat.cast_nonneg _
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 6 * C₀ + 2 * (10 * (q₀ : ℝ) + 17 + |a|) := ⟨_, rfl⟩
  have habs := abs_nonneg a
  have hA6 : 6 * C₀ ≤ A := by rw [hAdef]; linarith
  have hApos : 0 < A := by linarith
  have hAlog : 10 * (q₀ : ℝ) + 17 + |a| ≤ A * Real.log 2 := by
    have hl2 : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
    nlinarith [mul_nonneg hApos.le (sub_nonneg.2 hl2.le)]
  refine ⟨A + 1, by linarith, N₀, ?_⟩
  intro F N L back hN hS ha1 hab hbT hTθ ι _ hι Q Q' M hQ
  have hN1 : 1 ≤ N := by have := hS.two; omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hlogp, hp1⟩ := tut_log_le_p N hN1
  have hratio := tut_ratio_le F.E.β hS.env.beta N hN1
  have hερ : F.E.ε N ≤ scRho N := hratio.2.1
  have hεpos : 0 < F.E.ε N := hratio.1
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hbad_le : ∀ e, ∀ z ∈ shells F.E N,
      productLaw F.E.f (L.I.from' back) N (tut_bad F L back κ n (Q e) (tut_k A (likelihoodScale N) (scRf N) (M e) z) z)
        ≤ ENNReal.ofReal (Real.exp (-(A * likelihoodScale N * Real.log 2))) := by
    intro e z hz
    have hm : 0 ≤ M e := (hQ e).2.2.1
    have hy0 : 0 ≤ (z / scRf N) ^ 2 * M e := mul_nonneg (sq_nonneg _) hm
    have hx0 : 0 ≤ C₀ * (z / scRf N) ^ 2 * M e := mul_nonneg (mul_nonneg hC₀.le (sq_nonneg _)) hm
    have hzI := tut_shell_mem F.E N z hz hερ
    have hk := hprobe F N L back hN hS ha1 hab hbT hTθ (Q e) (Q' e) (hQ e).1 (hQ e).2.1 (M e) hm
      (hQ e).2.2.2 z hzI (tut_k A (likelihoodScale N) (scRf N) (M e) z)
    have hXle : A * (likelihoodScale N + (z / scRf N) ^ 2 * M e) ≤
        ((⌈A * (likelihoodScale N + (z / scRf N) ^ 2 * M e)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have hk6 : 6 * (C₀ * (z / scRf N) ^ 2 * M e) ≤ ((tut_k A (likelihoodScale N) (scRf N) (M e) z : ℕ) : ℝ) := by
      unfold tut_k; push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hA6) hy0, mul_nonneg hApos.le hp0]
    have hk1 : 1 ≤ tut_k A (likelihoodScale N) (scRf N) (M e) z := by unfold tut_k; omega
    have hfac := tut_pow_div_fact_le (C₀ * (z / scRf N) ^ 2 * M e) hx0 _ hk6 hk1
    have hAp : A * likelihoodScale N ≤ ((tut_k A (likelihoodScale N) (scRf N) (M e) z : ℕ) : ℝ) := by
      unfold tut_k; push_cast
      nlinarith [mul_nonneg hApos.le hy0]
    have hhalf := tut_half_pow_le _ _ hAp
    calc productLaw F.E.f (L.I.from' back) N (tut_bad F L back κ n (Q e) (tut_k A (likelihoodScale N) (scRf N) (M e) z) z)
        ≤ ENNReal.ofReal ((C₀ * (z / scRf N) ^ 2 * M e) ^ (tut_k A (likelihoodScale N) (scRf N) (M e) z)
            / ((tut_k A (likelihoodScale N) (scRf N) (M e) z).factorial : ℝ)) := hk
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (tut_k A (likelihoodScale N) (scRf N) (M e) z)) :=
          ENNReal.ofReal_le_ofReal hfac
      _ ≤ ENNReal.ofReal (Real.exp (-(A * likelihoodScale N * Real.log 2))) :=
          ENNReal.ofReal_le_ofReal hhalf
  have hsumE : ∑ e ∈ (Finset.univ : Finset ι), ∑ z ∈ shells F.E N, ENNReal.ofReal (Real.exp (-(A * likelihoodScale N * Real.log 2)))
      = ENNReal.ofReal (∑ e ∈ (Finset.univ : Finset ι), ∑ z ∈ shells F.E N, Real.exp (-(A * likelihoodScale N * Real.log 2))) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => Finset.sum_nonneg fun z _ => (Real.exp_pos _).le)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => (Real.exp_pos _).le)]
  have hB : productLaw F.E.f (L.I.from' back) N
      (⋃ e ∈ (Finset.univ : Finset ι), ⋃ z ∈ shells F.E N, tut_bad F L back κ n (Q e) (tut_k A (likelihoodScale N) (scRf N) (M e) z) z)
        ≤ ENNReal.ofReal (∑ e ∈ (Finset.univ : Finset ι), ∑ z ∈ shells F.E N, Real.exp (-(A * likelihoodScale N * Real.log 2))) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun e _ => (measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun z hz => hbad_le e z hz)) ?_
    exact hsumE.le
  have hreal : ∑ e ∈ (Finset.univ : Finset ι), ∑ z ∈ shells F.E N, Real.exp (-(A * likelihoodScale N * Real.log 2))
      ≤ Real.exp (-(a * likelihoodScale N)) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcι : (Fintype.card ι : ℝ) ≤ Real.exp (10 * (q₀ : ℝ) * likelihoodScale N) := by
      refine hι.trans ?_
      have e1 : Real.exp ((q₀ : ℝ) * Real.log N) = (N : ℝ) ^ q₀ := by
        rw [Real.exp_natCast_mul, Real.exp_log hNpos]
      rw [← e1]
      apply Real.exp_le_exp.2
      nlinarith [hlogp, hq0]
    have hcs : ((shells F.E N).card : ℝ) ≤ Real.exp (17 * likelihoodScale N) := by
      have := tut_shells_card_le F.E N hN1 hS.env.beta
      have := Real.add_one_le_exp (17 * likelihoodScale N)
      linarith
    have hfin : 10 * (q₀ : ℝ) + 17 + a ≤ A * Real.log 2 := by linarith [le_abs_self a]
    calc (Fintype.card ι : ℝ) * (((shells F.E N).card : ℝ) * Real.exp (-(A * likelihoodScale N * Real.log 2)))
        ≤ Real.exp (10 * (q₀ : ℝ) * likelihoodScale N) *
            (Real.exp (17 * likelihoodScale N) * Real.exp (-(A * likelihoodScale N * Real.log 2))) :=
          mul_le_mul hcι (mul_le_mul_of_nonneg_right hcs (Real.exp_pos _).le)
            (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (10 * (q₀ : ℝ) * likelihoodScale N + (17 * likelihoodScale N + -(A * likelihoodScale N * Real.log 2))) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-(a * likelihoodScale N)) := by
          apply Real.exp_le_exp.2
          nlinarith [mul_nonneg hp0 (sub_nonneg.2 hfin)]
  refine ⟨(toMeasurable (productLaw F.E.f (L.I.from' back) N) (⋃ e ∈ (Finset.univ : Finset ι), ⋃ z ∈ shells F.E N, tut_bad F L back κ n (Q e) (tut_k A (likelihoodScale N) (scRf N) (M e) z) z))ᶜ, ?_, ?_⟩
  · unfold SampleGood
    refine ⟨(measurableSet_toMeasurable _ _).compl, ?_⟩
    rw [compl_compl, measure_toMeasurable, one_mul, neg_mul]
    exact hB.trans (ENNReal.ofReal_le_ofReal hreal)
  · intro Z hZ e z hz
    have hZB : Z ∉ (⋃ e ∈ (Finset.univ : Finset ι), ⋃ z ∈ shells F.E N, tut_bad F L back κ n (Q e) (tut_k A (likelihoodScale N) (scRf N) (M e) z) z) :=
      fun h => hZ (subset_toMeasurable _ _ h)
    have hZb : Z ∉ tut_bad F L back κ n (Q e) (tut_k A (likelihoodScale N) (scRf N) (M e) z) z := fun h =>
      hZB (Set.mem_iUnion₂.2 ⟨e, Finset.mem_univ e, Set.mem_iUnion₂.2 ⟨z, hz, h⟩⟩)
    have hm : 0 ≤ M e := (hQ e).2.2.1
    have hy0 : 0 ≤ (z / scRf N) ^ 2 * M e := mul_nonneg (sq_nonneg _) hm
    refine ⟨⌈A * (likelihoodScale N + (z / scRf N) ^ 2 * M e)⌉₊, ?_, ?_⟩
    · have hXnn : 0 ≤ A * (likelihoodScale N + (z / scRf N) ^ 2 * M e) :=
        mul_nonneg hApos.le (by linarith)
      have hc := Nat.ceil_lt_add_one hXnn
      nlinarith [hy0, hp1]
    · intro 𝒟 hcl hdis
      by_contra hlt
      have hk : tut_k A (likelihoodScale N) (scRf N) (M e) z ≤ 𝒟.card := by
        unfold tut_k; have := not_le.1 hlt; omega
      obtain ⟨𝒟', hsub, hcard'⟩ := Finset.exists_subset_card_eq hk
      let eqv := 𝒟'.equivFin
      let σ : Fin (tut_k A (likelihoodScale N) (scRf N) (M e) z) → 𝒟' :=
        fun j => eqv.symm (Fin.cast hcard'.symm j)
      have hσ : Function.Injective σ := by
        intro j j' h
        have h3 := eqv.symm.injective h
        exact Fin.ext (by simpa using congrArg Fin.val h3)
      have hmem : ∀ j, (σ j).1 ∈ 𝒟 := fun j => hsub (σ j).2
      have hcl' : ∀ j, Function.Injective (σ j).1 ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') ((σ j).1 0) ((σ j).1 1) ∧ Q e fun r => Z ((σ j).1 r) :=
        fun j => hcl (σ j).1 (hmem j)
      apply hZb
      simp only [tut_bad, Set.mem_setOf_eq]
      refine ⟨fun j => (σ j).1, ?_, fun j => ⟨(hcl' j).2.1, (hcl' j).2.2⟩⟩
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

/-- **Removal** (`tuple_trim`, part 1): the tuples of a class are met by few labels. -/
theorem tut_remove (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (hκ : 0 < κ) (n : ℕ) (a : ℝ) (ha : 0 < a) (q₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N →
      F.Setup (L.I.from' back) P Bs T pad Cf cf N → L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' → L.T' ≤ F.θ →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ q₀ →
      ∀ (Q Q' : ι → (Fin (n + 2) → Phase) → Prop) (M : ι → ℝ),
        (∀ e, MeasurableSet {w | Q' e w} ∧
          (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → Q e w → Q' e (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) ∧
          0 ≤ M e ∧
          (N : ℝ≥0∞) ^ (n + 2) * (Measure.pi fun _ : Fin (n + 2) => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
            {w | Q' e w ∧ scBf N / 4 ≤ ‖(F.E.φ F.α (L.I.from' back) (w 0) - F.E.φ F.α (L.I.from' back) (w 1)).2‖ ∧
              ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
              ‖(F.E.φ t (L.I.from' back) (w 0) - F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 20 * scRf N} ≤ ENNReal.ofReal (M e)) →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' back) N) G ∧
          ∀ Z ∈ G, ∀ e, ∀ z ∈ shells F.E N, ∃ O : Finset (Fin N),
            (O.card : ℝ) ≤ (n + 2) * (C * (likelihoodScale N + (z / scRf N) ^ 2 * M e)) ∧
            ∀ τ : Fin (n + 2) → Fin N, Function.Injective τ → Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) →
              Q e (fun r => Z (τ r)) → ∃ i, τ i ∈ O := by
  obtain ⟨C, hC, N₀, h⟩ := tut_tuple_test P hP Bs T pad Cf cf κ hκ n a ha q₀
  refine ⟨C, hC, N₀, fun F N L back hN h1 h2 h3 h4 h5 ι _ hι Q Q' M hQ => ?_⟩
  obtain ⟨G, hG, hK⟩ := h F N L back hN h1 h2 h3 h4 h5 ι hι Q Q' M hQ
  refine ⟨G, hG, fun Z hZ e z hz => ?_⟩
  obtain ⟨K, hKC, hKb⟩ := hK Z hZ e z hz
  classical
  obtain ⟨⟨O, hO, hcov⟩, -⟩ := tuple_trim_proof (n + 2) K
    (Finset.univ.filter fun τ => Function.Injective τ ∧
      Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧ Q e fun r => Z (τ r))
    (by omega) (fun 𝒟 hsub hdis => hKb 𝒟 (fun τ hτ => (Finset.mem_filter.1 (hsub hτ)).2) hdis)
  refine ⟨O, ?_, fun τ hinj hfine hq => hcov τ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hinj, hfine, hq⟩)⟩
  have hOc : (O.card : ℝ) ≤ ((n + 2) * K : ℕ) := by exact_mod_cast hO
  calc (O.card : ℝ) ≤ ((n + 2) * K : ℕ) := hOc
    _ = ((n : ℝ) + 2) * K := by push_cast; ring
    _ ≤ ((n : ℝ) + 2) * (C * (likelihoodScale N + (z / scRf N) ^ 2 * M e)) :=
        mul_le_mul_of_nonneg_left hKC (by positivity)

/-- **Counting** (`tuple_trim`, part 2): with degree at most `D` per label, a family of tuples of a class has at most `(n+2) C(…) D` members. -/
theorem tut_count (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (hκ : 0 < κ) (n : ℕ) (a : ℝ) (ha : 0 < a) (q₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N →
      F.Setup (L.I.from' back) P Bs T pad Cf cf N → L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' → L.T' ≤ F.θ →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ q₀ →
      ∀ (Q Q' : ι → (Fin (n + 2) → Phase) → Prop) (M : ι → ℝ),
        (∀ e, MeasurableSet {w | Q' e w} ∧
          (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → Q e w → Q' e (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) ∧
          0 ≤ M e ∧
          (N : ℝ≥0∞) ^ (n + 2) * (Measure.pi fun _ : Fin (n + 2) => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
            {w | Q' e w ∧ scBf N / 4 ≤ ‖(F.E.φ F.α (L.I.from' back) (w 0) - F.E.φ F.α (L.I.from' back) (w 1)).2‖ ∧
              ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
              ‖(F.E.φ t (L.I.from' back) (w 0) - F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 20 * scRf N} ≤ ENNReal.ofReal (M e)) →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' back) N) G ∧
          ∀ Z ∈ G, ∀ e, ∀ z ∈ shells F.E N, ∀ 𝒮 : Finset (Fin (n + 2) → Fin N),
            (∀ τ ∈ 𝒮, Function.Injective τ ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧ Q e fun r => Z (τ r)) →
            ∀ D : ℕ, (∀ v : Fin N, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ D) →
              (𝒮.card : ℝ) ≤ (n + 2) * (C * (likelihoodScale N + (z / scRf N) ^ 2 * M e)) * D := by
  obtain ⟨C, hC, N₀, h⟩ := tut_tuple_test P hP Bs T pad Cf cf κ hκ n a ha q₀
  refine ⟨C, hC, N₀, fun F N L back hN h1 h2 h3 h4 h5 ι _ hι Q Q' M hQ => ?_⟩
  obtain ⟨G, hG, hK⟩ := h F N L back hN h1 h2 h3 h4 h5 ι hι Q Q' M hQ
  refine ⟨G, hG, fun Z hZ e z hz 𝒮 hmem D hD => ?_⟩
  obtain ⟨K, hKC, hKb⟩ := hK Z hZ e z hz
  classical
  obtain ⟨-, hD'⟩ := tuple_trim_proof (n + 2) K 𝒮 (by omega)
    (fun 𝒟 hsub hdis => hKb 𝒟 (fun τ hτ => hmem τ (hsub hτ)) hdis)
  have h5 : 𝒮.card ≤ (n + 2) * K * D := hD' D (fun v => by convert hD v)
  have h6 : (𝒮.card : ℝ) ≤ ((n : ℝ) + 2) * K * D := by exact_mod_cast h5
  calc (𝒮.card : ℝ) ≤ ((n : ℝ) + 2) * K * D := h6
    _ ≤ ((n : ℝ) + 2) * (C * (likelihoodScale N + (z / scRf N) ^ 2 * M e)) * D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKC (by positivity)) (Nat.cast_nonneg _)

/-- **Shells** (`shells`): every `z ∈ [ε, ρ]` has a shell `z' ∈ [z, 2z]`; `Fine` passes to larger radii and `Uw` at `z` is at most `2 q / z'`. -/
theorem tut_shell (E : Env) (N : ℕ) (hε : 0 < E.ε N) (z : ℝ) (hz : z ∈ Icc (E.ε N) (scRho N)) :
    ∃ z' ∈ shells E N, z ≤ z' ∧ z' ≤ 2 * z := by
  exact tut_shell_exists E N hε z hz

/-- **Shells, part 2**: the monotonicity of `Fine` and the bound on `Uw`, at a shell `z' ∈ [z, 2z]`. -/
theorem tut_shell_fine (F : Pred) (N : ℕ) (L : Restart N) (back : Bool) (Z : Config N) (κ : ℝ) (hκ : 0 ≤ κ)
    (y : Fin N → Fin N → ℝ → Pos) (z z' : ℝ) (hz : 0 < z) (J : Set ℝ) (hzz : z ≤ z') (hz'z : z' ≤ 2 * z) (i j : Fin N) :
    (Fine F L back Z y κ z J i j → Fine F L back Z y κ z' J i j) ∧
      Uw F L back Z y κ z J i j ≤ 2 * (charge N / z') := by
  have hq : 0 ≤ charge N := by
    have : charge N = (N : ℝ)⁻¹ := rfl
    rw [this]; positivity
  constructor
  · intro hF
    unfold Fine at hF ⊢
    obtain ⟨hne, hspd, t, ht, hy⟩ := hF
    exact ⟨hne, hspd, t, ht, hy.trans (mul_le_mul_of_nonneg_left hzz hκ)⟩
  · have hz' : 0 < z' := lt_of_lt_of_le hz hzz
    by_cases hF : Fine F L back Z y κ z J i j
    · have hF' : Fine F L back Z y κ z' J i j := by
        unfold Fine at hF ⊢
        obtain ⟨hne, hspd, t, ht, hy⟩ := hF
        exact ⟨hne, hspd, t, ht, hy.trans (mul_le_mul_of_nonneg_left hzz hκ)⟩
      unfold Uw
      rw [if_pos hF]
      have h1 : charge N / z ≤ 2 * charge N / z' := by
        rw [div_le_div_iff₀ hz hz']
        nlinarith [mul_le_mul_of_nonneg_left hz'z hq]
      calc charge N / z ≤ 2 * charge N / z' := h1
        _ = 2 * (charge N / z') := by ring
    · unfold Uw
      rw [if_neg hF]
      have : 0 ≤ charge N / z' := div_nonneg hq hz'.le
      linarith

end ChaosF.Proofs
