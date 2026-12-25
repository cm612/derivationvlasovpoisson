module

public import ChaosF.Section7.Proofs.TutTest

/-! # Point B: the class lemma (Job TCL)

`tcl_class` combines `tut_remove` (removal of labels) and `tut_count` (counting with degree bound `D`) for one family
of classes `Q e` with coarse masses `M e`.  Output: a set `O` of labels of size `C log^m N · p` such that every family
of tuples of a class `e` at a scale `z` avoiding `O` has at most `C (z/R)² M e · D` members, `D` the degree bound.
The number of classes `card ι` (hypothesis `hιlog`) and of shells (`tcl_shells_card`) are logarithmic.
-/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Classical S6 S7
open scoped ENNReal

/-- `log N ≥ 1` for `N ≥ 3`. -/
theorem tcl_log_ge_one (N : ℕ) (h3 : 3 ≤ N) : 1 ≤ Real.log N := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast h3
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3' : Real.exp 1 ≤ (N : ℝ) := le_trans he.le hN3
  have := Real.log_le_log (Real.exp_pos 1) h3'
  rwa [Real.log_exp] at this

/-- The number of shells is at most `4 log N` (for `N ≥ 3`). -/
theorem tcl_shells_card (E : Env) (N : ℕ) (hN : 3 ≤ N) (hβ : 7 / 10 ≤ E.β ∧ E.β ≤ 739 / 1000) :
    ((shells E N).card : ℝ) ≤ 4 * Real.log N := by
  obtain ⟨hε, _, hr⟩ := tut_ratio_le E.β hβ N (by omega)
  have hεE : E.ε N = coreRadius E.β N := rfl
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hrpos : 0 < scRho N / coreRadius E.β N := by
    have : 0 < scRho N := by simp [scRho, powScale]; positivity
    exact div_pos this hε
  have hcard : (shells E N).card ≤ ⌈Real.logb 2 (scRho N / E.ε N)⌉₊ + 1 := by
    unfold shells
    refine (Finset.card_image_le).trans ?_
    simp
  rw [hεE] at hcard
  have hlog : Real.logb 2 (scRho N / coreRadius E.β N) ≤ Real.logb 2 N :=
    (Real.logb_le_logb (by norm_num) hrpos hNpos).2 hr
  have hlogN : 0 ≤ Real.logb 2 N := Real.logb_nonneg (by norm_num) hN1
  have hceil : ((⌈Real.logb 2 (scRho N / coreRadius E.β N)⌉₊ : ℕ) : ℝ) ≤ Real.logb 2 N + 1 := by
    rcases le_or_gt (Real.logb 2 (scRho N / coreRadius E.β N)) 0 with h | h
    · rw [Nat.ceil_eq_zero.2 h]; simp; linarith
    · have := Nat.ceil_lt_add_one h.le; linarith
  have hc : ((shells E N).card : ℝ) ≤ Real.logb 2 N + 2 := by
    have : ((shells E N).card : ℝ) ≤ ((⌈Real.logb 2 (scRho N / coreRadius E.β N)⌉₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    push_cast at this
    linarith
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hL1 : 1 ≤ Real.log N := tcl_log_ge_one N hN
  have hlb : Real.logb 2 N = Real.log N / Real.log 2 := rfl
  rw [hlb] at hc
  have hdiv : Real.log N / Real.log 2 ≤ 2 * Real.log N := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log N) (by linarith : (0 : ℝ) ≤ Real.log 2 - 0.5)]
  linarith

/-- **Class lemma** (point B): labels removed by `O = O(log^m N · p)` leave tuples of each class with count
`≤ C (z/R)² M e · D` for every degree bound `D`. -/
theorem tcl_class (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (hκ : 0 < κ) (n : ℕ) (a : ℝ) (ha : 0 < a)
    (q₀ : ℕ) (C₁ : ℝ) (m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N →
      F.Setup (L.I.from' back) P Bs T pad Cf cf N → L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' → L.T' ≤ F.θ →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ q₀ → (Fintype.card ι : ℝ) ≤ C₁ * (Real.log N) ^ m₁ →
      ∀ (Q Q' : ι → (Fin (n + 2) → Phase) → Prop) (M : ι → ℝ),
        (∀ e, MeasurableSet {w | Q' e w} ∧
          (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → Q e w → Q' e (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) ∧
          0 ≤ M e ∧
          (N : ℝ≥0∞) ^ (n + 2) * (Measure.pi fun _ : Fin (n + 2) => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
            {w | Q' e w ∧ scBf N / 4 ≤ ‖(F.E.φ F.α (L.I.from' back) (w 0) - F.E.φ F.α (L.I.from' back) (w 1)).2‖ ∧
              ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
              ‖(F.E.φ t (L.I.from' back) (w 0) - F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 20 * scRf N} ≤ ENNReal.ofReal (M e)) →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' back) N) G ∧
          ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * (Real.log N) ^ m * likelihoodScale N ∧
            ∀ e, ∀ z ∈ shells F.E N, ∀ 𝒮 : Finset (Fin (n + 2) → Fin N),
              (∀ τ ∈ 𝒮, ∀ i, τ i ∉ O) →
              (∀ τ ∈ 𝒮, Function.Injective τ ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧
                Q e fun r => Z (τ r)) →
              ∀ D : ℕ, (∀ v : Fin N, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ D) →
                (𝒮.card : ℝ) ≤ C * ((z / scRf N) ^ 2 * M e) * D := by
  classical
  obtain ⟨Cr, hCr, N₁, hr⟩ := tut_remove P hP Bs T pad Cf cf κ hκ n (a + 1) (by linarith) q₀
  obtain ⟨Cc, hCc, N₂, hc⟩ := tut_count P hP Bs T pad Cf cf κ hκ n (a + 1) (by linarith) q₀
  refine ⟨8 * ((n : ℝ) + 2) * (Cr + Cc) * (|C₁| + 1) + 1, ?_, m₁ + 1, max N₁ (max N₂ 3), ?_⟩
  · have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hn2) (add_pos hCr hCc))
      (by positivity : (0 : ℝ) < |C₁| + 1)
    linarith
  intro F N L back hN hS ha1 hab hbT hTθ ι _ hι hιlog Q Q' M hQ
  have hNr : N₁ ≤ N := (le_max_left _ _).trans hN
  have hNc : N₂ ≤ N := ((le_max_left N₂ 3).trans (le_max_right _ _)).trans hN
  have h3 : 3 ≤ N := ((le_max_right N₂ 3).trans (le_max_right _ _)).trans hN
  obtain ⟨Gr, hGr, hr'⟩ := hr F N L back hNr hS ha1 hab hbT hTθ ι hι Q Q' M hQ
  obtain ⟨Gc, hGc, hc'⟩ := hc F N L back hNc hS ha1 hab hbT hTθ ι hι Q Q' M hQ
  have hp1 : 1 ≤ likelihoodScale N := (tut_log_le_p N (by omega)).2
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hL0 : 0 ≤ Real.log N := by linarith [tcl_log_ge_one N h3]
  have hL1 := tcl_log_ge_one N h3
  have hn2 : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
  have hβ := hS.env.beta
  choose! O hOc hOv using hr'
  have hCoef : 8 * ((n : ℝ) + 2) * Cr * |C₁| ≤ 8 * ((n : ℝ) + 2) * (Cr + Cc) * (|C₁| + 1) + 1 := by
    nlinarith [mul_nonneg hn2 hCr.le, mul_nonneg (mul_nonneg hn2 hCc.le) (abs_nonneg C₁), mul_nonneg hn2 hCc.le,
      abs_nonneg C₁, mul_nonneg (mul_nonneg hn2 hCr.le) (abs_nonneg C₁)]
  have hCC : 2 * ((n : ℝ) + 2) * Cc ≤ 8 * ((n : ℝ) + 2) * (Cr + Cc) * (|C₁| + 1) + 1 := by
    nlinarith [mul_nonneg hn2 hCr.le, mul_nonneg (mul_nonneg hn2 hCc.le) (abs_nonneg C₁), mul_nonneg hn2 hCc.le,
      abs_nonneg C₁, mul_nonneg (mul_nonneg hn2 hCr.le) (abs_nonneg C₁)]
  refine ⟨Gr ∩ Gc, ?_, ?_⟩
  · unfold SampleGood at hGr hGc ⊢
    obtain ⟨hGrm, hGrb⟩ := hGr
    obtain ⟨hGcm, hGcb⟩ := hGc
    refine ⟨hGrm.inter hGcm, ?_⟩
    have hx : Real.exp (-(a + 1) * likelihoodScale N)
        = Real.exp (-a * likelihoodScale N) * Real.exp (-likelihoodScale N) := by
      rw [← Real.exp_add]; congr 1; ring
    have hep : 2 ≤ Real.exp (likelihoodScale N) := by
      have h1 := Real.add_one_le_exp 1
      have h2 := Real.exp_le_exp.2 hp1
      linarith
    have hinv : Real.exp (-likelihoodScale N) * Real.exp (likelihoodScale N) = 1 := by
      rw [← Real.exp_add]; simp
    have h2e : 2 * Real.exp (-likelihoodScale N) ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hep (Real.exp_pos (-likelihoodScale N)).le]
    have hy := Real.exp_pos (-a * likelihoodScale N)
    have hkey : 1 * Real.exp (-(a + 1) * likelihoodScale N) + 1 * Real.exp (-(a + 1) * likelihoodScale N)
        ≤ 1 * Real.exp (-a * likelihoodScale N) := by
      rw [hx]; nlinarith [mul_nonneg hy.le (sub_nonneg.2 h2e)]
    calc (productLaw F.E.f (L.I.from' back) N) (Gr ∩ Gc)ᶜ
        = (productLaw F.E.f (L.I.from' back) N) (Grᶜ ∪ Gcᶜ) := by rw [Set.compl_inter]
      _ ≤ (productLaw F.E.f (L.I.from' back) N) Grᶜ + (productLaw F.E.f (L.I.from' back) N) Gcᶜ :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 * Real.exp (-(a + 1) * likelihoodScale N))
            + ENNReal.ofReal (1 * Real.exp (-(a + 1) * likelihoodScale N)) := add_le_add hGrb hGcb
      _ = ENNReal.ofReal (1 * Real.exp (-(a + 1) * likelihoodScale N)
            + 1 * Real.exp (-(a + 1) * likelihoodScale N)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (1 * Real.exp (-a * likelihoodScale N)) := ENNReal.ofReal_le_ofReal hkey
  · intro Z hZ
    have hZr : Z ∈ Gr := hZ.1
    have hZc : Z ∈ Gc := hZ.2
    obtain ⟨Oez, hOez⟩ : ∃ f : ι → ℝ → Finset (Fin N),
        ∀ e z, f e z = if (z / scRf N) ^ 2 * M e ≤ likelihoodScale N then O Z e z else ∅ := ⟨_, fun _ _ => rfl⟩
    obtain ⟨Ofin, hOfin⟩ : ∃ Ofin : Finset (Fin N),
        Ofin = Finset.univ.biUnion (fun e => (shells F.E N).biUnion fun z => Oez e z) := ⟨_, rfl⟩
    refine ⟨Ofin, ?_, ?_⟩
    · have hterm : ∀ e : ι, ∀ z ∈ shells F.E N,
          ((Oez e z).card : ℝ) ≤ ((n : ℝ) + 2) * (Cr * (2 * likelihoodScale N)) := by
        intro e z hz
        rw [hOez e z]
        split_ifs with h
        · have h1 := (hOc Z hZr e z hz)
          have hX : likelihoodScale N + (z / scRf N) ^ 2 * M e ≤ 2 * likelihoodScale N := by linarith
          have h2 : ((n : ℝ) + 2) * (Cr * (likelihoodScale N + (z / scRf N) ^ 2 * M e))
              ≤ ((n : ℝ) + 2) * (Cr * (2 * likelihoodScale N)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX hCr.le) hn2
          exact h1.trans h2
        · rw [Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg hn2 (mul_nonneg hCr.le (by linarith))
      have hcardO : (Ofin.card : ℝ) ≤ ∑ e : ι, ∑ z ∈ shells F.E N, ((Oez e z).card : ℝ) := by
        have h1 : Ofin.card ≤ ∑ e ∈ (Finset.univ : Finset ι), ((shells F.E N).biUnion fun z => Oez e z).card := by
          rw [hOfin]; exact Finset.card_biUnion_le
        have h2 : ∀ e ∈ (Finset.univ : Finset ι), ((shells F.E N).biUnion fun z => Oez e z).card
            ≤ ∑ z ∈ shells F.E N, (Oez e z).card := fun e _ => Finset.card_biUnion_le
        have h3' := h1.trans (Finset.sum_le_sum h2)
        exact_mod_cast h3'
      have hsum : ∑ e : ι, ∑ z ∈ shells F.E N, ((Oez e z).card : ℝ)
          ≤ ∑ e : ι, ∑ z ∈ shells F.E N, ((n : ℝ) + 2) * (Cr * (2 * likelihoodScale N)) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun z hz => hterm e z hz
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hsum
      have hA : (Fintype.card ι : ℝ) ≤ |C₁| * (Real.log N) ^ m₁ :=
        hιlog.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (pow_nonneg hL0 _))
      have hS' : ((shells F.E N).card : ℝ) ≤ 4 * Real.log N := tcl_shells_card F.E N h3 hβ
      have hBnn : 0 ≤ ((n : ℝ) + 2) * (Cr * (2 * likelihoodScale N)) :=
        mul_nonneg hn2 (mul_nonneg hCr.le (by linarith))
      have hYnn : 0 ≤ (Real.log N) ^ (m₁ + 1) * likelihoodScale N := mul_nonneg (pow_nonneg hL0 _) hp0
      have hfin : (Fintype.card ι : ℝ) * (((shells F.E N).card : ℝ) * (((n : ℝ) + 2) * (Cr * (2 * likelihoodScale N))))
          ≤ (8 * ((n : ℝ) + 2) * (Cr + Cc) * (|C₁| + 1) + 1) * (Real.log N) ^ (m₁ + 1) * likelihoodScale N := by
        calc (Fintype.card ι : ℝ) * (((shells F.E N).card : ℝ) * (((n : ℝ) + 2) * (Cr * (2 * likelihoodScale N))))
            ≤ (|C₁| * (Real.log N) ^ m₁) * ((4 * Real.log N) * (((n : ℝ) + 2) * (Cr * (2 * likelihoodScale N)))) :=
              mul_le_mul hA (mul_le_mul_of_nonneg_right hS' hBnn) (by positivity)
                (mul_nonneg (abs_nonneg _) (pow_nonneg hL0 _))
          _ = 8 * ((n : ℝ) + 2) * Cr * |C₁| * ((Real.log N) ^ (m₁ + 1) * likelihoodScale N) := by ring
          _ ≤ (8 * ((n : ℝ) + 2) * (Cr + Cc) * (|C₁| + 1) + 1) * ((Real.log N) ^ (m₁ + 1) * likelihoodScale N) :=
              mul_le_mul_of_nonneg_right hCoef hYnn
          _ = (8 * ((n : ℝ) + 2) * (Cr + Cc) * (|C₁| + 1) + 1) * (Real.log N) ^ (m₁ + 1) * likelihoodScale N := by
              ring
      rw [hOfin] at hcardO ⊢
      linarith
    · intro e z hz 𝒮 hlab hmem D hD
      have hX0 : 0 ≤ (z / scRf N) ^ 2 * M e := mul_nonneg (sq_nonneg _) (hQ e).2.2.1
      have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
      have hCpos : 0 ≤ 8 * ((n : ℝ) + 2) * (Cr + Cc) * (|C₁| + 1) + 1 := by
        nlinarith [mul_nonneg hn2 hCr.le, mul_nonneg hn2 hCc.le, abs_nonneg C₁]
      by_cases h : (z / scRf N) ^ 2 * M e ≤ likelihoodScale N
      · have h𝒮 : 𝒮 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro τ hτ
          obtain ⟨hinj, hfine, hq⟩ := hmem τ hτ
          obtain ⟨i, hi⟩ := hOv Z hZr e z hz τ hinj hfine hq
          apply hlab τ hτ i
          rw [hOfin]
          refine Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨z, hz, ?_⟩⟩
          rw [hOez e z, if_pos h]
          exact hi
        rw [h𝒮, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (mul_nonneg hCpos hX0) hD0
      · have hc2 := hc' Z hZc e z hz 𝒮 hmem D hD
        have hpX : likelihoodScale N + (z / scRf N) ^ 2 * M e ≤ 2 * ((z / scRf N) ^ 2 * M e) := by
          linarith [not_le.1 h]
        have hstep : ((n : ℝ) + 2) * (Cc * (likelihoodScale N + (z / scRf N) ^ 2 * M e)) * D
            ≤ ((n : ℝ) + 2) * (Cc * (2 * ((z / scRf N) ^ 2 * M e))) * D :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpX hCc.le) hn2) hD0
        have hfin2 : ((n : ℝ) + 2) * (Cc * (2 * ((z / scRf N) ^ 2 * M e)))
            ≤ (8 * ((n : ℝ) + 2) * (Cr + Cc) * (|C₁| + 1) + 1) * ((z / scRf N) ^ 2 * M e) := by
          nlinarith [mul_le_mul_of_nonneg_right hCC hX0]
        calc (𝒮.card : ℝ) ≤ ((n : ℝ) + 2) * (Cc * (likelihoodScale N + (z / scRf N) ^ 2 * M e)) * D := hc2
          _ ≤ ((n : ℝ) + 2) * (Cc * (2 * ((z / scRf N) ^ 2 * M e))) * D := hstep
          _ ≤ (8 * ((n : ℝ) + 2) * (Cr + Cc) * (|C₁| + 1) + 1) * ((z / scRf N) ^ 2 * M e) * D :=
              mul_le_mul_of_nonneg_right hfin2 hD0

end ChaosF.Proofs
