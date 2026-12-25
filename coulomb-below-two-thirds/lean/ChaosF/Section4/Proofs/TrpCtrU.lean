module
public import ChaosF.Section4.Proofs.TrpCtr
public import ChaosF.Section4.Proofs.PriceImpulseUnion
public import ChaosF.Section4.Proofs.PriceExteriorRow

/-! # `triple_sum_test`, the centred part: the event over the colourings and the lists (helper prefix `ctr_`)

`ctr_event`: outside a small set of bad colourings, every colouring `c` satisfies, for all lists `D` of
bounded size, the conditional concentration implication, and the exterior conclusions of `trp_ext` at `priceFirst c`.
The union over lists and colourings is `price_union_colours`, applied once with `d` omissions and once with none. -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal

/-- The implication of `trp_cen` for the column data of colouring `c` over the list `Dᶜ`
(conditions on the columns and on the variance, conclusion on the sum), with `b = I.h`. -/
def ctrImp {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (K : Pos → Pos) (back : Bool) (g : Phase → Phase → ℝ)
    (η γ θ : ℝ) (c : Fin N → Bool) (D : Finset (Fin N)) (Z : Config N) : Prop :=
  (∀ j ∈ Dᶜ.filter (fun j => c j = false), |ctrX I E χ K back g c Dᶜ Z j| ≤ I.h * (N : ℝ) ^ (-γ)) →
  trpVar (RepulsiveChaos.markLaw E.f (I.from' back)) (trpNu I) (trpM I E χ K back g)
      (fun Z t i => trpP I E χ back (priceFirst c) Z t i) I.h
      (Dᶜ.filter (fun i => c i = true)) (Dᶜ.filter (fun j => c j = false)) Z ≤ (N : ℝ) ^ (θ - γ) * I.h ^ 2 →
  |∑ j ∈ Dᶜ.filter (fun j => c j = false), ctrX I E χ K back g c Dᶜ Z j| < I.h * (N : ℝ) ^ (θ - η)

/-- **Event over the colourings (ctr_event).** Abstract form: `hcen` is `trp_cen` for each data (colouring, list),
`hext` is `trp_ext` at `priceFirst c`. The bad colourings of `Z` are at most `2 e^{-p} 2^N`, with `p = likelihoodScale N`. -/
theorem ctr_event {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (K : Pos → Pos) (back : Bool)
    (g : Phase → Phase → ℝ) (a η γ θ q Q0 A0 : ℝ) (d : ℕ) (hp1 : 1 ≤ likelihoodScale N)
    (hprob : IsProbabilityMeasure (RepulsiveChaos.productLaw E.f (I.from' back) N))
    (hA : ((2 * ((N : ℝ) + 1)) ^ d * Real.exp (-(a + 2) * q)) / Real.exp (-likelihoodScale N)
      ≤ Real.exp (-(a + 1) * likelihoodScale N) / 2)
    (hcen : ∀ (c : Fin N → Bool) (D : Finset (Fin N)), ∃ B : Set (Config N), MeasurableSet B ∧
      RepulsiveChaos.productLaw E.f (I.from' back) N B ≤ ENNReal.ofReal (Real.exp (-(a + 2) * q)) ∧
      ∀ Z ∉ B, ctrImp I E χ K back g η γ θ c D Z)
    (hext : ∀ c : Fin N → Bool, ∃ G : Set (Config N),
      SampleGood (a + 3) 1 (RepulsiveChaos.productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G,
        (∑ i, priceExtS I E χ (Step.dFlat N) back (priceFirst c) Z i ^ 2 ≤ Q0) ∧
        (∀ i, priceExtS I E χ (iv_r N) back (priceFirst c) Z i ≤ A0)) :
    ∃ G : Set (Config N), SampleGood (a + 1) 1 (RepulsiveChaos.productLaw E.f (I.from' back) N) G ∧
      ∀ Z ∈ G, ∃ Bd : Finset (Fin N → Bool), (Bd.card : ℝ) ≤ 2 * Real.exp (-likelihoodScale N) * 2 ^ N ∧
        ∀ c ∉ Bd, (∀ D : Finset (Fin N), D.card ≤ d → ctrImp I E χ K back g η γ θ c D Z) ∧
          (∑ i, priceExtS I E χ (Step.dFlat N) back (priceFirst c) Z i ^ 2 ≤ Q0) ∧
          (∀ i, priceExtS I E χ (iv_r N) back (priceFirst c) Z i ≤ A0) := by
  classical
  set μ := RepulsiveChaos.productLaw E.f (I.from' back) N with hμ
  have : IsProbabilityMeasure μ := hprob
  set p := likelihoodScale N with hpdef
  have hpos : 0 < Real.exp (-p) := Real.exp_pos _
  choose Bc hBcm hBcμ hBcZ using hcen
  choose Gc hGc hGcZ using hext
  -- first union: the lists of at most `d` omissions
  obtain ⟨G1, hG1m, hG1μ, hG1Z⟩ := price_union_colours μ N d Bc (fun c D => (hBcm c D))
    (Real.exp (-(a + 2) * q)) (Real.exp (-p)) (Real.exp_pos _).le hpos
    (fun c D _ => hBcμ c D)
  -- second union: no omissions, the exterior events
  obtain ⟨G2, hG2m, hG2μ, hG2Z⟩ := price_union_colours μ N 0 (fun c _ => (Gc c)ᶜ)
    (fun c _ => (hGc c).1.compl) (Real.exp (-(a + 3) * p)) (Real.exp (-p)) (Real.exp_pos _).le hpos
    (fun c _ _ => by simpa using (hGc c).2)
  refine ⟨G1 ∩ G2, ⟨hG1m.inter hG2m, ?_⟩, ?_⟩
  · -- the measure of the complement
    rw [one_mul]
    have hsplit : (G1 ∩ G2)ᶜ ⊆ G1ᶜ ∪ G2ᶜ := by
      intro Z hZ
      by_contra h
      exact hZ (by
        simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at h
        exact ⟨h.1, h.2⟩)
    refine (measure_mono hsplit).trans ((measure_union_le _ _).trans ?_)
    have h1 : μ G1ᶜ ≤ ENNReal.ofReal (Real.exp (-(a + 1) * p) / 2) :=
      hG1μ.trans (ENNReal.ofReal_le_ofReal hA)
    have hexp2 : Real.exp (-(a + 3) * p) / Real.exp (-p) = Real.exp (-(a + 2) * p) := by
      rw [← Real.exp_sub]; congr 1; ring
    have hle2 : Real.exp (-(a + 2) * p) ≤ Real.exp (-(a + 1) * p) / 2 := by
      have hsplit2 : Real.exp (-(a + 2) * p) = Real.exp (-(a + 1) * p) * Real.exp (-p) := by
        rw [← Real.exp_add]; congr 1; ring
      have hep : 2 ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
      have hinv : Real.exp (-p) * Real.exp p = 1 := by rw [← Real.exp_add]; simp
      have hq : Real.exp (-p) ≤ 1 / 2 := by
        have : Real.exp (-p) * 2 ≤ Real.exp (-p) * Real.exp p := mul_le_mul_of_nonneg_left hep hpos.le
        rw [hinv] at this; linarith
      rw [hsplit2]
      have : 0 ≤ Real.exp (-(a + 1) * p) := (Real.exp_pos _).le
      nlinarith
    have h2 : μ G2ᶜ ≤ ENNReal.ofReal (Real.exp (-(a + 1) * p) / 2) := by
      refine hG2μ.trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [pow_zero, one_mul]
      rw [hexp2]; exact hle2
    calc μ G1ᶜ + μ G2ᶜ ≤ ENNReal.ofReal (Real.exp (-(a + 1) * p) / 2) + ENNReal.ofReal (Real.exp (-(a + 1) * p) / 2) :=
          add_le_add h1 h2
      _ = ENNReal.ofReal (Real.exp (-(a + 1) * p)) := by
          rw [← ENNReal.ofReal_add (by have := Real.exp_pos (-(a + 1) * p); positivity) (by have := Real.exp_pos (-(a + 1) * p); positivity)]
          congr 1; ring
  · intro Z hZ
    obtain ⟨hZ1, hZ2⟩ := hZ
    refine ⟨univ.filter fun c => (∃ D : Finset (Fin N), D.card ≤ d ∧ Z ∈ Bc c D) ∨
      (∃ S : Finset (Fin N), S.card ≤ 0 ∧ Z ∈ (Gc c)ᶜ), ?_, ?_⟩
    · -- counting the bad colourings
      have hc1 := hG1Z Z hZ1
      have hc2 := hG2Z Z hZ2
      have hsub : (univ.filter fun c => (∃ D : Finset (Fin N), D.card ≤ d ∧ Z ∈ Bc c D) ∨
          (∃ S : Finset (Fin N), S.card ≤ 0 ∧ Z ∈ (Gc c)ᶜ)) ⊆
          (univ.filter fun c => ∃ D : Finset (Fin N), D.card ≤ d ∧ Z ∈ Bc c D) ∪
            (univ.filter fun c => ∃ S : Finset (Fin N), S.card ≤ 0 ∧ Z ∈ (Gc c)ᶜ) := by
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hc ⊢
        exact hc
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcardR : ((univ.filter fun c => (∃ D : Finset (Fin N), D.card ≤ d ∧ Z ∈ Bc c D) ∨
          (∃ S : Finset (Fin N), S.card ≤ 0 ∧ Z ∈ (Gc c)ᶜ)).card : ℝ) ≤
          ((univ.filter fun c => ∃ D : Finset (Fin N), D.card ≤ d ∧ Z ∈ Bc c D).card : ℝ) +
          ((univ.filter fun c => ∃ S : Finset (Fin N), S.card ≤ 0 ∧ Z ∈ (Gc c)ᶜ).card : ℝ) := by
        exact_mod_cast hcard
      have hc1' : ((univ.filter fun c => ∃ D : Finset (Fin N), D.card ≤ d ∧ Z ∈ Bc c D).card : ℝ) <
          Real.exp (-p) * 2 ^ N := by
        simpa using hc1
      have hc2' : ((univ.filter fun c => ∃ S : Finset (Fin N), S.card ≤ 0 ∧ Z ∈ (Gc c)ᶜ).card : ℝ) <
          Real.exp (-p) * 2 ^ N := by
        simpa using hc2
      linarith
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists, not_and] at hc
      obtain ⟨hc1, hc2⟩ := hc
      refine ⟨fun D hD => ?_, ?_, ?_⟩
      · exact hBcZ c D Z (hc1 D hD)
      · have hZc : Z ∈ Gc c := by
          by_contra hn
          exact hc2 ∅ (by simp) hn
        exact (hGcZ c Z hZc).1
      · have hZc : Z ∈ Gc c := by
          by_contra hn
          exact hc2 ∅ (by simp) hn
        exact (hGcZ c Z hZc).2

end ChaosF.Proofs
