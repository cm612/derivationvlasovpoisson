module

public import ChaosF.Section7.Proofs.HatTestsPullback
public import ChaosF.Section7.Proofs.ArrVisitsTest
public import ChaosF.Section7.Proofs.ArrTubesTest
public import ChaosF.Section7.Proofs.ArrBundle
public import ChaosF.Section7.Proofs.ArrMonotone

/-! # A common event for all untranslated clauses -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7 Classical

/-- The exact unchanged fields of the hatted array tests. No property
of the translated position function is used here. -/
structure HatTestsUnshifted {N : ℕ} (F : Pred) (L : Restart N)
    (Z : Config N) (Λ₁ : ℝ) (S₀ S : Finset (Fin N)) : Prop where
  sub : S ⊆ S₀
  speed : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2
  degree : ∀ i ∈ S, (((S.erase i).filter fun k => ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' false) Z i k t).1‖ ≤ 20 * scRf N).card : ℝ) ≤ Λ₁
  tubeCoarse : ∀ (w : Phase) (y₁ u t₁ t₂ : ℝ), F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → (t₂ - t₁) * (1 + ‖w.2‖) ≤ scTau N → scRf N ≤ y₁ → y₁ ≤ scTau N → y₁ / scTau N ≤ u →
    ((S.filter fun i => Hits F L false Z w y₁ u t₁ t₂ i ∧ ∃ j ∈ S, j ≠ i ∧ ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' false) Z i j t).1‖ ≤ 20 * scRf N).card : ℝ) ≤ Λ₁ * (1 + N * scTau N * y₁ ^ 2 * ff N * min 1 (u ^ 4))
  row : ∀ i ∈ S, ∑ k ∈ Finset.univ.erase i, Tw F L false Z (Icc F.α F.θ) i k ≤ Λ₁
  col : ∀ k, ∑ i ∈ S.erase k, Tw F L false Z (Icc F.α F.θ) i k ≤ Λ₁
  coarse : ∃ S' : Finset (Fin N), S ⊆ S' ∧ F.Coarse L.I.a Z 20 Λ₁ S'

/-- These witnesses lie on the reconstructed array. Their speed,
degree, coarse tube and row/column clauses can be used unchanged in the
translated test, with one common deletion set. -/
theorem hat_tests_ordinary_witness (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a)
    (Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F (Cl * logScale N ^ ml) →
      F.OffGood N L.I.a a fun Zh ξ =>
        let Z := shift Zh ξ
        let Λ := C * logScale N ^ m
        ∀ S₀ : Finset (Fin N), L.I.Prices F.E false (Cl * logScale N ^ ml) S₀ Z →
          (∀ i, ∑ l ∈ S₀.erase i, min 1 (L.I.Bker F.E false L.I.d (Z i) (Z l)) ≤
            Cl * logScale N ^ ml) →
          ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Λ * likelihoodScale N ∧
            ∀ S ⊆ S₀ \ O, HatTestsUnshifted F L Z Λ S₀ S := by
  have ev : arr_Bundle P Bs T pad Cf cf
      (fun F L b Z _ Λ _ _ S => Visits F L b Z (ypos F L b Z) κ Λ S) := by
    refine ⟨fun d hd => arr_visits_test P hP Bs T pad Cf cf κ d hκ hd, ?_⟩
    intro N hn F L b Z Λ A B c d S₀ S hh hd hh' hl hAB hc h
    exact arr_visits_mono hh hAB h
  have et : arr_Bundle P Bs T pad Cf cf
      (fun F L b Z _ Λ _ _ S => Tubes F L b Z (ypos F L b Z) κ Λ S) := by
    refine ⟨fun d hd => arr_tubes_test P hP Bs T pad Cf cf κ d hκ hd, ?_⟩
    intro N hn F L b Z Λ A B c d S₀ S hh hd hh' hl hAB hc h
    exact arr_tubes_mono hh hAB h
  have eg : arr_Bundle P Bs T pad Cf cf (fun F L b Z _ Λ _ _ S =>
      ∃ S' : Finset (Fin L.nn), S ⊆ S' ∧ F.Coarse (L.I.from' b) Z 20 Λ S') := by
    refine ⟨fun d hd => arr_coarse P hP Bs T pad Cf cf d hd, ?_⟩
    intro N hn F L b Z Λ A B c d S₀ S hh hd hh' hl hAB hc h
    obtain ⟨S', hS, hc'⟩ := h
    exact ⟨S', hS, arr_coarse_mono hAB hc'⟩
  obtain ⟨C, c, hC, hc, m, n₁, h⟩ :=
    (arr_bundle_join ev (arr_bundle_join et eg)).good (2 * a) (by positivity) Cl ml Ct mt
  obtain ⟨D, hD, n₂, hden⟩ := offset_density_proof P hP Bs T pad Cf cf
  refine ⟨C, hC, m, max n₁ n₂, fun F N L hn hF hL => ?_⟩
  obtain ⟨G, hG, hgood⟩ := h F N L false (by omega) hF hL
  obtain ⟨hhat, hp, _, hpd⟩ := hden F N L.I.a (by omega) hF
  exact hat_tests_pullback L.I.a a P hP Bs T pad Cf cf hF hhat hp
    (fun z => (hpd z).1) G hG (fun Z =>
      ∀ S₀ : Finset (Fin N), L.I.Prices F.E false (Cl * logScale N ^ ml) S₀ Z →
        (∀ i, ∑ l ∈ S₀.erase i, min 1 (L.I.Bker F.E false L.I.d (Z i) (Z l)) ≤
          Cl * logScale N ^ ml) →
        ∃ O : Finset (Fin N), (O.card : ℝ) ≤ (C * logScale N ^ m) * likelihoodScale N ∧
          ∀ S ⊆ S₀ \ O, HatTestsUnshifted F L Z (C * logScale N ^ m) S₀ S)
    (fun Z hZ S₀ hprice hrow => by
      obtain ⟨O, hO, ho⟩ := hgood Z hZ S₀ hprice hrow
      refine ⟨O, hO, fun S hS => ?_⟩
      obtain ⟨hv, ht, hg⟩ := ho S hS
      exact ⟨fun i hi => (Finset.mem_sdiff.mp (hS hi)).1,
        hv.speed, hv.degree, ht.coarse, ht.row, ht.col, hg⟩)

end ChaosF.Proofs
