module

public import ChaosF.Section7.Proofs.HatTestsTubeTail
public import ChaosF.Section7.Proofs.HatTestsBatch

/-! # Common receiver-locality test on the translated joint law -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7 Classical
open scoped ENNReal

set_option maxHeartbeats 750000 in
theorem hat_tests_tube_batch (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a Bc : ℝ) (mc : ℕ) (hκ : 0 < κ) (ha : 0 < a)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (g : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → ∀ {Λ : ℝ}, OutRestart P F L Λ →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ (A : Finset (Set Phase × Set Phase)) (mass : ℝ),
      A.card ≤ N^g → 0 ≤ mass →
      (∀ g ∈ A, MeasurableSet g.2 ∧ RepulsiveChaos.markLaw F.E.f L.I.a g.2 ≤ ENNReal.ofReal mass) →
      (∀ g ∈ A, ∀ Zh ξ (i : Fin N), ‖ξ i‖ ≤ 1 → shift Zh ξ i ∈ g.1 → Zh i ∈ g.2) →
      ∃ G : Set (Config N × (Fin N → Pos)),
        (MeasurableSet G ∧ curJointLaw F N L.I.a Gᶜ ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N))) ∧
        ∀ q ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C*logScale N^9*likelihoodScale N ∧
          ∀ g ∈ A, ∀ k : ℕ, ∀ M : Fin k → Fin 2 → Fin N, Function.Injective (Function.uncurry M) →
            let Z := shift q.1 q.2
            let y i j t := ypos F L false Z i j t +
              if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ q.1 Z i j t
            (∀ e, (∀ i, M e i ∉ O) ∧ Z (M e 0) ∈ g.1 ∧
              hatRowOK F L ((250000/gz 2 N)*(Bc*logScale N^mc)) q.1 (M e 0) (M e 1) ∧
              spd F L false Z (M e 0) (M e 1) ≤ 4*logScale N^2 ∧
              Fine F L false Z y κ z (Icc L.I.b L.T') (M e 0) (M e 1)) →
            (k:ℝ) ≤ C*logScale N^9*(1+(N:ℝ)^2*scTau N*z^2*mass) := by
  obtain ⟨D,hD,N₁,H⟩ := hat_tests_tube_tail P hP Bs T pad Cf cf κ Bc mc hκ χ hχ
  obtain ⟨C,hC,N₂,H'⟩ := hat_tests_batch_test a D ha hD 8 g 2
  refine ⟨C,hC,N₁+N₂,?_⟩
  intro F N L hn h Λ hOut z hz A mass hA hm hAm hReg
  let Ω := Config N × (Fin N → Pos)
  let μ := curJointLaw F N L.I.a
  let Z (q : Ω) := shift q.1 q.2
  let y (q : Ω) i j t := ypos F L false (Z q) i j t +
    if F.mult L.I.a (Z q) i j = 0 then 0 else Qhat F L χ q.1 (Z q) i j t
  let Q (q : Ω) (g : Set Phase × Set Phase) (τ : Fin 2 → Fin N) :=
    Z q (τ 0) ∈ g.1 ∧ hatRowOK F L ((250000/gz 2 N)*(Bc*logScale N^mc)) q.1 (τ 0) (τ 1) ∧
      spd F L false (Z q) (τ 0) (τ 1) ≤ 4*logScale N^2 ∧
      Fine F L false (Z q) (y q) κ z (Icc L.I.b L.T') (τ 0) (τ 1)
  let F₀ := (N:ℝ)^2*scTau N*z^2*mass
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hF₀ : 0 ≤ F₀ := by unfold F₀; positivity
  have htest (E : Finset (Set Phase × Set Phase)) (hE : E ⊆ A) (k : ℕ) :
      μ {q | ∃ M : Fin k → Fin 2 → Fin N, Function.Injective (Function.uncurry M) ∧
        ∀ e, ∃ g ∈ E, Q q g (M e)} ≤
      ENNReal.ofReal ((D*logScale N^8*(E.card:ℝ)*(1+F₀))^k/k.factorial) := by
    refine (H F N L (by omega) h hOut z hz E mass hm (fun g hg => hAm g (hE hg))
      (fun g hg => hReg g (hE hg)) k).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [show D*logScale N^8*(E.card:ℝ)*(N:ℝ)^2*scTau N*z^2*mass =
      D*logScale N^8*(E.card:ℝ)*F₀ by unfold F₀; ring]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)) _
  obtain ⟨G,hG,hgood⟩ := H' N (by omega) h.two (1+F₀)
    (le_add_of_nonneg_right hF₀) (Set Phase × Set Phase) A hA Ω μ Q htest
  refine ⟨G,hG,?_⟩
  intro q hq
  obtain ⟨O,hO,HH⟩ := hgood q hq
  refine ⟨O,hO,?_⟩
  intro g hg k M hM Z' y' he
  exact HH g hg k M hM (fun e => ⟨(he e).2,(he e).1⟩)

end ChaosF.Proofs
