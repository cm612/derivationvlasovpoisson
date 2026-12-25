module

public import ChaosF.Section7.Proofs.ArrTubeTail
public import ChaosF.Section7.Proofs.ArrTubeCoarseTail
public import ChaosF.Section7.Proofs.ArrBatchTest
public import ChaosF.Section4.Proofs.TestedAnd

/-! # Simultaneous fine and coarse visit tests for a finite catalogue -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 MeasureTheory Classical
open scoped ENNReal

theorem arr_tube_batch (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 0 < κ) (ha : 0 < a) (g : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      N₀ ≤ N → F.Setup (L.I.from' b) P Bs T pad Cf cf N →
      L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' → L.T' ≤ F.θ →
      0 ≤ L.I.h → ∀ z ∈ Icc (F.E.ε N) (scRho N),
      ∀ (G : Finset (Set Phase)) (B : ℝ), G.card ≤ N^g → 0 ≤ B →
        (∀ U ∈ G, MeasurableSet U ∧
          RepulsiveChaos.markLaw F.E.f (L.I.from' b) U ≤ ENNReal.ofReal B) →
        ∃ H : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' b) N) H ∧
          ∀ Z ∈ H, ∃ D : Finset (Fin N), (D.card:ℝ) ≤ C*logScale N^m*likelihoodScale N ∧
            ∀ U ∈ G, ∀ k : ℕ, ∀ M : Fin k → Fin 2 → Fin N,
              Function.Injective (Function.uncurry M) → (∀ e j, M e j ∉ D) →
              (∀ e, Z (M e 0) ∈ U ∧ spd F L b Z (M e 0) (M e 1) ≤ 4*logScale N^2) →
              ((∀ e, Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') (M e 0) (M e 1)) →
                (k:ℝ) ≤ C*logScale N^m*(1+(N:ℝ)^2*scTau N*z^2*B)) ∧
              ((∀ e, M e 0 ≠ M e 1 ∧ ∃ u ∈ Icc F.α F.θ,
                ‖(F.rel (L.I.from' b) Z (M e 0) (M e 1) u).1‖ ≤ 20*scRf N) →
                (k:ℝ) ≤ C*logScale N^m*(1+(N:ℝ)^2*scTau N*(scRf N)^2*B)) := by
  obtain ⟨A,hA,r,N₁,hfine⟩ := arr_tube_tail P hP Bs T pad Cf cf κ hκ
  obtain ⟨B₀,hB₀,s,N₂,hcoarse⟩ := arr_tube_coarse_tail P hP Bs T pad Cf cf
  obtain ⟨C,hC,N₃,hbatch₁⟩ := arr_batch_test (a+1) A (by linarith) hA r g 2
  obtain ⟨D,hD,N₄,hbatch₂⟩ := arr_batch_test (a+1) B₀ (by linarith) hB₀ s g 2
  let m := max (r+1) (s+1)
  refine ⟨C+D,add_pos hC hD,m,N₁+N₂+N₃+N₄,?_⟩
  intro F N L b hN h ha₁ hab hbl hT hh z hz G B hG hB hBG
  let l := logScale N
  let p := likelihoodScale N
  let μ := productLaw F.E.f (L.I.from' b) N
  let Q (Z : Config N) (U : Set Phase) (w : Fin 2 → Fin N) :=
    Z (w 0) ∈ U ∧ spd F L b Z (w 0) (w 1) ≤ 4*l^2
  let Q₁ (Z : Config N) (U : Set Phase) (w : Fin 2 → Fin N) :=
    Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') (w 0) (w 1) ∧ Q Z U w
  let Q₂ (Z : Config N) (U : Set Phase) (w : Fin 2 → Fin N) :=
    (w 0 ≠ w 1 ∧ ∃ u ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) Z (w 0) (w 1) u).1‖ ≤
      20*scRf N) ∧ Q Z U w
  let Y := (N:ℝ)^2*scTau N*z^2*B
  let Y₀ := (N:ℝ)^2*scTau N*(scRf N)^2*B
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hY₀ : 0 ≤ Y₀ := by dsimp [Y₀]; positivity
  have hl : 1 ≤ l := st_logScale_one h.two
  have hp : 1 ≤ p := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ N by have := h.two; omega)) (by norm_num [eta])
  have hmass₁ (J : Finset (Set Phase)) (hJ : J ⊆ G) (t : ℕ) :
      μ {Z | ∃ M : Fin t → Fin 2 → Fin N, Function.Injective (Function.uncurry M) ∧
        ∀ e, ∃ U ∈ J, Q₁ Z U (M e)} ≤ ENNReal.ofReal ((A*l^r*J.card*(1+Y))^t/t.factorial) := by
    refine (hfine F N L b (by omega) h ha₁ hab hbl hT hh z hz J B hB (fun U hU => hBG U (hJ hU)) t).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [show A*logScale N^r*(J.card:ℝ)*(N:ℝ)^2*scTau N*z^2*B = A*l^r*J.card*Y by
      dsimp [l,Y]; ring]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)) _
  have hmass₂ (J : Finset (Set Phase)) (hJ : J ⊆ G) (t : ℕ) :
      μ {Z | ∃ M : Fin t → Fin 2 → Fin N, Function.Injective (Function.uncurry M) ∧
        ∀ e, ∃ U ∈ J, Q₂ Z U (M e)} ≤ ENNReal.ofReal ((B₀*l^s*J.card*(1+Y₀))^t/t.factorial) := by
    refine (hcoarse F N L b (by omega) h J B hB (fun U hU => hBG U (hJ hU)) t).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [show B₀*logScale N^s*(J.card:ℝ)*(N:ℝ)^2*scTau N*(scRf N)^2*B = B₀*l^s*J.card*Y₀ by
      dsimp [l,Y₀]; ring]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)) _
  obtain ⟨H₁,hH₁,hH₁'⟩ := hbatch₁ N (by omega) h.two (1+Y) (le_add_of_nonneg_right hY)
    (Set Phase) G hG μ Q₁ hmass₁
  obtain ⟨H₂,hH₂,hH₂'⟩ := hbatch₂ N (by omega) h.two (1+Y₀) (le_add_of_nonneg_right hY₀)
    (Set Phase) G hG μ Q₂ hmass₂
  refine ⟨H₁ ∩ H₂,⟨hH₁.1.inter hH₂.1,?_⟩,?_⟩
  · rw [compl_inter,one_mul]
    exact (measure_union_le _ _).trans
      ((by simpa only [one_mul] using add_le_add hH₁.2 hH₂.2 :
        μ H₁ᶜ + μ H₂ᶜ ≤ ENNReal.ofReal (Real.exp (-(a+1)*p)) +
          ENNReal.ofReal (Real.exp (-(a+1)*p))).trans (confidence_two le_rfl hp))
  · intro Z hZ
    obtain ⟨D₁,hD₁,hD₁'⟩ := hH₁' Z hZ.1
    obtain ⟨D₂,hD₂,hD₂'⟩ := hH₂' Z hZ.2
    have he₁ : C*l^(r+1) ≤ C*l^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (le_max_left _ _)) hC.le
    have he₂ : D*l^(s+1) ≤ D*l^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (le_max_right _ _)) hD.le
    have hs₁ : C*l^(r+1) ≤ (C+D)*l^m := he₁.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (by positivity))
    have hs₂ : D*l^(s+1) ≤ (C+D)*l^m := he₂.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity))
    refine ⟨D₁ ∪ D₂,?_,?_⟩
    · have hD' : (((D₁ ∪ D₂).card:ℝ)) ≤ D₁.card+D₂.card := by
        exact_mod_cast Finset.card_union_le D₁ D₂
      refine hD'.trans ((add_le_add hD₁ hD₂).trans ?_)
      change C*l^(r+1)*p + D*l^(s+1)*p ≤ (C+D)*l^m*p
      rw [← add_mul,add_mul C D]
      exact mul_le_mul_of_nonneg_right (add_le_add he₁ he₂) (by linarith)
    · intro U hU k M hM hn hQ
      refine ⟨fun hFine => ?_,fun hCoarse => ?_⟩
      · exact (hD₁' U hU k M hM (fun e => ⟨⟨hFine e,hQ e⟩,fun i hm =>
          hn e i (Finset.mem_union_left _ hm)⟩)).trans
          (mul_le_mul_of_nonneg_right hs₁ (by positivity))
      · exact (hD₂' U hU k M hM (fun e => ⟨⟨hCoarse e,hQ e⟩,fun i hm =>
          hn e i (Finset.mem_union_right _ hm)⟩)).trans
          (mul_le_mul_of_nonneg_right hs₂ (by positivity))

end ChaosF.Proofs
