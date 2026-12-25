module

public import ChaosF.Section7.Proofs.ArrSparseTail
public import ChaosF.Section7.Proofs.ArrBatchTest
public import ChaosF.Section7.Proofs.ArrVisitBallMean
public import ChaosF.Section5.Proofs.LightGrid

/-! # Simultaneous sparse triple bounds on the position grid -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 S5 MeasureTheory Classical
open scoped ENNReal

theorem arr_sparse_batch (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) (Cl : ℝ) (ml : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ m n : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      n≤N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → L.Ok F (Cl*logScale N^ml) →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ y u : ℝ, scRf N ≤ y → y ≤ scTau N →
        y/scTau N ≤ u → u ≤ 16*logScale N^2 →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' b) N) G ∧
          ∀ Z ∈ G, ∃ D : Finset (Fin N), (D.card:ℝ) ≤ C*logScale N^m*likelihoodScale N ∧
            ∀ x ∈ lightGrid N, ∀ t : ℕ, ∀ M : Fin t → Fin 3 → Fin N,
              Function.Injective (Function.uncurry M) → (∀ e j, M e j ∉ D) →
              (∀ e, Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') (M e 0) (M e 1) ∧
                ‖(Z (M e 2)).1-x‖ ≤ 2*logScale N^3*L.I.h ∧
                (∃ r ∈ Icc F.α F.θ,
                  ‖(F.rel (L.I.from' b) Z (M e 0) (M e 2) r).1‖ ≤ y ∧
                    ‖(F.rel (L.I.from' b) Z (M e 0) (M e 2) r).2‖ ≤ u) ∧
                ‖(F.rel (L.I.from' b) Z (M e 0) (M e 1) F.α).2‖ ≤ 4*logScale N^2) →
              (t:ℝ) ≤ C*logScale N^m*
                (1+N*L.I.h^3*(N*scTau N*z^2)*(N*scTau N*y^2*min 1 (u^4))) := by
  obtain ⟨C₀,hC₀,m,N₁,htail⟩ := arr_sparse_tail P hP Bs T pad Cf cf κ (by linarith)
  let K := max 1 (coarseMassK Cf cf)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨C,hC,N₂,hbatch⟩ := arr_batch_test a (8*C₀*K) ha (by positivity) (m+9) 45 3
  refine ⟨C,hC,m+9+1,N₁+N₂,?_⟩
  intro F N L b hN h hok z hz y u hRy hy hyu hu
  let s := L.I.from' b
  let l := logScale N
  let μ := RepulsiveChaos.markLaw F.E.f s
  let H := 2*l^3*L.I.h
  let V (x : Pos) : Set Phase := {w | ‖w.1-x‖ ≤ H}
  let B := K*H^3
  let f := (N:ℝ)*L.I.h^3*(N*scTau N*z^2)*(N*scTau N*y^2*min 1 (u^4))
  let Q (Z : Config N) (x : Pos) (q : Fin 3 → Fin N) :=
    Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') (q 0) (q 1) ∧
      Z (q 2) ∈ V x ∧
      (∃ r ∈ Icc F.α F.θ, ‖(F.rel s Z (q 0) (q 2) r).1‖ ≤ y ∧
        ‖(F.rel s Z (q 0) (q 2) r).2‖ ≤ u) ∧
      ‖(F.rel s Z (q 0) (q 1) F.α).2‖ ≤ 4*l^2
  have hL := st_logScale_one h.two
  have hh : 0 ≤ L.I.h := by
    rcases hok.level with he | he <;> rw [he.1] <;> simp only [sch1,scH,powScale] <;> positivity
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hmin : 0 ≤ min 1 (u^4) := le_min zero_le_one (by positivity)
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have hH : 0 ≤ H := by dsimp [H,l]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs : s ∈ paddedWindow F.E.T pad := by
    have hp := h.env.data.pad_pos
    exact ⟨by linarith [h.ok.start,h.mem.1],by linarith [h.ok.stop,h.mem.2]⟩
  have hVm (x : Pos) : MeasurableSet (V x) ∧ μ (V x) ≤ ENNReal.ofReal B :=
    ⟨measurableSet_le (measurable_fst.sub measurable_const).norm measurable_const,
      (arr_visit_first_mark_ball h.env.data hs x hH).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)))⟩
  have htest (A : Finset Pos) (_ : A ⊆ lightGrid N) (t : ℕ) :
      productLaw F.E.f s N {Z | ∃ M : Fin t → Fin 3 → Fin N,
        Function.Injective (Function.uncurry M) ∧ ∀ e, ∃ x ∈ A, Q Z x (M e)} ≤
        ENNReal.ofReal (((8*C₀*K)*l^(m+9)*(A.card:ℝ)*(1+f))^t/t.factorial) := by
    let J := A.image V
    have hJ (U : Set Phase) (hU : U ∈ J) : MeasurableSet U ∧ μ U ≤ ENNReal.ofReal B := by
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hU
      exact hVm x
    refine ((measure_mono ?_).trans (htail F N L b (by omega) h
      ⟨hok.start,hok.order.trans (hok.suffix.trans hok.stop)⟩ hok.order hok.suffix hok.stop
      hh z hz y u hRy hy hyu hu J B hB hJ t)).trans ?_
    · rintro Z ⟨M,hM,hm⟩
      exact ⟨M,hM,fun e => by
        obtain ⟨x,hx,hq⟩ := hm e
        exact ⟨V x,Finset.mem_image.mpr ⟨x,hx,rfl⟩,hq⟩⟩
    · apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hcard : (J.card:ℝ) ≤ A.card := Nat.cast_le.mpr Finset.card_image_le
      have he : C₀*logScale N^m*(J.card:ℝ)*(N:ℝ)^3*scTau N*z^2*
          (scTau N*y^2*min 1 (u^4))*B = (8*C₀*K)*l^(m+9)*(J.card:ℝ)*f := by
        dsimp [B,H,f]
        rw [pow_add]
        change _ = (8*C₀*K)*(l^m*l^9)*_ * _
        dsimp [l]
        ring
      rw [he]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left hcard (by positivity))
          (le_add_of_nonneg_left zero_le_one) hf (by positivity)) _
  obtain ⟨G,hG,hG'⟩ := hbatch N (by omega) h.two (1+f) (le_add_of_nonneg_right hf)
    Pos (lightGrid N) (by exact_mod_cast light_grid_card N h.two) (productLaw F.E.f s N) Q htest
  refine ⟨G,hG,?_⟩
  intro Z hZ
  obtain ⟨D,hD,hD'⟩ := hG' Z hZ
  refine ⟨D,hD,?_⟩
  intro x hx t M hM hkeep hq
  exact hD' x hx t M hM fun e => ⟨hq e,hkeep e⟩

end ChaosF.Proofs
