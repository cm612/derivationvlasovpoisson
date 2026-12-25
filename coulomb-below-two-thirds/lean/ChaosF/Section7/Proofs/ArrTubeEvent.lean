module

public import ChaosF.Section7.Proofs.ArrTubeRound

/-! # A single exceptional set for all radii, speeds and reference windows -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 MeasureTheory Classical

theorem arr_tube_event (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0 < a) (Cl : ℝ) (ml : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      N₀ ≤ N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → L.Ok F (Cl*logScale N^ml) →
      ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' b) N) G ∧
        ∀ Z ∈ G, ∃ D : Finset (Fin N), (D.card:ℝ) ≤ C*logScale N^m*likelihoodScale N ∧
          ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ y ∈ Icc (scRf N) (N:ℝ), ∀ u, y/scTau N ≤ u →
            arr_MatchAt F L b Z D κ (C*logScale N^m) (arr_tube_vol N y u) z y u := by
  obtain ⟨A,hA,N₁,hcat⟩ := arr_tube_catalogue P Bs T pad Cf cf
  obtain ⟨B,hB,r,N₂,hbatch⟩ := arr_tube_batch P hP Bs T pad Cf cf κ (a+1)
    (by linarith) (by linarith) 198
  obtain ⟨J,hJ,N₃,hgrid⟩ := arr_tube_grid
  obtain ⟨N₄,hcomb⟩ := arr_grid_combine a 15
  let C := B*(J+1+256*A)
  refine ⟨C,by dsimp [C]; positivity,r+3,N₁+N₂+N₃+N₄,?_⟩
  intro F N L b hN h hok
  let s := L.I.from' b
  let l := logScale N
  let μ := productLaw F.E.f s N
  let p := likelihoodScale N
  have hl : 1 ≤ l := st_logScale_one h.two
  have hp : 0 ≤ p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hh : 0 ≤ L.I.h := by
    rcases hok.level with ho|hi
    · rw [ho.1]; unfold sch1 powScale; positivity
    · rw [hi.1]; unfold scH powScale; positivity
  obtain ⟨K,hK,hK',hpar,hcover⟩ := hgrid N (by omega) h.two F.E h.env.beta
  let Q (q : ℝ × ℝ × ℝ) (Z : Config N) (D : Finset (Fin N)) :=
    arr_MatchAt F L b Z D κ (B*l^r) (A*l^2*arr_tube_vol N q.2.1 q.2.2) q.1 q.2.1 q.2.2
  have he (q : ℝ × ℝ × ℝ) (hq : q ∈ K) :
      ∃ G : Set (Config N), SampleGood (a+1) 1 μ G ∧ ∀ Z ∈ G,
        ∃ D : Finset (Fin N), (D.card:ℝ) ≤ B*l^r*p ∧ Q q Z D := by
    obtain ⟨hz,hy,hu⟩ := hpar q hq
    have hy₀ : 0 ≤ q.2.1 := (show 0 ≤ scRf N from Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hy.1
    obtain ⟨R,hR,hR',hsub⟩ := hcat F N s (by omega) h _ _ hy.1 hy.2 hu
    have hv := arr_tube_vol_nonneg (N:=N) hy₀ q.2.2
    obtain ⟨G,hG,hgood⟩ := hbatch F N L b (by omega) h
      ⟨hok.start,hok.order.trans (hok.suffix.trans hok.stop)⟩ hok.order hok.suffix hok.stop hh
      _ hz R (A*l^2*arr_tube_vol N q.2.1 q.2.2) hR (by positivity) hR'
    refine ⟨G,hG,?_⟩
    intro Z hZ
    obtain ⟨D,hD,hM⟩ := hgood Z hZ
    refine ⟨D,hD,?_⟩
    intro W hw v hv k M hi hd he
    obtain ⟨U,hU,hU'⟩ := hsub W hw
    exact hM U hU k M hi hd (fun e =>
      ⟨hU' _ (he e).1 v hv (he e).2.1,(he e).2.2⟩)
  obtain ⟨G,hG,hgood⟩ := hcomb N (by omega) _ K hK' μ (B*l^r*p) Q he
  refine ⟨G,hG,?_⟩
  intro Z hZ
  obtain ⟨D,hD,hD'⟩ := hgood Z hZ
  refine ⟨D,hD.trans ?_,?_⟩
  · change _ ≤ C*l^(r+3)*p
    calc
      _ ≤ J*l^3*(B*l^r*p) := by gcongr
      _ = (B*J)*l^(r+3)*p := by rw [pow_add]; ring
      _ ≤ _ := by dsimp [C]; gcongr; linarith
  intro z hz y hy u hu
  let v := max (y/scTau N) (min u 1)
  have hy₀ : 0 ≤ y := (show 0 ≤ scRf N from Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hy.1
  have hz₀ : 0 ≤ z := (show 0 ≤ F.E.ε N from Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hz.1
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hu₀ := (div_nonneg hy₀ hτ).trans hu
  have hv : v ≤ u := max_le hu (min_le_left _ _)
  have hv' : v ≤ max (y/scTau N) (8*l^2) := max_le_max le_rfl
    ((min_le_right _ _).trans (by nlinarith))
  obtain ⟨q,hq,hz₁,hz₂,hy₁,hy₂,hv₁,hv₂,hcut⟩ :=
    hcover z hz y hy v (le_max_left _ _) hv'
  obtain ⟨D',hD',hm⟩ := hD' q hq
  have hu' : u ≤ q.2.2 ∨ 1 ≤ q.2.2 := by
    have he := (le_max_right (y/scTau N) (min u 1)).trans hv₁
    exact min_le_iff.mp he
  have hq₀ : 0 ≤ q.2.2 := (div_nonneg hy₀ hτ).trans ((le_max_left _ _).trans hv₁)
  have hr := arr_tube_round (A:=A*l^2) (Λ:=B*l^r) hm hD' (by linarith) (by positivity)
    (by positivity) hz₀ hz₁ hz₂ hy₀ hu₀ hy₁ hy₂ hq₀ (hv₂.trans (by gcongr)) hcut hu'
  have hle : B*l^r*(1+256*(A*l^2)) ≤ C*l^(r+3) := by
    have hl' : l^2 ≤ l^3 := pow_le_pow_right₀ hl (by omega)
    have hpow : 1+256*(A*l^2) ≤ (J+1+256*A)*l^3 := by
      linarith only [mul_le_mul_of_nonneg_left hl' hA.le,one_le_pow₀ (n:=3) hl,
        show 0 ≤ J*l^3 by positivity]
    exact (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ B*l^r)).trans_eq
      (by dsimp [C]; rw [pow_add]; ring)
  have hv₀ := arr_tube_vol_nonneg (N:=N) hy₀ u
  exact arr_match_mono hr (Finset.Subset.refl _) (by linarith) hle
    (mul_le_mul_of_nonneg_right hle hv₀) le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) hv₀)
    le_rfl (Or.inl le_rfl)

end ChaosF.Proofs
