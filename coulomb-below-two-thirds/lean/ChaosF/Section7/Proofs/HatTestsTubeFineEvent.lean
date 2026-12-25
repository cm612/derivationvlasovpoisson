module

public import ChaosF.Section7.Proofs.HatTestsTubeMatch
public import ChaosF.Section7.Proofs.ArrTubeGrid
public import ChaosF.Section4.Proofs.TestedProb

/-! # Common high-confidence event over translated tube radii and velocities -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 MeasureTheory Classical
open scoped ENNReal

set_option maxHeartbeats 800000 in
theorem hat_tests_tube_fine_event (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a Bc : ℝ) (mc : ℕ) (hκ : 0 < κ) (ha : 0 < a) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → ∀ {Λ : ℝ}, OutRestart P F L Λ →
      Real.exp (max 1 Cf*scTau N) ≤ 2 → scTau N ≤ 1 →
      ∃ G : Set (Config N × (Fin N → Pos)),
        (MeasurableSet G ∧ curJointLaw F N L.I.a Gᶜ ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N))) ∧
        ∀ q ∈ G, ∃ D : Finset (Fin N), (D.card:ℝ) ≤ C*logScale N^12*likelihoodScale N ∧
          ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ y ∈ Icc (scRf N) 1, ∀ u, y/scTau N ≤ u →
            hatTubeFineAt F L χ q.1 q.2 D ((250000/gz 2 N)*(Bc*logScale N^mc)) κ
              (C*logScale N^12) (arr_tube_vol N y u) z y u := by
  obtain ⟨A,hA,N₁,hcat⟩ := hat_tests_tube_catalogue P Bs T pad Cf cf
  obtain ⟨B,hB,N₂,hbatch⟩ := hat_tests_tube_batch P hP Bs T pad Cf cf κ (a+1) Bc mc
    hκ (by linarith) χ hχ 198
  obtain ⟨J,hJ,N₃,hgrid⟩ := arr_tube_grid
  obtain ⟨N₄,hpoly⟩ := polynomial_paid_by_confidence 15 1 one_pos
  let C := B*(J+1+256*A)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,6+N₁+N₂+N₃+N₄,?_⟩
  intro F N L hN h Λ hOut hexp hτ₁
  let l := logScale N
  let p := likelihoodScale N
  let μ := curJointLaw F N L.I.a
  let R₀ := (250000/gz 2 N)*(Bc*l^mc)
  have hl : 1 ≤ l := st_logScale_one h.two
  have hl0 : 0 ≤ l := by linarith
  have hp : 0 ≤ p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hn6 : (6:ℝ) ≤ N := by exact_mod_cast (show 6 ≤ N by omega)
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hn0.le _
  have hR : 0 ≤ scRf N := Real.rpow_nonneg hn0.le _
  obtain ⟨K,hK,hK',hpar,hcover⟩ := hgrid N (by omega) h.two F.E h.env.beta
  let K' := K.filter fun q => q.2.1 ≤ 2
  let Q (q : ℝ × ℝ × ℝ) (Z : Config N × (Fin N → Pos)) (D : Finset (Fin N)) :=
    hatTubeFineAt F L χ Z.1 Z.2 D R₀ κ (B*l^9) (A*l^2*arr_tube_vol N q.2.1 q.2.2) q.1 q.2.1 q.2.2
  have he (q : ℝ × ℝ × ℝ) (hq' : q ∈ K') :
      ∃ G : Set (Config N × (Fin N → Pos)),
        (MeasurableSet G ∧ μ Gᶜ ≤ ENNReal.ofReal (Real.exp (-(a+1)*p))) ∧ ∀ Z ∈ G,
        ∃ D : Finset (Fin N), (D.card:ℝ) ≤ B*l^9*p ∧ Q q Z D := by
    obtain ⟨hq,hq2⟩ := Finset.mem_filter.mp hq'
    obtain ⟨hz,hy,hu⟩ := hpar q hq
    have hy₀ : 0 ≤ q.2.1 := hR.trans hy.1
    obtain ⟨R,hR₁,hR₂,htransfer,hsub⟩ := hcat F N L (by omega) h hexp hτ₁ q.2.1 q.2.2 hy.1
      (by linarith) hu
    have hv := arr_tube_vol_nonneg (N:=N) hy₀ q.2.2
    obtain ⟨G,hG,hgood⟩ := hbatch F N L (by omega) h hOut q.1 hz R
      (A*l^2*arr_tube_vol N q.2.1 q.2.2) hR₁ (by positivity) hR₂ htransfer
    refine ⟨G,hG,?_⟩
    intro Z hZ
    obtain ⟨D,hD,hM⟩ := hgood Z hZ
    refine ⟨D,hD,?_⟩
    intro W hw v hv k M hi hd he
    obtain ⟨g,hg,hU'⟩ := hsub W hw
    exact hM g hg k M hi (by
      intro e
      obtain ⟨hb,hh,hspd,hrow,hfine⟩ := he e
      exact ⟨hd e,hU' _ hb v hv hh,hrow,hspd,hfine⟩)
  choose G hG hgood using he
  let Bad q := if hq : q ∈ K' then (G q hq)ᶜ else ∅
  let E := (⋃ q ∈ K', Bad q)ᶜ
  have hBad q (hq : q ∈ K') : MeasurableSet (Bad q) := by
    simpa only [Bad,dite_eq_left hq] using (hG q hq).1.compl
  refine ⟨E,⟨(K'.measurableSet_biUnion hBad).compl,?_⟩,?_⟩
  · change μ ((⋃ q ∈ K', Bad q)ᶜ)ᶜ ≤ _
    rw [compl_compl]
    have hcard : (K'.card:ℝ) ≤ K.card := Nat.cast_le.mpr (Finset.card_filter_le _ _)
    calc
      _ ≤ ∑ q ∈ K', μ (Bad q) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ K', ENNReal.ofReal (Real.exp (-(a+1)*p)) := Finset.sum_le_sum fun q hq =>
        by simpa only [Bad,dite_eq_left hq] using (hG q hq).2
      _ = ENNReal.ofReal ((K'.card:ℝ)*Real.exp (-(a+1)*p)) := by
        rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (Real.exp p*Real.exp (-(a+1)*p)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (hcard.trans (hK'.trans (by simpa only [one_mul] using hpoly N (by omega)))) (Real.exp_nonneg _))
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  · intro q hq
    have H (r : ℝ × ℝ × ℝ) (hr : r ∈ K') : q ∈ G r hr := by
      by_contra hn
      exact hq (mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨hr,by
        simpa only [Bad,dite_eq_left hr] using (show q ∈ (G r hr)ᶜ from hn)⟩⟩)
    choose D hD hmatch using fun r hr => hgood r hr q (H r hr)
    let D₀ := K'.attach.biUnion fun r => D r r.property
    have hD₀ (r : ℝ × ℝ × ℝ) (hr : r ∈ K') : D r hr ⊆ D₀ :=
      fun i hi => Finset.mem_biUnion.mpr ⟨⟨r,hr⟩,Finset.mem_attach _ _,hi⟩
    refine ⟨D₀,?_ ,?_⟩
    · calc
        (D₀.card:ℝ) ≤ ∑ r ∈ K'.attach, ((D r r.property).card : ℝ) := by
          exact_mod_cast (Finset.card_biUnion_le (s := K'.attach) (t := fun r => D r r.property))
        _ ≤ ∑ _r ∈ K'.attach, B*l^9*p := Finset.sum_le_sum fun r _ => hD r r.property
        _ = K'.card*(B*l^9*p) := by simp [nsmul_eq_mul]
        _ ≤ (J*l^3)*(B*l^9*p) := mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hK) (by positivity)
        _ = B*J*l^12*p := by ring
        _ ≤ _ := by unfold C; gcongr; linarith
    · intro z hz y hy u hu
      let v := max (y/scTau N) (min u 1)
      have hy₀ : 0 ≤ y := hR.trans hy.1
      have hz₀ : 0 ≤ z := (show 0 ≤ F.E.ε N from Real.rpow_nonneg hn0.le _).trans hz.1
      have hu₀ := (div_nonneg hy₀ hτ).trans hu
      have hv : v ≤ u := max_le hu (min_le_left _ _)
      have hv' : v ≤ max (y/scTau N) (8*l^2) := max_le_max le_rfl
        ((min_le_right _ _).trans (by nlinarith))
      obtain ⟨r,hr,hz₁,hz₂,hy₁,hy₂,hv₁,hv₂,hcut⟩ :=
        hcover z hz y ⟨hy.1,hy.2.trans hn1⟩ v (le_max_left _ _) hv'
      have hr' : r ∈ K' := Finset.mem_filter.mpr ⟨hr,hy₂.trans (by linarith [hy.2])⟩
      have hu' : u ≤ r.2.2 ∨ 1 ≤ r.2.2 := by
        have he := (le_max_right (y/scTau N) (min u 1)).trans hv₁
        exact min_le_iff.mp he
      have hq₀ : 0 ≤ r.2.2 := (div_nonneg hy₀ hτ).trans ((le_max_left _ _).trans hv₁)
      have H' := hat_tests_tube_match_round (A := A*l^2) (Λ := B*l^9) (hmatch r hr')
        (hD₀ r hr') hκ.le (by positivity) (by positivity) hz₀ hz₁ hz₂ hy₀ hu₀ hy₁ hy₂ hq₀
        (hv₂.trans (mul_le_mul_of_nonneg_left hv (by norm_num))) hcut hu'
      have hle : B*l^9*(1+256*(A*l^2)) ≤ C*l^12 := by
        have hl' : l^2 ≤ l^3 := pow_le_pow_right₀ hl (by omega)
        have hp' : 1+256*(A*l^2) ≤ (J+1+256*A)*l^3 := by
          linarith only [mul_le_mul_of_nonneg_left hl' hA.le,one_le_pow₀ (n:=3) hl,
            show 0 ≤ J*l^3 by positivity]
        exact (mul_le_mul_of_nonneg_left hp' (by positivity : 0 ≤ B*l^9)).trans_eq (by unfold C; ring)
      intro W hW v hv k M hM havoid hgood
      exact (H' W hW v hv k M hM havoid hgood).trans
        (mul_le_mul_of_nonneg_right hle (by positivity [arr_tube_vol_nonneg (N := N) hy₀ u]))

end ChaosF.Proofs
