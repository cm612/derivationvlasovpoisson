module

public import ChaosF.Section7.Proofs.HatTestsSparseBatch
public import ChaosF.Section7.Proofs.ArrTubeGrid
public import ChaosF.Section7.Proofs.ArrTubeRound
public import ChaosF.Section4.Proofs.TestedProb

/-! # A common sparse-event witness for all three dyadic scales -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 MeasureTheory Classical
open scoped ENNReal

theorem hat_tests_sparse_round {F : Pred} {N : ℕ} {L : Restart N} {χ : ℝ → ℝ}
    {Zh : Config N} {ξ : Fin N → Pos} {D D' : Finset (Fin N)}
    {K₀ κ K A z z' y y' u u' : ℝ}
    (h : hatSparseAt F L χ Zh ξ D' K₀ κ K z' y' u')
    (hd : D' ⊆ D) (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hKA : 256*K ≤ A) (hh : 0 ≤ L.I.h)
    (hz : 0 ≤ z) (hzz : z ≤ z') (hzz' : z' ≤ 2*z)
    (hy : 0 ≤ y) (hu : 0 ≤ u) (hY : y ≤ y') (hY' : y' ≤ 2*y)
    (hU : u ≤ u') (hU' : u' ≤ 2*u) (ht : y' ≤ scTau N) :
    hatSparseAt F L χ Zh ξ D K₀ κ A z y u := by
  intro x hx t M hi hn hm
  refine (h x hx t M hi (fun e j he => hn e j (hd he)) ?_).trans ?_
  · intro e
    obtain ⟨hb,⟨v,hv,hx,hv'⟩,hrow,hspd,hne,hs,r,hr,hrz⟩ := hm e
    exact ⟨hb,⟨v,hv,hx.trans hY,hv'.trans hU⟩,hrow,hspd,hne,hs,r,hr,
      hrz.trans (mul_le_mul_of_nonneg_left hzz hκ)⟩
  have hv := arr_tube_vol_double hy hu hY hY' (hu.trans hU) hU' (fun _ => ht)
  unfold arr_tube_vol at hv
  rw [ite_eq_left ht,ite_eq_left (hY.trans ht)] at hv
  have hτ := hy.trans (hY.trans ht)
  have hz' := hz.trans hzz
  have hcost : arr_sparse_cost L z' y' u' ≤ 256*arr_sparse_cost L z y u := by
    unfold arr_sparse_cost
    rw [show N*scTau N*y'^2*min 1 (u'^4) = (N:ℝ)*(scTau N*y'^2*min 1 (u'^4)) by ring]
    calc
      _ ≤ 1+N*L.I.h^3*(N*scTau N*(2*z)^2)*(N*(64*(scTau N*y^2*min 1 (u^4)))) := by gcongr
      _ ≤ _ := by linarith only
  exact (mul_le_mul_of_nonneg_left hcost hK).trans
    ((by ring : K*(256*arr_sparse_cost L z y u) = 256*K*arr_sparse_cost L z y u).le.trans
      (mul_le_mul_of_nonneg_right hKA (arr_sparse_cost_nonneg L hh z y u)))

set_option maxHeartbeats 800000 in
theorem hat_tests_sparse_event (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a Bc : ℝ) (mc : ℕ) (hκ : 0 < κ) (ha : 0 < a) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → ∀ {Λ : ℝ}, OutRestart P F L Λ →
      ∃ G : Set (Config N × (Fin N → Pos)),
        (MeasurableSet G ∧ curJointLaw F N L.I.a Gᶜ ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N))) ∧
        ∀ q ∈ G, ∃ D : Finset (Fin N), (D.card:ℝ) ≤ C*logScale N^23*likelihoodScale N ∧
          ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ y ∈ Icc (scRf N) (scTau N), ∀ u ∈ Icc (y/scTau N) (8*logScale N^2),
            hatSparseAt F L χ q.1 q.2 D ((250000/gz 2 N)*(Bc*logScale N^mc)) κ (C*logScale N^23) z y u := by
  obtain ⟨B,hB,N₁,hbatch⟩ := hat_tests_sparse_batch P hP Bs T pad Cf cf κ (a+1) Bc mc
    hκ (by linarith) χ hχ
  obtain ⟨J,hJ,N₂,hgrid⟩ := arr_tube_grid
  obtain ⟨N₃,hpoly⟩ := polynomial_paid_by_confidence 15 1 one_pos
  let C := B*(J+256)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,N₁+N₂+N₃,?_⟩
  intro F N L hN h Λ hOut
  let μ := curJointLaw F N L.I.a
  let l := logScale N
  let p := likelihoodScale N
  let K₀ := (250000/gz 2 N)*(Bc*l^mc)
  have hl : 1 ≤ l := st_logScale_one h.two
  have hl0 : 0 ≤ l := zero_le_one.trans hl
  have hp : 0 ≤ p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hh : 0 ≤ L.I.h := by rw [hOut.2.1.1]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨K,hK,hK',hpar,hcover⟩ := hgrid N (by omega) h.two F.E h.env.beta
  let R := K.filter fun q => q.2.1 ≤ scTau N ∧ q.2.2 ≤ 16*l^2
  have hR : (R.card:ℝ) ≤ K.card := Nat.cast_le.mpr (Finset.card_filter_le _ _)
  let Q (q : ℝ × ℝ × ℝ) (Z : Config N × (Fin N → Pos)) (D : Finset (Fin N)) :=
    hatSparseAt F L χ Z.1 Z.2 D K₀ κ (B*l^20) q.1 q.2.1 q.2.2
  have he (q : ℝ × ℝ × ℝ) (hq : q ∈ R) :
      ∃ G : Set (Config N × (Fin N → Pos)),
        (MeasurableSet G ∧ μ Gᶜ ≤ ENNReal.ofReal (Real.exp (-(a+1)*p))) ∧ ∀ Z ∈ G,
        ∃ D : Finset (Fin N), (D.card:ℝ) ≤ B*l^20*p ∧ Q q Z D := by
    obtain ⟨hk,ht,hv⟩ := Finset.mem_filter.mp hq
    obtain ⟨hz,hy,hu⟩ := hpar q hk
    exact hbatch F N L (by omega) h hOut _ hz _ _ hy.1 hu hv
  choose G hG hgood using he
  let Bad q := if hq : q ∈ R then (G q hq)ᶜ else ∅
  let E := (⋃ q ∈ R, Bad q)ᶜ
  have hBad q (hq : q ∈ R) : MeasurableSet (Bad q) := by
    simpa only [Bad,dite_eq_left hq] using (hG q hq).1.compl
  refine ⟨E,⟨(R.measurableSet_biUnion hBad).compl,?_⟩,?_⟩
  · change μ ((⋃ q ∈ R, Bad q)ᶜ)ᶜ ≤ _
    rw [compl_compl]
    calc
      _ ≤ ∑ q ∈ R, μ (Bad q) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ R, ENNReal.ofReal (Real.exp (-(a+1)*p)) := Finset.sum_le_sum fun q hq =>
        by simpa only [Bad,dite_eq_left hq] using (hG q hq).2
      _ = ENNReal.ofReal ((R.card:ℝ)*Real.exp (-(a+1)*p)) := by
        rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (Real.exp p*Real.exp (-(a+1)*p)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (hR.trans (hK'.trans (by simpa only [one_mul] using hpoly N (by omega)))) (Real.exp_nonneg _))
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  · intro q hq
    have H (r : ℝ × ℝ × ℝ) (hr : r ∈ R) : q ∈ G r hr := by
      by_contra hn
      exact hq (mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨hr,by
        simpa only [Bad,dite_eq_left hr] using (show q ∈ (G r hr)ᶜ from hn)⟩⟩)
    choose D hD hmatch using fun r hr => hgood r hr q (H r hr)
    let D₀ := R.attach.biUnion fun r => D r r.property
    have hD₀ (r : ℝ × ℝ × ℝ) (hr : r ∈ R) : D r hr ⊆ D₀ :=
      fun i hi => Finset.mem_biUnion.mpr ⟨⟨r,hr⟩,Finset.mem_attach _ _,hi⟩
    refine ⟨D₀,?_ ,?_⟩
    · calc
        (D₀.card:ℝ) ≤ ∑ r ∈ R.attach, ((D r r.property).card : ℝ) := by
          exact_mod_cast (Finset.card_biUnion_le (s := R.attach) (t := fun r => D r r.property))
        _ ≤ ∑ _r ∈ R.attach, B*l^20*p := Finset.sum_le_sum fun r _ => hD r r.property
        _ = R.card*(B*l^20*p) := by simp [nsmul_eq_mul]
        _ ≤ (J*l^3)*(B*l^20*p) := mul_le_mul_of_nonneg_right (hR.trans hK) (by positivity)
        _ = B*J*l^23*p := by ring
        _ ≤ _ := by unfold C; gcongr; linarith
    · intro z hz y hy u hu
      have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from le_trans (by decide) h.two)
      have ht : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])
      have hy₀ := (show 0 ≤ scRf N from Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hy.1
      have hz₀ := (show 0 ≤ F.E.ε N from Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hz.1
      have hu₀ := (div_nonneg hy₀ (hy₀.trans hy.2)).trans hu.1
      obtain ⟨r,hr,hz₁,hz₂,hy₁,hy₂,hu₁,hu₂,hcut⟩ :=
        hcover z hz y ⟨hy.1,hy.2.trans (ht.trans hn)⟩ u hu.1 (hu.2.trans (le_max_right _ _))
      have hr' : r ∈ R := Finset.mem_filter.mpr ⟨hr,hcut hy.2,hu₂.trans (by linarith only [hu.2])⟩
      have hle : 256*(B*l^20) ≤ C*l^23 := by
        rw [← mul_assoc]
        exact mul_le_mul (by unfold C; nlinarith) (pow_le_pow_right₀ hl (by omega))
          (by positivity) (by unfold C; positivity)
      exact hat_tests_sparse_round (hmatch r hr') (hD₀ r hr') hκ.le (by positivity) hle hh
        hz₀ hz₁ hz₂ hy₀ hu₀ hy₁ hy₂ hu₁ hu₂ (hcut hy.2)

end ChaosF.Proofs
