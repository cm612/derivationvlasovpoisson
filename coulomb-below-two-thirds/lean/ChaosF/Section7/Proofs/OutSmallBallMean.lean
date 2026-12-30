module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.OuterDefs
public import ChaosF.Section7.Proofs.ArrVisitBallMean
public import ChaosF.Section4.Proofs.RatioGeometry
public import ChaosF.Section4.Proofs.PrcMeas
public import ChaosF.Section3.Proofs.SparseCells

/-! # The two-mark mean for small pairs with a prescribed receiver ball -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 MeasureTheory Classical
open scoped ENNReal

private theorem out_small_ball_scales {N : ℕ} (hN : 2 ≤ N) (I : Step N) (hI : I.Scales) :
    scSigma N ≤ I.h ∧ I.h ≤ sch1 N ∧ (N:ℝ)^2*I.h^4*scSigma N^2 ≤ 1 := by
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have h₁ : scSigma N ≤ I.h := by
    rcases hI with he | he | he <;> rw [he.1] <;>
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  have h₂ : I.h ≤ sch1 N := by
    rcases hI with he | he | he
    · rw [he.1]; exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
    · exact he.1.le
    · rw [he.1]; exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  have hσ : 0 ≤ scSigma N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨h₁,h₂,?_⟩
  calc
    _ ≤ (N:ℝ)^2*(sch1 N)^4*scSigma N^2 := by have := hσ.trans h₁; gcongr
    _ ≤ 1 := by
      unfold sch1 scSigma powScale
      rw [← Real.rpow_natCast (N:ℝ) 2, ← Real.rpow_mul_natCast hn₀.le,
        ← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])

set_option maxHeartbeats 480000 in
theorem out_small_ball_mean (T pad Cf cf : ℝ) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T=T →
      ∀ N≥N₀,2≤N → ∀ I : Step N, I.Scales → I.d=scd1 N → I.InTime T →
      ∀ b, ∀ G : Finset Pos,
        (N:ℝ≥0∞)^2 * (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw E.f (I.from' b))
          {w | (∃ x∈G, ‖(w 0).1-x‖ ≤ 2*logScale N^3*I.h) ∧
            ‖(w 0).2‖ ≤ logScale N^2 ∧ ‖(w 1).2‖ ≤ logScale N^2 ∧ Small E I b (w 0) (w 1)} ≤
          ENNReal.ofReal (C*logScale N^13*G.card) := by
  by_cases hpos : 0 < Cf ∧ 0 < pad
  · obtain ⟨N₁,hsmall⟩ := ratio_small_steps Cf hpos.1
    obtain ⟨N₂,hpad⟩ := cap_small_power (219583*eta) (pad/2) (by norm_num [eta]) (half_pos hpos.2)
    let B := max 1 (coarseMassK Cf cf)
    let D := 216*(B+Cf*RepulsiveChaos.spatialBallConstant^2)
    have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
    have hD : 0 < D := mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg hB (mul_nonneg hpos.1.le (sq_nonneg _)))
    refine ⟨32*D*B,by positivity,N₁+N₂,?_⟩
    intro E hE hT N hN hn I hI _ ht b G
    subst T
    let s := I.from' b
    let l := logScale N
    let H := 2*l^3*I.h
    let U := 4*l^2
    let μ := RepulsiveChaos.markLaw E.f s
    let V := {w : Phase | ∃ x∈G, ‖w.1-x‖ ≤ H}
    let Q (w₀ w₁ : Phase) := ‖w₀.2‖ ≤ l^2 ∧ ‖w₁.2‖ ≤ l^2 ∧ Small E I b w₀ w₁
    obtain ⟨hσh,hh₁,hscale⟩ := out_small_ball_scales hn I hI
    have hσ : 0 < scSigma N := Real.rpow_pos_of_pos
      (by exact_mod_cast (show 0 < N by omega)) _
    have hh := hσ.trans_le hσh
    have hhl : I.h ≤ 1 := hh₁.trans (Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta]))
    have hl := st_logScale_one hn
    have hU : 0 < U := by dsimp [U,l]; positivity
    have hH : 0 < H := by dsimp [H,l]; positivity
    obtain ⟨hs₁,hs₂⟩ := hsmall N (by omega) hn I hI
    have hhp : I.h ≤ pad/2 := hh₁.trans (by
      simpa only [sch1,powScale,Int.cast_neg,Int.cast_ofNat,neg_mul] using hpad N (by omega))
    have hincl : Icc I.a I.b ⊆ Icc I.a (I.a+I.h) := fun _ ht' =>
      ⟨ht'.1,by linarith [ht'.2,ht.length]⟩
    have hwin : Icc I.a (I.a+I.h) ⊆ paddedWindow E.T pad := fun _ ht' =>
      ⟨by linarith [ht.start,ht'.1,hpos.2],by linarith [ht.order,ht.stop,ht'.2]⟩
    have hs := hwin (hincl (miss_from_mem ht b))
    haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData s hs).1
    have hV' : V = ⋃ x ∈ G, {w : Phase | ‖w.1-x‖ ≤ H} := by ext w; simp [V]
    have hV : MeasurableSet V := by
      rw [hV']
      exact G.measurableSet_biUnion fun x _ =>
        measurableSet_le (measurable_fst.sub measurable_const).norm measurable_const
    have hVm : μ V ≤ ENNReal.ofReal (G.card*B*H^3) := by
      rw [hV']
      calc
        _ ≤ ∑ x ∈ G, μ {w : Phase | ‖w.1-x‖ ≤ H} := measure_biUnion_finset_le _ _
        _ ≤ ∑ _ ∈ G, ENNReal.ofReal (B*H^3) := Finset.sum_le_sum fun x _ =>
          (arr_visit_first_mark_ball hE.data hs x hH.le).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
        _ = _ := by
          rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
    have hQ : MeasurableSet {w : Fin 2 → Phase | Q (w 0) (w 1)} := by
      have h0 : Measurable (fun w : Fin 2 → Phase => w 0) := measurable_pi_apply 0
      have h1 : Measurable (fun w : Fin 2 → Phase => w 1) := measurable_pi_apply 1
      have hpr := (prc_pr_measurable hE I ht b).comp (h0.prodMk h1)
      exact (measurableSet_le h0.snd.norm measurable_const).inter
        ((measurableSet_le h1.snd.norm measurable_const).inter
          (measurableSet_le hpr measurable_const))
    have hslice (w₀ : Phase) : μ {w₁ | Q w₀ w₁} ≤ ENNReal.ofReal (D*I.h*scSigma N^2*U) := by
      have hsub : {w₁ | Q w₀ w₁} ⊆ {w₁ | ∃ t ∈ Icc I.a (I.a+I.h),
          ‖(I.path E b t w₀).1-(I.path E b t w₁).1‖ ≤ scSigma N ∧
          ‖(I.path E b t w₀).2-(I.path E b t w₁).2‖ ≤ U} := by
        rintro w₁ ⟨h₀,h₁,hr⟩
        obtain ⟨_,_,_,t,ht',he⟩ := ratio_price_min I E hE ht hn b w₀ w₁
        have hc := (ratio_time_gap_speed I E hE ht hn hh hhl hs₁ hs₂ b w₀ w₁).2.2.2.1 t ht'
        have hh' : I.pr E b w₀ w₁ / I.h ≤ 1 :=
          (div_le_one hh).mpr (hr.trans hσh)
        change ‖w₀.2‖ ≤ l^2 at h₀
        change ‖w₁.2‖ ≤ l^2 at h₁
        have hvel := norm_sub_le w₀.2 w₁.2
        have hU' : I.pu E b w₀ w₁ ≤ 2*l^2 := by
          unfold Step.pu
          exact max_le (hvel.trans (by linarith only [h₀,h₁]))
            (hh'.trans (by nlinarith only [show 1 ≤ l from hl,sq_nonneg (l-1)]))
        refine ⟨t,hincl ht',?_,hc.trans (by dsimp [U]; linarith)⟩
        change I.pr E b w₀ w₁ ≤ scSigma N at hr
        rw [he] at hr
        exact (le_max_right _ _).trans hr
      have htmp : scSigma N ≤ (I.a+I.h-I.a)*U := by
        rw [add_sub_cancel_left]
        exact hσh.trans (le_mul_of_one_le_right hh.le (by dsimp [U]; nlinarith [sq_nonneg (l-1)]))
      have hm : μ ≤ ENNReal.ofReal 1 • RepulsiveChaos.markLaw E.f s := by simp [μ]
      refine ((measure_mono hsub).trans (signed_tube_mass hE.data hE.flow hs hwin
        (by rw [add_sub_cancel_left]; linarith) hσ hU htmp μ 1 zero_le_one hm w₀)).trans ?_
      rw [add_sub_cancel_left,mul_one]
      apply ENNReal.ofReal_le_ofReal
      let X := I.h*scSigma N^2*U
      have hX : 0 ≤ X := by dsimp [X]; positivity
      have hD' : 216*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2) ≤ D :=
        mul_le_mul_of_nonneg_left (add_le_add (le_max_right 1 _) le_rfl) (by norm_num)
      have hmin : 0 ≤ min 1 (U^3) := le_min zero_le_one (by positivity)
      change 216*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2) *
        (X*min 1 (U^3)) ≤ _
      calc
        _ ≤ D*X := mul_le_mul hD' (mul_le_of_le_one_right hX (min_le_left _ _))
          (mul_nonneg hX hmin) hD.le
        _ = _ := by dsimp [X]; ring
    have hp := arr_visit_fin_two μ Q _ V hV hQ hslice
    refine (mul_le_mul_of_nonneg_left
      (hp.trans (mul_le_mul_of_nonneg_left hVm bot_le)) bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (32*D*B*l^11*G.card)*((N:ℝ)^2*I.h^4*scSigma N^2) := by dsimp [H,U]; ring
      _ ≤ (32*D*B*l^11*G.card)*1 := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ ≤ _ := by
        rw [mul_one]
        have hl' : l^11 ≤ l^13 := pow_le_pow_right₀ hl (by norm_num)
        gcongr
  · exact ⟨1,one_pos,0,fun E hE => (hpos ⟨hE.data.C_pos,hE.data.pad_pos⟩).elim⟩

end ChaosF.Proofs
