module

public import ChaosF.Section4.Proofs.WtsRows
public import ChaosF.Section4.Proofs.WtsKern
public import ChaosF.Section4.Proofs.FdiffInnerTests
public import ChaosF.Section4.Proofs.TestedProb
public import ChaosF.Section4.Proofs.PrcMeas

/-! The time-integrated test for the full-population centred far rows. -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical RepulsiveChaos
open scoped ENNReal

variable {N : ℕ}

/-- The centred far row on the reference array issued from `Z` at the time `s`. -/
noncomputable def wts_row (E : Env) (χ : ℝ → ℝ) (y s u : ℝ) (Z : Config N) (i : Fin N) : Pos :=
  charge N • ∑ k ∈ univ.erase i, (wts_F E χ N y ((E.φ u s (Z i)).1 - (E.φ u s (Z k)).1) -
    forceMean (wts_F E χ N y) E.f u (E.φ u s (Z i)).1)

lemma wts_norm_le_coord (v : Pos) : ‖v‖ ≤ ∑ c : Fin 3, |v c| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2), sq_abs (v 0), sq_abs (v 1), sq_abs (v 2),
    mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)), mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 2)),
    mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2))]

lemma wts_coord_le (v : Pos) (c : Fin 3) : |v c| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v c

set_option maxHeartbeats 800000 in
theorem wts_far_step (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.InTime E.T → I.b - I.a ≤ I.h → 0 < I.h →
      ∀ y : ℝ, 0 < y → charge N * likelihoodScale N ≤ y ^ 3 → ∀ back,
      ∃ G : Set (Config N), SampleGood (a + 1) 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∀ i,
        ∫ u in I.a..I.b, ‖wts_row E χ y (I.from' back) u Z i‖ ≤ C * (I.h * y) := by
  classical
  set Cv := wts_M Cf cf * (4 * wts_J) with hCv
  have hCv0 : 0 ≤ Cv := mul_nonneg (wts_M_nonneg _ _) (mul_nonneg (by norm_num) wts_J_nonneg)
  set C := 3 * (Real.sqrt (2 * Cv * (a + 4)) + 4 / 3 * (a + 4)) + 4 with hC
  have hC0 : 0 < C := by
    have := Real.sqrt_nonneg (2 * Cv * (a + 4))
    positivity
  obtain ⟨n₁, hpoly⟩ := polynomial_paid_by_confidence 22 1 (by norm_num)
  refine ⟨C, hC0, max 6 n₁, ?_⟩
  intro E hE N hN hN2 I hI hlen hh y hy hqp back
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  set s := I.from' back with hs
  set p := likelihoodScale N with hp
  have hp1 : 1 ≤ p := Real.one_le_rpow hn1 (by norm_num [eta])
  have hp0 : 0 < p := one_pos.trans_le hp1
  set q := charge N with hq
  have hqv : q = (N:ℝ)⁻¹ := rfl
  have hq0 : 0 < q := by rw [hqv]; positivity
  obtain ⟨hε, _, _⟩ := price_core_range E hE hN2
  have hk := wts_kern E hE χ hχ N hε (by omega) hy
  have hsw : s ∈ paddedWindow E.T pad := prc_Icc_sub_window hE hI (prc_from'_mem hI back)
  have hf := hE.data
  set μ := markLaw E.f s with hμ
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData s hsw).1
  have hlaw : productLaw E.f s N = Measure.pi (fun _ : Fin N => μ) := (dns_markLaw_facts hf.toDensData s hsw).2 N
  set F := wts_F E χ N y with hF
  have hFb (x : Pos) : ‖F x‖ ≤ 2 / y ^ 2 := hk.F_cap x
  have hFm : Measurable F := hk.F_cont.measurable
  -- the flow, clamped to the step
  let φ' : ℝ → Phase → Phase := fun u z => E.φ (projIcc I.a I.b hI.order u) s z
  have hφ' : Continuous fun q : ℝ × Phase => φ' q.1 q.2 := by
    have h1 : Continuous fun q : ℝ × Phase => (((projIcc I.a I.b hI.order q.1 : ℝ)), s, q.2) :=
      (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst)).prodMk (continuous_const.prodMk continuous_snd)
    exact hE.flow.joint_continuous.comp_continuous h1 (fun q =>
      ⟨prc_Icc_sub_window hE hI (projIcc I.a I.b hI.order q.1).2, hsw, mem_univ _⟩)
  have hφ'eq (u : ℝ) (hu : u ∈ Icc I.a I.b) (z : Phase) : φ' u z = E.φ u s z := by
    simp only [φ', projIcc_of_mem hI.order hu]
  have hφ'm : Measurable fun q : ℝ × Phase => (φ' q.1 q.2).1 := hφ'.fst.measurable
  obtain ⟨U, hUd⟩ : ∃ U : Fin 3 → ℝ → Phase → Phase → ℝ, ∀ c u x z, U c u x z = F ((φ' u x).1 - (φ' u z).1) c :=
    ⟨fun c u x z => F ((φ' u x).1 - (φ' u z).1) c, fun _ _ _ _ => rfl⟩
  obtain ⟨m, hmd⟩ : ∃ m : Fin 3 → ℝ → Phase → ℝ, ∀ c u x, m c u x = ∫ z, U c u x z ∂μ :=
    ⟨fun c u x => ∫ z, U c u x z ∂μ, fun _ _ _ => rfl⟩
  have hco (c : Fin 3) : Measurable fun v : Pos => v c := (PiLp.continuous_apply 2 _ c).measurable
  have hUm (c : Fin 3) : Measurable fun q : (ℝ × Phase) × Phase => U c q.1.1 q.1.2 q.2 := by
    simp only [hUd]
    exact (hco c).comp (hFm.comp ((hφ'm.comp measurable_fst).sub (hφ'm.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
  have hmm (c : Fin 3) : Measurable fun q : ℝ × Phase => m c q.1 q.2 := by
    simp only [hmd]
    exact ((hUm c).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  set V := Cv / y with hV
  set b := 2 / y ^ 2 with hb
  set t := (a + 4) * p with ht
  have ht0 : 0 ≤ t := by positivity
  set thr := Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) * V) * t) + 2 * b * t / 3 with hthr
  have hthr0 : 0 ≤ thr := by
    have := Real.sqrt_nonneg (2 * (((N - 1 : ℕ) : ℝ) * V) * t)
    have hb0 : 0 ≤ b := by positivity
    rw [hthr]
    positivity
  have hcap (c : Fin 3) (u : ℝ) (x z : Phase) : |U c u x z| ≤ b := by
    rw [hUd]
    exact (wts_coord_le _ c).trans (hFb _)
  let row : Fin 3 → Fin N → ℝ × Config N → ℝ := fun c i w =>
    ∑ k ∈ univ.erase i, (U c w.1 (w.2 i) (w.2 k) - m c w.1 (w.2 i))
  have hrm (c : Fin 3) (i : Fin N) : Measurable (row c i) := by
    refine Finset.measurable_sum _ fun k _ => ?_
    have h1 : Measurable fun w : ℝ × Config N => ((w.1, w.2 i), w.2 k) :=
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)).prodMk ((measurable_pi_apply k).comp measurable_snd)
    have h2 : Measurable fun w : ℝ × Config N => (w.1, w.2 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact (Measurable.comp (g := fun q : (ℝ × Phase) × Phase => U c q.1.1 q.1.2 q.2) (hUm c) h1).sub
      (Measurable.comp (g := fun q : ℝ × Phase => m c q.1 q.2) (hmm c) h2)
  let B : Set (ℝ × Config N) := ⋃ c, ⋃ i, {w | thr < |row c i w|}
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun i =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hrm c i))
  set ν := Measure.pi (fun _ : Fin N => μ) with hν
  have hslice (u : ℝ) (hu : u ∈ Icc I.a I.b) : ν (Prod.mk u ⁻¹' B) ≤ ENNReal.ofReal (6 * N * Real.exp (-t)) := by
    have huw : u ∈ paddedWindow E.T pad := prc_Icc_sub_window hE hI hu
    have htr := (coarse_reference_transport hE.data hE.flow hsw huw)
    have hvar (c : Fin 3) (x : Phase) : ∫ z, (U c u x z) ^ 2 ∂μ ≤ V := by
      set X := (φ' u x).1 with hX
      have hg : Measurable fun w : Phase => ‖F (X - w.1)‖ ^ 2 := (hFm.comp (measurable_const.sub measurable_fst)).norm.pow_const 2
      have hcm : Measurable fun z => E.φ u s z := htr.1.measurable
      have h1 : ∫ z, ‖F (X - (E.φ u s z).1)‖ ^ 2 ∂μ = ∫ w, ‖F (X - w.1)‖ ^ 2 ∂markLaw E.f u := by
        rw [← htr.2, ← hμ, integral_map hcm.aemeasurable hg.aestronglyMeasurable]
      have h2 := wts_variance hE hy hk huw X
      rw [← h1] at h2
      refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) ?_
        (Filter.Eventually.of_forall fun z => ?_)) h2
      · refine Integrable.of_bound ((hg.comp hcm).aestronglyMeasurable) (b ^ 2) (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hFb _) 2
      · change (U c u x z) ^ 2 ≤ ‖F (X - (E.φ u s z).1)‖ ^ 2
        have h3 : |U c u x z| ≤ ‖F (X - (E.φ u s z).1)‖ := by
          rw [hUd, hφ'eq u hu z, ← hX]
          exact wts_coord_le _ c
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have hN1 : N - 1 + 1 = N := by omega
    have hrows (c : Fin 3) : ν (⋃ i, {Z : Config N | thr < |row c i (u, Z)|}) ≤ (N:ℕ) * ENNReal.ofReal (2 * Real.exp (-t)) := by
      have hm1 : Measurable (Function.uncurry (U c u)) :=
        Measurable.comp (g := fun q : (ℝ × Phase) × Phase => U c q.1.1 q.1.2 q.2) (hUm c)
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      have h := wts_all_rows μ (N - 1) (U c u) hm1 b V t (by positivity) ht0 (hcap c u) (hvar c)
      rw [← hthr, hN1] at h
      obtain ⟨G, _, hGm, hG⟩ := h
      refine le_trans (measure_mono ?_) hGm
      intro Z hZ
      obtain ⟨i, hi⟩ := mem_iUnion.mp hZ
      intro hZG
      have hi' : thr < |row c i (u, Z)| := hi
      simp only [row, hmd] at hi'
      exact absurd (hG Z hZG i) (not_le.mpr hi')
    have heq : Prod.mk u ⁻¹' B = ⋃ c, ⋃ i, {Z : Config N | thr < |row c i (u, Z)|} := by
      ext Z
      simp [B]
    rw [heq]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun c _ => hrows c).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast N,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), show ((3:ℕ):ℝ≥0∞) = ENNReal.ofReal 3 by simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  -- time integration
  set lam := volume.restrict (Icc I.a I.b) with hlam
  let bad : Config N → ℝ≥0∞ := fun Z => lam ((fun u => (u, Z)) ⁻¹' B)
  have hbadm : Measurable bad := measurable_measure_prodMk_right hBm
  have hint : ∫⁻ Z, bad Z ∂ν ≤ ENNReal.ofReal (6 * N * Real.exp (-t) * I.h) := by
    have h1 : ∫⁻ Z, bad Z ∂ν = ∫⁻ u, ν (Prod.mk u ⁻¹' B) ∂lam := by
      rw [← Measure.prod_apply_symm hBm, Measure.prod_apply hBm]
    rw [h1]
    calc ∫⁻ u, ν (Prod.mk u ⁻¹' B) ∂lam ≤ ∫⁻ _u, ENNReal.ofReal (6 * N * Real.exp (-t)) ∂lam := by
          refine lintegral_mono_ae ?_
          exact (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hslice)
      _ ≤ _ := by
          rw [lintegral_const, hlam, Measure.restrict_apply_univ, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlen (by positivity))
  set w := I.h * (N:ℝ) ^ (-(20:ℝ)) with hw
  have hw0 : 0 < w := mul_pos hh (Real.rpow_pos_of_pos hn _)
  let G : Set (Config N) := {Z | bad Z ≤ ENNReal.ofReal w}
  have hGm : MeasurableSet G := measurableSet_le hbadm measurable_const
  refine ⟨G, ⟨hGm, ?_⟩, ?_⟩
  · rw [hlaw, one_mul]
    have h1 : ν Gᶜ ≤ ENNReal.ofReal (6 * N * Real.exp (-t) * I.h) / ENNReal.ofReal w := by
      refine (measure_mono (show Gᶜ ⊆ {Z | ENNReal.ofReal w ≤ bad Z} from fun Z hZ => by
        change ENNReal.ofReal w ≤ bad Z
        exact le_of_lt (not_le.mp hZ))).trans ?_
      refine (meas_ge_le_lintegral_div hbadm.aemeasurable (ENNReal.ofReal_pos.mpr hw0).ne' ENNReal.ofReal_ne_top).trans ?_
      exact ENNReal.div_le_div_right hint _
    refine h1.trans ?_
    rw [← ENNReal.ofReal_div_of_pos hw0]
    apply ENNReal.ofReal_le_ofReal
    have he : 6 * N * Real.exp (-t) * I.h / w = 6 * (N:ℝ) ^ (21:ℕ) * Real.exp (-t) := by
      rw [hw, Real.rpow_neg hn.le, show (20:ℝ) = ((20:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    rw [he]
    have h6 : 6 * (N:ℝ) ^ (21:ℕ) ≤ (N:ℝ) ^ (22:ℕ) := by
      rw [show (N:ℝ) ^ (22:ℕ) = N * (N:ℝ) ^ (21:ℕ) by ring]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 6 ≤ N by omega)) (by positivity)
    have h7 : (N:ℝ) ^ (22:ℕ) ≤ Real.exp p := by
      have h := hpoly N (by omega)
      rw [one_mul] at h
      exact_mod_cast h
    calc 6 * (N:ℝ) ^ (21:ℕ) * Real.exp (-t) ≤ Real.exp p * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (h6.trans h7) (Real.exp_pos _).le
      _ ≤ Real.exp (-(a + 1) * p) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          rw [ht]
          nlinarith
  · intro Z hZ i
    set A := 3 * (q * thr) with hA
    have hA0 : 0 ≤ A := by positivity
    set Mc := 3 * (2 * b) with hMc
    have hMc0 : 0 ≤ Mc := by positivity
    set Bz : Set ℝ := (fun u => (u, Z)) ⁻¹' B with hBz
    have hBzm : MeasurableSet Bz := hBm.preimage (measurable_id.prodMk measurable_const)
    have hpt (u : ℝ) (hu : u ∈ Icc I.a I.b) : ‖wts_row E χ y s u Z i‖ ≤ A + Bz.indicator (fun _ => Mc) u := by
      have huw : u ∈ paddedWindow E.T pad := prc_Icc_sub_window hE hI hu
      have htr := (coarse_reference_transport hE.data hE.flow hsw huw)
      have hcoord (c : Fin 3) : (wts_row E χ y s u Z i) c = q * row c i (u, Z) := by
        have hmean : forceMean F E.f u (E.φ u s (Z i)).1 c = m c u (Z i) := by
          have hgm : Measurable fun w : Phase => F ((E.φ u s (Z i)).1 - w.1) := hFm.comp (measurable_const.sub measurable_fst)
          have hint : Integrable (fun z => F ((E.φ u s (Z i)).1 - (E.φ u s z).1)) μ :=
            Integrable.of_bound (hgm.comp htr.1.measurable).aestronglyMeasurable b (Filter.Eventually.of_forall fun z => hFb _)
          have h1 : forceMean F E.f u (E.φ u s (Z i)).1 = ∫ z, F ((E.φ u s (Z i)).1 - (E.φ u s z).1) ∂μ := by
            unfold forceMean
            rw [← htr.2, ← hμ, integral_map htr.1.measurable.aemeasurable hgm.aestronglyMeasurable]
          rw [h1]
          have h2 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) c).integral_comp_comm hint
          simp only [PiLp.proj_apply] at h2
          rw [← h2, hmd]
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          simp only [hUd, hφ'eq u hu]
        unfold wts_row
        rw [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [PiLp.sub_apply, hmean]
        simp only [hUd, hφ'eq u hu]
        rfl
      refine (wts_norm_le_coord _).trans ?_
      by_cases hub : u ∈ Bz
      · rw [Set.indicator_of_mem hub]
        refine le_trans ?_ (le_add_of_nonneg_left hA0)
        rw [hMc]
        refine (Finset.sum_le_card_nsmul univ _ (2 * b) (fun c _ => ?_)).trans (le_of_eq (by simp))
        rw [hcoord, abs_mul, abs_of_pos hq0]
        have hm (x : Phase) : |m c u x| ≤ b := by
          have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => U c u x z) (C := b)
            (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hcap c u x z)
          simpa [hmd, Real.norm_eq_abs] using this
        have h1 : |row c i (u, Z)| ≤ (N:ℝ) * (2 * b) := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_card_nsmul _ _ (2 * b) (fun k _ => ?_)).trans ?_
          · exact (abs_sub _ _).trans (by linarith [hcap c u (Z i) (Z k), hm (Z i)])
          · rw [nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin N)
        refine (mul_le_mul_of_nonneg_left h1 hq0.le).trans_eq ?_
        rw [hqv, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
      · rw [Set.indicator_of_notMem hub, add_zero, hA]
        refine (Finset.sum_le_card_nsmul univ _ (q * thr) (fun c _ => ?_)).trans (le_of_eq (by simp))
        rw [hcoord, abs_mul, abs_of_pos hq0]
        refine mul_le_mul_of_nonneg_left ?_ hq0.le
        refine le_of_not_gt fun h => hub ?_
        exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨i, h⟩⟩
    have hBzr : lam.real Bz ≤ w := ENNReal.toReal_le_of_le_ofReal hw0.le hZ
    have hgi : Integrable (fun u => A + Bz.indicator (fun _ => Mc) u) lam :=
      (integrable_const _).add ((integrable_const Mc).indicator hBzm)
    have h1 : ∫ u in I.a..I.b, ‖wts_row E χ y s u Z i‖ ≤ ∫ u, (A + Bz.indicator (fun _ => Mc) u) ∂lam := by
      rw [intervalIntegral.integral_of_le hI.order, ← integral_Icc_eq_integral_Ioc, ← hlam]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hgi ?_
      exact (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hpt)
    have h2 : ∫ u, (A + Bz.indicator (fun _ => Mc) u) ∂lam = (I.b - I.a) * A + lam.real Bz * Mc := by
      rw [integral_add (integrable_const _) ((integrable_const Mc).indicator hBzm), integral_const,
        integral_indicator_const _ hBzm, smul_eq_mul, smul_eq_mul, hlam, measureReal_restrict_apply_univ,
        Real.volume_real_Icc_of_le hI.order]
    have h3 : (I.b - I.a) * A + lam.real Bz * Mc ≤ I.h * A + w * Mc :=
      add_le_add (mul_le_mul_of_nonneg_right hlen hA0) (mul_le_mul_of_nonneg_right hBzr hMc0)
    refine h1.trans (h2.le.trans (h3.trans ?_))
    -- arithmetic
    have hqp : q * p ≤ y ^ 3 := hqp
    have hqthr : q * thr ≤ (Real.sqrt (2 * Cv * (a + 4)) + 4 / 3 * (a + 4)) * y := by
      have h1 : q * Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) * V) * t) ≤ Real.sqrt (2 * Cv * (a + 4)) * y := by
        have hN1 : (((N - 1 : ℕ) : ℝ)) ≤ N := by exact_mod_cast Nat.sub_le N 1
        have h2 : q ^ 2 * (2 * (((N - 1 : ℕ) : ℝ) * V) * t) ≤ (2 * Cv * (a + 4)) * y ^ 2 := by
          have hV0 : 0 ≤ V := by positivity
          calc q ^ 2 * (2 * (((N - 1 : ℕ) : ℝ) * V) * t) ≤ q ^ 2 * (2 * ((N:ℝ) * V) * t) := by gcongr
            _ = (2 * Cv * (a + 4)) * (q * p) / y := by
                rw [hV, ht, hqv]
                field_simp
            _ ≤ (2 * Cv * (a + 4)) * y ^ 3 / y := by gcongr
            _ = _ := by field_simp
        have h3 := Real.sqrt_le_sqrt h2
        rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq0.le,
          Real.sqrt_mul (show 0 ≤ 2 * Cv * (a + 4) by positivity) (y ^ 2), Real.sqrt_sq hy.le] at h3
        exact h3
      have h4 : q * (2 * b * t / 3) ≤ 4 / 3 * (a + 4) * y := by
        have h5 : q * (2 * b * t / 3) = 4 / 3 * (a + 4) * ((q * p) / y ^ 2) := by
          rw [hb, ht]; ring
        rw [h5]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        exact hqp.trans_eq (by ring)
      rw [hthr, mul_add, add_mul]
      exact add_le_add h1 h4
    have hwM : w * Mc ≤ 4 * (I.h * y) := by
      have h1 : (N:ℝ) ^ (-(20:ℝ)) * Mc ≤ 4 * y := by
        have hy3 : (N:ℝ)⁻¹ ≤ y ^ 3 := by
          refine le_trans ?_ hqp
          rw [hqv]
          exact le_mul_of_one_le_right (by positivity) hp1
        have h20 : (N:ℝ) ^ (-(20:ℝ)) ≤ (N:ℝ)⁻¹ * (N:ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hn]
          exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        have h12 : 12 * (N:ℝ)⁻¹ ≤ 4 := by
          have h3 : (3:ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
          rw [← div_eq_mul_inv, div_le_iff₀ hn]; linarith
        have hMe : Mc = 12 / y ^ 2 := by rw [hMc, hb]; ring
        rw [hMe, mul_div_assoc', div_le_iff₀ (by positivity)]
        calc (N:ℝ) ^ (-(20:ℝ)) * 12 ≤ ((N:ℝ)⁻¹ * (N:ℝ)⁻¹) * 12 := mul_le_mul_of_nonneg_right h20 (by norm_num)
          _ = (12 * (N:ℝ)⁻¹) * (N:ℝ)⁻¹ := by ring
          _ ≤ 4 * y ^ 3 := mul_le_mul h12 hy3 (by positivity) (by norm_num)
          _ = 4 * y * y ^ 2 := by ring
      rw [hw, mul_assoc]
      exact (mul_le_mul_of_nonneg_left h1 hh.le).trans_eq (by ring)
    have hfin : I.h * A ≤ 3 * (Real.sqrt (2 * Cv * (a + 4)) + 4 / 3 * (a + 4)) * (I.h * y) := by
      rw [hA]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqthr (by norm_num : (0:ℝ) ≤ 3)) hh.le).trans_eq (by ring)
    rw [hC]
    linarith

end ChaosF.Proofs
