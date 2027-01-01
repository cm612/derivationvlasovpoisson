module

public import VPFPChaos.Tracking.R3.EPathAux
public import VPFPChaos.Tracking.R1.PN
public import VPFPChaos.Tracking.R1.FinalBounds
public import VPFPChaos.Tracking.R3.BpMeasurable
public import VPFPChaos.Tracking.R1.FinalTheorem

/-!
# Block R3: the pathwise estimate `trkR3Epath`

This file contains the fixed-sample analytic bound: assuming the deterministic force
averaging estimate at every time (with constant `K`), the normalized `ℓᵖ` norm of the
tracking error up to time `h` is bounded by the time integral of `ℬ_p`, via Minkowski's
integral inequality and Grönwall's lemma.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R3

open CoulombCutoff MeasureTheory Set Classical Filter Topology
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface

set_option maxHeartbeats 800000 in
/-- Fixed-sample bound from the force averaging estimate. -/
lemma trkR3_fixed_sample_bound
    {T C0 m κ ν : ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C0 m κ ν fIn W E γ)
    (φ : Pos → ℝ) (hφ : trkR1IsMollifier φ) (M : ℝ) (hM : 0 < M)
    {N : ℕ} (hN : 2 ≤ N) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 3 / 2)
    {Z : Config N × Noise N → ℝ → Config N} {ω : Config N × Noise N}
    (hsol : IsSol ν T ω.1 ω.2 (Z ω))
    (href : ∀ i : Fin N, IsRef ν E T (ω.1 i) (ω.2 i) (γ (ω.1 i, ω.2 i)))
    {K : ℝ} (hK : 0 < K)
    (hSample : ∀ t ∈ Icc (0 : ℝ) T,
      avgNorm p (fun i => ENNReal.ofReal (trkR3_gdiff T E Z γ ω i t)) ≤
        ENNReal.ofReal K *
          (avgNorm p (fun i => ENNReal.ofReal
              ‖(Z ω t i).1 - (γ (ω.1 i, ω.2 i) t).1‖) +
            trkR2Bp φ M p fIn W γ Z t ω))
    (hB_ae : AEMeasurable (fun t => trkR2Bp φ M p fIn W γ Z t ω)
      (volume.restrict (Ioc (0 : ℝ) T))) :
    ∀ h ∈ Ioc (0 : ℝ) T,
      trkR3ENorm N p Z γ ω h ≤
        ENNReal.ofReal ((1 + T) * K * Real.exp (K * (1 + T) * T)) *
          ∫⁻ t, trkR2Bp φ M p fIn W γ Z t ω ∂(volume.restrict (Ioc (0 : ℝ) h)) := by
  let gi : Fin N → ℝ → ℝ := fun i => trkR3_gdiff T E Z γ ω i
  let G : Fin N → ℝ → ℝ := fun i t => ∫ r in (0 : ℝ)..t, gi i r
  let Mfun : ℝ → ℝ := fun t => trkR3_ravg N p (fun i => G i t)
  let D : ℝ → ℝ := fun r => trkR3_ravg N p (fun i => gi i r)
  let B : ℝ → ℝ≥0∞ := fun r => trkR2Bp φ M p fIn W γ Z r ω
  have hN1 : 1 ≤ N := by omega
  have hTnonneg : 0 ≤ T := hT.le
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hprops := fun i => trkR3_gdiff_props hT hD hsol href i
  have hgi_meas : ∀ i : Fin N, Measurable (gi i) := fun i => (hprops i).1
  have hgi_int : ∀ i : Fin N, IntervalIntegrable (gi i) volume (0 : ℝ) T :=
    fun i => (hprops i).2.1
  have hgi_nn : ∀ i r, 0 ≤ gi i r := fun i r => trkR3_gdiff_nonneg T E Z γ ω i r
  choose Cg hCg_nn hCg_le using fun i => (hprops i).2.2.1
  let Cgall : ℝ := ∑ i : Fin N, Cg i
  have hCgall_nn : 0 ≤ Cgall := Finset.sum_nonneg fun i _ => hCg_nn i
  have hCgall_le : ∀ i : Fin N, Cg i ≤ Cgall := by
    intro i
    exact Finset.single_le_sum (s := Finset.univ) (f := Cg)
      (fun j _ => hCg_nn j) (Finset.mem_univ i)
  have hgi_le_Cgall : ∀ i r, gi i r ≤ Cgall := by
    intro i r
    exact (hCg_le i r).trans (hCgall_le i)
  have hG_nn : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ G i t := by
    intro i t ht
    exact intervalIntegral.integral_nonneg ht.1 (fun r _ => hgi_nn i r)
  have hMcont : ContinuousOn Mfun (Icc (0 : ℝ) T) := by
    dsimp [Mfun, G]
    exact trkR3_primitive_ravg_continuousOn (N := N) (p := p) hp0 hTnonneg hgi_int hgi_nn
  have hDmeas : Measurable D := by
    dsimp [D]
    exact trkR3_ravg_measurable (N := N) (p := p) hp0 hgi_meas hgi_nn
  have hD_nn : ∀ r, 0 ≤ D r := fun r => trkR3_ravg_nonneg N p _
  have hD_bdd : ∀ r, D r ≤ Cgall := by
    intro r
    exact trkR3_ravg_le_const hN1 hp0 (fun i => hgi_nn i r) hCgall_nn
      (fun i => hgi_le_Cgall i r)
  have hD_interval : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable D volume (0 : ℝ) t := by
    intro t ht
    refine VPFPChaos.Hierarchy.intervalIntegrable_of_measurable_bdd (B := Cgall) hDmeas ?_ 0 t
    intro r
    rw [abs_of_nonneg (hD_nn r)]
    exact hD_bdd r
  have hD_int : ∀ t : ℝ, 0 ≤ t → IntegrableOn D (Ioc (0 : ℝ) t) volume := by
    intro t ht
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hD_interval t ht)
  have hM_int : ∀ t : ℝ, t ∈ Icc (0 : ℝ) T → IntegrableOn Mfun (Ioc (0 : ℝ) t) volume := by
    intro t ht
    have hcont_t : ContinuousOn Mfun (Icc (0 : ℝ) t) :=
      hMcont.mono (Icc_subset_Icc le_rfl ht.2)
    exact hcont_t.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hRint : ∀ t : ℝ, t ∈ Icc (0 : ℝ) T →
      (∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (D r)) =
        ENNReal.ofReal (∫ r in Ioc (0 : ℝ) t, D r) := by
    intro t ht
    exact (ofReal_integral_eq_lintegral_ofReal (hD_int t ht.1)
      (Filter.Eventually.of_forall hD_nn)).symm
  have hM_le_D : ∀ t : ℝ, t ∈ Icc (0 : ℝ) T →
      Mfun t ≤ ∫ r in Ioc (0 : ℝ) t, D r := by
    intro t ht
    have hOf : ENNReal.ofReal (Mfun t) =
        avgNorm p (fun i => ENNReal.ofReal (G i t)) := by
      dsimp [Mfun]
      exact (trkR3_ravg_eq_ofReal hN1 hp0 (fun i => G i t)
        (fun i => hG_nn i t ht)).symm
    have hconv : ∀ i : Fin N, ENNReal.ofReal (G i t) =
        ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (gi i r) := by
      intro i
      have hgi_t : IntervalIntegrable (gi i) volume (0 : ℝ) t :=
        (hgi_int i).mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le hTnonneg]
          exact Icc_subset_Icc le_rfl ht.2)
      have hInt_t : IntegrableOn (gi i) (Ioc (0 : ℝ) t) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hgi_t
      have hG_eq : G i t = ∫ r in Ioc (0 : ℝ) t, gi i r := by
        dsimp [G]
        exact intervalIntegral.integral_of_le ht.1
      rw [hG_eq]
      exact ofReal_integral_eq_lintegral_ofReal hInt_t
        (Filter.Eventually.of_forall (fun r => hgi_nn i r))
    have hmink : avgNorm p (fun i : Fin N =>
          ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (gi i r)) ≤
        ∫⁻ r in Ioc (0 : ℝ) t,
          avgNorm p (fun i : Fin N => ENNReal.ofReal (gi i r)) := by
      exact trkR3_avgNorm_lintegral_le (N := N) (p := p) hp1
        (α := ℝ) (ν := volume.restrict (Ioc (0 : ℝ) t))
        (trkR3_measurable_uncurry_fin (fun i => (hgi_meas i).ennreal_ofReal))
    have hpt : (fun r => avgNorm p (fun i : Fin N => ENNReal.ofReal (gi i r))) =
        fun r => ENNReal.ofReal (D r) := by
      funext r
      exact trkR3_ravg_eq_ofReal hN1 hp0 (fun i => gi i r)
        (fun i => hgi_nn i r)
    have hENN : ENNReal.ofReal (Mfun t) ≤
        ENNReal.ofReal (∫ r in Ioc (0 : ℝ) t, D r) := by
      calc ENNReal.ofReal (Mfun t)
          = avgNorm p (fun i : Fin N =>
              ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (gi i r)) := by
              rw [hOf]
              simp_rw [hconv]
        _ ≤ ∫⁻ r in Ioc (0 : ℝ) t,
              avgNorm p (fun i : Fin N => ENNReal.ofReal (gi i r)) := hmink
        _ = ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (D r) := by rw [hpt]
        _ = ENNReal.ofReal (∫ r in Ioc (0 : ℝ) t, D r) := hRint t ht
    exact (ENNReal.ofReal_le_ofReal_iff
      (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall hD_nn))).mp hENN
  have hx_le_G : ∀ r ∈ Icc (0 : ℝ) T, ∀ i : Fin N,
      ‖(Z ω r i).1 - (γ (ω.1 i, ω.2 i) r).1‖ ≤ (1 + T) * G i r := by
    intro r hr i
    have hgorig_int : ∀ j : Fin N, IntervalIntegrable
        (fun s => ‖forceC N (Z ω s) j - E s (γ (ω.1 j, ω.2 j) s).1‖)
        volume (0 : ℝ) T :=
      fun j => trkR3_forceDiff_intervalIntegrable hT hD hsol href j
    have hdel := trkR3_path_delta_le (h := r) hsol href hgorig_int i hr.1 hr.2
    have hd := hdel r ⟨hr.1, le_rfl⟩
    have hint_eq : (∫ s in (0 : ℝ)..r,
        ‖forceC N (Z ω s) i - E s (γ (ω.1 i, ω.2 i) s).1‖) = G i r := by
      dsimp [G, gi]
      exact (trkR3_gdiff_integral_eq_orig hT hD hsol href i hr).symm
    rw [hint_eq] at hd
    have hv_nn : 0 ≤ ‖(Z ω r i).2 - (γ (ω.1 i, ω.2 i) r).2‖ := norm_nonneg _
    linarith
  have hDr_le : ∀ r ∈ Icc (0 : ℝ) T,
      ENNReal.ofReal (D r) ≤ ENNReal.ofReal K *
        (ENNReal.ofReal ((1 + T) * Mfun r) + B r) := by
    intro r hr
    have hsamp := hSample r hr
    have hL : avgNorm p (fun i : Fin N => ENNReal.ofReal (gi i r)) =
        ENNReal.ofReal (D r) :=
      trkR3_ravg_eq_ofReal hN1 hp0 (fun i => gi i r) (fun i => hgi_nn i r)
    have hX : avgNorm p (fun i : Fin N => ENNReal.ofReal
          ‖(Z ω r i).1 - (γ (ω.1 i, ω.2 i) r).1‖) ≤
        ENNReal.ofReal ((1 + T) * Mfun r) := by
      have hmono : trkR3_ravg N p (fun i : Fin N =>
            ‖(Z ω r i).1 - (γ (ω.1 i, ω.2 i) r).1‖) ≤
          trkR3_ravg N p (fun i : Fin N => (1 + T) * G i r) := by
        refine trkR3_ravg_mono hp0 (fun i => ?_)
        rw [abs_of_nonneg (norm_nonneg _)]
        have hG_nn_r : 0 ≤ G i r := hG_nn i r hr
        rw [abs_of_nonneg (mul_nonneg (by positivity) hG_nn_r)]
        exact hx_le_G r hr i
      have hmul : trkR3_ravg N p (fun i : Fin N => (1 + T) * G i r) =
          (1 + T) * Mfun r := by
        dsimp [Mfun]
        exact trkR3_ravg_mul_const (N := N) (p := p) hp0 (by positivity : 0 ≤ 1 + T)
          (fun i => G i r)
      have havg_eq : avgNorm p (fun i : Fin N => ENNReal.ofReal
            ‖(Z ω r i).1 - (γ (ω.1 i, ω.2 i) r).1‖) =
          ENNReal.ofReal (trkR3_ravg N p (fun i : Fin N =>
            ‖(Z ω r i).1 - (γ (ω.1 i, ω.2 i) r).1‖)) :=
        trkR3_ravg_eq_ofReal hN1 hp0 _ (fun i => norm_nonneg _)
      rw [havg_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hmul] at hmono
      exact hmono
    calc ENNReal.ofReal (D r)
        = avgNorm p (fun i : Fin N => ENNReal.ofReal (gi i r)) := hL.symm
      _ ≤ ENNReal.ofReal K *
            (avgNorm p (fun i : Fin N => ENNReal.ofReal
                ‖(Z ω r i).1 - (γ (ω.1 i, ω.2 i) r).1‖) + B r) := by
          simpa [B, gi] using hsamp
      _ ≤ ENNReal.ofReal K *
            (ENNReal.ofReal ((1 + T) * Mfun r) + B r) := by
          gcongr
  have hMEA : ∀ t ∈ Icc (0 : ℝ) T,
      ENNReal.ofReal (Mfun t) ≤ ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (D r) := by
    intro t ht
    rw [hRint t ht]
    exact ENNReal.ofReal_le_ofReal (hM_le_D t ht)
  have hInt_le : ∀ t ∈ Icc (0 : ℝ) T,
      ENNReal.ofReal (Mfun t) ≤
        ENNReal.ofReal K *
          (ENNReal.ofReal ((1 + T) * (∫ r in Ioc (0 : ℝ) t, Mfun r)) +
            ∫⁻ r in Ioc (0 : ℝ) t, B r) := by
    intro t ht
    have hstep1 := hMEA t ht
    have hmono_int : (∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (D r)) ≤
        ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal K *
          (ENNReal.ofReal ((1 + T) * Mfun r) + B r) := by
      refine lintegral_mono_ae ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr => ?_)
      exact hDr_le r ⟨hr.1.le, hr.2.trans ht.2⟩
    have hB_ae_t : AEMeasurable B (volume.restrict (Ioc (0 : ℝ) t)) :=
      hB_ae.mono_measure (Measure.restrict_mono_set volume (by
        intro r hr; exact ⟨hr.1, hr.2.trans ht.2⟩))
    have hMcont_ae_t : AEMeasurable Mfun (volume.restrict (Ioc (0 : ℝ) t)) :=
      (hMcont.aemeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono_set volume (by
          intro r hr; exact ⟨hr.1.le, hr.2.trans ht.2⟩))
    have hMof_ae_t : AEMeasurable (fun r : ℝ => ENNReal.ofReal ((1 + T) * Mfun r))
        (volume.restrict (Ioc (0 : ℝ) t)) := by
      have hflow : Continuous (fun x : ℝ => ENNReal.ofReal ((1 + T) * x)) :=
        ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
      exact hflow.measurable.comp_aemeasurable hMcont_ae_t
    have hsplit : (∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal K *
          (ENNReal.ofReal ((1 + T) * Mfun r) + B r)) =
        ENNReal.ofReal K *
          ((∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal ((1 + T) * Mfun r)) +
            (∫⁻ r in Ioc (0 : ℝ) t, B r)) := by
      calc (∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal K *
            (ENNReal.ofReal ((1 + T) * Mfun r) + B r))
          = ENNReal.ofReal K * ∫⁻ r in Ioc (0 : ℝ) t,
              (ENNReal.ofReal ((1 + T) * Mfun r) + B r) := by
            exact lintegral_const_mul'' (ENNReal.ofReal K) (hMof_ae_t.add hB_ae_t)
        _ = ENNReal.ofReal K *
              ((∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal ((1 + T) * Mfun r)) +
                (∫⁻ r in Ioc (0 : ℝ) t, B r)) := by
            rw [lintegral_add_left' hMof_ae_t B]
    have hMof_int : (∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal ((1 + T) * Mfun r)) =
        ENNReal.ofReal ((1 + T) * (∫ r in Ioc (0 : ℝ) t, Mfun r)) := by
      have hIntFun : IntegrableOn (fun r : ℝ => (1 + T) * Mfun r)
          (Ioc (0 : ℝ) t) volume :=
        (hM_int t ht).const_mul (1 + T)
      calc ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal ((1 + T) * Mfun r)
          = ENNReal.ofReal (∫ r in Ioc (0 : ℝ) t, (1 + T) * Mfun r) :=
            (ofReal_integral_eq_lintegral_ofReal hIntFun
              (Filter.Eventually.of_forall (fun r =>
                mul_nonneg (by positivity) (trkR3_ravg_nonneg N p _)))).symm
        _ = ENNReal.ofReal ((1 + T) * (∫ r in Ioc (0 : ℝ) t, Mfun r)) := by
            rw [integral_const_mul]
    calc ENNReal.ofReal (Mfun t)
        ≤ ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (D r) := hstep1
      _ ≤ ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal K *
            (ENNReal.ofReal ((1 + T) * Mfun r) + B r) := hmono_int
      _ = ENNReal.ofReal K *
            ((∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal ((1 + T) * Mfun r)) +
              (∫⁻ r in Ioc (0 : ℝ) t, B r)) := hsplit
      _ = ENNReal.ofReal K *
            (ENNReal.ofReal ((1 + T) * (∫ r in Ioc (0 : ℝ) t, Mfun r)) +
              (∫⁻ r in Ioc (0 : ℝ) t, B r)) := by rw [hMof_int]
  intro h hh
  have hhIcc : h ∈ Icc (0 : ℝ) T := ⟨hh.1.le, hh.2⟩
  have hhT : h ≤ T := hh.2
  have hT0 : 0 ≤ h := hh.1.le
  let bh : ℝ := (∫⁻ r in Ioc (0 : ℝ) h, B r).toReal
  have hCpos : 0 < (1 + T) * K * Real.exp (K * (1 + T) * T) := by
    have h1 : 0 < 1 + T := by linarith
    positivity
  by_cases hBtop : (∫⁻ r in Ioc (0 : ℝ) h, B r) = ⊤
  · have hmul : ENNReal.ofReal ((1 + T) * K * Real.exp (K * (1 + T) * T)) *
        (∫⁻ r in Ioc (0 : ℝ) h, B r) = ⊤ := by
      rw [hBtop, ENNReal.mul_top]
      exact (ENNReal.ofReal_pos.mpr hCpos).ne'
    rw [hmul]
    exact le_top
  · have hIt_le_bh : ∀ t : ℝ, t ∈ Icc (0 : ℝ) h →
        (∫⁻ r in Ioc (0 : ℝ) t, B r).toReal ≤ bh := by
      intro t ht
      have hle : (∫⁻ r in Ioc (0 : ℝ) t, B r) ≤ ∫⁻ r in Ioc (0 : ℝ) h, B r :=
        lintegral_mono_set (fun r hr => ⟨hr.1, hr.2.trans ht.2⟩)
      exact ENNReal.toReal_mono hBtop hle
    have hMtoReal : ∀ t ∈ Icc (0 : ℝ) h,
        Mfun t ≤ K * (∫⁻ r in Ioc (0 : ℝ) t, B r).toReal +
          (K * (1 + T)) * (∫ r in (0 : ℝ)..t, Mfun r) := by
      intro t ht
      have htIcc : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.trans hhT⟩
      have hIttop : (∫⁻ r in Ioc (0 : ℝ) t, B r) ≠ ⊤ := by
        have hle : (∫⁻ r in Ioc (0 : ℝ) t, B r) ≤ ∫⁻ r in Ioc (0 : ℝ) h, B r :=
          lintegral_mono_set (fun r hr => ⟨hr.1, hr.2.trans ht.2⟩)
        exact ne_top_of_le_ne_top hBtop hle
      have hleH := hInt_le t htIcc
      have hA_nn : 0 ≤ (1 + T) * (∫ r in Ioc (0 : ℝ) t, Mfun r) := by
        have hMnn : 0 ≤ ∫ r in Ioc (0 : ℝ) t, Mfun r :=
          setIntegral_nonneg_of_ae (Filter.Eventually.of_forall
            (fun r => trkR3_ravg_nonneg N p _))
        positivity
      have hb_nn : 0 ≤ (∫⁻ r in Ioc (0 : ℝ) t, B r).toReal := ENNReal.toReal_nonneg
      have hrewrite : ENNReal.ofReal K *
          (ENNReal.ofReal ((1 + T) * (∫ r in Ioc (0 : ℝ) t, Mfun r)) +
            ∫⁻ r in Ioc (0 : ℝ) t, B r) =
          ENNReal.ofReal (K * ((1 + T) * (∫ r in Ioc (0 : ℝ) t, Mfun r) +
            (∫⁻ r in Ioc (0 : ℝ) t, B r).toReal)) := by
        conv_lhs =>
          rw [← ENNReal.ofReal_toReal hIttop]
          rw [← ENNReal.ofReal_add hA_nn hb_nn]
          rw [← ENNReal.ofReal_mul hK.le]
      have hle2 : ENNReal.ofReal (Mfun t) ≤
          ENNReal.ofReal (K * ((1 + T) * (∫ r in Ioc (0 : ℝ) t, Mfun r) +
            (∫⁻ r in Ioc (0 : ℝ) t, B r).toReal)) := by
        rwa [hrewrite] at hleH
      have hRnonneg : 0 ≤ K * ((1 + T) * (∫ r in Ioc (0 : ℝ) t, Mfun r) +
            (∫⁻ r in Ioc (0 : ℝ) t, B r).toReal) := by
        have hI_M_nn : 0 ≤ ∫ r in Ioc (0 : ℝ) t, Mfun r :=
          setIntegral_nonneg_of_ae (Filter.Eventually.of_forall
            (fun r => trkR3_ravg_nonneg N p _))
        have hbt : 0 ≤ (∫⁻ r in Ioc (0 : ℝ) t, B r).toReal := ENNReal.toReal_nonneg
        have hT1 : 0 ≤ 1 + T := by linarith
        positivity
      have hreal : Mfun t ≤
          K * ((1 + T) * (∫ r in Ioc (0 : ℝ) t, Mfun r) +
            (∫⁻ r in Ioc (0 : ℝ) t, B r).toReal) :=
        (ENNReal.ofReal_le_ofReal_iff hRnonneg).mp hle2
      rw [← intervalIntegral.integral_of_le ht.1] at hreal
      have hring : K * ((1 + T) * (∫ r in (0 : ℝ)..t, Mfun r) +
            (∫⁻ r in Ioc (0 : ℝ) t, B r).toReal) =
          K * (∫⁻ r in Ioc (0 : ℝ) t, B r).toReal +
            (K * (1 + T)) * (∫ r in (0 : ℝ)..t, Mfun r) := by ring
      rwa [hring] at hreal
    have hMineq : ∀ t ∈ Icc (0 : ℝ) h,
        Mfun t ≤ K * bh + (K * (1 + T)) * ∫ r in (0 : ℝ)..t, Mfun r := by
      intro t ht
      have h1 := hMtoReal t ht
      have h2 := hIt_le_bh t ht
      have h3 := mul_le_mul_of_nonneg_left h2 hK.le
      linarith
    have hcont_h : ContinuousOn Mfun (Icc (0 : ℝ) h) :=
      hMcont.mono (Icc_subset_Icc le_rfl hhT)
    have hMnn : ∀ t ∈ Icc (0 : ℝ) h, 0 ≤ Mfun t :=
      fun t _ => trkR3_ravg_nonneg N p _
    have hKbh_nn : 0 ≤ K * bh := mul_nonneg hK.le ENNReal.toReal_nonneg
    have hL_nn : 0 ≤ K * (1 + T) := by positivity
    have hGron := VPFPChaos.Tracking.S2.trkS2_gronwall_integral (u := Mfun) (a := (0 : ℝ)) (b := h)
      (c := K * bh) (L := K * (1 + T)) hh.1.le hcont_h hMnn hKbh_nn hL_nn hMineq
    have hh_mem : h ∈ Icc (0 : ℝ) h := ⟨hh.1.le, le_rfl⟩
    have hMh_bound := hGron h hh_mem
    have hexp_le : Real.exp ((K * (1 + T)) * (h - 0)) ≤
        Real.exp ((K * (1 + T)) * T) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hhT, hL_nn]
    have hMh : Mfun h ≤ K * Real.exp (K * (1 + T) * T) * bh := by
      calc Mfun h ≤ (K * bh) * Real.exp ((K * (1 + T)) * (h - 0)) := hMh_bound
        _ ≤ (K * bh) * Real.exp ((K * (1 + T)) * T) := by
            exact mul_le_mul_of_nonneg_left hexp_le hKbh_nn
        _ = K * Real.exp (K * (1 + T) * T) * bh := by ring
    have hEN_le : trkR3ENorm N p Z γ ω h ≤ ENNReal.ofReal ((1 + T) * Mfun h) := by
      have hpoint : ∀ i : Fin N, trkR3E N Z γ ω i h ≤
          ENNReal.ofReal ((1 + T) * G i h) := by
        intro i
        have hgorig_int : ∀ j : Fin N, IntervalIntegrable
            (fun s => ‖forceC N (Z ω s) j - E s (γ (ω.1 j, ω.2 j) s).1‖)
            volume (0 : ℝ) T :=
          fun j => trkR3_forceDiff_intervalIntegrable hT hD hsol href j
        have hpw := trkR3_path_pointwise hsol href hgorig_int i hT0 hhT
        have hint_eq : (∫ s in (0 : ℝ)..h,
            ‖forceC N (Z ω s) i - E s (γ (ω.1 i, ω.2 i) s).1‖) = G i h := by
          dsimp [G, gi]
          exact (trkR3_gdiff_integral_eq_orig hT hD hsol href i hhIcc).symm
        rwa [hint_eq] at hpw
      have hmono := VPFPChaos.Tracking.R1.trkR1_avgNorm_mono (N := N) (p := p) hp0
        (f := fun i : Fin N => trkR3E N Z γ ω i h)
        (g := fun i : Fin N => ENNReal.ofReal ((1 + T) * G i h)) hpoint
      have hg_eq : avgNorm p (fun i : Fin N => ENNReal.ofReal ((1 + T) * G i h)) =
          ENNReal.ofReal ((1 + T) * Mfun h) := by
        have hmul := VPFPChaos.Tracking.R1.trkR1_avgNorm_ofReal_mul_const (N := N) hN1 hp0
          (by positivity : 0 ≤ 1 + T) (fun i => G i h) (fun i => hG_nn i h hhIcc)
        have hGavg : avgNorm p (fun i : Fin N => ENNReal.ofReal (G i h)) =
            ENNReal.ofReal (Mfun h) :=
          trkR3_ravg_eq_ofReal hN1 hp0 (fun i => G i h) (fun i => hG_nn i h hhIcc)
        rw [hmul, hGavg, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + T)]
      calc trkR3ENorm N p Z γ ω h
          = avgNorm p (fun i : Fin N => trkR3E N Z γ ω i h) := rfl
        _ ≤ avgNorm p (fun i : Fin N => ENNReal.ofReal ((1 + T) * G i h)) := hmono
        _ = ENNReal.ofReal ((1 + T) * Mfun h) := hg_eq
    have hreal_final : (1 + T) * Mfun h ≤
        ((1 + T) * K * Real.exp (K * (1 + T) * T)) * bh := by
      have h1 := mul_le_mul_of_nonneg_left hMh (by linarith : 0 ≤ 1 + T)
      calc (1 + T) * Mfun h
          ≤ (1 + T) * (K * Real.exp (K * (1 + T) * T) * bh) := h1
        _ = ((1 + T) * K * Real.exp (K * (1 + T) * T)) * bh := by ring
    have hC_nn : 0 ≤ (1 + T) * K * Real.exp (K * (1 + T) * T) := hCpos.le
    calc trkR3ENorm N p Z γ ω h
        ≤ ENNReal.ofReal ((1 + T) * Mfun h) := hEN_le
      _ ≤ ENNReal.ofReal (((1 + T) * K * Real.exp (K * (1 + T) * T)) * bh) :=
          ENNReal.ofReal_le_ofReal hreal_final
      _ = ENNReal.ofReal ((1 + T) * K * Real.exp (K * (1 + T) * T)) * ENNReal.ofReal bh :=
          ENNReal.ofReal_mul hC_nn
      _ = ENNReal.ofReal ((1 + T) * K * Real.exp (K * (1 + T) * T)) *
            ∫⁻ t, B t ∂(volume.restrict (Ioc (0 : ℝ) h)) := by
          rw [ENNReal.ofReal_toReal hBtop]

end VPFPChaos.Tracking.R3
