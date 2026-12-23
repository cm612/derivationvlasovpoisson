module

public import VPFPChaos.Stops.Defs
public import VPFPChaos.Hierarchy.Stop
public import VPFPChaos.Hierarchy.WeakHier
public import VPFPChaos.Hierarchy.InitMarg
public import VPFPChaos.Infra.Dynkin.Formula

/-! # Section 6 group A: the stopped Dynkin inequality (`hier_stopped_ineq`)

The gate `{0 < ζ_1}` is measurable with respect to the initial σ-algebra, and the stopped
Dynkin identity on the gate is compared with the marginal of `muK`. -/

@[expose] public section

namespace VPFPChaos.Stops

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory
  Set Filter Topology
open scoped NNReal ENNReal
open Classical

variable {I : Interaction} (D : ExitData I)

/-- The continuity of the effective mark in `B_0`. -/
theorem continuous_B0eff (G : Geometry) : Continuous fun b : Pos => B0eff G b := by
  unfold B0eff
  by_cases hG : G = .torus
  · simp only [hG, if_true]; exact continuous_const
  · simp only [hG, if_false]; exact continuous_id

/-- Positivity of `ζ_1`: the initial state is not discarded, has mark speed `≤ 1`, and is good. -/
theorem zeta1_pos_iff (N : ℕ) [NeZero N] (ε A0 A M : ℝ) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (p : Samp (UH N) N) (hc : Continuous fun t => Zr t p) :
    0 < zeta1 N ε A0 A M G Zr p ↔
      (¬ Disc G N A0 (Zr 0 p) ∧ ¬ 1 < ‖B0eff G p.1.2‖ ∧ Good ε G N M A p.1.2 (Zr 0 p)) := by
  unfold zeta1
  constructor
  · intro h
    split_ifs at h with hd
    · exact absurd h (lt_irrefl 0)
    · rw [not_or] at hd
      refine ⟨hd.1, hd.2, ?_⟩
      by_contra hg
      have h0 : (⨅ (t : ℝ≥0) (_ : ¬ Good ε G N M A p.1.2 (Zr t p)), (t : ℝ≥0∞)) ≤ ((0 : ℝ≥0) : ℝ≥0∞) :=
        iInf₂_le (0 : ℝ≥0) hg
      rw [ENNReal.coe_zero] at h0
      exact absurd h (not_lt.2 h0)
  · rintro ⟨hD, hB, hg⟩
    have hnd : ¬ (Disc G N A0 (Zr 0 p) ∨ 1 < ‖B0eff G p.1.2‖) := by
      rintro (h | h)
      · exact hD h
      · exact hB h
    rw [if_neg hnd]
    have hopen : IsOpen ((fun t => (Zr t p, p.1.2)) ⁻¹' {q : Config N × Pos | Good ε G N M A q.2 q.1}) :=
      (good_isOpen_joint ε G N M A).preimage (hc.prodMk continuous_const)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 hg
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 hδ) (le_iInf₂ fun t ht => ?_)
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    by_contra hlt
    push_neg at hlt
    have htb : t ∈ Metric.ball (0 : ℝ≥0) δ := by
      rw [Metric.mem_ball, NNReal.dist_eq]
      simp only [NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)]
      exact hlt
    exact ht (hball htb)

/-- The gate `{0 < ζ_1}` is measurable with respect to the initial σ-algebra `ℱ_0`. -/
theorem measurableSet_zeta1_pos (N : ℕ) [NeZero N] (ε A0 A M : ℝ) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (hZc : ∀ p, Continuous fun t => Zr t p)
    (hZa : ∀ t, Measurable[filt t] (Zr t)) :
    MeasurableSet[filt (0 : ℝ≥0)] {p : Samp (UH N) N | 0 < zeta1 N ε A0 A M G Zr p} := by
  have hDset : MeasurableSet {z : Config N | Disc G N A0 z} := by
    have e1 : {z : Config N | Disc G N A0 z} = {z | BadQ G N A0 z} ∪ {z | BadR G N (Dd N ^ 2) z} := by
      ext z; exact Iff.rfl
    rw [e1]
    exact (measurableSet_BadQ G N A0).union (measurableSet_BadR G N (Dd N ^ 2))
  have hpast : Measurable[filt (U := UH N) (N := N) (0 : ℝ≥0)]
      (past (U := UH N) (N := N) (0 : ℝ≥0)) := by
    unfold filt
    exact comap_measurable _
  have hpm : Measurable[filt (0 : ℝ≥0)] (fun p : Samp (UH N) N => p.1) := hpast.fst
  have hpm2 : Measurable[filt (0 : ℝ≥0)] (fun p : Samp (UH N) N => p.1.2) := hpm.snd
  have hD : MeasurableSet[filt (0 : ℝ≥0)] {p : Samp (UH N) N | Disc G N A0 (Zr 0 p)} := hZa 0 hDset
  have hBm : Measurable (fun b : Pos => ‖B0eff G b‖) := (continuous_norm.comp (continuous_B0eff G)).measurable
  have hBf : MeasurableSet[filt (0 : ℝ≥0)] {p : Samp (UH N) N | 1 < ‖B0eff G p.1.2‖} :=
    measurableSet_lt measurable_const (hBm.comp hpm2)
  have hgm : Measurable[filt (0 : ℝ≥0)] (fun p : Samp (UH N) N => (Zr 0 p, p.1.2)) :=
    (hZa 0).prodMk hpm2
  have hgo : MeasurableSet {q : Config N × Pos | Good ε G N M A q.2 q.1} :=
    (good_isOpen_joint ε G N M A).measurableSet
  have hG : MeasurableSet[filt (0 : ℝ≥0)] {p : Samp (UH N) N | Good ε G N M A p.1.2 (Zr 0 p)} :=
    hgm hgo
  have e : {p : Samp (UH N) N | 0 < zeta1 N ε A0 A M G Zr p} =
      {p : Samp (UH N) N | Disc G N A0 (Zr 0 p)}ᶜ ∩
        ({p : Samp (UH N) N | 1 < ‖B0eff G p.1.2‖}ᶜ ∩ {p : Samp (UH N) N | Good ε G N M A p.1.2 (Zr 0 p)}) := by
    ext p
    simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff]
    rw [zeta1_pos_iff N ε A0 A M G Zr p (hZc p)]
  rw [e]
  exact hD.compl.inter (hBf.compl.inter hG)

/-- Gated Fubini bound: the time integral of a gated integrand, integrated over the probability
space, is bounded by the time integral of the upper majorant. -/
theorem gated_fubini_le {β : Type*} [MeasurableSpace β] (μ : Measure β) [IsFiniteMeasure μ]
    (ζ : β → ℝ≥0∞) (F M : ℝ → β → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hFm : Measurable fun q : ℝ × β => F q.1 q.2) (hMm : Measurable fun q : ℝ × β => M q.1 q.2)
    (BF BM : ℝ) (hFb : ∀ u p, |F u p| ≤ BF) (hMb : ∀ u p, |M u p| ≤ BM)
    (hzero : ∀ u p, ζ p ≤ 0 → F u p = 0)
    (hFM : ∀ u ∈ Icc (0 : ℝ) T, ∀ p, F u p ≤ M u p) :
    ∫ p, (if 0 < ζ p then (1 : ℝ) else 0) * (∫ u in (0 : ℝ)..T, F u p) ∂μ
      ≤ ∫ u in (0 : ℝ)..T, ∫ p, M u p ∂μ := by
  have h1 : ∀ p, (if 0 < ζ p then (1 : ℝ) else 0) * (∫ u in (0 : ℝ)..T, F u p)
      = ∫ u in (0 : ℝ)..T, F u p := by
    intro p
    by_cases h : 0 < ζ p
    · simp [h]
    · have hF0 : ∀ u, F u p = 0 := fun u => hzero u p (not_lt.1 h)
      simp [h, hF0]
  simp only [h1]
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) := ⟨by simp⟩
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Ioc (0 : ℝ) T)).prod μ) :=
    Integrable.of_bound (f := fun q : ℝ × β => F q.1 q.2) hFm.aestronglyMeasurable BF
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hFb _ _)
  have hswap : ∫ p, (∫ u in (0 : ℝ)..T, F u p) ∂μ = ∫ u in (0 : ℝ)..T, ∫ p, F u p ∂μ := by
    simp only [intervalIntegral.integral_of_le hT]
    exact (integral_integral_swap (f := F) hint).symm
  rw [hswap]
  have hFintg : IntervalIntegrable (fun u => ∫ p, F u p ∂μ) volume 0 T := by
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := BF * μ.real univ)) ?_ ?_
    · exact (hFm.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable
    · refine ae_of_all _ fun u => ?_
      exact norm_integral_le_of_norm_le_const (μ := μ) (f := fun p => F u p) (C := BF)
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hFb u p)
  have hMintg : IntervalIntegrable (fun u => ∫ p, M u p ∂μ) volume 0 T := by
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := BM * μ.real univ)) ?_ ?_
    · exact (hMm.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable
    · refine ae_of_all _ fun u => ?_
      exact norm_integral_le_of_norm_le_const (μ := μ) (f := fun p => M u p) (C := BM)
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hMb u p)
  refine intervalIntegral.integral_mono_on hT hFintg hMintg fun u hu => ?_
  refine integral_mono ?_ ?_ (fun p => hFM u hu p)
  · exact Integrable.of_bound (f := fun p => F u p)
      (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable BF
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hFb u p)
  · exact Integrable.of_bound (f := fun p => M u p)
      (hMm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable BM
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hMb u p)

/-- The drift difference of `genK` is the inner product with the drift difference. -/
theorem genK_drift_diff {k : ℕ} (σ : ℝ) (ψ : (Fin k → Phase) → ℝ) (z : Fin k → Phase)
    (β β0 : Fin k → Pos) :
    genK σ ψ z β - genK σ ψ z β0
      = ∑ i : Fin k, inner ℝ (β i - β0 i)
          (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2) := by
  have h1 := genK_sub_zero σ ψ z β
  have h2 := genK_sub_zero σ ψ z β0
  rw [show genK σ ψ z β - genK σ ψ z β0
      = (genK σ ψ z β - genK σ ψ z (fun _ => 0)) - (genK σ ψ z β0 - genK σ ψ z (fun _ => 0)) by ring,
    h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sub_left]

/-- The `margX` part of the time-`u` margin equals the marginal generator term on `muK`. -/
theorem hier_stopped_X_eq (D : ExitData I)
    (h2 : 2 ≤ D.N) (h3 : 3 ≤ D.N) {ψ : (Fin 2 → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (C' : ℝ) (hS : StoppedSys h2 I.σ D.ν D.W (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr)
      (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2)
      (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then
        forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) C' (D.M * Real.sqrt (Lg D.N) + 1))
    (hkill : KillRate (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (fun u p => cW D.N D.Cs I.geom D.Zr u p)
      (D.Cs * (D.N : ℝ) ^ 2 * Lg D.N) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr))
    (hb0b : ∀ (u : ℝ≥0) (p : Samp (UH D.N) D.N), (u : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p →
      ∀ i : Fin 2, ‖intForce I D.N (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 u p) i‖ ≤ C') (u : ℝ) :
    ∫ p, (margX I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun z => intForce I D.N z)
      (fun z => Wk I.geom D.N 2 D.Cs z) u p) ∂D.P
      = ∫ z, (genK I.σ ψ z (intForce I D.N z) - Wk I.geom D.N 2 D.Cs z * ψ z)
        ∂(D.mu h2 u.toNNReal) := by
  have hW : IsWienerMeasure D.W := D.hW
  have hPfin : IsFiniteMeasure (Pr (N := D.N) D.ν D.W) := inferInstanceAs (IsFiniteMeasure D.P)
  have hM0 : 0 ≤ D.M := zero_le_one.trans D.hM
  have hσ : 0 ≤ I.σ := I.σ_pos.le
  have hψ2 : ContDiff ℝ 2 ψ := hψ.contDiff.of_le (by norm_num)
  have hψm : Measurable ψ := hψ.contDiff.continuous.measurable
  have hψ3 : IsC3b ψ K := hψ
  have hζm : Measurable (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) := measurable_zeta hS
  have hZt : ∀ r : ℝ≥0, Measurable (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 r) :=
    fun r => (hS.adapted r).mono (filt_le r) le_rfl
  have hb0m : Measurable (fun z : Fin 2 → Phase => intForce I D.N z) := measurable_intForce I D.N 2
  have hcm : Measurable (fun z : Fin 2 → Phase => Wk I.geom D.N 2 D.Cs z) :=
    measurable_Wk_fin I.geom D.N 2 D.Cs
  have hWk0 : ∀ z : Fin 2 → Phase, 0 ≤ Wk I.geom D.N 2 D.Cs z := fun z => Wk_fin_nonneg I.geom D.N 2 D.hCs z
  have hc' : ∀ (u : ℝ≥0) (p : Samp (UH D.N) D.N), (u : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p →
      Wk I.geom D.N 2 D.Cs (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 u p) ≤ cW D.N D.Cs I.geom D.Zr u p :=
    fun u p hu => Wk_fin_le_cW D.N h2 I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.hCs h2 u p hu
  have hψC : Continuous fun q : (Fin 2 → Phase) × (Fin 2 → Pos) => genK I.σ ψ q.1 q.2 :=
    continuous_genK hψ2 I.σ
  have hgz : Measurable fun z : Fin 2 → Phase => genK I.σ ψ z (intForce I D.N z) := by
    have hcomp := hψC.measurable.comp (measurable_id.prodMk hb0m)
    exact hcomp
  have hfz : Measurable fun z : Fin 2 → Phase =>
      genK I.σ ψ z (intForce I D.N z) - Wk I.geom D.N 2 D.Cs z * ψ z := by
    have hcomp := hgz.sub (hcm.mul hψm)
    exact hcomp
  unfold ExitData.mu muK
  rw [integral_survMeasure_meas u.toNNReal (hZt _) hζm (measurable_A_path hkill _) hfz]
  congr 1
  funext p
  by_cases h : (u.toNNReal : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p
  · simp only [margX, live, h, if_true]
  · simp only [margX, live, h, if_false]

/-- The `margX` part is integrable on the path space (bounded and measurable). -/
theorem hier_stopped_X_int (D : ExitData I)
    (h2 : 2 ≤ D.N) (h3 : 3 ≤ D.N) {ψ : (Fin 2 → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (C' : ℝ) (hS : StoppedSys h2 I.σ D.ν D.W (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr)
      (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2)
      (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then
        forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) C' (D.M * Real.sqrt (Lg D.N) + 1))
    (hkill : KillRate (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (fun u p => cW D.N D.Cs I.geom D.Zr u p)
      (D.Cs * (D.N : ℝ) ^ 2 * Lg D.N) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr))
    (hb0b : ∀ (u : ℝ≥0) (p : Samp (UH D.N) D.N), (u : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p →
      ∀ i : Fin 2, ‖intForce I D.N (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 u p) i‖ ≤ C') (u : ℝ) :
    Integrable (fun p => margX I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun z => intForce I D.N z) (fun z => Wk I.geom D.N 2 D.Cs z) u p) D.P := by
  have hW : IsWienerMeasure D.W := D.hW
  have hPfin : IsFiniteMeasure (Pr (N := D.N) D.ν D.W) := inferInstanceAs (IsFiniteMeasure D.P)
  have hM0 : 0 ≤ D.M := zero_le_one.trans D.hM
  have hσ : 0 ≤ I.σ := I.σ_pos.le
  have hψ2 : ContDiff ℝ 2 ψ := hψ.contDiff.of_le (by norm_num)
  have hψm : Measurable ψ := hψ.contDiff.continuous.measurable
  have hψ3 : IsC3b ψ K := hψ
  have hζm : Measurable (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) := measurable_zeta hS
  have hZt : ∀ r : ℝ≥0, Measurable (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 r) :=
    fun r => (hS.adapted r).mono (filt_le r) le_rfl
  have hb0m : Measurable (fun z : Fin 2 → Phase => intForce I D.N z) := measurable_intForce I D.N 2
  have hcm : Measurable (fun z : Fin 2 → Phase => Wk I.geom D.N 2 D.Cs z) :=
    measurable_Wk_fin I.geom D.N 2 D.Cs
  have hWk0 : ∀ z : Fin 2 → Phase, 0 ≤ Wk I.geom D.N 2 D.Cs z := fun z => Wk_fin_nonneg I.geom D.N 2 D.hCs z
  have hc' : ∀ (u : ℝ≥0) (p : Samp (UH D.N) D.N), (u : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p →
      Wk I.geom D.N 2 D.Cs (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 u p) ≤ cW D.N D.Cs I.geom D.Zr u p :=
    fun u p hu => Wk_fin_le_cW D.N h2 I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.hCs h2 u p hu
  have hψC : Continuous fun q : (Fin 2 → Phase) × (Fin 2 → Pos) => genK I.σ ψ q.1 q.2 :=
    continuous_genK hψ2 I.σ
  have hgz : Measurable fun z : Fin 2 → Phase => genK I.σ ψ z (intForce I D.N z) := by
    have hcomp := hψC.measurable.comp (measurable_id.prodMk hb0m)
    exact hcomp
  have hfz : Measurable fun z : Fin 2 → Phase =>
      genK I.σ ψ z (intForce I D.N z) - Wk I.geom D.N 2 D.Cs z * ψ z := by
    have hcomp := hgz.sub (hcm.mul hψm)
    exact hcomp
  have hmeasX := measurable_margX hS hψ3 hkill (fun z => intForce I D.N z) hb0m (fun z => Wk I.geom D.N 2 D.Cs z) hcm
  have hmeasXu := hmeasX.comp (measurable_prodMk_left (x := u))
  exact integrable_bdd_path (ν := D.ν) (W := D.W) (f := fun p => margX I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun z => intForce I D.N z) (fun z => Wk I.geom D.N 2 D.Cs z) u p) hmeasXu
    (fun p => abs_margX_le hS hψ3 hkill (fun z => intForce I D.N z) (fun z => Wk I.geom D.N 2 D.Cs z) hb0b hWk0 hc' u p)

/-- The `margY` part of the time-`u` margin, in the inner-product form on the live set. -/
theorem hier_stopped_Y_eq (D : ExitData I)
    (h2 : 2 ≤ D.N) (h3 : 3 ≤ D.N) {ψ : (Fin 2 → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (C' : ℝ) (hS : StoppedSys h2 I.σ D.ν D.W (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr)
      (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2)
      (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then
        forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) C' (D.M * Real.sqrt (Lg D.N) + 1))
    (hkill : KillRate (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (fun u p => cW D.N D.Cs I.geom D.Zr u p)
      (D.Cs * (D.N : ℝ) ^ 2 * Lg D.N) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr))
    (hb0b : ∀ (u : ℝ≥0) (p : Samp (UH D.N) D.N), (u : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p →
      ∀ i : Fin 2, ‖intForce I D.N (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 u p) i‖ ≤ C') (u : ℝ) :
    ∫ p, (margY I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) (fun z => intForce I D.N z) u p) ∂D.P
      = ∫ p, (if live ((zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) p) u then Real.exp (-((Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) u.toNNReal p)) *
          ∑ i : Fin 2, inner ℝ ((fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) u.toNNReal p i - intForce I D.N ((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) u.toNNReal p) i)
            (gradient (fun v => ψ (Function.update ((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) u.toNNReal p) i
              (((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) u.toNNReal p i).1, v))) ((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) u.toNNReal p i).2) else 0) ∂D.P := by
  have hW : IsWienerMeasure D.W := D.hW
  have hPfin : IsFiniteMeasure (Pr (N := D.N) D.ν D.W) := inferInstanceAs (IsFiniteMeasure D.P)
  have hM0 : 0 ≤ D.M := zero_le_one.trans D.hM
  have hσ : 0 ≤ I.σ := I.σ_pos.le
  have hψ2 : ContDiff ℝ 2 ψ := hψ.contDiff.of_le (by norm_num)
  have hψm : Measurable ψ := hψ.contDiff.continuous.measurable
  have hψ3 : IsC3b ψ K := hψ
  have hζm : Measurable (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) := measurable_zeta hS
  have hZt : ∀ r : ℝ≥0, Measurable (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 r) :=
    fun r => (hS.adapted r).mono (filt_le r) le_rfl
  have hb0m : Measurable (fun z : Fin 2 → Phase => intForce I D.N z) := measurable_intForce I D.N 2
  have hcm : Measurable (fun z : Fin 2 → Phase => Wk I.geom D.N 2 D.Cs z) :=
    measurable_Wk_fin I.geom D.N 2 D.Cs
  have hWk0 : ∀ z : Fin 2 → Phase, 0 ≤ Wk I.geom D.N 2 D.Cs z := fun z => Wk_fin_nonneg I.geom D.N 2 D.hCs z
  have hc' : ∀ (u : ℝ≥0) (p : Samp (UH D.N) D.N), (u : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p →
      Wk I.geom D.N 2 D.Cs (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 u p) ≤ cW D.N D.Cs I.geom D.Zr u p :=
    fun u p hu => Wk_fin_le_cW D.N h2 I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.hCs h2 u p hu
  have hψC : Continuous fun q : (Fin 2 → Phase) × (Fin 2 → Pos) => genK I.σ ψ q.1 q.2 :=
    continuous_genK hψ2 I.σ
  have hgz : Measurable fun z : Fin 2 → Phase => genK I.σ ψ z (intForce I D.N z) := by
    have hcomp := hψC.measurable.comp (measurable_id.prodMk hb0m)
    exact hcomp
  have hfz : Measurable fun z : Fin 2 → Phase =>
      genK I.σ ψ z (intForce I D.N z) - Wk I.geom D.N 2 D.Cs z * ψ z := by
    have hcomp := hgz.sub (hcm.mul hψm)
    exact hcomp
  congr 1
  funext p
  unfold margY
  split_ifs with h
  · rw [genK_drift_diff]
  · rfl

/-- The inner-product part of the margin equals the exchange term for the third particle. -/
theorem hier_stopped_Y_marg (D : ExitData I)
    (h2 : 2 ≤ D.N) (h3 : 3 ≤ D.N) {ψ : (Fin 2 → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (C' : ℝ) (hS : StoppedSys h2 I.σ D.ν D.W (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr)
      (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2)
      (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then
        forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) C' (D.M * Real.sqrt (Lg D.N) + 1))
    (hkill : KillRate (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (fun u p => cW D.N D.Cs I.geom D.Zr u p)
      (D.Cs * (D.N : ℝ) ^ 2 * Lg D.N) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr))
    (hb0b : ∀ (u : ℝ≥0) (p : Samp (UH D.N) D.N), (u : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p →
      ∀ i : Fin 2, ‖intForce I D.N (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 u p) i‖ ≤ C') (u : ℝ) :
    ∫ p, (if live ((zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) p) u then Real.exp (-((Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) u.toNNReal p)) *
        ∑ i : Fin 2, inner ℝ ((fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) u.toNNReal p i - intForce I D.N ((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) u.toNNReal p) i)
          (gradient (fun v => ψ (Function.update ((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) u.toNNReal p) i (((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) u.toNNReal p i).1, v)))
            ((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) u.toNNReal p i).2) else 0) ∂D.P
      = ((D.N : ℝ) - 2) / D.N * ∫ zyu : Fin 3 → Phase, ∑ i : Fin 2,
          inner ℝ (I.K ((zyu (Fin.castLE (by omega) i)).1 - (zyu (Fin.last 2)).1))
            (gradient (fun v => ψ (Function.update (fun j : Fin 2 => zyu (Fin.castLE (by omega) j)) i
              ((zyu (Fin.castLE (by omega) i)).1, v))) (zyu (Fin.castLE (by omega) i)).2)
          ∂(D.mu h3 u.toNNReal) := by
  have hW : IsWienerMeasure D.W := D.hW
  have hPfin : IsFiniteMeasure (Pr (N := D.N) D.ν D.W) := inferInstanceAs (IsFiniteMeasure D.P)
  have hM0 : 0 ≤ D.M := zero_le_one.trans D.hM
  have hσ : 0 ≤ I.σ := I.σ_pos.le
  have hψ2 : ContDiff ℝ 2 ψ := hψ.contDiff.of_le (by norm_num)
  have hψm : Measurable ψ := hψ.contDiff.continuous.measurable
  have hψ3 : IsC3b ψ K := hψ
  have hζm : Measurable (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) := measurable_zeta hS
  have hZt : ∀ r : ℝ≥0, Measurable (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 r) :=
    fun r => (hS.adapted r).mono (filt_le r) le_rfl
  have hb0m : Measurable (fun z : Fin 2 → Phase => intForce I D.N z) := measurable_intForce I D.N 2
  have hcm : Measurable (fun z : Fin 2 → Phase => Wk I.geom D.N 2 D.Cs z) :=
    measurable_Wk_fin I.geom D.N 2 D.Cs
  have hWk0 : ∀ z : Fin 2 → Phase, 0 ≤ Wk I.geom D.N 2 D.Cs z := fun z => Wk_fin_nonneg I.geom D.N 2 D.hCs z
  have hc' : ∀ (u : ℝ≥0) (p : Samp (UH D.N) D.N), (u : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p →
      Wk I.geom D.N 2 D.Cs (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 u p) ≤ cW D.N D.Cs I.geom D.Zr u p :=
    fun u p hu => Wk_fin_le_cW D.N h2 I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.hCs h2 u p hu
  have hψC : Continuous fun q : (Fin 2 → Phase) × (Fin 2 → Pos) => genK I.σ ψ q.1 q.2 :=
    continuous_genK hψ2 I.σ
  have hgz : Measurable fun z : Fin 2 → Phase => genK I.σ ψ z (intForce I D.N z) := by
    have hcomp := hψC.measurable.comp (measurable_id.prodMk hb0m)
    exact hcomp
  have hfz : Measurable fun z : Fin 2 → Phase =>
      genK I.σ ψ z (intForce I D.N z) - Wk I.geom D.N 2 D.Cs z * ψ z := by
    have hcomp := hgz.sub (hcm.mul hψm)
    exact hcomp
  obtain ⟨B, hB⟩ := D.hK.bdd
  haveI := initialMeasure_isProb D.fIn D.hf.2.2.2.2.1
  have hsym : ∀ π : Equiv.Perm (Fin D.N), (∀ i : Fin D.N, i.val = 0 → π i = i) →
      D.ν.map (fun u : UH D.N => ((fun i => u.1 (π i)), u.2)) = D.ν := fun π hπ =>
    nuH_exchangeable I D.N (initialMeasure D.fIn) D.ρ0 π hπ
  have hmarg := margin_eq_exch (ν := D.ν) (W := D.W) I h2 D.hK D.hW D.hZ hsym D.A0 D.A D.M D.Cs hM0 D.hCs
    (by omega : 2 < D.N) hB hψ3 u.toNNReal
  simp only [Nat.cast_ofNat] at hmarg
  unfold extI at hmarg
  unfold ExitData.mu
  simp only [live]
  convert hmarg using 2
  all_goals first | rfl | (funext p; split_ifs <;> first | rfl | simp_all) | skip

/-- Integrability of the `margY` part. -/
theorem hier_stopped_Y_int (D : ExitData I)
    (h2 : 2 ≤ D.N) (h3 : 3 ≤ D.N) {ψ : (Fin 2 → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (C' : ℝ) (hS : StoppedSys h2 I.σ D.ν D.W (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr)
      (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2)
      (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then
        forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) C' (D.M * Real.sqrt (Lg D.N) + 1))
    (hkill : KillRate (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (fun u p => cW D.N D.Cs I.geom D.Zr u p)
      (D.Cs * (D.N : ℝ) ^ 2 * Lg D.N) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr))
    (hb0b : ∀ (u : ℝ≥0) (p : Samp (UH D.N) D.N), (u : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p →
      ∀ i : Fin 2, ‖intForce I D.N (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 u p) i‖ ≤ C') (u : ℝ) :
    Integrable (fun p => margY I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) (fun z => intForce I D.N z) u p) D.P := by
  have hW : IsWienerMeasure D.W := D.hW
  have hPfin : IsFiniteMeasure (Pr (N := D.N) D.ν D.W) := inferInstanceAs (IsFiniteMeasure D.P)
  have hM0 : 0 ≤ D.M := zero_le_one.trans D.hM
  have hσ : 0 ≤ I.σ := I.σ_pos.le
  have hψ2 : ContDiff ℝ 2 ψ := hψ.contDiff.of_le (by norm_num)
  have hψm : Measurable ψ := hψ.contDiff.continuous.measurable
  have hψ3 : IsC3b ψ K := hψ
  have hζm : Measurable (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) := measurable_zeta hS
  have hZt : ∀ r : ℝ≥0, Measurable (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 r) :=
    fun r => (hS.adapted r).mono (filt_le r) le_rfl
  have hb0m : Measurable (fun z : Fin 2 → Phase => intForce I D.N z) := measurable_intForce I D.N 2
  have hcm : Measurable (fun z : Fin 2 → Phase => Wk I.geom D.N 2 D.Cs z) :=
    measurable_Wk_fin I.geom D.N 2 D.Cs
  have hWk0 : ∀ z : Fin 2 → Phase, 0 ≤ Wk I.geom D.N 2 D.Cs z := fun z => Wk_fin_nonneg I.geom D.N 2 D.hCs z
  have hc' : ∀ (u : ℝ≥0) (p : Samp (UH D.N) D.N), (u : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p →
      Wk I.geom D.N 2 D.Cs (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 u p) ≤ cW D.N D.Cs I.geom D.Zr u p :=
    fun u p hu => Wk_fin_le_cW D.N h2 I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.hCs h2 u p hu
  have hψC : Continuous fun q : (Fin 2 → Phase) × (Fin 2 → Pos) => genK I.σ ψ q.1 q.2 :=
    continuous_genK hψ2 I.σ
  have hgz : Measurable fun z : Fin 2 → Phase => genK I.σ ψ z (intForce I D.N z) := by
    have hcomp := hψC.measurable.comp (measurable_id.prodMk hb0m)
    exact hcomp
  have hfz : Measurable fun z : Fin 2 → Phase =>
      genK I.σ ψ z (intForce I D.N z) - Wk I.geom D.N 2 D.Cs z * ψ z := by
    have hcomp := hgz.sub (hcm.mul hψm)
    exact hcomp
  have hmeasY := measurable_margY hS hψ3 hkill (fun z => intForce I D.N z) hb0m
  have hmeasYu := hmeasY.comp (measurable_prodMk_left (x := u))
  exact integrable_bdd_path (ν := D.ν) (W := D.W) (f := fun p => margY I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) (fun z => intForce I D.N z) u p) hmeasYu
    (fun p => abs_margY_le hS hψ3 hkill (fun z => intForce I D.N z) u p hb0b)

/-- **Per-time identity** for the stopped marginal. -/
theorem hier_stopped_margin (D : ExitData I)
    (h2 : 2 ≤ D.N) (h3 : 3 ≤ D.N) {ψ : (Fin 2 → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (C' : ℝ) (hS : StoppedSys h2 I.σ D.ν D.W (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr)
      (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2)
      (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then
        forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) C' (D.M * Real.sqrt (Lg D.N) + 1))
    (hkill : KillRate (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (fun u p => cW D.N D.Cs I.geom D.Zr u p)
      (D.Cs * (D.N : ℝ) ^ 2 * Lg D.N) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr))
    (hb0b : ∀ (u : ℝ≥0) (p : Samp (UH D.N) D.N), (u : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p →
      ∀ i : Fin 2, ‖intForce I D.N (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 u p) i‖ ≤ C') (u : ℝ) :
    ∫ p, (margX I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun z => intForce I D.N z) (fun z => Wk I.geom D.N 2 D.Cs z) u p + margY I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) (fun z => intForce I D.N z) u p) ∂D.P
      = ((∫ z, (genK I.σ ψ z (intForce I D.N z) - Wk I.geom D.N 2 D.Cs z * ψ z)
            ∂(D.mu h2 u.toNNReal))
          + (((D.N : ℝ) - 2) / D.N) * ∫ zyu : Fin 3 → Phase, ∑ i : Fin 2,
              inner ℝ (I.K ((zyu (Fin.castLE (by omega) i)).1 - (zyu (Fin.last 2)).1))
                (gradient (fun v => ψ (Function.update (fun j : Fin 2 => zyu (Fin.castLE (by omega) j)) i
                  ((zyu (Fin.castLE (by omega) i)).1, v))) (zyu (Fin.castLE (by omega) i)).2)
              ∂(D.mu h3 u.toNNReal)) := by
  rw [integral_add (hier_stopped_X_int D h2 h3 hψ C' hS hkill hb0b u)
    (hier_stopped_Y_int D h2 h3 hψ C' hS hkill hb0b u),
    hier_stopped_X_eq D h2 h3 hψ C' hS hkill hb0b u, hier_stopped_Y_eq D h2 h3 hψ C' hS hkill hb0b u,
    hier_stopped_Y_marg D h2 h3 hψ C' hS hkill hb0b u]

/-- The time-zero term of the gated Dynkin identity equals the initial marginal. -/
theorem hier_stopped_T0 (D : ExitData I)
    (h2 : 2 ≤ D.N) (h3 : 3 ≤ D.N) {ψ : (Fin 2 → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (C' : ℝ) (hS : StoppedSys h2 I.σ D.ν D.W (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr)
      (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2)
      (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then
        forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) C' (D.M * Real.sqrt (Lg D.N) + 1))
    (hkill : KillRate (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (fun u p => cW D.N D.Cs I.geom D.Zr u p)
      (D.Cs * (D.N : ℝ) ^ 2 * Lg D.N) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr))
    (hb0b : ∀ (u : ℝ≥0) (p : Samp (UH D.N) D.N), (u : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p →
      ∀ i : Fin 2, ‖intForce I D.N (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 u p) i‖ ≤ C') :
    ∫ p, (if 0 < D.z1 p then (1 : ℝ) else 0) *
      (Real.exp (-((Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) 0 p)) * ψ ((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) 0 p)) ∂D.P = ∫ z, ψ z ∂(D.mu h2 0) := by
  have hW : IsWienerMeasure D.W := D.hW
  have hPfin : IsFiniteMeasure (Pr (N := D.N) D.ν D.W) := inferInstanceAs (IsFiniteMeasure D.P)
  have hM0 : 0 ≤ D.M := zero_le_one.trans D.hM
  have hσ : 0 ≤ I.σ := I.σ_pos.le
  have hψ2 : ContDiff ℝ 2 ψ := hψ.contDiff.of_le (by norm_num)
  have hψm : Measurable ψ := hψ.contDiff.continuous.measurable
  have hψ3 : IsC3b ψ K := hψ
  have hζm : Measurable (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) := measurable_zeta hS
  have hZt : ∀ r : ℝ≥0, Measurable (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 r) :=
    fun r => (hS.adapted r).mono (filt_le r) le_rfl
  have hb0m : Measurable (fun z : Fin 2 → Phase => intForce I D.N z) := measurable_intForce I D.N 2
  have hcm : Measurable (fun z : Fin 2 → Phase => Wk I.geom D.N 2 D.Cs z) :=
    measurable_Wk_fin I.geom D.N 2 D.Cs
  have hWk0 : ∀ z : Fin 2 → Phase, 0 ≤ Wk I.geom D.N 2 D.Cs z := fun z => Wk_fin_nonneg I.geom D.N 2 D.hCs z
  have hc' : ∀ (u : ℝ≥0) (p : Samp (UH D.N) D.N), (u : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p →
      Wk I.geom D.N 2 D.Cs (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 u p) ≤ cW D.N D.Cs I.geom D.Zr u p :=
    fun u p hu => Wk_fin_le_cW D.N h2 I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.hCs h2 u p hu
  have hψC : Continuous fun q : (Fin 2 → Phase) × (Fin 2 → Pos) => genK I.σ ψ q.1 q.2 :=
    continuous_genK hψ2 I.σ
  have hgz : Measurable fun z : Fin 2 → Phase => genK I.σ ψ z (intForce I D.N z) := by
    have hcomp := hψC.measurable.comp (measurable_id.prodMk hb0m)
    exact hcomp
  have hfz : Measurable fun z : Fin 2 → Phase =>
      genK I.σ ψ z (intForce I D.N z) - Wk I.geom D.N 2 D.Cs z * ψ z := by
    have hcomp := hgz.sub (hcm.mul hψm)
    exact hcomp
  unfold ExitData.mu muK
  rw [integral_survMeasure_meas 0 (hZt 0) hζm (measurable_A_path hkill 0) hψm]
  congr 1
  funext p
  rw [show D.z1 p = zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p from rfl]
  by_cases h : 0 < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p
  · simp [h]
  · simp [h]

/-- The gated bound: the killed observable integrated over time is dominated by the margin. -/
theorem hier_stopped_key (D : ExitData I)
    (h2 : 2 ≤ D.N) (h3 : 3 ≤ D.N) {ψ : (Fin 2 → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (C' : ℝ) (hS : StoppedSys h2 I.σ D.ν D.W (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr)
      (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2)
      (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then
        forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) C' (D.M * Real.sqrt (Lg D.N) + 1))
    (hkill : KillRate (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (fun u p => cW D.N D.Cs I.geom D.Zr u p)
      (D.Cs * (D.N : ℝ) ^ 2 * Lg D.N) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr))
    (hb0b : ∀ (u : ℝ≥0) (p : Samp (UH D.N) D.N), (u : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p →
      ∀ i : Fin 2, ‖intForce I D.N (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 u p) i‖ ≤ C')
    (hψ0 : ∀ z, 0 ≤ ψ z) :
    ∫ p, (if 0 < D.z1 p then (1 : ℝ) else 0) *
      (∫ u in (0 : ℝ)..(D.T : ℝ), (fun (u : ℝ) (p : Samp (UH D.N) D.N) => if live ((zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) p) u then Real.exp (-((Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) u.toNNReal p)) * (genK I.σ ψ ((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) u.toNNReal p) ((fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) u.toNNReal p) - (fun u p => cW D.N D.Cs I.geom D.Zr u p) u.toNNReal p * ψ ((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) u.toNNReal p)) else 0) u p) ∂D.P
      ≤ ∫ u in (0 : ℝ)..(D.T : ℝ), ∫ p, (fun (u : ℝ) (p : Samp (UH D.N) D.N) => margX I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun z => intForce I D.N z) (fun z => Wk I.geom D.N 2 D.Cs z) u p + margY I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) (fun z => intForce I D.N z) u p) u p ∂D.P := by
  have hW : IsWienerMeasure D.W := D.hW
  have hPfin : IsFiniteMeasure (Pr (N := D.N) D.ν D.W) := inferInstanceAs (IsFiniteMeasure D.P)
  have hM0 : 0 ≤ D.M := zero_le_one.trans D.hM
  have hσ : 0 ≤ I.σ := I.σ_pos.le
  have hψ2 : ContDiff ℝ 2 ψ := hψ.contDiff.of_le (by norm_num)
  have hψm : Measurable ψ := hψ.contDiff.continuous.measurable
  have hψ3 : IsC3b ψ K := hψ
  have hζm : Measurable (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) := measurable_zeta hS
  have hZt : ∀ r : ℝ≥0, Measurable (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 r) :=
    fun r => (hS.adapted r).mono (filt_le r) le_rfl
  have hb0m : Measurable (fun z : Fin 2 → Phase => intForce I D.N z) := measurable_intForce I D.N 2
  have hcm : Measurable (fun z : Fin 2 → Phase => Wk I.geom D.N 2 D.Cs z) :=
    measurable_Wk_fin I.geom D.N 2 D.Cs
  have hWk0 : ∀ z : Fin 2 → Phase, 0 ≤ Wk I.geom D.N 2 D.Cs z := fun z => Wk_fin_nonneg I.geom D.N 2 D.hCs z
  have hc' : ∀ (u : ℝ≥0) (p : Samp (UH D.N) D.N), (u : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p →
      Wk I.geom D.N 2 D.Cs (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 u p) ≤ cW D.N D.Cs I.geom D.Zr u p :=
    fun u p hu => Wk_fin_le_cW D.N h2 I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.hCs h2 u p hu
  have hψC : Continuous fun q : (Fin 2 → Phase) × (Fin 2 → Pos) => genK I.σ ψ q.1 q.2 :=
    continuous_genK hψ2 I.σ
  have hgz : Measurable fun z : Fin 2 → Phase => genK I.σ ψ z (intForce I D.N z) := by
    have hcomp := hψC.measurable.comp (measurable_id.prodMk hb0m)
    exact hcomp
  have hfz : Measurable fun z : Fin 2 → Phase =>
      genK I.σ ψ z (intForce I D.N z) - Wk I.geom D.N 2 D.Cs z * ψ z := by
    have hcomp := hgz.sub (hcm.mul hψm)
    exact hcomp
  -- bounds and measurability of the time integrand and of the margin
  have hFm := measurable_killed hS hψ3 hkill
  have hMm := (measurable_margX hS hψ3 hkill (fun z => intForce I D.N z) hb0m
    (fun z => Wk I.geom D.N 2 D.Cs z) hcm).add
    (measurable_margY hS hψ3 hkill (fun z => intForce I D.N z) hb0m)
  obtain ⟨BF, hFb⟩ : ∃ BF : ℝ, ∀ (u : ℝ) (p : Samp (UH D.N) D.N), |(fun (u : ℝ) (p : Samp (UH D.N) D.N) => if live ((zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) p) u then Real.exp (-((Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) u.toNNReal p)) * (genK I.σ ψ ((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) u.toNNReal p) ((fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) u.toNNReal p) - (fun u p => cW D.N D.Cs I.geom D.Zr u p) u.toNNReal p * ψ ((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) u.toNNReal p)) else 0) u p| ≤ BF :=
    ⟨_, fun u p => abs_killed_le hS hψ3 hkill u p⟩
  obtain ⟨BM, hMb⟩ : ∃ BM : ℝ, ∀ (u : ℝ) (p : Samp (UH D.N) D.N), |(fun (u : ℝ) (p : Samp (UH D.N) D.N) => margX I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun z => intForce I D.N z) (fun z => Wk I.geom D.N 2 D.Cs z) u p + margY I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) (fun z => intForce I D.N z) u p) u p| ≤ BM :=
    ⟨_, fun u p => (abs_add_le _ _).trans (add_le_add
      (abs_margX_le hS hψ3 hkill (fun z => intForce I D.N z) (fun z => Wk I.geom D.N 2 D.Cs z)
        hb0b hWk0 hc' u p)
      (abs_margY_le hS hψ3 hkill (fun z => intForce I D.N z) u p hb0b))⟩
  have hzero : ∀ (u : ℝ) (p : Samp (UH D.N) D.N), D.z1 p ≤ 0 → (fun (u : ℝ) (p : Samp (UH D.N) D.N) => if live ((zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) p) u then Real.exp (-((Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) u.toNNReal p)) * (genK I.σ ψ ((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) u.toNNReal p) ((fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) u.toNNReal p) - (fun u p => cW D.N D.Cs I.geom D.Zr u p) u.toNNReal p * ψ ((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) u.toNNReal p)) else 0) u p = 0 := fun u p h => by
    have hn : ¬ (u.toNNReal : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p :=
      not_lt.2 (h.trans zero_le)
    simp [live, hn]
  have hFM : ∀ u ∈ Icc (0 : ℝ) (D.T : ℝ), ∀ p, (fun (u : ℝ) (p : Samp (UH D.N) D.N) => if live ((zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) p) u then Real.exp (-((Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) u.toNNReal p)) * (genK I.σ ψ ((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) u.toNNReal p) ((fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) u.toNNReal p) - (fun u p => cW D.N D.Cs I.geom D.Zr u p) u.toNNReal p * ψ ((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) u.toNNReal p)) else 0) u p ≤ (fun (u : ℝ) (p : Samp (UH D.N) D.N) => margX I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun z => intForce I D.N z) (fun z => Wk I.geom D.N 2 D.Cs z) u p + margY I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) (fun z => intForce I D.N z) u p) u p := fun u _ p =>
    integrand_le_margin (σ := I.σ) (ψ := ψ) (ζ := (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr)) (Z := (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2)) (A := (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr)) (b := (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0)) (c := fun (u : ℝ≥0) (p : Samp (UH D.N) D.N) => cW D.N D.Cs I.geom D.Zr u p) (b0 := fun z => intForce I D.N z) (c' := fun z => Wk I.geom D.N 2 D.Cs z) hψ0 hc' u p
  exact gated_fubini_le D.P D.z1 (fun (u : ℝ) (p : Samp (UH D.N) D.N) => if live ((zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) p) u then Real.exp (-((Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) u.toNNReal p)) * (genK I.σ ψ ((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) u.toNNReal p) ((fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) u.toNNReal p) - (fun u p => cW D.N D.Cs I.geom D.Zr u p) u.toNNReal p * ψ ((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) u.toNNReal p)) else 0) (fun (u : ℝ) (p : Samp (UH D.N) D.N) => margX I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun z => intForce I D.N z) (fun z => Wk I.geom D.N 2 D.Cs z) u p + margY I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) (fun z => intForce I D.N z) u p) (NNReal.coe_nonneg D.T) hFm hMm BF BM hFb hMb hzero hFM

/-- **Gated Dynkin inequality** (time-integral form) for `hier_stopped_ineq`. -/
theorem hier_stopped_dynkin (D : ExitData I)
    (h2 : 2 ≤ D.N) (h3 : 3 ≤ D.N) {ψ : (Fin 2 → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (C' : ℝ) (hS : StoppedSys h2 I.σ D.ν D.W (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr)
      (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2)
      (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then
        forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) C' (D.M * Real.sqrt (Lg D.N) + 1))
    (hkill : KillRate (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (fun u p => cW D.N D.Cs I.geom D.Zr u p)
      (D.Cs * (D.N : ℝ) ^ 2 * Lg D.N) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr))
    (hb0b : ∀ (u : ℝ≥0) (p : Samp (UH D.N) D.N), (u : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p →
      ∀ i : Fin 2, ‖intForce I D.N (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 u p) i‖ ≤ C')
    (hψ0 : ∀ z, 0 ≤ ψ z) :
    ∫ p in {p | 0 < D.z1 p}, Real.exp (-Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.T p) *
        ψ (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 D.T p) ∂D.P
      ≤ ∫ z, ψ z ∂(D.mu h2 0) + ∫ u in (0 : ℝ)..(D.T : ℝ), ∫ p, (margX I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun z => intForce I D.N z) (fun z => Wk I.geom D.N 2 D.Cs z) u p + margY I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) (fun z => intForce I D.N z) u p) ∂D.P := by
  have hW : IsWienerMeasure D.W := D.hW
  have hPfin : IsFiniteMeasure (Pr (N := D.N) D.ν D.W) := inferInstanceAs (IsFiniteMeasure D.P)
  have hM0 : 0 ≤ D.M := zero_le_one.trans D.hM
  have hσ : 0 ≤ I.σ := I.σ_pos.le
  have hψ2 : ContDiff ℝ 2 ψ := hψ.contDiff.of_le (by norm_num)
  have hψm : Measurable ψ := hψ.contDiff.continuous.measurable
  have hψ3 : IsC3b ψ K := hψ
  have hζm : Measurable (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) := measurable_zeta hS
  have hZt : ∀ r : ℝ≥0, Measurable (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 r) :=
    fun r => (hS.adapted r).mono (filt_le r) le_rfl
  have hb0m : Measurable (fun z : Fin 2 → Phase => intForce I D.N z) := measurable_intForce I D.N 2
  have hcm : Measurable (fun z : Fin 2 → Phase => Wk I.geom D.N 2 D.Cs z) :=
    measurable_Wk_fin I.geom D.N 2 D.Cs
  have hWk0 : ∀ z : Fin 2 → Phase, 0 ≤ Wk I.geom D.N 2 D.Cs z := fun z => Wk_fin_nonneg I.geom D.N 2 D.hCs z
  have hc' : ∀ (u : ℝ≥0) (p : Samp (UH D.N) D.N), (u : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p →
      Wk I.geom D.N 2 D.Cs (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 u p) ≤ cW D.N D.Cs I.geom D.Zr u p :=
    fun u p hu => Wk_fin_le_cW D.N h2 I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.hCs h2 u p hu
  have hψC : Continuous fun q : (Fin 2 → Phase) × (Fin 2 → Pos) => genK I.σ ψ q.1 q.2 :=
    continuous_genK hψ2 I.σ
  have hgz : Measurable fun z : Fin 2 → Phase => genK I.σ ψ z (intForce I D.N z) := by
    have hcomp := hψC.measurable.comp (measurable_id.prodMk hb0m)
    exact hcomp
  have hfz : Measurable fun z : Fin 2 → Phase =>
      genK I.σ ψ z (intForce I D.N z) - Wk I.geom D.N 2 D.Cs z * ψ z := by
    have hcomp := hgz.sub (hcm.mul hψm)
    exact hcomp
  -- the gate and the Dynkin identity on it
  have hSm : MeasurableSet[filt (0 : ℝ≥0)] {p : Samp (UH D.N) D.N | 0 < D.z1 p} :=
    measurableSet_zeta1_pos D.N I.ε D.A0 D.A D.M I.geom D.Zr D.hZ.cont D.hZ.adapted
  have hGm : Measurable[filt (0 : ℝ≥0)]
      (fun p : Samp (UH D.N) D.N => if 0 < D.z1 p then (1 : ℝ) else 0) :=
    Measurable.ite hSm measurable_const measurable_const
  have hGB : ∀ p : Samp (UH D.N) D.N, |(if 0 < D.z1 p then (1 : ℝ) else 0)| ≤ 1 := fun p => by
    split_ifs <;> simp
  have hst : (0 : ℝ≥0) ≤ D.T := by positivity
  have hD := dynkin_killed hW hS hσ hkill hψ3 hst hGm hGB
  -- the gated set integral as an integral against the gate
  have hLHS : ∫ p in {p : Samp (UH D.N) D.N | 0 < D.z1 p}, Real.exp (-((Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) D.T p)) *
      ψ ((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) D.T p) ∂D.P = ∫ p, (if 0 < D.z1 p then (1 : ℝ) else 0) *
      (Real.exp (-((Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) D.T p)) * ψ ((Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) D.T p)) ∂D.P := by
    rw [← integral_indicator (filt_le (0 : ℝ≥0) _ hSm)]
    congr 1
    funext p
    by_cases h : 0 < D.z1 p <;> simp [Set.indicator, h]
  have key := hier_stopped_key D h2 h3 hψ C' hS hkill hb0b hψ0
  have hT0 := hier_stopped_T0 D h2 h3 hψ C' hS hkill hb0b
  rw [hLHS]
  rw [NNReal.coe_zero] at hD
  simp only [ExitData.P] at hD key hT0 ⊢
  linarith [hD, key, hT0]

/-- **Stopped inequality (`hier_stopped_ineq`).** The gated mass `{0 < ζ_1}` of the stopped
two-particle observable is bounded by the initial marginal plus the time integral of the marginal
generator (with the exchange term for the third particle). -/
theorem hier_stopped_ineq (D : ExitData I) (h2 : 2 ≤ D.N) (h3 : 3 ≤ D.N) {ψ : (Fin 2 → Phase) → ℝ} {K : ℝ}
    (hψ : IsC3b ψ K) (hψ0 : ∀ z, 0 ≤ ψ z) :
    ∫ p in {p | 0 < D.z1 p}, Real.exp (-Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.T p) *
        ψ (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 D.T p) ∂D.P
      ≤ ∫ z, ψ z ∂(D.mu h2 0) + ∫ u in (0 : ℝ)..(D.T : ℝ), ((∫ z, (genK I.σ ψ z (intForce I D.N z) - Wk I.geom D.N 2 D.Cs z * ψ z)
            ∂(D.mu h2 u.toNNReal))
          + (((D.N : ℝ) - 2) / D.N) * ∫ zyu : Fin 3 → Phase, ∑ i : Fin 2,
              inner ℝ (I.K ((zyu (Fin.castLE (by omega) i)).1 - (zyu (Fin.last 2)).1))
                (gradient (fun v => ψ (Function.update (fun j : Fin 2 => zyu (Fin.castLE (by omega) j)) i
                  ((zyu (Fin.castLE (by omega) i)).1, v))) (zyu (Fin.castLE (by omega) i)).2)
              ∂(D.mu h3 u.toNNReal)) := by
  obtain ⟨B, hB⟩ := D.hK.bdd
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hM0 : 0 ≤ D.M := zero_le_one.trans D.hM
  have hrS := rStarE_pos D.N h2 I.ε
  obtain ⟨C0, hS0⟩ := stoppedSys_Zk (ν := D.ν) D.N I h2 I.ε D.A0 D.A D.M D.hK D.hW D.hZ h2 hM0
  have hS := stoppedSys_mono_C hS0 (le_max_left C0 B)
  have hkill := killRate_cW D.N I.ε D.A0 D.A D.M D.Cs I.geom D.hCs (by omega : 1 ≤ D.N) D.Zr
    D.hZ.cont D.hZ.adapted (isStopTime_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr D.hZ.cont D.hZ.adapted)
  have hb0b : ∀ (u : ℝ≥0) (p : Samp (UH D.N) D.N), (u : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p →
      ∀ i : Fin 2, ‖intForce I D.N (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 u p) i‖ ≤ max C0 B := by
    intro u p hu i
    rw [Zk_of_lt D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 u p hu]
    have hg := good_of_lt_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p u hu
    have hz : ∀ a b : Fin 2, a ≠ b →
        rStarE D.N I.ε / 2 ≤ rd I.geom (D.Zr u p (Fin.castLE h2 a)).1 (D.Zr u p (Fin.castLE h2 b)).1 := by
      intro a b hab
      have h1 := hg.1 (Fin.castLE h2 a) (Fin.castLE h2 b) (fun h => hab (Fin.castLE_injective _ h))
      linarith
    exact (intForce_norm_le D.hK D.N h2 hB hB0 hz i).trans (le_max_right _ _)
  have h1 := hier_stopped_dynkin D h2 h3 hψ (max C0 B) hS hkill hb0b hψ0
  have hint : ∫ u in (0 : ℝ)..(D.T : ℝ), ∫ p, (margX I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun z => intForce I D.N z) (fun z => Wk I.geom D.N 2 D.Cs z) u p + margY I.σ ψ (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2) (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr) (fun (t : ℝ≥0) p i => if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then forceKt D.Kt D.N (D.Zr t p) (Fin.castLE h2 i) else 0) (fun z => intForce I D.N z) u p) ∂D.P
      = ∫ u in (0 : ℝ)..(D.T : ℝ), ((∫ z, (genK I.σ ψ z (intForce I D.N z) - Wk I.geom D.N 2 D.Cs z * ψ z)
            ∂(D.mu h2 u.toNNReal))
          + (((D.N : ℝ) - 2) / D.N) * ∫ zyu : Fin 3 → Phase, ∑ i : Fin 2,
              inner ℝ (I.K ((zyu (Fin.castLE (by omega) i)).1 - (zyu (Fin.last 2)).1))
                (gradient (fun v => ψ (Function.update (fun j : Fin 2 => zyu (Fin.castLE (by omega) j)) i
                  ((zyu (Fin.castLE (by omega) i)).1, v))) (zyu (Fin.castLE (by omega) i)).2)
              ∂(D.mu h3 u.toNNReal)) :=
    intervalIntegral.integral_congr (fun u _ => hier_stopped_margin D h2 h3 hψ (max C0 B) hS hkill hb0b u)
  rw [hint] at h1
  exact h1

end VPFPChaos.Stops
