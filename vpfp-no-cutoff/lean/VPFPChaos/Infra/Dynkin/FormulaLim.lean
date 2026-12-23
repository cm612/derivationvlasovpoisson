module

public import VPFPChaos.Infra.Dynkin.FormulaBase

/-!
# Measurability and limits for the killed Dynkin formula (D9)

Joint measurability in (time, path) of the time-indexed quantities of D9, and the measurability
of time integrals as functions of the path. Used by `Formula.lean`.
-/

@[expose] public section

namespace VPFPChaos.Dynkin

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U]

/-- Carath\'eodory: a map continuous in the real time and measurable in the path is jointly
measurable. -/
theorem joint_of_cont {N : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X] {F : ℝ → Samp U N → X}
    (hc : ∀ p, Continuous fun u => F u p) (hm : ∀ u, Measurable (F u)) :
    Measurable fun q : ℝ × Samp U N => F q.1 q.2 :=
  measurable_uncurry_of_continuous_of_measurable hc hm

/-- The stopping time is measurable on the whole path space. -/
theorem measurable_zeta {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M) :
    Measurable ζ := by
  refine measurable_of_Iic fun x => ?_
  induction x using ENNReal.recTopCoe with
  | top => simp
  | coe r => exact filt_le r _ (hS.stop r)

/-- The joint path-time map `(u, p) ↦ Z_{u⁺} p`. -/
theorem measurable_jointZ {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M) :
    Measurable fun q : ℝ × Samp U N => Z q.1.toNNReal q.2 :=
  joint_of_cont (fun p => (hS.cont p).comp continuous_real_toNNReal)
    (fun _u => ((hS.adapted _).mono (filt_le _) le_rfl))

/-- The joint map `(u, p) ↦ b_{u⁺} p`. -/
theorem measurable_jointB {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M) :
    Measurable fun q : ℝ × Samp U N => b q.1.toNNReal q.2 :=
  hS.b_meas.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

/-- The joint map `(u, p) ↦ c_{u⁺} p`. -/
theorem measurable_jointC {N : ℕ} {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} {ζ : Samp U N → ℝ≥0∞}
    {A : ℝ≥0 → Samp U N → ℝ} (hc : KillRate ζ c Cc A) :
    Measurable fun q : ℝ × Samp U N => c q.1.toNNReal q.2 :=
  hc.meas.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

/-- The joint map `(u, p) ↦ A_{u⁺} p`. -/
theorem measurable_jointA {N : ℕ} {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} {ζ : Samp U N → ℝ≥0∞}
    {A : ℝ≥0 → Samp U N → ℝ} (hc : KillRate ζ c Cc A) :
    Measurable fun q : ℝ × Samp U N => A q.1.toNNReal q.2 :=
  joint_of_cont (fun p => (killRate_A_cont hc p).comp continuous_real_toNNReal)
    (fun u => measurable_A_path hc u.toNNReal)

/-- The joint liveness set `{(u, p) | u⁺ < ζ p}`. -/
theorem measurableSet_jointLive {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M) :
    MeasurableSet {q : ℝ × Samp U N | live (ζ q.2) q.1} :=
  measurableSet_lt ((measurable_real_toNNReal.comp measurable_fst).coe_nnreal_ennreal)
    ((measurable_zeta hS).comp measurable_snd)

/-- Integrals over `[s, t]` of a jointly measurable integrand are measurable in the path. -/
theorem measurable_intervalIntegral_path {N : ℕ} {F : ℝ × Samp U N → ℝ}
    (hF : Measurable F) {s t : ℝ} (hst : s ≤ t) :
    Measurable fun p : Samp U N => ∫ u in s..t, F (u, p) := by
  have hF' : StronglyMeasurable fun q : Samp U N × ℝ => F (q.2, q.1) :=
    (hF.comp measurable_swap).stronglyMeasurable
  have hI := hF'.integral_prod_right' (ν := volume.restrict (Set.Ioc s t))
  have e : (fun p : Samp U N => ∫ u in s..t, F (u, p))
      = fun p => ∫ u, F (u, p) ∂(volume.restrict (Set.Ioc s t)) := by
    funext p
    rw [intervalIntegral.integral_of_le hst]
  rw [e]
  exact hI.measurable

section Gen

variable {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
  {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
  {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ} {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ}
  {A : ℝ≥0 → Samp U N → ℝ} {ψ : (Fin k → Phase) → ℝ}

open Classical in
/-- The generator part of the killed integrand at real time `u`, zero off the live set. -/
noncomputable def killGen (σ : ℝ) (ψ : (Fin k → Phase) → ℝ) (ζ : Samp U N → ℝ≥0∞)
    (Z : ℝ≥0 → Samp U N → Fin k → Phase) (b : ℝ≥0 → Samp U N → Fin k → Pos)
    (A : ℝ≥0 → Samp U N → ℝ) (u : ℝ) (p : Samp U N) : ℝ :=
  if live (ζ p) u then Real.exp (-A u.toNNReal p) * genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
    else 0

/-- The generator part is bounded uniformly in time and path. -/
theorem killGen_abs_le (hS : StoppedSys hk σ ν W ζ Z b C M) (hc : KillRate ζ c Cc A)
    (hψ : IsC3b ψ K) (u : ℝ) (p : Samp U N) :
    |killGen σ ψ ζ Z b A u p| ≤ k * K * (M + C + 3 * |σ|) := by
  unfold killGen
  have hB : 0 ≤ (k : ℝ) * K * (M + C + 3 * |σ|) := by
    have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
    have h1 := hS.M_nonneg
    have h2 := hS.C_nonneg
    positivity
  split_ifs with hl
  · have hb := expA_bounds hc u.toNNReal p
    have hg := abs_genK_le hψ σ (Z u.toNNReal p) (b u.toNNReal p)
      (fun i => hS.v_bdd p _ i hl) (fun i => hS.b_bdd p _ i hl)
    rw [abs_mul, abs_of_nonneg hb.1]
    calc Real.exp (-A u.toNNReal p) * |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)|
        ≤ 1 * |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)| :=
          mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hg
  · rw [abs_zero]
    exact hB

/-- The generator evaluated along the path, jointly measurable in (time, path). -/
theorem measurable_jointGen (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) :
    Measurable fun q : ℝ × Samp U N => genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2) := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.contDiff.of_le (by norm_num)
  have hc : Continuous fun x : (Fin k → Phase) × (Fin k → Pos) => genK σ ψ x.1 x.2 :=
    continuous_genK hψ2 σ
  have hpair : Measurable fun q : ℝ × Samp U N => (Z q.1.toNNReal q.2, b q.1.toNNReal q.2) :=
    (measurable_jointZ hS).prodMk (measurable_jointB hS)
  have hcomp := hc.measurable.comp hpair
  exact hcomp

/-- Joint measurability of the generator part in (time, path). -/
theorem measurable_jointKillGen (hS : StoppedSys hk σ ν W ζ Z b C M) (hc : KillRate ζ c Cc A)
    (hψ : IsC3b ψ K) :
    Measurable fun q : ℝ × Samp U N => killGen σ ψ ζ Z b A q.1 q.2 := by
  have hexp : Measurable fun q : ℝ × Samp U N => Real.exp (-A q.1.toNNReal q.2) :=
    Real.continuous_exp.measurable.comp (measurable_jointA hc).neg
  have hmul := hexp.mul (measurable_jointGen hS hψ)
  have hset := measurableSet_jointLive hS
  classical
  exact Measurable.ite (p := fun q : ℝ × Samp U N => live (ζ q.2) q.1) hset hmul measurable_const

/-- The generator part is continuous in time away from the stopping time. -/
theorem killGen_continuousAt (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K)
    (hc : KillRate ζ c Cc A) (p : Samp U N) (v : ℝ) (hv : v ≠ (ζ p).toReal) :
    ContinuousAt (fun w => killGen σ ψ ζ Z b A w p) v := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.contDiff.of_le (by norm_num)
  have hfc : Continuous fun w : ℝ => ((w.toNNReal : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.continuous_coe.comp continuous_real_toNNReal
  have hZc : Continuous fun w : ℝ => Z w.toNNReal p := (hS.cont p).comp continuous_real_toNNReal
  have hAc : Continuous fun w : ℝ => Real.exp (-A w.toNNReal p) :=
    Real.continuous_exp.comp ((killRate_A_cont hc p).comp continuous_real_toNNReal).neg
  by_cases hg : ((v.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ p
  · have hbc : ContinuousAt (fun w : ℝ => b w.toNNReal p) v :=
      (hS.b_cont p _ hg).comp continuous_real_toNNReal.continuousAt
    have hgen : ContinuousAt (fun w : ℝ => genK σ ψ (Z w.toNNReal p) (b w.toNNReal p)) v :=
      (continuous_genK hψ2 σ).continuousAt.comp (f := fun w : ℝ => (Z w.toNNReal p, b w.toNNReal p))
        (hZc.continuousAt.prodMk hbc)
    have hev : (fun w => killGen σ ψ ζ Z b A w p) =ᶠ[𝓝 v]
        (fun w => Real.exp (-A w.toNNReal p) * genK σ ψ (Z w.toNNReal p) (b w.toNNReal p)) := by
      filter_upwards [(isOpen_Iio.preimage hfc).mem_nhds hg] with w hw
      have hw' : ((w.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ p := hw
      simp only [killGen, live, hw', ↓reduceIte]
    exact (hAc.continuousAt.mul hgen).congr hev.symm
  · by_cases hlt : ζ p < ((v.toNNReal : ℝ≥0) : ℝ≥0∞)
    · have hev : (fun w => killGen σ ψ ζ Z b A w p) =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_Ioi.preimage hfc).mem_nhds hlt] with w hw
        have hw' : ¬ (((w.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ p) := not_lt.2 (le_of_lt hw)
        simp only [killGen, live, hw', ↓reduceIte]
      exact continuousAt_const.congr hev.symm
    · have heq : ((v.toNNReal : ℝ≥0) : ℝ≥0∞) = ζ p :=
        le_antisymm (not_lt.1 hlt) (not_lt.1 hg)
      by_cases hnn : 0 ≤ v
      · exfalso
        apply hv
        rw [← heq, ENNReal.coe_toReal, Real.coe_toNNReal _ hnn]
      · replace hnn := not_le.1 hnn
        have hz : ζ p = 0 := by
          have h0 : ((v.toNNReal : ℝ≥0) : ℝ≥0∞) = 0 := by
            rw [Real.toNNReal_of_nonpos hnn.le]
            rfl
          exact heq.symm.trans h0
        have hev : (fun w => killGen σ ψ ζ Z b A w p) =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hnn] with w hw
          have hw0 : w.toNNReal = 0 := Real.toNNReal_of_nonpos hw.le
          simp only [killGen, live, hw0, hz, ENNReal.coe_zero, lt_self_iff_false, ↓reduceIte]
        exact continuousAt_const.congr hev.symm

/-- Pathwise Riemann limit of the generator part of the killed integrand. -/
theorem tendsto_killGen_riemann (hS : StoppedSys hk σ ν W ζ Z b C M) (hc : KillRate ζ c Cc A)
    (hψ : IsC3b ψ K) {s t : ℝ≥0} (hst : s ≤ t) (p : Samp U N) :
    Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n,
        ((t - s : ℝ≥0) / n : ℝ) * killGen σ ψ ζ Z b A ((mesh s t n m : ℝ≥0) : ℝ) p) atTop
      (𝓝 (∫ u in (s : ℝ)..(t : ℝ), killGen σ ψ ζ Z b A u p)) := by
  have hmeas : Measurable fun u : ℝ => killGen σ ψ ζ Z b A u p :=
    (measurable_jointKillGen hS hc hψ).comp (measurable_id.prodMk measurable_const)
  exact tendsto_riemann_mesh s t hst (fun u => killGen σ ψ ζ Z b A u p) hmeas
    (B := k * K * (M + C + 3 * |σ|)) (fun u => killGen_abs_le hS hc hψ u p) (ζ p).toReal
    (fun u hu => killGen_continuousAt hS hψ hc p u hu)

end Gen

section Gam

variable {N : ℕ} {ζ : Samp U N → ℝ≥0∞} {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ}
  {A : ℝ≥0 → Samp U N → ℝ}

open Classical in
/-- The killing rate restricted to the live set, as a function of real time. -/
noncomputable def gamF (ζ : Samp U N → ℝ≥0∞) (c : ℝ≥0 → Samp U N → ℝ) (u : ℝ) (p : Samp U N) : ℝ :=
  if live (ζ p) u then c u.toNNReal p else 0

theorem gamF_nonneg (hc : KillRate ζ c Cc A) (u : ℝ) (p : Samp U N) : 0 ≤ gamF ζ c u p := by
  unfold gamF
  split_ifs
  exacts [hc.nonneg _ _, le_rfl]

theorem gamF_abs_le (hc : KillRate ζ c Cc A) (u : ℝ) (p : Samp U N) : |gamF ζ c u p| ≤ Cc := by
  unfold gamF
  split_ifs
  · rw [abs_of_nonneg (hc.nonneg _ _)]
    exact hc.bdd _ _
  · rw [abs_zero]
    exact (hc.nonneg 0 p).trans (hc.bdd 0 p)

theorem measurable_gamF (hc : KillRate ζ c Cc A) (p : Samp U N) :
    Measurable (fun u : ℝ => gamF ζ c u p) := by
  classical
  unfold gamF
  have hcm : Measurable fun u : ℝ => c u.toNNReal p :=
    hc.meas.comp (measurable_real_toNNReal.prodMk measurable_const)
  exact Measurable.ite (measurableSet_live (ζ p)) hcm measurable_const

theorem intervalIntegrable_gamF (hc : KillRate ζ c Cc A) (p : Samp U N) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => gamF ζ c u p) volume a b :=
  IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := Cc))
    (measurable_gamF hc p).aestronglyMeasurable
    (ae_of_all _ fun u => by
      show ‖gamF ζ c u p‖ ≤ Cc
      rw [Real.norm_eq_abs]
      exact gamF_abs_le hc u p)

theorem A_sub_eq (hc : KillRate ζ c Cc A) (p : Samp U N) {x y : ℝ≥0} (hxy : x ≤ y) :
    A y p - A x p = ∫ u in (x : ℝ)..(y : ℝ), gamF ζ c u p := by
  have _ := hxy
  rw [hc.A_def p y, hc.A_def p x]
  exact intervalIntegral.integral_interval_sub_left (intervalIntegrable_gamF hc p _ _)
    (intervalIntegrable_gamF hc p _ _)

theorem exp_A_step (hc : KillRate ζ c Cc A) (p : Samp U N) {x y : ℝ≥0} (hxy : x ≤ y) :
    Real.exp (-A y p) = Real.exp (-A x p) * Real.exp (-∫ u in (x : ℝ)..(y : ℝ), gamF ζ c u p) := by
  rw [← Real.exp_add]
  congr 1
  have := A_sub_eq hc p hxy
  linarith

theorem gamF_integral_nonneg (hc : KillRate ζ c Cc A) (p : Samp U N) {x y : ℝ≥0} (hxy : x ≤ y) :
    0 ≤ ∫ u in (x : ℝ)..(y : ℝ), gamF ζ c u p :=
  intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hxy) fun u _ => gamF_nonneg hc u p

theorem gamF_integral_le (hc : KillRate ζ c Cc A) (p : Samp U N) {x y : ℝ≥0} (hxy : x ≤ y) :
    ∫ u in (x : ℝ)..(y : ℝ), gamF ζ c u p ≤ Cc * ((y : ℝ) - x) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (x : ℝ)) (b := (y : ℝ))
    (C := Cc) (f := fun u => gamF ζ c u p) (fun u _ => by
      show ‖gamF ζ c u p‖ ≤ Cc
      rw [Real.norm_eq_abs]
      exact gamF_abs_le hc u p)
  have hd : (0 : ℝ) ≤ (y : ℝ) - x := by
    have := NNReal.coe_le_coe.2 hxy
    linarith
  rw [abs_of_nonneg hd] at h
  exact (le_abs_self _).trans h

/-- Exponential of the killing: a one-cell increment is at most the cell integral of the rate. -/
theorem cell_exp_diff (hc : KillRate ζ c Cc A) (p : Samp U N) {x y : ℝ≥0} (hxy : x ≤ y) :
    |Real.exp (-A y p) - Real.exp (-A x p)| ≤ Cc * ((y : ℝ) - x) := by
  rw [exp_A_step hc p hxy]
  set δ := ∫ u in (x : ℝ)..(y : ℝ), gamF ζ c u p with hδ
  have h1 : 0 ≤ δ := gamF_integral_nonneg hc p hxy
  have h2 : δ ≤ Cc * ((y : ℝ) - x) := gamF_integral_le hc p hxy
  have hb := expA_bounds hc x p
  have h3 : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : 1 - δ ≤ Real.exp (-δ) := by
    have := Real.add_one_le_exp (-δ)
    linarith
  have e : Real.exp (-A x p) * Real.exp (-δ) - Real.exp (-A x p)
      = -(Real.exp (-A x p) * (1 - Real.exp (-δ))) := by ring
  rw [e, abs_neg, abs_of_nonneg (mul_nonneg hb.1 (by linarith))]
  calc Real.exp (-A x p) * (1 - Real.exp (-δ)) ≤ 1 * δ :=
        mul_le_mul hb.2 (by linarith) (by linarith) zero_le_one
    _ = δ := one_mul δ
    _ ≤ Cc * ((y : ℝ) - x) := h2

/-- Cell comparison: an integral of the rate against a nearly constant weight. -/
theorem abs_gamF_mul_le (hc : KillRate ζ c Cc A) (p : Samp U N) {a b : ℝ} (hab : a ≤ b)
    (γ ε : ℝ) (Φ : ℝ → ℝ) (hΦ : ∀ u ∈ Set.Icc a b, |γ - Φ u| ≤ ε) :
    |∫ u in a..b, gamF ζ c u p * (γ - Φ u)| ≤ Cc * ε * (b - a) := by
  have hC : 0 ≤ Cc := (hc.nonneg 0 p).trans (hc.bdd 0 p)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := Cc * ε)
    (f := fun u => gamF ζ c u p * (γ - Φ u)) (fun u hu => by
      rw [Set.uIoc_of_le hab] at hu
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (gamF_abs_le hc u p) (hΦ u ⟨hu.1.le, hu.2⟩) (abs_nonneg _) hC)
  have hd : 0 ≤ b - a := by linarith
  rw [abs_of_nonneg hd] at h
  exact h

end Gam

/-- The killed test function `exp(-A) ψ(Z)` at real time `u` (for the limit of the `c`-term). -/
noncomputable def phiR {k N : ℕ} (A : ℝ≥0 → Samp U N → ℝ) (Z : ℝ≥0 → Samp U N → Fin k → Phase)
    (ψ : (Fin k → Phase) → ℝ) (u : ℝ) (p : Samp U N) : ℝ :=
  Real.exp (-A u.toNNReal p) * ψ (Z u.toNNReal p)

section Cell

variable {k N : ℕ} {ζ : Samp U N → ℝ≥0∞} {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ}
  {A : ℝ≥0 → Samp U N → ℝ} {ψ : (Fin k → Phase) → ℝ} {K : ℝ}
  {Z : ℝ≥0 → Samp U N → Fin k → Phase} {hk : k ≤ N} {σ : ℝ} {ν : Measure U}
  {W : Measure C(ℝ≥0, Pos)} {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}

/-- Second order Taylor bound for the one-cell change of the killing factor. -/
theorem taylor_term {e δ v K : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hv : |v| ≤ K) :
    |(e * Real.exp (-δ) - e) * v + δ * (e * v)| ≤ K * δ ^ 2 := by
  have hT := Real.abs_exp_sub_one_sub_id_le (x := -δ) (by rw [abs_neg, abs_of_nonneg hδ0]; exact hδ1)
  rw [neg_sq] at hT
  have hK : 0 ≤ K := (abs_nonneg v).trans hv
  have e1 : (e * Real.exp (-δ) - e) * v + δ * (e * v) = e * v * (Real.exp (-δ) - 1 - (-δ)) := by
    ring
  rw [e1, abs_mul, abs_mul, abs_of_nonneg he0]
  have h1 : e * |v| ≤ 1 * K := mul_le_mul he1 hv (abs_nonneg _) zero_le_one
  calc e * |v| * |Real.exp (-δ) - 1 - (-δ)| ≤ 1 * K * δ ^ 2 :=
        mul_le_mul h1 hT (abs_nonneg _) (mul_nonneg zero_le_one hK)
    _ = K * δ ^ 2 := by ring

/-- Consecutive mesh points are at distance `(t - s) / n`. -/
theorem mesh_diff_real {s t : ℝ≥0} (hst : s ≤ t) (n m : ℕ) :
    ((mesh s t n (m + 1) : ℝ≥0) : ℝ) - ((mesh s t n m : ℝ≥0) : ℝ) = ((t : ℝ) - s) / n := by
  rw [coe_mesh s t hst, coe_mesh s t hst]
  push_cast
  ring

/-- One cell of the third telescoping term: the exact increment minus its linearisation is
bounded by `K (Cc h)^2` per cell. -/
theorem cell_decomp (hc : KillRate ζ c Cc A) (hψ : IsC3b ψ K) {s t : ℝ≥0} (hst : s ≤ t)
    {n : ℕ} (p : Samp U N) (hCh : Cc * (((t : ℝ) - s) / n) ≤ 1) :
    |(∑ m ∈ Finset.range n, (Real.exp (-A (mesh s t n (m + 1)) p) - Real.exp (-A (mesh s t n m) p))
          * ψ (Z (mesh s t n (m + 1)) p))
      + ∑ m ∈ Finset.range n, (∫ u in ((mesh s t n m : ℝ≥0) : ℝ)..((mesh s t n (m + 1) : ℝ≥0) : ℝ),
          gamF ζ c u p) * (Real.exp (-A (mesh s t n m) p) * ψ (Z (mesh s t n (m + 1)) p))|
      ≤ n * (K * (Cc * (((t : ℝ) - s) / n)) ^ 2) := by
  have hC : 0 ≤ Cc := (hc.nonneg 0 p).trans (hc.bdd 0 p)
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  rw [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ m ∈ Finset.range n,
      |(Real.exp (-A (mesh s t n (m + 1)) p) - Real.exp (-A (mesh s t n m) p))
          * ψ (Z (mesh s t n (m + 1)) p)
        + (∫ u in ((mesh s t n m : ℝ≥0) : ℝ)..((mesh s t n (m + 1) : ℝ≥0) : ℝ), gamF ζ c u p)
          * (Real.exp (-A (mesh s t n m) p) * ψ (Z (mesh s t n (m + 1)) p))|
        ≤ K * (Cc * (((t : ℝ) - s) / n)) ^ 2 := by
    intro m _
    have hxy : mesh s t n m ≤ mesh s t n (m + 1) := mesh_mono hst (Nat.le_succ m)
    have hx := mesh_diff_real hst n m
    set x := mesh s t n m with hxdef
    set y := mesh s t n (m + 1) with hydef
    have hstep := exp_A_step hc p hxy
    set δ := ∫ u in (x : ℝ)..(y : ℝ), gamF ζ c u p with hδ
    have hδ0 : 0 ≤ δ := gamF_integral_nonneg hc p hxy
    have hδc : δ ≤ Cc * (((t : ℝ) - s) / n) := by
      have := gamF_integral_le hc p hxy
      rw [hx] at this
      exact this
    have hb := expA_bounds hc x p
    have e1 : (Real.exp (-A y p) - Real.exp (-A x p)) * ψ (Z y p)
        + δ * (Real.exp (-A x p) * ψ (Z y p))
        = (Real.exp (-A x p) * Real.exp (-δ) - Real.exp (-A x p)) * ψ (Z y p)
          + δ * (Real.exp (-A x p) * ψ (Z y p)) := by
      rw [hstep]
    rw [e1]
    have hδ1 : δ ≤ 1 := hδc.trans hCh
    refine (taylor_term hb.1 hb.2 hδ0 hδ1 (hψ.bound0 _)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 hδc 2) hK
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Continuity of the killed test function in real time. -/
theorem phiR_continuous (hS : StoppedSys hk σ ν W ζ Z b C M) (hc : KillRate ζ c Cc A)
    (hψ : IsC3b ψ K) (p : Samp U N) : Continuous fun u : ℝ => phiR A Z ψ u p :=
  (Real.continuous_exp.comp (((killRate_A_cont hc p).comp continuous_real_toNNReal).neg)).mul
    (hψ.contDiff.continuous.comp ((hS.cont p).comp continuous_real_toNNReal))

/-- On a cell the weight `e_m ψ_{m+1}` is uniformly close to `φ`. -/
theorem cell_near (hc : KillRate ζ c Cc A) (hψ : IsC3b ψ K) {s t : ℝ≥0} (hst : s ≤ t) {n : ℕ}
    (p : Samp U N) {m : ℕ} (hm : m < n) (ε' δ : ℝ)
    (hΦ : ∀ x y : ℝ, x ∈ Set.Icc (s : ℝ) t → y ∈ Set.Icc (s : ℝ) t → |x - y| < δ →
      |phiR A Z ψ x p - phiR A Z ψ y p| < ε')
    (hh : ((t : ℝ) - s) / n < δ) (u : ℝ)
    (hu : u ∈ Set.Icc ((mesh s t n m : ℝ≥0) : ℝ) ((mesh s t n (m + 1) : ℝ≥0) : ℝ)) :
    |Real.exp (-A (mesh s t n m) p) * ψ (Z (mesh s t n (m + 1)) p) - phiR A Z ψ u p|
      ≤ Cc * K * (((t : ℝ) - s) / n) + ε' := by
  have hC : 0 ≤ Cc := (hc.nonneg 0 p).trans (hc.bdd 0 p)
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hxy : mesh s t n m ≤ mesh s t n (m + 1) := mesh_mono hst (Nat.le_succ m)
  have hd := mesh_diff_real hst n m
  have hbx := mesh_bounds hst (Nat.pos_of_ne_zero (by omega)) (show m ≤ n by omega)
  have hby := mesh_bounds hst (Nat.pos_of_ne_zero (by omega)) (show m + 1 ≤ n by omega)
  have hxS : ((mesh s t n m : ℝ≥0) : ℝ) ∈ Set.Icc (s : ℝ) t :=
    ⟨NNReal.coe_le_coe.2 hbx.1, NNReal.coe_le_coe.2 hbx.2⟩
  have hyS : ((mesh s t n (m + 1) : ℝ≥0) : ℝ) ∈ Set.Icc (s : ℝ) t :=
    ⟨NNReal.coe_le_coe.2 hby.1, NNReal.coe_le_coe.2 hby.2⟩
  set x : ℝ := ((mesh s t n m : ℝ≥0) : ℝ) with hx
  set y : ℝ := ((mesh s t n (m + 1) : ℝ≥0) : ℝ) with hy
  have hxy' : x ≤ y := NNReal.coe_le_coe.2 hxy
  have hyφ : phiR A Z ψ y p = Real.exp (-A (mesh s t n (m + 1)) p) * ψ (Z (mesh s t n (m + 1)) p) := by
    unfold phiR
    rw [hy, Real.toNNReal_coe]
  have hA : |Real.exp (-A (mesh s t n m) p) - Real.exp (-A (mesh s t n (m + 1)) p)|
      ≤ Cc * (((t : ℝ) - s) / n) := by
    rw [abs_sub_comm]
    have := cell_exp_diff hc p hxy
    rw [hd] at this
    exact this
  have hψb : |ψ (Z (mesh s t n (m + 1)) p)| ≤ K := hψ.bound0 _
  have hh0 : 0 ≤ ((t : ℝ) - s) / n := div_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)) (Nat.cast_nonneg n)
  have hcond : |y - u| < δ := by
    rw [abs_sub_lt_iff]
    constructor
    · linarith [hu.1]
    · linarith [hu.2]
  have hφu := hΦ y u hyS ⟨hxS.1.trans hu.1, hu.2.trans hyS.2⟩ hcond
  rw [hyφ] at hφu
  have e : Real.exp (-A (mesh s t n m) p) * ψ (Z (mesh s t n (m + 1)) p) - phiR A Z ψ u p
      = (Real.exp (-A (mesh s t n m) p) - Real.exp (-A (mesh s t n (m + 1)) p))
          * ψ (Z (mesh s t n (m + 1)) p)
        + (Real.exp (-A (mesh s t n (m + 1)) p) * ψ (Z (mesh s t n (m + 1)) p)
          - phiR A Z ψ u p) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ (le_of_lt ?_))
  · rw [abs_mul]
    exact (mul_le_mul hA hψb (abs_nonneg _) (mul_nonneg hC hh0)).trans_eq (by ring)
  · exact hφu

/-- The cell sum of the `c`-term against the full integral, up to `Cc (t - s) (Cc K h + ε')`. -/
theorem sum_cell_compare (hc : KillRate ζ c Cc A) (hψ : IsC3b ψ K)
    (hS : StoppedSys hk σ ν W ζ Z b C M) {s t : ℝ≥0} (hst : s < t) {n : ℕ} (hn : 0 < n)
    (p : Samp U N) (ε' δ : ℝ)
    (hΦ : ∀ x y : ℝ, x ∈ Set.Icc (s : ℝ) t → y ∈ Set.Icc (s : ℝ) t → |x - y| < δ →
      |phiR A Z ψ x p - phiR A Z ψ y p| < ε')
    (hh : ((t : ℝ) - s) / n < δ) :
    |(∑ m ∈ Finset.range n, (∫ u in ((mesh s t n m : ℝ≥0) : ℝ)..((mesh s t n (m + 1) : ℝ≥0) : ℝ),
          gamF ζ c u p) * (Real.exp (-A (mesh s t n m) p) * ψ (Z (mesh s t n (m + 1)) p)))
        - ∫ u in (s : ℝ)..(t : ℝ), gamF ζ c u p * phiR A Z ψ u p|
      ≤ Cc * ((t : ℝ) - s) * (Cc * K * (((t : ℝ) - s) / n) + ε') := by
  have hst' : s ≤ t := hst.le
  have hcont := phiR_continuous hS hc hψ p
  have hcellint : ∀ m : ℕ, IntervalIntegrable (fun u => gamF ζ c u p * phiR A Z ψ u p) volume
      ((mesh s t n m : ℝ≥0) : ℝ) ((mesh s t n (m + 1) : ℝ≥0) : ℝ) :=
    fun m => (intervalIntegrable_gamF hc p _ _).mul_continuousOn hcont.continuousOn
  have h0 : ((mesh s t n 0 : ℝ≥0) : ℝ) = s := by rw [mesh_zero]
  have hnT : ((mesh s t n n : ℝ≥0) : ℝ) = t := by rw [mesh_last s t hn hst']
  have hsum : ∑ m ∈ Finset.range n, ∫ u in ((mesh s t n m : ℝ≥0) : ℝ)..((mesh s t n (m + 1) : ℝ≥0) : ℝ),
      gamF ζ c u p * phiR A Z ψ u p = ∫ u in (s : ℝ)..(t : ℝ), gamF ζ c u p * phiR A Z ψ u p := by
    have := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun m : ℕ => ((mesh s t n m : ℝ≥0) : ℝ))
      (f := fun u => gamF ζ c u p * phiR A Z ψ u p) (μ := volume) (n := n)
      (fun m _ => hcellint m)
    rw [h0, hnT] at this
    exact this
  have hcell : ∀ m ∈ Finset.range n,
      (∫ u in ((mesh s t n m : ℝ≥0) : ℝ)..((mesh s t n (m + 1) : ℝ≥0) : ℝ), gamF ζ c u p)
          * (Real.exp (-A (mesh s t n m) p) * ψ (Z (mesh s t n (m + 1)) p))
        - ∫ u in ((mesh s t n m : ℝ≥0) : ℝ)..((mesh s t n (m + 1) : ℝ≥0) : ℝ),
            gamF ζ c u p * phiR A Z ψ u p
      = ∫ u in ((mesh s t n m : ℝ≥0) : ℝ)..((mesh s t n (m + 1) : ℝ≥0) : ℝ),
          gamF ζ c u p * (Real.exp (-A (mesh s t n m) p) * ψ (Z (mesh s t n (m + 1)) p)
            - phiR A Z ψ u p) := by
    intro m _
    have hA : IntervalIntegrable (fun u => gamF ζ c u p
        * (Real.exp (-A (mesh s t n m) p) * ψ (Z (mesh s t n (m + 1)) p))) volume
        ((mesh s t n m : ℝ≥0) : ℝ) ((mesh s t n (m + 1) : ℝ≥0) : ℝ) :=
      (intervalIntegrable_gamF hc p _ _).mul_continuousOn continuousOn_const
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub hA (hcellint m), intervalIntegral.integral_mul_const]
  have key : (∑ m ∈ Finset.range n, (∫ u in ((mesh s t n m : ℝ≥0) : ℝ)..((mesh s t n (m + 1) : ℝ≥0) : ℝ),
          gamF ζ c u p) * (Real.exp (-A (mesh s t n m) p) * ψ (Z (mesh s t n (m + 1)) p)))
        - ∫ u in (s : ℝ)..(t : ℝ), gamF ζ c u p * phiR A Z ψ u p
      = ∑ m ∈ Finset.range n, ∫ u in ((mesh s t n m : ℝ≥0) : ℝ)..((mesh s t n (m + 1) : ℝ≥0) : ℝ),
          gamF ζ c u p * (Real.exp (-A (mesh s t n m) p) * ψ (Z (mesh s t n (m + 1)) p)
            - phiR A Z ψ u p) := by
    rw [← hsum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun m hm => hcell m hm)
  rw [key]
  have hbound : ∀ m ∈ Finset.range n,
      |∫ u in ((mesh s t n m : ℝ≥0) : ℝ)..((mesh s t n (m + 1) : ℝ≥0) : ℝ),
          gamF ζ c u p * (Real.exp (-A (mesh s t n m) p) * ψ (Z (mesh s t n (m + 1)) p)
            - phiR A Z ψ u p)|
        ≤ Cc * (Cc * K * (((t : ℝ) - s) / n) + ε') * (((t : ℝ) - s) / n) := by
    intro m hm
    have hm' : m < n := Finset.mem_range.1 hm
    have hab : ((mesh s t n m : ℝ≥0) : ℝ) ≤ ((mesh s t n (m + 1) : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.2 (mesh_mono hst' (Nat.le_succ m))
    have := abs_gamF_mul_le hc p hab _ _ (fun u => phiR A Z ψ u p) (fun u hu =>
      cell_near hc hψ hst' p hm' ε' δ hΦ hh u hu)
    rwa [mesh_diff_real hst' n m] at this
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hbound).trans (le_of_eq ?_))
  have hnh : (n : ℝ) * (((t : ℝ) - s) / n) = (t : ℝ) - s := by
    field_simp
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (n : ℝ) * (Cc * (Cc * K * (((t : ℝ) - s) / n) + ε') * (((t : ℝ) - s) / n))
      = Cc * (Cc * K * (((t : ℝ) - s) / n) + ε') * ((n : ℝ) * (((t : ℝ) - s) / n)) := by ring
    _ = Cc * ((t : ℝ) - s) * (Cc * K * (((t : ℝ) - s) / n) + ε') := by rw [hnh]; ring

/-- Pathwise limit of the cell sum of the `c`-term. -/
theorem tendsto_cell_sum (hc : KillRate ζ c Cc A) (hψ : IsC3b ψ K)
    (hS : StoppedSys hk σ ν W ζ Z b C M) {s t : ℝ≥0} (hst : s < t) (p : Samp U N) :
    Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n,
        (Real.exp (-A (mesh s t n (m + 1)) p) - Real.exp (-A (mesh s t n m) p))
          * ψ (Z (mesh s t n (m + 1)) p)) atTop
      (𝓝 (-∫ u in (s : ℝ)..(t : ℝ), gamF ζ c u p * phiR A Z ψ u p)) := by
  have hcont := phiR_continuous hS hc hψ p
  have hUC := (isCompact_Icc (a := (s : ℝ)) (b := (t : ℝ))).uniformContinuousOn_of_continuous
    hcont.continuousOn
  have hCc : 0 ≤ Cc := (hc.nonneg 0 p).trans (hc.bdd 0 p)
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hT : 0 < (t : ℝ) - s := sub_pos.2 (NNReal.coe_lt_coe.2 hst)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = ε / (2 * (Cc * ((t : ℝ) - s) + 1)) := ⟨_, rfl⟩
  have hden : 0 < 2 * (Cc * ((t : ℝ) - s) + 1) := by nlinarith [mul_nonneg hCc hT.le]
  have hε'pos : 0 < ε' := hε'.symm ▸ div_pos hε hden
  have key : Cc * ((t : ℝ) - s) * ε' ≤ ε / 2 := by
    rw [hε', ← mul_div_assoc, div_le_iff₀ hden]
    nlinarith [mul_nonneg hCc hT.le]
  obtain ⟨δ, hδ, hδU⟩ := Metric.uniformContinuousOn_iff.1 hUC ε' hε'pos
  have hΦ : ∀ x y : ℝ, x ∈ Set.Icc (s : ℝ) t → y ∈ Set.Icc (s : ℝ) t → |x - y| < δ →
      |phiR A Z ψ x p - phiR A Z ψ y p| < ε' := by
    intro x y hx hy hxy
    have h := hδU x hx y hy (by rw [Real.dist_eq]; exact hxy)
    rw [Real.dist_eq] at h
    exact h
  have hlim : Tendsto (fun n : ℕ => ((t : ℝ) - s) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hlim' : Tendsto (fun n : ℕ => 2 * K * Cc ^ 2 * ((t : ℝ) - s) * (((t : ℝ) - s) / n))
      atTop (𝓝 0) := by
    simpa using hlim.const_mul (2 * K * Cc ^ 2 * ((t : ℝ) - s))
  have hev1 : ∀ᶠ n : ℕ in atTop, ((t : ℝ) - s) / n < δ := (tendsto_order.1 hlim).2 δ hδ
  have hev2 : ∀ᶠ n : ℕ in atTop, ((t : ℝ) - s) / n < 1 / (|Cc| + 1) :=
    (tendsto_order.1 hlim).2 _ (by positivity)
  have hev3 : ∀ᶠ n : ℕ in atTop,
      2 * K * Cc ^ 2 * ((t : ℝ) - s) * (((t : ℝ) - s) / n) < ε / 2 :=
    (tendsto_order.1 hlim').2 _ (half_pos hε)
  filter_upwards [hev1, hev2, hev3, eventually_ge_atTop 1] with n hn1 hn2 hn3 hn4
  have hh0 : 0 ≤ ((t : ℝ) - s) / n := div_nonneg hT.le (Nat.cast_nonneg n)
  have hCh : Cc * (((t : ℝ) - s) / n) ≤ 1 := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < |Cc| + 1)).1 hn2
    nlinarith [le_abs_self Cc, abs_nonneg Cc]
  have hdec := cell_decomp (Z := Z) hc hψ hst.le p hCh
  have hcmp := sum_cell_compare hc hψ hS hst hn4 p ε' δ hΦ hn1
  have hnh : (n : ℝ) * (((t : ℝ) - s) / n) = (t : ℝ) - s := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  have hconst : (n : ℝ) * (K * (Cc * (((t : ℝ) - s) / n)) ^ 2)
      = K * Cc ^ 2 * ((t : ℝ) - s) * (((t : ℝ) - s) / n) := by
    have e2 : (n : ℝ) * (K * (Cc * (((t : ℝ) - s) / n)) ^ 2)
        = K * Cc ^ 2 * (((t : ℝ) - s) / n) * ((n : ℝ) * (((t : ℝ) - s) / n)) := by ring
    rw [e2, hnh]
    ring
  have hfin : |(∑ m ∈ Finset.range n, (Real.exp (-A (mesh s t n (m + 1)) p)
          - Real.exp (-A (mesh s t n m) p)) * ψ (Z (mesh s t n (m + 1)) p))
        - -∫ u in (s : ℝ)..(t : ℝ), gamF ζ c u p * phiR A Z ψ u p| < ε := by
    have e : (∑ m ∈ Finset.range n, (Real.exp (-A (mesh s t n (m + 1)) p)
          - Real.exp (-A (mesh s t n m) p)) * ψ (Z (mesh s t n (m + 1)) p))
        - -∫ u in (s : ℝ)..(t : ℝ), gamF ζ c u p * phiR A Z ψ u p
        = (∑ m ∈ Finset.range n, (Real.exp (-A (mesh s t n (m + 1)) p)
              - Real.exp (-A (mesh s t n m) p)) * ψ (Z (mesh s t n (m + 1)) p)
            + ∑ m ∈ Finset.range n, (∫ u in ((mesh s t n m : ℝ≥0) : ℝ)..((mesh s t n (m + 1) : ℝ≥0) : ℝ),
                gamF ζ c u p) * (Real.exp (-A (mesh s t n m) p) * ψ (Z (mesh s t n (m + 1)) p)))
          - ((∑ m ∈ Finset.range n, (∫ u in ((mesh s t n m : ℝ≥0) : ℝ)..((mesh s t n (m + 1) : ℝ≥0) : ℝ),
                gamF ζ c u p) * (Real.exp (-A (mesh s t n m) p) * ψ (Z (mesh s t n (m + 1)) p)))
            - ∫ u in (s : ℝ)..(t : ℝ), gamF ζ c u p * phiR A Z ψ u p) := by ring
    rw [e]
    refine (abs_sub _ _).trans_lt ?_
    have hA := hdec.trans hconst.le
    have hexp : K * Cc ^ 2 * ((t : ℝ) - s) * (((t : ℝ) - s) / n)
        + Cc * ((t : ℝ) - s) * (Cc * K * (((t : ℝ) - s) / n) + ε')
        = 2 * K * Cc ^ 2 * ((t : ℝ) - s) * (((t : ℝ) - s) / n) + Cc * ((t : ℝ) - s) * ε' := by
      ring
    linarith [hA, hcmp, hexp, hn3, key]
  rw [Real.dist_eq]
  exact hfin

end Cell

end VPFPChaos.Dynkin
