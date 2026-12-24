module
public import ThermalChaos.Stop.Velocity.RelEnergy
public import ThermalChaos.Stop.Shared.LastExit
public import ThermalChaos.Stop.Shared.Path
public import ThermalChaos.Infra.Flow.Energy
public import ThermalChaos.Infra.Torus.Bounds
public import ThermalChaos.Setting.GeometryProofs

/-! Step 3 of the velocity-integration plan: `lowEnergy_work` (A7d, TeX L624-630).
A deterministic work lower bound on an exit through (iii).  Helpers are prefixed `lw_`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem lw_lattice_sub {k₁ k₂ : Pos} (h₁ : k₁ ∈ lattice) (h₂ : k₂ ∈ lattice) :
    k₁ - k₂ ∈ lattice := by
  have h₁' : ∀ i, ∃ n : ℤ, k₁ i = n := h₁
  have h₂' : ∀ i, ∃ n : ℤ, k₂ i = n := h₂
  show ∀ i, ∃ n : ℤ, (k₁ - k₂) i = n
  intro i
  obtain ⟨n₁, hn₁⟩ := h₁' i
  obtain ⟨n₂, hn₂⟩ := h₂' i
  exact ⟨n₁ - n₂, by simp [hn₁, hn₂]⟩

/-- Torus: the three quantities entering `relForce` are invariant under independent lattice
translations of the two positions. -/
theorem lw_torus_three (x y ku kv : Pos) (hu : ku ∈ lattice) (hv : kv ∈ lattice) :
    distance .torus (x + ku) (y + kv) = distance .torus x y ∧
    relVec .torus ((x + ku) - (y + kv)) = relVec .torus (x - y) ∧
    gradient (green .torus) ((x + ku) - (y + kv)) = gradient (green .torus) (x - y) := by
  have hk : ku - kv ∈ lattice := lw_lattice_sub hu hv
  have he : (x + ku) - (y + kv) = (x - y) + (ku - kv) := by abel
  refine ⟨?_, ?_, ?_⟩
  · show ‖nearRepresentative ((x + ku) - (y + kv))‖ = ‖nearRepresentative (x - y)‖
    rw [he, GreenProofs.gc_nearRep_periodic _ _ hk]
  · show nearRepresentative ((x + ku) - (y + kv)) = nearRepresentative (x - y)
    rw [he, GreenProofs.gc_nearRep_periodic _ _ hk]
  · show gradient torusGreen ((x + ku) - (y + kv)) = gradient torusGreen (x - y)
    rw [he]
    exact GreenProofs.gc_gradient_periodic FlowProofs.fc_torus_periodic (x - y) (ku - kv) hk

theorem lw_pa_torus (s : Sign) {N : ℕ} (Y : LiftConfig N) (k : Fin N → Pos)
    (hk : ∀ m, k m ∈ lattice) (i : Fin N) :
    particleAcceleration .torus s (fun m => ((Y m).1 + k m, (Y m).2)) i =
      particleAcceleration .torus s Y i := by
  have hW : ∀ x : Pos, gradient (ThermalChaos.W .torus) x = 0 := by
    intro x
    have h0 : ThermalChaos.W .torus = fun _ => (0 : ℝ) := rfl
    rw [h0]
    simp [gradient]
  unfold particleAcceleration
  simp only [hW, neg_zero, zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact (lw_torus_three (Y i).1 (Y j).1 (k i) (k j) (hk i) (hk j)).2.2

theorem lw_relForce_shift (s : Sign) {N : ℕ} (Y : LiftConfig N) (k : Fin N → Pos)
    (hk : ∀ m, k m ∈ lattice) (i j : Fin N) :
    relForce .torus s (fun m => ((Y m).1 + k m, (Y m).2)) i j = relForce .torus s Y i j := by
  have h3 := lw_torus_three (Y i).1 (Y j).1 (k i) (k j) (hk i) (hk j)
  unfold relForce
  rw [lw_pa_torus s Y k hk i, lw_pa_torus s Y k hk j]
  dsimp only
  rw [h3.1, h3.2.1]

theorem lw_relForce_wrap (g : Geometry) (s : Sign) {N : ℕ} (Y : LiftConfig N) (i j : Fin N) :
    relForce g s (fun m => ThermalChaos.lift g (project g (Y m))) i j = relForce g s Y i j := by
  cases g with
  | trap ω =>
    have h : (fun m => ThermalChaos.lift (.trap ω) (project (.trap ω) (Y m))) = Y := rfl
    rw [h]
  | torus =>
    have hk : ∀ m, (wrapVec (Y m).1 - (Y m).1) ∈ lattice :=
      fun m => FlowProofs.fc_wrap_shift (Y m).1
    have h : (fun m => ThermalChaos.lift .torus (project .torus (Y m))) =
        fun m => ((Y m).1 + (wrapVec (Y m).1 - (Y m).1), (Y m).2) := by
      funext m
      simp [ThermalChaos.lift, project, wrap]
    rw [h]
    exact lw_relForce_shift s Y _ hk i j

theorem lw_pairDist_nonneg (g : Geometry) {N : ℕ} (X : Fin N → Position g) (i j : Fin N) :
    0 ≤ pairDist g X i j := by
  unfold pairDist
  cases g <;> simp only [distance] <;> exact norm_nonneg _

theorem lw_relEnergy_symm (g : Geometry) (s : Sign) {N : ℕ} (Y : Config g N) (i j : Fin N) :
    relEnergy g s Y j i = relEnergy g s Y i j := by
  unfold relEnergy pairDist
  rw [norm_sub_rev, GreenProofs.gf_symm g]

theorem lw_sign_le (s : Sign) : s.val ≤ 1 := by
  cases s <;> norm_num [Sign.val]

/-- Attractive-energy bound: `e ≤ -1` forces attraction and `0 < r ≤ q`. -/
theorem lw_real_low (s : Sign) (N : ℕ) (hN : 2 ≤ N) (X r : ℝ) (hX : 0 ≤ X) (hr : 0 ≤ r)
    (h : X - s.val * q N / r ≤ -1) : s = Sign.attract ∧ 0 < r ∧ r ≤ q N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hq : 0 < q N := by
    unfold q
    exact inv_pos.2 (by linarith)
  cases s with
  | repel =>
    exfalso
    have hv : Sign.val Sign.repel = -1 := rfl
    rw [hv] at h
    have : 0 ≤ q N / r := div_nonneg hq.le hr
    have h2 : -1 * q N / r = -(q N / r) := by ring
    rw [h2] at h
    linarith
  | attract =>
    have hv : Sign.val Sign.attract = 1 := rfl
    rw [hv, one_mul] at h
    have hpos : 0 < r := by
      rcases hr.lt_or_eq with h' | h'
      · exact h'
      · rw [← h', div_zero] at h
        linarith
    have h1 : 1 ≤ q N / r := by
      have : 0 ≤ X := hX
      linarith
    rw [le_div_iff₀ hpos] at h1
    exact ⟨rfl, hpos, by linarith⟩

theorem lw_surv_mono {g : Geometry} {s : Sign} {N : ℕ} {Z : Config g N} {t u : ℝ}
    (hs : survives g s t Z) (hu0 : 0 ≤ u) (hut : u ≤ t) : survives g s u Z := by
  obtain ⟨_, S, htS, γ, hγ⟩ := hs
  exact ⟨hu0, S, lt_of_le_of_lt hut htS, γ, hγ⟩

theorem lw_energy_eq (g : Geometry) (s : Sign) {N : ℕ} (Z : Config g N) (u : ℝ) (k l : Fin N) :
    liftEnergy g s (liveLift g s u Z) k l = relEnergy g s (liveFlow g s u Z) k l := by
  unfold liftEnergy relEnergy
  rw [pairDist_liveFlow_eq]
  rfl

/-- Stopping minimality: before `τ = t`, no pair is within `q²` (condition (iv)). -/
theorem lw_stop_pos (g : Geometry) (s : Sign) (a : ℝ) (ρ : Position g → ℝ) (M A t : ℝ)
    {N : ℕ} (Z : Config g N) (hInit : InitGood g a ρ M Z)
    (hstop : stopTime g s a ρ M A Z = ENNReal.ofReal t)
    (u : ℝ) (hu0 : 0 ≤ u) (hut : u < t) (hsurv : survives g s t Z) (i j : Fin N) (hij : i ≠ j) :
    (q N) ^ 2 < pairDist g (configPos (liveFlow g s u Z)) i j := by
  by_contra hcon
  push_neg at hcon
  have hsu : survives g s u Z := lw_surv_mono hsurv hu0 hut.le
  have hStop : StopEvent g s a ρ M A u (liveFlow g s u Z) :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hij, hcon⟩)))
  have hle : sInf {r : ENNReal | ∃ v : ℝ, 0 ≤ v ∧ r = ENNReal.ofReal v ∧ survives g s v Z ∧
      StopEvent g s a ρ M A v (liveFlow g s v Z)} ≤ ENNReal.ofReal u :=
    sInf_le ⟨u, hu0, rfl, hsu, hStop⟩
  unfold stopTime at hstop
  simp only [hInit, if_true] at hstop
  rw [hstop] at hle
  exact absurd ((ENNReal.ofReal_le_ofReal_iff hu0).1 hle) (not_le.2 hut)

/-- The work density dominates the single pair term (ordered pair `k < l`). -/
theorem lw_wd_ge (g : Geometry) (s : Sign) {N : ℕ} (Y : LiftConfig N) (k l : Fin N)
    (hkl : k < l) (hd : distance g (Y k).1 (Y l).1 ≤ 2 * q N) :
    ENNReal.ofReal (‖(Y k).2 - (Y l).2‖ * ‖relForce g s Y k l‖) ≤
      workDensity g s (fun m => project g (Y m)) := by
  set Y' : Config g N := fun m => project g (Y m) with hY'
  have hpd : pairDist g (configPos Y') k l ≤ 2 * q N :=
    (GreenProofs.gf_periodic g (Y k).1 (Y l).1).trans_le hd
  have hrf : relForce g s (fun m => ThermalChaos.lift g (Y' m)) k l = relForce g s Y k l :=
    lw_relForce_wrap g s Y k l
  set G : Fin N → Fin N → ENNReal := fun i j => if pairDist g (configPos Y') i j ≤ 2 * q N then
    ENNReal.ofReal (‖(Y' i).2 - (Y' j).2‖ * ‖relForce g s (fun m => ThermalChaos.lift g (Y' m)) i j‖)
    else 0 with hG
  have h4 : ENNReal.ofReal (‖(Y k).2 - (Y l).2‖ * ‖relForce g s Y k l‖) ≤ G k l := by
    rw [hG]
    dsimp only
    rw [if_pos hpd, hrf]
    exact le_of_eq rfl
  have h1 : G k l ≤ ∑ j ∈ Finset.Ioi k, G k j :=
    Finset.single_le_sum (f := fun j => G k j) (fun _ _ => by simp) (Finset.mem_Ioi.2 hkl)
  have h2 : ∑ j ∈ Finset.Ioi k, G k j ≤ ∑ i, ∑ j ∈ Finset.Ioi i, G i j :=
    Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.Ioi i, G i j) (fun _ _ => by simp)
      (Finset.mem_univ k)
  have h3 : workDensity g s Y' = ∑ i, ∑ j ∈ Finset.Ioi i, G i j := rfl
  rw [h3]
  exact h4.trans (h1.trans h2)

theorem lowEnergy_work_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a : ℝ) :
    ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (M A T : ℝ) (Z : Config g N),
      Z ∈ exitEvent g s a ρ M A T N (fun _ Y => LowEnergy g s Y) →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ stopTime g s a ρ M A Z = ENNReal.ofReal t ∧
          1 ≤ ∫⁻ u in Icc 0 t, workDensity g s (liveFlow g s u Z) := by
  obtain ⟨N₀, hder⟩ := relEnergy_deriv_proof g hg s
  refine ⟨N₀, fun ρ N hNN hN2 M A T Z hZ => ?_⟩
  obtain ⟨hInit, t, ht0, htT, hstop, hsurv, hLow⟩ := hZ
  refine ⟨t, ht0, htT, hstop, ?_⟩
  obtain ⟨i, j, hij, he⟩ := hLow
  obtain ⟨k, l, hkl, hel⟩ : ∃ k l : Fin N, k < l ∧ relEnergy g s (liveFlow g s t Z) k l ≤ -1 := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, he⟩
    · exact ⟨j, i, h, by rw [lw_relEnergy_symm]; exact he⟩
  have hq : 0 < q N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    unfold q
    exact inv_pos.2 (by linarith)
  -- the pair at time `t`
  have hel' := hel
  unfold relEnergy at hel'
  obtain ⟨hsA, hrpos, hrle⟩ := lw_real_low s N hN2 _ _ (by positivity)
    (lw_pairDist_nonneg g _ k l) hel'
  -- `t > 0`
  have htpos : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hs0 : survives g s 0 Z := by rw [← h] at hsurv; exact hsurv
      have hfz : pairDist g (configPos (liveFlow g s t Z)) k l = pairDist g (configPos Z) k l := by
        rw [← h, liveFlow_zero g hg s Z hs0]
      linarith [hInit.2.2.2 k l hkl.ne]
  set pd : ℝ → ℝ := fun u => pairDist g (configPos (liveFlow g s u Z)) k l with hpd_def
  have hfc : ContinuousOn pd (Icc 0 t) :=
    pairDist_liveFlow_continuousOn g hg s Z t htpos hsurv k l
  have hf0 : 2 * q N ≤ pd 0 := by
    have hs0 : survives g s 0 Z := lw_surv_mono hsurv le_rfl ht0
    show 2 * q N ≤ pairDist g (configPos (liveFlow g s 0 Z)) k l
    rw [liveFlow_zero g hg s Z hs0]
    linarith [hInit.2.2.2 k l hkl.ne]
  have hft : pd t ≤ q N := hrle
  obtain ⟨s₁, hs₀, hs₁t, hfs₁, hmax⟩ :=
    last_exit pd ht0 hfc hf0 hft (by linarith : q N < 2 * q N)
  have hpos : ∀ u ∈ Icc s₁ t, 0 < pd u := by
    intro u hu
    rcases hu.2.lt_or_eq with h | h
    · exact lt_trans (pow_pos hq 2)
        (lw_stop_pos g s a ρ M A t Z hInit hstop u (le_trans hs₀ hu.1) h hsurv k l hkl.ne)
    · rw [h]
      exact hrpos
  have hdist_pos : ∀ u ∈ Icc s₁ t, distance g (liveLift g s u Z k).1 (liveLift g s u Z l).1 ≠ 0 := by
    intro u hu
    rw [← pairDist_liveFlow_eq]
    exact (hpos u hu).ne'
  have hdist_cont : ContinuousOn (fun u => distance g (liveLift g s u Z k).1 (liveLift g s u Z l).1)
      (Icc s₁ t) :=
    (hfc.mono (Icc_subset_Icc hs₀ le_rfl)).congr (fun u _ => (pairDist_liveFlow_eq g s u Z k l).symm)
  have hTraj := FlowProofs.fb_trajectory_restrict g hg s N Z t htpos hsurv
  have hvk : ContinuousOn (fun u => (liveLift g s u Z k).2) (Icc s₁ t) :=
    (traj_vel_continuousOn g s _ t _ hTraj k).mono (Icc_subset_Icc hs₀ le_rfl)
  have hvl : ContinuousOn (fun u => (liveLift g s u Z l).2) (Icc s₁ t) :=
    (traj_vel_continuousOn g s _ t _ hTraj l).mono (Icc_subset_Icc hs₀ le_rfl)
  have hEc : ContinuousOn (fun u => liftEnergy g s (liveLift g s u Z) k l) (Icc s₁ t) := by
    have hn : ContinuousOn (fun u => ‖(liveLift g s u Z k).2 - (liveLift g s u Z l).2‖ ^ 2 / 4)
        (Icc s₁ t) :=
      (((hvk.sub hvl).norm).pow 2).div_const 4
    have hq' : ContinuousOn
        (fun u => s.val * q N / distance g (liveLift g s u Z k).1 (liveLift g s u Z l).1) (Icc s₁ t) :=
      continuousOn_const.div hdist_cont hdist_pos
    exact hn.sub hq'
  have hEt : liftEnergy g s (liveLift g s t Z) k l ≤ -1 := by
    rw [lw_energy_eq]
    exact hel
  have hEs : -1 / 2 ≤ liftEnergy g s (liveLift g s s₁ Z) k l := by
    have hd2 : distance g (liveLift g s s₁ Z k).1 (liveLift g s s₁ Z l).1 = 2 * q N := by
      rw [← pairDist_liveFlow_eq]
      exact hfs₁
    have hsv := lw_sign_le s
    have hfrac : s.val * q N / (2 * q N) = s.val / 2 := by
      field_simp
    unfold liftEnergy
    rw [hd2, hfrac]
    have : 0 ≤ ‖(liveLift g s s₁ Z k).2 - (liveLift g s s₁ Z l).2‖ ^ 2 / 4 := by positivity
    linarith
  set D : ℝ → ℝ := fun u => (1 / 2 : ℝ) *
    inner ℝ ((liveLift g s u Z k).2 - (liveLift g s u Z l).2) (relForce g s (liveLift g s u Z) k l)
    with hD_def
  set wf : ℝ → ℝ := fun u => ‖(liveLift g s u Z k).2 - (liveLift g s u Z l).2‖ *
    ‖relForce g s (liveLift g s u Z) k l‖ with hwf_def
  have hwf_nn : ∀ u, 0 ≤ wf u := fun u => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hbound : ∀ u : ℝ, |D u| ≤ (1 / 2 : ℝ) * wf u := by
    intro u
    show |(1 / 2 : ℝ) * inner ℝ _ _| ≤ (1 / 2 : ℝ) * wf u
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
  have hderiv : ∀ u ∈ Ioo s₁ t,
      HasDerivWithinAt (fun u => liftEnergy g s (liveLift g s u Z) k l) (D u) (Ioi u) u := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans hs₀ hu.1.le
    have hd : distance g (liveLift g s u Z k).1 (liveLift g s u Z l).1 ≤ 2 * q N := by
      rw [← pairDist_liveFlow_eq]
      exact hmax u ⟨hu.1.le, hu.2.le⟩
    exact (hder N hNN hN2 Z u hu0 (lw_surv_mono hsurv hu0 hu.2.le) k l hkl.ne hd).mono
      Ioi_subset_Ici_self
  have hkey : (1 : ℝ≥0∞) ≤ ∫⁻ u in Icc s₁ t, ENNReal.ofReal (wf u) := by
    by_cases hfin : ∫⁻ u in Icc s₁ t, ENNReal.ofReal (wf u) = ⊤
    · rw [hfin]
      exact le_top
    have hmeasD : AEStronglyMeasurable D (volume.restrict (Icc s₁ t)) := by
      have hm : Measurable (fun u => derivWithin
          (fun u => liftEnergy g s (liveLift g s u Z) k l) (Ioi u) u) :=
        measurable_derivWithin_Ioi (fun u => liftEnergy g s (liveLift g s u Z) k l)
      refine hm.aestronglyMeasurable.congr ?_
      have hset : Ioo s₁ t =ᵐ[(volume : Measure ℝ)] Icc s₁ t :=
        Ioo_ae_eq_Icc' Real.volume_singleton Real.volume_singleton
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hset] with u hu hIcc
      have hIoo : u ∈ Ioo s₁ t := hu.mpr hIcc
      exact (hderiv u hIoo).derivWithin (uniqueDiffWithinAt_Ioi u)
    have hintD : IntegrableOn D (Icc s₁ t) := by
      refine ⟨hmeasD, ?_⟩
      refine lt_of_le_of_lt (lintegral_mono (fun u => ?_)) (lt_top_iff_ne_top.2 hfin)
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hbound u).trans (by linarith [hwf_nn u]))
    have hint : ∫ y in Icc s₁ t, D y ≤
        liftEnergy g s (liveLift g s t Z) k l - liftEnergy g s (liveLift g s s₁ Z) k l := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs₁t]
      exact intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hs₁t hEc hderiv hintD (fun x _ => le_rfl)
    have hintNeg : Integrable (fun y => -2 * D y) (volume.restrict (Icc s₁ t)) :=
      hintD.const_mul (-2)
    have hint2 : 1 ≤ ∫ y in Icc s₁ t, (-2 * D y) := by
      rw [integral_const_mul]
      linarith [hEt, hEs]
    have hψint : Integrable (fun y => max (-2 * D y) 0) (volume.restrict (Icc s₁ t)) :=
      hintNeg.pos_part
    have hψle : ∫ y in Icc s₁ t, (-2 * D y) ≤ ∫ y in Icc s₁ t, max (-2 * D y) 0 :=
      integral_mono hintNeg hψint (fun y => le_max_left _ _)
    have hlint : ENNReal.ofReal (∫ y in Icc s₁ t, max (-2 * D y) 0) ≤
        ∫⁻ y in Icc s₁ t, ENNReal.ofReal (wf y) := by
      rw [ofReal_integral_eq_lintegral_ofReal hψint (ae_of_all _ (fun y => le_max_right _ _))]
      refine setLIntegral_mono' measurableSet_Icc (fun y _ => ENNReal.ofReal_le_ofReal (max_le ?_ (hwf_nn y)))
      have h1 := hbound y
      have h2 := neg_le_abs (D y)
      linarith
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (∫ y in Icc s₁ t, max (-2 * D y) 0) :=
          ENNReal.ofReal_le_ofReal (hint2.trans hψle)
      _ ≤ _ := hlint
  have hwd : ∫⁻ u in Icc s₁ t, ENNReal.ofReal (wf u) ≤
      ∫⁻ u in Icc s₁ t, workDensity g s (liveFlow g s u Z) := by
    refine setLIntegral_mono' measurableSet_Icc (fun u hu => ?_)
    exact lw_wd_ge g s (liveLift g s u Z) k l hkl
      (by rw [← pairDist_liveFlow_eq]; exact hmax u hu)
  exact le_trans hkey (le_trans hwd (lintegral_mono_set (Icc_subset_Icc hs₀ le_rfl)))

end ThermalChaos.StopProofs
