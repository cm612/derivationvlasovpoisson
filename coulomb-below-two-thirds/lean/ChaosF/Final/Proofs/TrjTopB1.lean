module

public import ChaosF.Final.Proofs.TrjDefs
public import ChaosF.Section6.Proofs.LogLip
public import ChaosF.Section3.Proofs.HistoryCont
public import ChaosF.Final.Proofs.TbaA
public import ChaosF.Final.Proofs.ThdH2

/-! # Part F, `main_trajectories`: helpers for the deterministic Gronwall estimate (prefix `trt_`, file TrjTopB1).

The real-variable Gronwall inequality with a continuous forcing term, used by `trt_gron_det` (TrjTopB). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Classical Finset Topology

/-- Gronwall with forcing: `D t ≤ ∫_0^t (A D + g)` for `t ∈ [0,T]` gives `D t ≤ e^{AT} ∫_0^T g`. -/
theorem trt_gronwall {A T : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T) {D g : ℝ → ℝ}
    (hD : ContinuousOn D (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) (hg0 : ∀ u ∈ Icc 0 T, 0 ≤ g u)
    (hD0 : ∀ t ∈ Icc 0 T, D t ≤ ∫ u in (0:ℝ)..t, (A * D u + g u)) :
    ∀ t ∈ Icc 0 T, D t ≤ Real.exp (A * T) * ∫ u in (0:ℝ)..T, g u := by
  have hcont : ContinuousOn (fun u => A * D u + g u) (Icc 0 T) :=
    (continuousOn_const.mul hD).add hg
  have hsub : ∀ t ∈ Icc 0 T, Icc 0 t ⊆ Icc 0 T := fun t ht => Icc_subset_Icc le_rfl ht.2
  have hintF : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun u => A * D u + g u) volume 0 t := by
    intro t ht
    apply ContinuousOn.intervalIntegrable
    apply hcont.mono
    rw [Set.uIcc_of_le ht.1]; exact hsub t ht
  have hintg : ∀ t ∈ Icc 0 T, IntervalIntegrable g volume 0 t := by
    intro t ht
    apply ContinuousOn.intervalIntegrable
    apply hg.mono
    rw [Set.uIcc_of_le ht.1]; exact hsub t ht
  have hYc : ContinuousOn (fun t => ∫ u in (0:ℝ)..t, (A * D u + g u)) (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := 0) (b := T) (f := fun u => A * D u + g u)
      (by rw [Set.uIcc_of_le hT]; exact hcont.integrableOn_Icc)
    rw [Set.uIcc_of_le hT] at h
    exact h
  have hIc : ContinuousOn (fun t => ∫ u in (0:ℝ)..t, g u) (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := 0) (b := T) (f := g) (by rw [Set.uIcc_of_le hT]; exact hg.integrableOn_Icc)
    rw [Set.uIcc_of_le hT] at h
    exact h
  set Y : ℝ → ℝ := fun t => ∫ u in (0:ℝ)..t, (A * D u + g u) with hY
  set I : ℝ → ℝ := fun t => ∫ u in (0:ℝ)..t, g u with hI
  set H : ℝ → ℝ := fun t => Real.exp (-A * t) * Y t - I t with hH
  have hHc : ContinuousOn H (Icc 0 T) := by
    apply ContinuousOn.sub _ hIc
    apply ContinuousOn.mul _ hYc
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hHd : ∀ t ∈ interior (Icc 0 T), HasDerivWithinAt H
      (Real.exp (-A * t) * (-A * 1) * Y t + Real.exp (-A * t) * (A * D t + g t) - g t) (interior (Icc 0 T)) t := by
    intro t ht
    rw [interior_Icc] at ht ⊢
    have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hmeasF : StronglyMeasurableAtFilter (fun u => A * D u + g u) (𝓝 t) volume :=
      (hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hmeasg : StronglyMeasurableAtFilter g (𝓝 t) volume :=
      (hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hYd : HasDerivAt Y (A * D t + g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hintF t ht') hmeasF
        (hcont.continuousAt (Icc_mem_nhds ht.1 ht.2))
    have hId : HasDerivAt I (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hintg t ht') hmeasg
        (hg.continuousAt (Icc_mem_nhds ht.1 ht.2))
    have hE : HasDerivAt (fun x : ℝ => Real.exp (-A * x)) (Real.exp (-A * t) * (-A * 1)) t :=
      ((hasDerivAt_id' t).const_mul (-A)).exp
    exact ((hE.mul hYd).sub hId).hasDerivWithinAt
  have hanti : AntitoneOn H (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hHc
      (fun t ht => hHd t ht)
    intro t ht
    rw [interior_Icc] at ht
    have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hDY : D t ≤ Y t := hD0 t ht'
    have hgt : 0 ≤ g t := hg0 t ht'
    have he : 0 < Real.exp (-A * t) := Real.exp_pos _
    have he1 : Real.exp (-A * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [ht.1, ht.2]
    have h1 : 0 ≤ A * Real.exp (-A * t) * (Y t - D t) :=
      mul_nonneg (mul_nonneg hA he.le) (sub_nonneg.2 hDY)
    have h2 : 0 ≤ (1 - Real.exp (-A * t)) * g t := mul_nonneg (sub_nonneg.2 he1) hgt
    nlinarith [h1, h2]
  intro t ht
  have hHt : H t ≤ H 0 := hanti ⟨le_rfl, hT⟩ ht ht.1
  have hH0 : H 0 = 0 := by simp [hH, hY, hI]
  rw [hH0] at hHt
  have hG0 : 0 ≤ ∫ u in (0:ℝ)..T, g u :=
    intervalIntegral.integral_nonneg hT (fun u hu => hg0 u hu)
  have hIT : I t ≤ ∫ u in (0:ℝ)..T, g u := by
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => hg0 u ⟨hu.1.le, hu.2⟩) (hintg T ⟨hT, le_rfl⟩)
  have hYI : Y t ≤ Real.exp (A * t) * I t := by
    have h3 : Real.exp (-A * t) * Y t ≤ I t := by simp only [hH] at hHt; linarith
    calc Y t = Real.exp (A * t) * (Real.exp (-A * t) * Y t) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (A * t) * I t := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  have hexp : Real.exp (A * t) ≤ Real.exp (A * T) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hA)
  calc D t ≤ Y t := hD0 t ht
    _ ≤ Real.exp (A * t) * I t := hYI
    _ ≤ Real.exp (A * T) * ∫ u in (0:ℝ)..T, g u := by
        apply mul_le_mul hexp hIT (intervalIntegral.integral_nonneg ht.1 (fun u hu => hg0 u ⟨hu.1, hu.2.trans ht.2⟩))
          (Real.exp_pos _).le


/-- The flow of a good datum: the initial value, the collision-free ODE solution, for all times. -/
theorem trt_flow_spec {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) {Z : Config N} (hZ : Z ∈ goodInitial ζ β) :
    particleFlow ζ β 0 Z = Z ∧ (∀ t, DistinctPositions (particleFlow ζ β t Z)) ∧
      ∀ t, HasDerivAt (fun u => particleFlow ζ β u Z) (newtonField ζ β (particleFlow ζ β t Z)) t := by
  have key : ∀ t, particleFlow ζ β t Z = Classical.choose hZ t := fun t => by
    unfold particleFlow; rw [dif_pos hZ]
  have hspec := Classical.choose_spec hZ
  refine ⟨?_, ?_, ?_⟩
  · rw [key]; exact hspec.1
  · intro t; rw [key]; exact hspec.2.1 t
  · intro t
    simp only [key]
    exact hspec.2.2 t

/-- Continuity of the field `E` along a path which is continuous on `[0,T]`. -/
theorem trt_E_cont {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) (hT : 0 < T)
    {p : ℝ → Pos} (hp : ContinuousOn p (Icc 0 T)) :
    ContinuousOn (fun u => RepulsiveChaos.E f u (p u)) (Icc 0 T) := by
  have hk : ∀ t, max 0 (min t T) ∈ paddedWindow T pad := fun t => by
    refine ⟨lt_of_lt_of_le (by linarith [hf.pad_pos]) (le_max_left _ _), ?_⟩
    exact max_lt (by linarith [hf.pad_pos]) (lt_of_le_of_lt (min_le_right t T) (by linarith [hf.pad_pos]))
  have hkc : Continuous fun t : ℝ => max 0 (min t T) := by fun_prop
  have hE := ChaosF.Thd.thd_fl_clamped_field (ChaosF.Thd.FlowData.of_base hf) (fun t => max 0 (min t T)) hkc hk
  have h := hE.comp_continuousOn ((continuousOn_id).prodMk hp)
  refine h.congr ?_
  intro u hu
  have hu' : max 0 (min u T) = u := by
    rw [min_eq_left hu.2, max_eq_right hu.1]
  simp only [Function.comp, id]
  rw [hu']

/-- Norm of a pair difference: the velocity part and the force part. -/
theorem trt_pair_norm {L : ℝ} (hL : 0 ≤ L) (a b : Phase) (F Ea Eb : Pos)
    (hE : ‖Ea - Eb‖ ≤ L * ‖a.1 - b.1‖) :
    ‖(a.2 - b.2, F - Eb)‖ ≤ (1 + L) * ‖a - b‖ + ‖F - Ea‖ := by
  have h1 : ‖a.1 - b.1‖ ≤ ‖a - b‖ := by rw [← Prod.fst_sub]; exact norm_fst_le _
  have h2 : ‖a.2 - b.2‖ ≤ ‖a - b‖ := by rw [← Prod.snd_sub]; exact norm_snd_le _
  have hn : 0 ≤ ‖a - b‖ := norm_nonneg _
  have hF : 0 ≤ ‖F - Ea‖ := norm_nonneg _
  have hLb : L * ‖a.1 - b.1‖ ≤ L * ‖a - b‖ := mul_le_mul_of_nonneg_left h1 hL
  rw [Prod.norm_def]
  apply max_le
  · simp only
    nlinarith [h2, hn, hF, mul_nonneg hL hn]
  · have h3 : ‖F - Eb‖ ≤ ‖F - Ea‖ + ‖Ea - Eb‖ := by
      calc ‖F - Eb‖ = ‖(F - Ea) + (Ea - Eb)‖ := by congr 1; abel
        _ ≤ ‖F - Ea‖ + ‖Ea - Eb‖ := norm_add_le _ _
    simp only
    nlinarith [h3, hE, hLb, hn, hF]

/-- Splitting a truncated force sum: the far part (with `¬ p`-complement the near part) and the bound by norms. -/
theorem trt_force_bound {N : ℕ} (c : ℝ) (hc : 0 ≤ c) (s : Finset (Fin N)) (K : Fin N → Pos) (E : Pos)
    (p q : Fin N → Prop) [DecidablePred p] [DecidablePred q] (hq : ∀ j, q j ↔ ¬ p j) :
    ‖c • ∑ j ∈ s, K j - E‖ ≤ ‖c • ∑ j ∈ s.filter p, K j - E‖ + ∑ j ∈ s.filter q, c * ‖K j‖ := by
  have hsplit : s.filter q = s.filter (fun j => ¬ p j) := Finset.filter_congr (fun j _ => hq j)
  have hsum : ∑ j ∈ s, K j = ∑ j ∈ s.filter p, K j + ∑ j ∈ s.filter (fun j => ¬ p j), K j :=
    (Finset.sum_filter_add_sum_filter_not s p K).symm
  rw [hsplit, hsum, smul_add]
  have hb : ‖c • ∑ j ∈ s.filter (fun j => ¬ p j), K j‖ ≤ ∑ j ∈ s.filter (fun j => ¬ p j), c * ‖K j‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc
  calc ‖c • ∑ j ∈ s.filter p, K j + c • ∑ j ∈ s.filter (fun j => ¬ p j), K j - E‖
      = ‖(c • ∑ j ∈ s.filter p, K j - E) + c • ∑ j ∈ s.filter (fun j => ¬ p j), K j‖ := by
        congr 1; abel
    _ ≤ ‖c • ∑ j ∈ s.filter p, K j - E‖ + ‖c • ∑ j ∈ s.filter (fun j => ¬ p j), K j‖ := norm_add_le _ _
    _ ≤ _ := by linarith [hb]

/-- Integrability of a filtered sum of continuous functions with measurable filters. -/
theorem trt_integrableOn_filter {N : ℕ} {E' : Type*} [NormedAddCommGroup E'] {a b : ℝ}
    (F : ℝ → Fin N → E') (P : ℝ → Fin N → Prop) (s : Finset (Fin N))
    (hF : ∀ j ∈ s, Continuous fun u => F u j) (hP : ∀ j ∈ s, MeasurableSet {u | P u j}) :
    IntegrableOn (fun u => ∑ j ∈ s.filter (fun j => P u j), F u j) (Icc a b) := by
  have hfun : (fun u => ∑ j ∈ s.filter (fun j => P u j), F u j) =
      fun u => ∑ j ∈ s, {u | P u j}.indicator (fun u => F u j) u := by
    funext u
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : P u j <;> simp [Set.indicator, h]
  rw [hfun]
  refine integrable_finsetSum _ fun j hj => ?_
  exact ((hF j hj).continuousOn.integrableOn_Icc).indicator (hP j hj)


/-- Continuity of the particle force along a collision-free path. -/
theorem trt_force_cont {N : ℕ} {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {β : ℝ} {ε : ℝ} (hε : 0 < ε)
    {Z : Config N} (hγc : Continuous fun u => particleFlow ζ β u Z)
    (hdist : ∀ u, DistinctPositions (particleFlow ζ β u Z)) (i : Fin N) :
    Continuous fun u => CoulombCutoff.particleForce (coreForce ζ ε) (particleFlow ζ β u Z) i := by
  have hγi : ∀ k : Fin N, Continuous fun u => (particleFlow ζ β u Z k).1 := fun k =>
    continuous_fst.comp ((continuous_apply k).comp hγc)
  unfold CoulombCutoff.particleForce
  refine Continuous.const_smul ?_ ((N : ℝ)⁻¹)
  refine continuous_finsetSum _ fun j hj => ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  have hx : ∀ u, (particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1 ≠ 0 :=
    fun u => sub_ne_zero.2 (hdist u i j hij)
  have hxc : Continuous fun u => (particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1 :=
    (hγi i).sub (hγi j)
  exact continuous_iff_continuousAt.2 fun u =>
    ContinuousAt.comp (f := fun u => (particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)
      (coreForce_contAt hζ hε (hx u)) hxc.continuousAt

/-- The deviation of one coordinate: `‖γ_i(t) - φ t 0 (Z_i)‖ ≤ e^{(1+Cf)T} ∫_0^T g_i`. -/
theorem trt_dev_one {T pad Cf cf : ℝ} (ζ : ℝ → ℝ) (hζ : ContinuousOn ζ (Ici 0)) (β : ℝ) (hT : 0 < T)
    (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (hf : BaseData T pad Cf cf f)
    (hφ : ReferenceFlow T pad f φ) (N : ℕ) (hN : 1 ≤ N) (Z : Config N) (hZ : Z ∈ goodInitial ζ β) (i : Fin N) :
    ∀ t ∈ Icc 0 T, ‖particleFlow ζ β t Z i - φ t 0 (Z i)‖ ≤
      Real.exp ((1 + Cf) * T) * ∫ u in (0:ℝ)..T,
        ‖CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖ := by
  obtain ⟨hγ0, hdist, hder⟩ := trt_flow_spec ζ β hZ
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos hNpos _
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hwin : ∀ u ∈ Icc (0:ℝ) T, u ∈ paddedWindow T pad := fun u hu =>
    ⟨by linarith [hu.1, hf.pad_pos], by linarith [hu.2, hf.pad_pos]⟩
  have h0 : (0:ℝ) ∈ paddedWindow T pad := hwin 0 ⟨le_rfl, hT.le⟩
  have hγc : Continuous fun u => particleFlow ζ β u Z :=
    continuous_iff_continuousAt.2 fun u => (hder u).continuousAt
  have hγi : Continuous fun u => particleFlow ζ β u Z i := (continuous_apply i).comp hγc
  have hFc := trt_force_cont (N := N) hζ hε hγc hdist i
  have hrd : ∀ u ∈ paddedWindow T pad,
      HasDerivAt (fun u => φ u 0 (Z i)) ((φ u 0 (Z i)).2, RepulsiveChaos.E f u (φ u 0 (Z i)).1) u :=
    fun u hu => hφ.deriv 0 h0 u hu (Z i)
  have hrc : ContinuousOn (fun u => φ u 0 (Z i)) (Icc 0 T) := fun u hu =>
    (hrd u (hwin u hu)).continuousAt.continuousWithinAt
  have hEa : ContinuousOn (fun u => RepulsiveChaos.E f u (particleFlow ζ β u Z i).1) (Icc 0 T) :=
    trt_E_cont hf hT (p := fun u => (particleFlow ζ β u Z i).1) (continuous_fst.comp hγi).continuousOn
  have hEr : ContinuousOn (fun u => RepulsiveChaos.E f u (φ u 0 (Z i)).1) (Icc 0 T) :=
    trt_E_cont hf hT (p := fun u => (φ u 0 (Z i)).1) (continuous_fst.comp_continuousOn hrc)
  have hΔd : ∀ u ∈ paddedWindow T pad, HasDerivAt (fun u => particleFlow ζ β u Z i - φ u 0 (Z i))
      ((particleFlow ζ β u Z i).2 - (φ u 0 (Z i)).2,
        CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (φ u 0 (Z i)).1) u := by
    intro u hu
    have h1 : HasDerivAt (fun u => particleFlow ζ β u Z i) ((particleFlow ζ β u Z i).2, CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i) u :=
      hasDerivAt_pi.1 (hder u) i
    exact h1.sub (hrd u hu)
  have hΔc : ContinuousOn (fun u => ((particleFlow ζ β u Z i).2 - (φ u 0 (Z i)).2,
        CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (φ u 0 (Z i)).1)) (Icc 0 T) :=
    ContinuousOn.prodMk ((continuous_snd.comp hγi).continuousOn.sub (continuous_snd.comp_continuousOn hrc))
      (hFc.continuousOn.sub hEr)
  have hpt : ∀ u ∈ Icc (0:ℝ) T, ‖((particleFlow ζ β u Z i).2 - (φ u 0 (Z i)).2,
        CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (φ u 0 (Z i)).1)‖ ≤
      (1 + Cf) * ‖particleFlow ζ β u Z i - φ u 0 (Z i)‖ + ‖CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖ := by
    intro u hu
    exact trt_pair_norm hCf (particleFlow ζ β u Z i) (φ u 0 (Z i)) _ _ _
      (ChaosF.Tba.tba_field_lipschitz hf (hwin u hu) (particleFlow ζ β u Z i).1 (φ u 0 (Z i)).1)
  have hDc : ContinuousOn (fun u => ‖particleFlow ζ β u Z i - φ u 0 (Z i)‖) (Icc 0 T) :=
    ((hγi.continuousOn).sub hrc).norm
  have hGc : ContinuousOn (fun u => ‖CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖) (Icc 0 T) :=
    ((hFc.continuousOn).sub hEa).norm
  have hint : ∀ t ∈ Icc (0:ℝ) T, ‖particleFlow ζ β t Z i - φ t 0 (Z i)‖ ≤
      ∫ u in (0:ℝ)..t, ((1 + Cf) * ‖particleFlow ζ β u Z i - φ u 0 (Z i)‖ +
        ‖CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hFTC : ∫ u in (0:ℝ)..t, ((particleFlow ζ β u Z i).2 - (φ u 0 (Z i)).2,
        CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (φ u 0 (Z i)).1) =
        (particleFlow ζ β t Z i - φ t 0 (Z i)) - (particleFlow ζ β 0 Z i - φ 0 0 (Z i)) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => particleFlow ζ β u Z i - φ u 0 (Z i))
      · intro u hu
        rw [Set.uIcc_of_le ht.1] at hu
        exact hΔd u (hwin u (hsub hu))
      · apply ContinuousOn.intervalIntegrable
        apply hΔc.mono
        rw [Set.uIcc_of_le ht.1]; exact hsub
    have h0' : particleFlow ζ β 0 Z i - φ 0 0 (Z i) = 0 := by
      rw [hγ0, hφ.self 0 h0, sub_self]
    rw [h0', sub_zero] at hFTC
    calc ‖particleFlow ζ β t Z i - φ t 0 (Z i)‖
        = ‖∫ u in (0:ℝ)..t, ((particleFlow ζ β u Z i).2 - (φ u 0 (Z i)).2,
            CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (φ u 0 (Z i)).1)‖ := by rw [hFTC]
      _ ≤ ∫ u in (0:ℝ)..t, ‖((particleFlow ζ β u Z i).2 - (φ u 0 (Z i)).2,
            CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (φ u 0 (Z i)).1)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ u in (0:ℝ)..t, ((1 + Cf) * ‖particleFlow ζ β u Z i - φ u 0 (Z i)‖ +
            ‖CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖) := by
          apply intervalIntegral.integral_mono_on ht.1
          · apply ContinuousOn.intervalIntegrable
            apply (hΔc.norm).mono
            rw [Set.uIcc_of_le ht.1]; exact hsub
          · apply ContinuousOn.intervalIntegrable
            apply (((continuousOn_const.mul hDc).add hGc)).mono
            rw [Set.uIcc_of_le ht.1]; exact hsub
          · intro u hu
            exact hpt u ⟨hu.1, hu.2.trans ht.2⟩
  intro t ht
  exact trt_gronwall (A := 1 + Cf) (by linarith) hT.le hDc hGc (fun u _ => norm_nonneg _) hint t ht


/-- Deterministic Gronwall estimate for the trajectories of a good datum, with the continuity of `ζ` on `[0,∞)`
(the regularity of `Cutoff ζ`, which `main_trajectories_of` has) instead of the open statement's silence on `ζ`. -/
theorem trt_gron_det_cut (ζ : ℝ → ℝ) (hζ : ContinuousOn ζ (Ici 0)) (β : ℝ) (T pad Cf cf : ℝ) (hT : 0 < T)
    (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (hf : BaseData T pad Cf cf f) (hφ : ReferenceFlow T pad f φ)
    (N : ℕ) (hN : 1 ≤ N) (Z : Config N) (hZ : Z ∈ goodInitial ζ β) (Cfr Cnr : ℝ)
    (hFar : intervalIntegral (fun u : ℝ => ∑ i : Fin N,
      ‖∑ j ∈ (Finset.univ.erase i).filter (fun j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖),
          charge N • coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)
        - ChaosF.E f u (particleFlow ζ β u Z i).1‖) 0 T volume ≤ Cfr * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (hNear : intervalIntegral (fun u : ℝ => ∑ i : Fin N,
      ∑ j ∈ (Finset.univ.erase i).filter (fun j => ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))),
        charge N * ‖coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)‖) 0 T volume
      ≤ Cnr * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) :
    ∃ s : Fin N → ℝ, (∀ i, ∀ t ∈ Icc 0 T, ‖particleFlow ζ β t Z i - φ t 0 (Z i)‖ ≤ s i) ∧
      (N : ℝ)⁻¹ * ∑ i, s i ≤ Real.exp ((1 + Cf) * T) * (Cfr + Cnr) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨_, hdist, hder⟩ := trt_flow_spec ζ β hZ
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos hNpos _
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hc0 : 0 ≤ charge N := by unfold charge; positivity
  have hγc : Continuous fun u => particleFlow ζ β u Z :=
    continuous_iff_continuousAt.2 fun u => (hder u).continuousAt
  have hγi : ∀ k : Fin N, Continuous fun u => particleFlow ζ β u Z k := fun k => (continuous_apply k).comp hγc
  have hxc : ∀ i j : Fin N, Continuous fun u => (particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1 :=
    fun i j => ((continuous_fst.comp (hγi i)).sub (continuous_fst.comp (hγi j)))
  have hKc : ∀ i j : Fin N, i ≠ j → Continuous fun u =>
      coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1) := fun i j hij =>
    continuous_iff_continuousAt.2 fun u =>
      ContinuousAt.comp (f := fun u => (particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)
        (coreForce_contAt hζ hε (sub_ne_zero.2 (hdist u i j hij))) (hxc i j).continuousAt
  have hFc : ∀ i, Continuous fun u => CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i := fun i => trt_force_cont hζ hε hγc hdist i
  have hEi : ∀ i, ContinuousOn (fun u => RepulsiveChaos.E f u (particleFlow ζ β u Z i).1) (Icc 0 T) := fun i =>
    trt_E_cont hf hT (p := fun u => (particleFlow ζ β u Z i).1) (continuous_fst.comp (hγi i)).continuousOn
  have hgI : ∀ i, ContinuousOn (fun u => ‖CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖) (Icc 0 T) := fun i =>
    ((hFc i).continuousOn.sub (hEi i)).norm
  have hcI : ∀ {F : ℝ → ℝ}, ContinuousOn F (Icc 0 T) → IntervalIntegrable F volume 0 T := fun hF => by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT.le]; exact hF
  have hgII : ∀ i, IntervalIntegrable (fun u => ‖CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖) volume 0 T := fun i => hcI (hgI i)
  refine ⟨fun i => Real.exp ((1 + Cf) * T) * ∫ u in (0:ℝ)..T, ‖CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖,
    fun i t ht => trt_dev_one ζ hζ β hT f φ hf hφ N hN Z hZ i t ht, ?_⟩
  rw [← Finset.mul_sum]
  -- the force splits into the far and the near part, pointwise
  have hpf : ∀ u (i : Fin N), CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i =
      charge N • ∑ j ∈ Finset.univ.erase i, coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1) :=
    fun _ _ => rfl
  have hb : ∀ u, ∀ i : Fin N, ‖CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖ ≤
      ‖∑ j ∈ (Finset.univ.erase i).filter (fun j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖),
          charge N • coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1) - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖ +
        ∑ j ∈ (Finset.univ.erase i).filter (fun j => ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))),
          charge N * ‖coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)‖ := by
    intro u i
    have h := trt_force_bound (charge N) hc0 (Finset.univ.erase i)
      (fun j => coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)) (RepulsiveChaos.E f u (particleFlow ζ β u Z i).1)
      (fun j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖) (fun j => ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))) (fun j => not_le.symm)
    rw [hpf u i]
    simp only [Finset.smul_sum] at h ⊢
    exact h
  have hpt : ∀ u, ∑ i : Fin N, ‖CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖ ≤
      ∑ i : Fin N, (‖∑ j ∈ (Finset.univ.erase i).filter (fun j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖),
          charge N • coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1) - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖ +
        ∑ j ∈ (Finset.univ.erase i).filter (fun j => ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))),
          charge N * ‖coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)‖) :=
    fun u => Finset.sum_le_sum (fun i _ => hb u i)
  -- integrability of the far and the near parts
  have hFarI : IntervalIntegrable (fun u : ℝ => ∑ i : Fin N,
      ‖∑ j ∈ (Finset.univ.erase i).filter (fun j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖),
          charge N • coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1) - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
    refine integrable_finsetSum _ fun i _ => ?_
    have hF : ∀ j ∈ Finset.univ.erase i, Continuous fun u =>
        charge N • coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1) := by
      intro j hj
      exact Continuous.const_smul (hKc i j (Finset.ne_of_mem_erase hj).symm) (charge N)
    have hP : ∀ j ∈ Finset.univ.erase i, MeasurableSet {u : ℝ | (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖} := by
      intro j _
      exact measurableSet_le measurable_const (continuous_norm.comp (hxc i j)).measurable
    have hS := trt_integrableOn_filter (E' := Pos) (a := 0) (b := T)
      (fun u j => charge N • coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1))
      (fun u j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖) (Finset.univ.erase i) hF hP
    exact (hS.sub (hEi i).integrableOn_Icc).norm
  have hNearI : IntervalIntegrable (fun u : ℝ => ∑ i : Fin N,
      ∑ j ∈ (Finset.univ.erase i).filter (fun j => ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))),
          charge N * ‖coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)‖) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
    refine integrable_finsetSum _ fun i _ => ?_
    have hF : ∀ j ∈ Finset.univ.erase i, Continuous fun u =>
        charge N * ‖coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)‖ := by
      intro j hj
      exact continuous_const.mul (continuous_norm.comp (hKc i j (Finset.ne_of_mem_erase hj).symm))
    have hP : ∀ j ∈ Finset.univ.erase i, MeasurableSet {u : ℝ | ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))} := by
      intro j _
      exact measurableSet_lt (continuous_norm.comp (hxc i j)).measurable measurable_const
    exact trt_integrableOn_filter (E' := ℝ) (a := 0) (b := T)
      (fun u j => charge N * ‖coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)‖)
      (fun u j => ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))) (Finset.univ.erase i) hF hP
  have hsumI : IntervalIntegrable (fun u => ∑ i : Fin N, ‖CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖) volume 0 T :=
    hcI (continuousOn_finsetSum _ fun i _ => hgI i)
  have hmono : ∫ u in (0:ℝ)..T, ∑ i : Fin N, ‖CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖ ≤
      ∫ u in (0:ℝ)..T, (∑ i : Fin N,
      ‖∑ j ∈ (Finset.univ.erase i).filter (fun j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖),
          charge N • coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1) - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖ +
        ∑ i : Fin N, ∑ j ∈ (Finset.univ.erase i).filter (fun j => ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))),
          charge N * ‖coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)‖) := by
    apply intervalIntegral.integral_mono_on hT.le hsumI
    · exact hFarI.add hNearI
    · intro u _
      rw [← Finset.sum_add_distrib]
      exact hpt u
  rw [intervalIntegral.integral_add hFarI hNearI] at hmono
  have hsumEq : ∑ i : Fin N, (∫ u in (0:ℝ)..T, ‖CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖) = ∫ u in (0:ℝ)..T, ∑ i : Fin N, ‖CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖ :=
    (intervalIntegral.integral_finsetSum (fun i _ => hgII i)).symm
  have hfin : ∑ i : Fin N, (∫ u in (0:ℝ)..T, ‖CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖) ≤
      Cfr * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) + Cnr * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [hsumEq]; linarith [hFar, hNear]
  have hfin2 : (N : ℝ)⁻¹ * (Real.exp ((1 + Cf) * T) * ∑ i : Fin N, ∫ u in (0:ℝ)..T, ‖CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖) ≤
      (N : ℝ)⁻¹ * (Real.exp ((1 + Cf) * T) * (Cfr * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
        Cnr * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfin (Real.exp_pos _).le) (inv_nonneg.2 hNpos.le)
  have hNe : (N : ℝ) ≠ 0 := hNpos.ne'
  calc (N : ℝ)⁻¹ * (Real.exp ((1 + Cf) * T) * ∑ i : Fin N, ∫ u in (0:ℝ)..T, ‖CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i - RepulsiveChaos.E f u (particleFlow ζ β u Z i).1‖)
        ≤ _ := hfin2
    _ = Real.exp ((1 + Cf) * T) * (Cfr + Cnr) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
        field_simp

end ChaosF.Proofs
