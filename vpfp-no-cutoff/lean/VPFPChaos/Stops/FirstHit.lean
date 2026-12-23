module

public import VPFPChaos.Stops.Relabel
public import VPFPChaos.Stops.FirstTest
public import VPFPChaos.Stops.HitSign
public import VPFPChaos.Stops.Reductions

/-! # The first hit: relabelling of exit masses, the lower bound at a hit, and the speed
before an exit (section B of the first-approach plan). -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Stops

variable {I : Interaction}

/-- The survival weight at a fixed time is jointly measurable with the time and the sample. -/
theorem exit_surv_joint (D : ExitData I) :
    Measurable fun q : ℝ≥0 × Samp (UH D.N) D.N => D.surv q.1 q.2 := by
  have hstop := isStopTime_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr D.hZ.cont D.hZ.adapted
  have hA : Measurable fun q : ℝ≥0 × Samp (UH D.N) D.N =>
      Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr q.1 q.2 :=
    measurable_uncurry_of_continuous_of_measurable
      (fun p => Aint_continuous_time D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr D.hZ.cont p)
      (fun t => (Aint_adapted D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.hZ.cont D.hZ.adapted hstop t).mono
        (filt_le t) le_rfl)
  exact Real.continuous_exp.measurable.comp hA.neg

/-- The survival weight at a random time `τ x` along a path `φ x` is measurable. -/
theorem exit_surv_comp (D : ExitData I) {X : Type*} [MeasurableSpace X] (τ : X → ℝ≥0)
    (hτ : Measurable τ) (φ : X → Samp (UH D.N) D.N) (hφ : Measurable φ) :
    Measurable fun x => D.surv (τ x) (φ x) := by
  have h := (exit_surv_joint D).comp (hτ.prodMk hφ)
  exact h

/-- **Relabelling of an exit mass.** Proof: as `E_relabel`, with the time `t` replaced by the time
`ζ_1 ∧ T` (which is itself invariant, `zeta1_permShift`). -/
theorem exitMass_relabel (D : ExitData I) {k : ℕ} (hk : 0 < k) (hkN : k ≤ D.N) (ι : Fin k → Fin D.N)
    (hι : Function.Injective ι) {F : (Fin k → Phase) → Prop} (hF : MeasurableSet {w | F w})
    (hinv : ∀ a w, F (translate a w) ↔ F w) :
    D.exitMass (fun _ z => F (fun l => z (ι l))) = D.exitMass (fun _ z => F (fun l => z (Fin.castLE hkN l))) := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hkN) ι (Fin.castLE_injective hkN) hι
  haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (initialMeasure D.fIn) := initialMeasure_isProb D.fIn D.hf.2.2.2.2.1
  -- the frame label of the datum and the base space
  have hπi : π (i0 D.N) = ι ⟨0, hk⟩ := by
    have e : Fin.castLE hkN ⟨0, hk⟩ = i0 D.N := Fin.ext rfl
    rw [← e, hπ]
  set i : Fin D.N := ι ⟨0, hk⟩ with hi
  let ρq : Measure (Config D.N × (Pos × Pos)) :=
    ((Measure.pi fun _ : Fin D.N => initialMeasure D.fIn).restrict
      {z : Config D.N | ∀ j, ‖(z j).1‖ ≤ D.ρ0}).prod (unifBall.prod unifBall)
  let base : Measure ((Config D.N × (Pos × Pos)) × (Fin D.N → C(ℝ≥0, Pos))) :=
    ρq.prod (Measure.pi fun _ : Fin D.N => D.W)
  let f0 : Config D.N × (Pos × Pos) → UH D.N := fun q =>
    (thetaInitAt I D.N (i0 D.N) q.1 q.2.1 q.2.2, B0eff I.geom q.2.2)
  let fi : Config D.N × (Pos × Pos) → UH D.N := fun q =>
    (thetaInitAt I D.N i q.1 q.2.1 q.2.2, B0eff I.geom q.2.2)
  let R : UH D.N → UH D.N := fun u => ((fun j => u.1 (π j)), u.2)
  let Φ0 : (Config D.N × (Pos × Pos)) × (Fin D.N → C(ℝ≥0, Pos)) → Samp (UH D.N) D.N :=
    fun x => (f0 x.1, x.2)
  let Φ1 : (Config D.N × (Pos × Pos)) × (Fin D.N → C(ℝ≥0, Pos)) → Samp (UH D.N) D.N :=
    fun x => (R (fi x.1), permNoise π x.2)
  have hf0 : Measurable f0 :=
    (measurable_thetaInitAt I D.N (i0 D.N)).prodMk ((measurable_B0eff I.geom).comp (measurable_snd.comp measurable_snd))
  have hfi : Measurable fi :=
    (measurable_thetaInitAt I D.N i).prodMk ((measurable_B0eff I.geom).comp (measurable_snd.comp measurable_snd))
  have hR : Measurable R :=
    (measurable_pi_iff.2 fun j => (measurable_pi_apply (π j)).comp measurable_fst).prodMk measurable_snd
  have hΦ0 : Measurable Φ0 := (hf0.comp measurable_fst).prodMk measurable_snd
  have hΦ1 : Measurable Φ1 := (hR.comp (hfi.comp measurable_fst)).prodMk
    (measurable_pi_iff.2 fun j => (measurable_pi_apply (π j)).comp measurable_snd)
  -- the two push-forwards of the base measure are the law `P`
  have hP0 : base.map Φ0 = D.P := by
    have hfmap : ρq.map f0 = D.ν := by
      show ρq.map f0 = nuH I D.N (Measure.pi fun _ : Fin D.N => initialMeasure D.fIn) D.ρ0
      rw [nuH_eq_nuHAt]; rfl
    have e : Φ0 = Prod.map f0 id := rfl
    rw [e, show base = ρq.prod (Measure.pi fun _ : Fin D.N => D.W) from rfl,
      ← Measure.map_prod_map _ _ hf0 measurable_id, Measure.map_id, hfmap]
    rfl
  have hP1 : base.map Φ1 = D.P := by
    have hgmap : ρq.map (R ∘ fi) = D.ν := by
      rw [← Measure.map_map hR hfi]
      show (nuHAt I D.N i (Measure.pi fun _ : Fin D.N => initialMeasure D.fIn) D.ρ0).map R = _
      exact nuH_frame_relabel I D.N (initialMeasure D.fIn) D.ρ0 i π hπi
    have e : Φ1 = Prod.map (R ∘ fi) (permNoise π) := rfl
    rw [e, show base = ρq.prod (Measure.pi fun _ : Fin D.N => D.W) from rfl,
      ← Measure.map_prod_map _ _ (hR.comp hfi)
        (show Measurable (permNoise π) from measurable_pi_iff.2 fun j => measurable_pi_apply (π j)),
      pi_perm_map D.W π, hgmap]
    rfl
  have hZm : ∀ s : ℝ≥0, Measurable (D.Zr s) := fun s => (D.hZ.adapted s).mono (filt_le s) le_rfl
  -- the relabelled point satisfies the same regularised equations, a.e. under the base measure
  have hrel : ∀ᵐ x ∂base, ∃ a : Pos, ∀ s : ℝ≥0, D.Zr s (Φ1 x) = permShift π a (D.Zr s (Φ0 x)) := by
    have q0 : ∀ᵐ p ∂(base.map Φ0), ∀ (s : ℝ≥0) (j : Fin D.N), (D.Zr s p j).1 =
        (D.Zr 0 p j).1 + ∫ u in (0 : ℝ)..(s : ℝ), (D.Zr u.toNNReal p j).2 := by
      rw [hP0]; exact D.hZ.position
    have v0 : ∀ᵐ p ∂(base.map Φ0), ∀ (s : ℝ≥0) (j : Fin D.N), (D.Zr s p j).2 =
        (D.Zr 0 p j).2 + (∫ u in (0 : ℝ)..(s : ℝ), forceKt D.Kt D.N (D.Zr u.toNNReal p) j) +
          Real.sqrt (2 * I.σ) • (p.2 j s - p.2 j 0) := by
      rw [hP0]; exact D.hZ.velocity
    have q1 : ∀ᵐ p ∂(base.map Φ1), ∀ (s : ℝ≥0) (j : Fin D.N), (D.Zr s p j).1 =
        (D.Zr 0 p j).1 + ∫ u in (0 : ℝ)..(s : ℝ), (D.Zr u.toNNReal p j).2 := by
      rw [hP1]; exact D.hZ.position
    have v1 : ∀ᵐ p ∂(base.map Φ1), ∀ (s : ℝ≥0) (j : Fin D.N), (D.Zr s p j).2 =
        (D.Zr 0 p j).2 + (∫ u in (0 : ℝ)..(s : ℝ), forceKt D.Kt D.N (D.Zr u.toNNReal p) j) +
          Real.sqrt (2 * I.σ) • (p.2 j s - p.2 j 0) := by
      rw [hP1]; exact D.hZ.velocity
    filter_upwards [ae_of_ae_map hΦ0.aemeasurable q0, ae_of_ae_map hΦ0.aemeasurable v0,
      ae_of_ae_map hΦ1.aemeasurable q1, ae_of_ae_map hΦ1.aemeasurable v1] with x q0x v0x q1x v1x
    obtain ⟨a, ha⟩ := thetaInitAt_shift I D.N i (i0 D.N) x.1.1 x.1.2.1 x.1.2.2
    refine ⟨a, fun s => ?_⟩
    refine pathwise_relabel D.hK π a x.2 (A := fun t => D.Zr t (Φ1 x)) (B := fun t => D.Zr t (Φ0 x))
      (D.hZ.cont _) (D.hZ.cont _) ?_ (fun t j => q1x t j) (fun t j => q0x t j)
      (fun t j => v1x t j) (fun t j => v0x t j) s
    rw [D.hZ.start (Φ1 x), D.hZ.start (Φ0 x)]
    show (Φ1 x).1.1 = permShift π a (Φ0 x).1.1
    funext j
    exact ha (π j)
  -- the exit integrands of the two labellings
  have hZ0 : Measurable (D.Zr 0) := (D.hZ.adapted 0).mono (filt_le 0) le_rfl
  have hZj : Measurable fun q : ℝ≥0 × Samp (UH D.N) D.N => D.Zr q.1 q.2 :=
    measurable_zr_joint D.N D.Zr D.hZ.cont D.hZ.adapted
  have hZζ : Measurable fun p : Samp (UH D.N) D.N => D.Zr (D.z1 p).toNNReal p :=
    hZj.comp ((ENNReal.measurable_toNNReal.comp D.measurable_z1).prodMk measurable_id)
  have hSζ : Measurable fun p : Samp (UH D.N) D.N => D.surv (D.z1 p).toNNReal p :=
    exit_surv_comp D (fun p => (D.z1 p).toNNReal) (ENNReal.measurable_toNNReal.comp D.measurable_z1)
      (fun p => p) measurable_id
  have hWm : ∀ j : Fin k → Fin D.N, Measurable (fun p : Samp (UH D.N) D.N =>
      if D.z1 p ≤ (D.T : ℝ≥0∞) ∧ ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) ∧
          F (fun l => D.Zr (D.z1 p).toNNReal p (j l))
        then ENNReal.ofReal (D.surv (D.z1 p).toNNReal p) else 0) := by
    intro j
    have hmap : Measurable fun p : Samp (UH D.N) D.N => (fun l => D.Zr (D.z1 p).toNNReal p (j l)) :=
      measurable_pi_iff.2 fun l => (measurable_pi_apply (j l)).comp hZζ
    have hS : MeasurableSet {p : Samp (UH D.N) D.N | D.z1 p ≤ (D.T : ℝ≥0∞) ∧
        ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) ∧ F (fun l => D.Zr (D.z1 p).toNNReal p (j l))} :=
      (measurableSet_le D.measurable_z1 measurable_const).inter
        ((hZ0 (measurableSet_Disc I.geom D.N D.A0).compl).inter (hF.preimage hmap))
    exact Measurable.ite hS (ENNReal.measurable_ofReal.comp hSζ) measurable_const
  set Wι : Samp (UH D.N) D.N → ℝ≥0∞ := fun p =>
    if D.z1 p ≤ (D.T : ℝ≥0∞) ∧ ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) ∧ F (fun l => D.Zr (D.z1 p).toNNReal p (ι l))
      then ENNReal.ofReal (D.surv (D.z1 p).toNNReal p) else 0 with hWι
  set Wc : Samp (UH D.N) D.N → ℝ≥0∞ := fun p =>
    if D.z1 p ≤ (D.T : ℝ≥0∞) ∧ ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) ∧
        F (fun l => D.Zr (D.z1 p).toNNReal p (Fin.castLE hkN l))
      then ENNReal.ofReal (D.surv (D.z1 p).toNNReal p) else 0 with hWc
  have hunf : D.exitMass (fun _ z => F (fun l => z (ι l))) = ∫⁻ p, Wι p ∂D.P := rfl
  have hunfc : D.exitMass (fun _ z => F (fun l => z (Fin.castLE hkN l))) = ∫⁻ p, Wc p ∂D.P := rfl
  have stepA : ∫⁻ p, Wι p ∂D.P = ∫⁻ x, Wι (Φ0 x) ∂base := by
    rw [← hP0]
    exact lintegral_map (hWm ι) hΦ0
  have stepB : ∫⁻ x, Wι (Φ0 x) ∂base = ∫⁻ x, Wc (Φ1 x) ∂base := by
    refine lintegral_congr_ae ?_
    filter_upwards [hrel] with x hx
    obtain ⟨a, ha⟩ := hx
    have hz : D.z1 (Φ1 x) = D.z1 (Φ0 x) :=
      zeta1_permShift D.N I.ε D.A0 D.A D.M I.geom D.Zr (Φ0 x) (Φ1 x) π a rfl ha
    have hs : D.surv (D.z1 (Φ0 x)).toNNReal (Φ1 x) = D.surv (D.z1 (Φ0 x)).toNNReal (Φ0 x) := by
      unfold ExitData.surv
      rw [Aint_permShift I.ε D.A0 D.A D.M D.Cs D.N I.geom D.Zr (D.z1 (Φ0 x)).toNNReal (Φ0 x) (Φ1 x) π a rfl ha]
    have hdisc : Disc I.geom D.N D.A0 (D.Zr 0 (Φ1 x)) ↔ Disc I.geom D.N D.A0 (D.Zr 0 (Φ0 x)) := by
      rw [ha 0, disc_permShift]
    have hFc : ∀ s : ℝ≥0, (fun l => D.Zr s (Φ1 x) (Fin.castLE hkN l))
        = translate a (fun l => D.Zr s (Φ0 x) (ι l)) := by
      intro s
      funext l
      rw [ha s]
      show ((D.Zr s (Φ0 x) (π (Fin.castLE hkN l))).1 + a, (D.Zr s (Φ0 x) (π (Fin.castLE hkN l))).2) = _
      rw [hπ l]
      rfl
    have hFiff : F (fun l => D.Zr (D.z1 (Φ0 x)).toNNReal (Φ1 x) (Fin.castLE hkN l)) ↔
        F (fun l => D.Zr (D.z1 (Φ0 x)).toNNReal (Φ0 x) (ι l)) := by
      rw [hFc]
      exact hinv a _
    have hcond : (D.z1 (Φ0 x) ≤ (D.T : ℝ≥0∞) ∧ ¬ Disc I.geom D.N D.A0 (D.Zr 0 (Φ0 x)) ∧
        F (fun l => D.Zr (D.z1 (Φ0 x)).toNNReal (Φ0 x) (ι l))) ↔
        (D.z1 (Φ0 x) ≤ (D.T : ℝ≥0∞) ∧ ¬ Disc I.geom D.N D.A0 (D.Zr 0 (Φ1 x)) ∧
        F (fun l => D.Zr (D.z1 (Φ0 x)).toNNReal (Φ1 x) (Fin.castLE hkN l))) :=
      and_congr Iff.rfl (and_congr (not_congr hdisc.symm) hFiff.symm)
    simp only [hWι, hWc]
    rw [hz, hs]
    by_cases hc : D.z1 (Φ0 x) ≤ (D.T : ℝ≥0∞) ∧ ¬ Disc I.geom D.N D.A0 (D.Zr 0 (Φ0 x)) ∧
        F (fun l => D.Zr (D.z1 (Φ0 x)).toNNReal (Φ0 x) (ι l))
    · rw [if_pos hc, if_pos (hcond.1 hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hcond.2 h))]
  have stepC : ∫⁻ x, Wc (Φ1 x) ∂base = ∫⁻ p, Wc p ∂D.P := by
    rw [← hP1]
    exact (lintegral_map (hWm (Fin.castLE hkN)) hΦ1).symm
  rw [hunf, hunfc]
  exact stepA.trans (stepB.trans stepC)

/-- **Speed before the exit.** Before `ζ_1` every pair of relative velocities is below `2 M √L`
(the second clause of `Good`; the common shift `B_0` cancels). Proof: as `mu_supported`. -/
theorem mu_speed (D : ExitData I) {k : ℕ} (hk : k ≤ D.N) {t : ℝ≥0} (ht : t ≤ D.T) (i j : Fin k) :
    ∀ᵐ w ∂(D.mu hk t), ‖(w i).2 - (w j).2‖ < 2 * D.M * Real.sqrt (Lg D.N) := by
  have hZkm := Zk_measurable (N := D.N) (ε := I.ε) (A0 := D.A0) (A := D.A) (M := D.M) (G := I.geom)
    (Zr := D.Zr) D.hZ.cont D.hZ.adapted hk t
  have hf : Measurable fun w : Fin k → Phase => ‖(w i).2 - (w j).2‖ := by
    fun_prop
  have hS : MeasurableSet {w : Fin k → Phase | ¬ (‖(w i).2 - (w j).2‖ < 2 * D.M * Real.sqrt (Lg D.N))} :=
    (measurableSet_lt hf measurable_const).compl
  rw [ae_iff]
  unfold ExitData.mu muK survMeasure
  rw [Measure.map_apply hZkm hS, withDensity_apply _ (hZkm hS)]
  have hzero : ∀ p ∈ (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr hk t) ⁻¹' {w : Fin k → Phase |
      ¬ (‖(w i).2 - (w j).2‖ < 2 * D.M * Real.sqrt (Lg D.N))},
      ENNReal.ofReal (if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p
        then Real.exp (-Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t p) else 0) = 0 := by
    intro p hp
    have hnot : ¬ ((t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p) := by
      intro hlt
      apply hp
      have hG := good_of_lt_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p t hlt
      have h1 := hG.2.1 (Fin.castLE hk i)
      have h2 := hG.2.1 (Fin.castLE hk j)
      rw [Zk_eq_of_lt D hk p hlt]
      show ‖(D.Zr t p (Fin.castLE hk i)).2 - (D.Zr t p (Fin.castLE hk j)).2‖ < _
      have hsplit : (D.Zr t p (Fin.castLE hk i)).2 - (D.Zr t p (Fin.castLE hk j)).2 =
          ((D.Zr t p (Fin.castLE hk i)).2 - B0eff I.geom p.1.2) -
            ((D.Zr t p (Fin.castLE hk j)).2 - B0eff I.geom p.1.2) := by abel
      rw [hsplit]
      calc ‖((D.Zr t p (Fin.castLE hk i)).2 - B0eff I.geom p.1.2) -
            ((D.Zr t p (Fin.castLE hk j)).2 - B0eff I.geom p.1.2)‖
          ≤ ‖(D.Zr t p (Fin.castLE hk i)).2 - B0eff I.geom p.1.2‖ +
              ‖(D.Zr t p (Fin.castLE hk j)).2 - B0eff I.geom p.1.2‖ := norm_sub_le _ _
        _ < D.M * Real.sqrt (Lg D.N) + D.M * Real.sqrt (Lg D.N) := add_lt_add h1 h2
        _ = 2 * D.M * Real.sqrt (Lg D.N) := by ring
    simp [hnot]
  rw [setLIntegral_congr_fun (hZkm hS) hzero]
  simp


/-! ### The lower bound at a hit -/

theorem rStarE_neg (N : ℕ) : rStarE N (-1) = VPFPChaos.rStar N := by
  unfold rStarE
  rw [if_neg (by norm_num)]
  rfl

theorem inv_lt_half_of_three (N : ℕ) (hN : 3 ≤ N) : (N : ℝ)⁻¹ < 1 / 2 := by
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  calc (N : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
    _ < 1 / 2 := by norm_num

/-- The stop `ζ_1 ≤ T` freezes the clock: `A_T = A_{ζ_1}`. -/
theorem aint_stop_eq (D : ExitData I) (p : Samp (UH D.N) D.N) (ht : D.z1 p ≤ (D.T : ℝ≥0∞)) :
    Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.T p =
      Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr (D.z1 p).toNNReal p :=
  Aint_eq_stop D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr D.hZ.cont p ht

/-- The first `k` particles at time `T` are those at the stop `ζ_1 ≤ T`. -/
theorem Zk_eq_of_le (D : ExitData I) {k : ℕ} (hk : k ≤ D.N) (p : Samp (UH D.N) D.N)
    (ht : D.z1 p ≤ (D.T : ℝ≥0∞)) :
    Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr hk D.T p = fun i => D.Zr (D.z1 p).toNNReal p (Fin.castLE hk i) := by
  funext i
  have ht' : zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p ≤ (D.T : ℝ≥0∞) := ht
  have hst : stopT (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p) D.T = (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p).toNNReal := by
    unfold stopT
    rw [min_eq_right ht']
  unfold Zk
  rw [hst]
  rfl

/-- At a hit, the test function is bounded below: `phiCut = Φ` there, and `perSum` keeps only the
term at the lattice representative `y`. -/
theorem psiPair_hit_lower {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ}
    (h : IsAngular I N M l0 C Φ) (w : Fin 2 → Phase) {y : Pos} (hy : y ∈ I.geom.periods)
    (hr : ‖(w 0).1 - (w 1).1 - y‖ = VPFPChaos.rStar N) (hlt : ‖(w 0).1 - (w 1).1 - y‖ < 1 / 2)
    (hin : inner ℝ ((w 0).1 - (w 1).1 - y) ((w 0).2 - (w 1).2) ≤ 0)
    (hv : ‖(w 0).2 - (w 1).2‖ ≤ 2 * M * Real.sqrt (Lg N)) :
    Real.exp (-4 * M ^ 2) / 2 ≤ psiPair I N M Φ w := by
  have hs : ∀ z u : Pos, 1 / 8 < ‖z‖ → phiCut N M Φ z u = 0 :=
    fun z u hz => phiCut_supp h z u hz
  unfold psiPair relOf
  rw [perSum_eq (h := fun q : Phase => phiCut N M Φ q.1 q.2) I.geom hs hy hlt]
  show Real.exp (-4 * M ^ 2) / 2 ≤ phiCut N M Φ _ _
  have hz : VPFPChaos.rStar N ≤ ‖(w 0).1 - (w 1).1 - y‖ := hr.ge
  have hu : ‖(w 0).2 - (w 1).2‖ ≤ velU N M := by
    unfold velU
    linarith
  rw [phiCut_eq hN hM hz hu]
  exact h.lower _ _ hr hin hv

/-- **Lower bound at a hit.** -/
theorem hit_lower (hε : I.ε = -1) : ∃ N0 : ℕ, ∀ (D : ExitData I) (h2 : 2 ≤ D.N), N0 ≤ D.N → ∀ (C : ℝ) (Φ : Pos → Pos → ℝ),
    IsAngular I D.N D.M D.l0 C Φ →
    ENNReal.ofReal (Real.exp (-4 * D.M ^ 2) / 2) * D.exitMass (fun _ z =>
        rd I.geom (z (Fin.castLE h2 0)).1 (z (Fin.castLE h2 1)).1 ≤ rStarE D.N I.ε) ≤
      ENNReal.ofReal (∫ p in {p | 0 < D.z1 p}, Real.exp (-Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.T p) *
        psiPair I D.N D.M Φ (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 D.T p) ∂D.P) := by
  obtain ⟨Nh, hh⟩ := hit_sign (I := I)
  refine ⟨max 3 Nh, fun D h2 hN C Φ hang => ?_⟩
  have h3 : 3 ≤ D.N := (le_max_left _ _).trans hN
  have hNh : Nh ≤ D.N := (le_max_right _ _).trans hN
  have hA := hh D hNh
  obtain ⟨K, hK⟩ := psiPair_C3b (I := I) h3 D.hM hang
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK.bound0 0)
  set S : Set (Samp (UH D.N) D.N) := {p | 0 < D.z1 p} with hS
  set g : Samp (UH D.N) D.N → ℝ := fun p => Real.exp (-Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.T p) *
    psiPair I D.N D.M Φ (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 D.T p) with hg
  set G : Samp (UH D.N) D.N → ℝ := S.indicator g with hG
  show _ ≤ ENNReal.ofReal (∫ p in S, g p ∂D.P)
  have hSm : MeasurableSet S := measurableSet_lt measurable_const D.measurable_z1
  have hpsim : Measurable fun p : Samp (UH D.N) D.N =>
      psiPair I D.N D.M Φ (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 D.T p) :=
    hK.contDiff.continuous.measurable.comp (Zk_measurable (N := D.N) (ε := I.ε) (A0 := D.A0) (A := D.A)
      (M := D.M) (G := I.geom) (Zr := D.Zr) D.hZ.cont D.hZ.adapted h2 D.T)
  have hgm : Measurable g := (D.measurable_surv D.T).mul hpsim
  have hGm : Measurable G := hgm.indicator hSm
  have hexp : ∀ p : Samp (UH D.N) D.N, 0 ≤ Real.exp (-Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.T p) ∧
      Real.exp (-Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.T p) ≤ 1 := fun p =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by
      linarith [Aint_nonneg' D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr D.T p])⟩
  have hgb : ∀ p, 0 ≤ g p ∧ g p ≤ K := by
    intro p
    have hb0 := psiPair_nonneg hang (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 D.T p)
    have hbK : psiPair I D.N D.M Φ (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 D.T p) ≤ K :=
      (le_abs_self _).trans (hK.bound0 _)
    obtain ⟨he0, he1⟩ := hexp p
    exact ⟨mul_nonneg he0 hb0, (mul_le_of_le_one_left hb0 he1).trans hbK⟩
  have hG01 : ∀ p, 0 ≤ G p ∧ G p ≤ K := by
    intro p
    by_cases hp : p ∈ S
    · rw [hG, Set.indicator_apply, if_pos hp]
      exact hgb p
    · rw [hG, Set.indicator_apply, if_neg hp]
      exact ⟨le_rfl, hK0⟩
  have hGi : Integrable G D.P :=
    (integrable_const K).mono' hGm.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG01 p).1]
      exact (hG01 p).2)
  have hint : ∫ p in S, g p ∂D.P = ∫ p, G p ∂D.P := (MeasureTheory.integral_indicator hSm).symm
  have hRHS : ENNReal.ofReal (∫ p in S, g p ∂D.P) = ∫⁻ p, ENNReal.ofReal (G p) ∂D.P := by
    rw [hint]
    exact ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ fun p => (hG01 p).1)
  rw [hRHS, ExitData.exitMass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hA] with p hp
  split_ifs with hc
  · have hne : Fin.castLE h2 0 ≠ Fin.castLE h2 1 := by
      intro h
      have := congrArg Fin.val h
      simp at this
    obtain ⟨hpos, y, hy, hnorm, hin, hv⟩ := hp hc.1 hc.2.1 (Fin.castLE h2 0) (Fin.castLE h2 1) hne hc.2.2
    have hG' : G p = g p := by
      rw [hG, Set.indicator_of_mem (show p ∈ S from hpos)]
    have hnorm' := hnorm
    rw [hε] at hnorm'
    have hr' := hnorm'.trans (rStarE_neg D.N)
    have hlt : ‖(D.Zr (D.z1 p).toNNReal p (Fin.castLE h2 0)).1 - (D.Zr (D.z1 p).toNNReal p (Fin.castLE h2 1)).1 - y‖
        < 1 / 2 := by
      rw [hnorm, hε, rStarE_neg]
      rw [← hr']
      rw [hnorm]
      exact (rStarE_le_inv D.N h3 _).trans_lt (inv_lt_half_of_three D.N h3) |>.trans_le' le_rfl
    have hpsi := psiPair_hit_lower h3 D.hM hang (w := fun i => D.Zr (D.z1 p).toNNReal p (Fin.castLE h2 i))
      hy hr' hlt hin hv
    rw [hG', hg]
    simp only
    rw [aint_stop_eq D p hc.1, Zk_eq_of_le D h2 p hc.1, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ Real.exp (-4 * D.M ^ 2) / 2)]
    apply ENNReal.ofReal_le_ofReal
    have ha0 : 0 ≤ D.surv (D.z1 p).toNNReal p := (Real.exp_pos _).le
    calc Real.exp (-4 * D.M ^ 2) / 2 * D.surv (D.z1 p).toNNReal p
        = D.surv (D.z1 p).toNNReal p * (Real.exp (-4 * D.M ^ 2) / 2) := mul_comm _ _
      _ ≤ D.surv (D.z1 p).toNNReal p * psiPair I D.N D.M Φ (fun i => D.Zr (D.z1 p).toNNReal p (Fin.castLE h2 i)) :=
          mul_le_mul_of_nonneg_left hpsi ha0
  · rw [mul_zero]
    exact zero_le

end VPFPChaos.Stops
