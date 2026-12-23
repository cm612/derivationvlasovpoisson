module

public import VPFPChaos.Stops.RelabelAlg

/-! # Relabelling of the regularised process (Q5, part 2)

The process started from the datum framed at label `i` is, pathwise, the process of the datum framed
at label `0`, relabelled by a permutation `π` with `π 0 = i` and translated by a common vector
(`pathwise_relabel`, by the uniqueness argument of `frame_pathwise`). Together with the invariance
of the stop data (`RelabelAlg.lean`) and the invariance of the initial law under relabelling
(`nuH_frame_relabel`, `pi_perm_map`), this gives `E[h ∘ ι] = E[h ∘ castLE]` (`E_relabel`), and hence
`dual_relabel` from `dual_prefix`. -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Stops

/-- The frame of the datum at label `i` is a translate of the frame at label `j`, relabelled
by the identity (only a common shift of positions). -/
theorem thetaInitAt_shift (I : Interaction) (N : ℕ) (i j : Fin N) (z : Config N) (Y B0 : Pos) :
    ∃ a : Pos, ∀ k : Fin N, thetaInitAt I N i z Y B0 k =
      ((thetaInitAt I N j z Y B0 k).1 + a, (thetaInitAt I N j z Y B0 k).2) := by
  unfold thetaInitAt
  by_cases hT : I.geom = .torus
  · exact ⟨0, fun k => by simp [hT]⟩
  · refine ⟨(z j).1 - (z i).1, fun k => ?_⟩
    simp only [if_neg hT]
    refine Prod.ext ?_ rfl
    simp only
    abel

/-- The law `pi_perm_map`: relabelling the noise paths preserves the product Wiener measure. -/
theorem pi_perm_map {N : ℕ} (μ1 : Measure C(ℝ≥0, Pos)) [IsProbabilityMeasure μ1]
    (π : Equiv.Perm (Fin N)) :
    (Measure.pi fun _ : Fin N => μ1).map (permNoise π) = Measure.pi fun _ : Fin N => μ1 := by
  have hm := measurePreserving_piCongrLeft (fun _ : Fin N => μ1) π.symm
  have hfun : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin N => C(ℝ≥0, Pos)) π.symm) =
      permNoise π := by
    funext w j
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, permNoise]
  have hMP : MeasurePreserving (permNoise π) (Measure.pi fun _ : Fin N => μ1)
      (Measure.pi fun _ : Fin N => μ1) := by
    rw [← hfun]; exact hm
  exact hMP.map_eq

/-- **Pathwise relabelling.** Two regular paths (the second started from the relabelled and translated
first datum, driven by the relabelled noise) satisfy `A_t = permShift π a (B_t)` for all `t`:
both sides solve the same integral equations with a Lipschitz force, and uniqueness (`frame_pathwise`)
applies. -/
theorem pathwise_relabel {N : ℕ} {I : Interaction} {Kt : Pos → Pos} {ρ : ℝ}
    (hK : RegKernel I ρ Kt) (π : Equiv.Perm (Fin N)) (a : Pos) (w : Fin N → C(ℝ≥0, Pos))
    {A B : ℝ≥0 → Config N} (hA : Continuous A) (hB : Continuous B)
    (hA0 : A 0 = permShift π a (B 0))
    (hApos : ∀ (t : ℝ≥0) (i : Fin N), (A t i).1 = (A 0 i).1 + ∫ u in (0 : ℝ)..(t : ℝ), (A u.toNNReal i).2)
    (hBpos : ∀ (t : ℝ≥0) (i : Fin N), (B t i).1 = (B 0 i).1 + ∫ u in (0 : ℝ)..(t : ℝ), (B u.toNNReal i).2)
    (hAvel : ∀ (t : ℝ≥0) (i : Fin N), (A t i).2 = (A 0 i).2 +
      (∫ u in (0 : ℝ)..(t : ℝ), forceKt Kt N (A u.toNNReal) i) +
      Real.sqrt (2 * I.σ) • (w (π i) t - w (π i) 0))
    (hBvel : ∀ (t : ℝ≥0) (i : Fin N), (B t i).2 = (B 0 i).2 +
      (∫ u in (0 : ℝ)..(t : ℝ), forceKt Kt N (B u.toNNReal) i) +
      Real.sqrt (2 * I.σ) • (w i t - w i 0))
    (t : ℝ≥0) : A t = permShift π a (B t) := by
  obtain ⟨L, hL⟩ := forceKt_lipschitz hK N
  set Ξ : ℝ≥0 → Config N := fun t => permShift π a (B t) with hΞ_def
  have hΞc : Continuous Ξ := by
    refine continuous_pi fun j => ?_
    show Continuous fun t => ((B t (π j)).1 + a, (B t (π j)).2)
    have hc : Continuous fun t => B t (π j) := (continuous_apply (π j)).comp hB
    exact Continuous.prodMk (hc.fst.add continuous_const) hc.snd
  have hA00 : ∀ i, (A 0 i).1 = (Ξ 0 i).1 ∧ (A 0 i).2 = (Ξ 0 i).2 := fun i => by
    rw [hA0]; exact ⟨rfl, rfl⟩
  have hΞpos : ∀ (t : ℝ≥0) (i : Fin N), (Ξ t i).1 = (Ξ 0 i).1 +
      ∫ u in (0 : ℝ)..(t : ℝ), (Ξ u.toNNReal i).2 := by
    intro t i
    have h := hBpos t (π i)
    show (B t (π i)).1 + a = (B 0 (π i)).1 + a +
      ∫ u in (0 : ℝ)..(t : ℝ), (B u.toNNReal (π i)).2
    rw [h]; abel
  have hpos : ∀ (t : ℝ≥0) (i : Fin N), (A t i).1 - (Ξ t i).1 =
      ∫ u in (0 : ℝ)..(t : ℝ), ((A u.toNNReal i).2 - (Ξ u.toNNReal i).2) := by
    intro t i
    have hint1 : IntervalIntegrable (fun u : ℝ => (A u.toNNReal i).2) volume 0 (t : ℝ) :=
      (continuous_snd.comp ((continuous_apply i).comp (hA.comp continuous_real_toNNReal))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun u : ℝ => (Ξ u.toNNReal i).2) volume 0 (t : ℝ) :=
      (continuous_snd.comp ((continuous_apply i).comp (hΞc.comp continuous_real_toNNReal))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hint1 hint2, hApos t i, hΞpos t i, (hA00 i).1]
    abel
  have hfs : ∀ (u : ℝ≥0) (i : Fin N), forceKt Kt N (Ξ u) i = forceKt Kt N (B u) (π i) :=
    fun u i => forceKt_permShift Kt π a (B u) i
  have hvel : ∀ (t : ℝ≥0) (i : Fin N), (A t i).2 - (Ξ t i).2 =
      ∫ u in (0 : ℝ)..(t : ℝ), (forceKt Kt N (A u.toNNReal) i - forceKt Kt N (Ξ u.toNNReal) i) := by
    intro t i
    have hfc1 : Continuous fun u : ℝ => forceKt Kt N (A u.toNNReal) i :=
      (continuous_apply i).comp (hL.continuous.comp (hA.comp continuous_real_toNNReal))
    have hfc2 : Continuous fun u : ℝ => forceKt Kt N (Ξ u.toNNReal) i :=
      (continuous_apply i).comp (hL.continuous.comp (hΞc.comp continuous_real_toNNReal))
    rw [intervalIntegral.integral_sub (hfc1.intervalIntegrable _ _) (hfc2.intervalIntegrable _ _)]
    simp only [hfs]
    have hΞ2 : (Ξ t i).2 = (B t (π i)).2 := rfl
    have hΞ0 : (Ξ 0 i).2 = (B 0 (π i)).2 := rfl
    rw [hAvel t i, hΞ2, hBvel t (π i), (hA00 i).2, hΞ0]
    abel
  exact frame_pathwise hL hA hΞc hpos hvel t

section relabelE
variable {I : Interaction} (D : ExitData I)

/-- **The relabelled exit integral.** For a permutation `π` with `π (castLE l) = ι l` (so that
`π 0 = ι 0` is the frame of the datum), the exit integral of `h ∘ ι` equals that of `h ∘ castLE`. -/
theorem E_relabel {k : ℕ} (hk : 0 < k) (hkN : k ≤ D.N) (ι : Fin k → Fin D.N)
    (π : Equiv.Perm (Fin D.N)) (hπ : ∀ l, π (Fin.castLE hkN l) = ι l) {t : ℝ≥0}
    {h : (Fin k → Phase) → ℝ≥0∞} (hm : Measurable h) (hinv : ∀ a z, h (translate a z) = h z) :
    D.E t (fun z => h (fun l => z (ι l))) = D.E t (fun z => h (fun l => z (Fin.castLE hkN l))) := by
  classical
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
  -- the integrands at the two points agree a.e.
  have hmeasG : ∀ (t : ℝ≥0) (g : Config D.N → ℝ≥0∞), Measurable g →
      Measurable (fun p : Samp (UH D.N) D.N => if (t : ℝ≥0∞) < D.z1 p then
        ENNReal.ofReal (D.surv t p) * g (D.Zr t p) else 0) := by
    intro t g hg
    refine Measurable.ite (measurableSet_lt measurable_const D.measurable_z1) ?_ measurable_const
    exact (ENNReal.measurable_ofReal.comp (D.measurable_surv t)).mul (hg.comp (hZm t))
  have hgι : Measurable (fun z : Config D.N => h (fun l => z (ι l))) :=
    hm.comp (measurable_pi_iff.2 fun l => measurable_pi_apply (ι l))
  have hgc : Measurable (fun z : Config D.N => h (fun l => z (Fin.castLE hkN l))) :=
    hm.comp (measurable_pi_iff.2 fun l => measurable_pi_apply _)
  have stepA : ∫⁻ p, (if (t : ℝ≥0∞) < D.z1 p then ENNReal.ofReal (D.surv t p) *
      h (fun l => D.Zr t p (ι l)) else 0) ∂D.P =
      ∫⁻ x, (if (t : ℝ≥0∞) < D.z1 (Φ0 x) then ENNReal.ofReal (D.surv t (Φ0 x)) *
        h (fun l => D.Zr t (Φ0 x) (ι l)) else 0) ∂base := by
    rw [← hP0]
    exact lintegral_map (hmeasG t _ hgι) hΦ0
  have stepB : ∫⁻ x, (if (t : ℝ≥0∞) < D.z1 (Φ0 x) then ENNReal.ofReal (D.surv t (Φ0 x)) *
        h (fun l => D.Zr t (Φ0 x) (ι l)) else 0) ∂base =
      ∫⁻ x, (if (t : ℝ≥0∞) < D.z1 (Φ1 x) then ENNReal.ofReal (D.surv t (Φ1 x)) *
        h (fun l => D.Zr t (Φ1 x) (Fin.castLE hkN l)) else 0) ∂base := by
    refine lintegral_congr_ae ?_
    filter_upwards [hrel] with x hx
    obtain ⟨a, ha⟩ := hx
    have hz : D.z1 (Φ1 x) = D.z1 (Φ0 x) :=
      zeta1_permShift D.N I.ε D.A0 D.A D.M I.geom D.Zr (Φ0 x) (Φ1 x) π a rfl ha
    have hs : D.surv t (Φ1 x) = D.surv t (Φ0 x) := by
      unfold ExitData.surv
      rw [Aint_permShift I.ε D.A0 D.A D.M D.Cs D.N I.geom D.Zr t (Φ0 x) (Φ1 x) π a rfl ha]
    have hh : (fun l => D.Zr t (Φ1 x) (Fin.castLE hkN l)) =
        translate a (fun l => D.Zr t (Φ0 x) (ι l)) := by
      funext l
      rw [ha t]
      show ((D.Zr t (Φ0 x) (π (Fin.castLE hkN l))).1 + a, (D.Zr t (Φ0 x) (π (Fin.castLE hkN l))).2) = _
      rw [hπ l]
      rfl
    rw [hz, hs, hh, hinv]
  have stepC : ∫⁻ x, (if (t : ℝ≥0∞) < D.z1 (Φ1 x) then ENNReal.ofReal (D.surv t (Φ1 x)) *
        h (fun l => D.Zr t (Φ1 x) (Fin.castLE hkN l)) else 0) ∂base =
      ∫⁻ p, (if (t : ℝ≥0∞) < D.z1 p then ENNReal.ofReal (D.surv t p) *
        h (fun l => D.Zr t p (Fin.castLE hkN l)) else 0) ∂D.P := by
    rw [← hP1]
    exact (lintegral_map (hmeasG t _ hgc) hΦ1).symm
  unfold ExitData.E
  exact stepA.trans (stepB.trans stepC)

end relabelE


section dualRelabel
variable {I : Interaction} (D : ExitData I)

/-- **Relabelling of the dual bound.** For `ι` injective and `h` translation invariant, the exit
integral of the first `k` labels is bounded by the dual integral over `𝒜_k`. -/
theorem dual_relabel {k : ℕ} (hk : 0 < k) (ι : Fin k → Fin D.N) (hι : Function.Injective ι) {t : ℝ≥0}
    (ht : t ≤ D.T) {h : (Fin k → Phase) → ℝ≥0∞} (hm : Measurable h)
    (hinv : ∀ a z, h (translate a z) = h z) :
    D.E t (fun z => h (fun l => z (ι l))) ≤ ENNReal.ofReal (D.C0 ^ k) ^ (1 / 256 : ℝ) *
      (∫⁻ z in Aset I.ε I.geom D.N D.A k, h z ^ (256 / 255 : ℝ) *
        ENNReal.ofReal (wk I D.N hk D.l0 D.κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ) := by
  have hkN : k ≤ D.N := by
    simpa using Fintype.card_le_of_injective ι hι
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hkN) ι (Fin.castLE_injective hkN) hι
  rw [E_relabel D hk hkN ι π hπ hm hinv]
  exact dual_prefix D hk hkN ht hm

/-- **Removing the potential from the dual weight.** `w_k^{-1/(p-1)} = Ω^{-1/(p-1)} e^{-λH_k/(p-1)}`,
`λ ∈ [λ_0/2, λ_0]` (`0 ≤ t ≤ T`, `κT ≤ log 2`), and `-λH_k ≤ -λ∑|v_i|² + λ B` on a set where
`-(2/N)∑_{i<j} g ≤ B`. Hence for `h` vanishing off such a set `S ⊆ 𝒜_k`:
`E[1_{t<ζ} h(Z∘ι)] ≤ C_0^{k/p} e^{λ_0 B/p} (∫ h^{p'} freeW)^{1/p'}`, with `freeW` a Gaussian in the velocities. -/
theorem dual_free_bound {k : ℕ} (hk : 0 < k) (ι : Fin k → Fin D.N) (hι : Function.Injective ι) {t : ℝ≥0}
    (ht : t ≤ D.T) {h : (Fin k → Phase) → ℝ≥0∞} (hm : Measurable h) (hinv : ∀ a z, h (translate a z) = h z)
    (S : Set (Fin k → Phase)) (hS : S ⊆ Aset I.ε I.geom D.N D.A k) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ S, -(2 / (D.N : ℝ)) * ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤ B)
    (hS0 : ∀ z, z ∉ S → h z = 0) :
    D.E t (fun z => h (fun l => z (ι l))) ≤ ENNReal.ofReal (D.C0 ^ k) ^ (1 / 256 : ℝ) *
      ENNReal.ofReal (Real.exp (D.l0 * B / 256)) *
      (∫⁻ z, h z ^ (256 / 255 : ℝ) * ENNReal.ofReal (freeW I.geom D.l0 hk z)) ^ (255 / 256 : ℝ) := by
  have hdual := dual_relabel D hk ι hι ht hm hinv
  have htR : (t : ℝ) ≤ (D.T : ℝ) := NNReal.coe_le_coe.2 ht
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
  have hkT : D.κ * (t : ℝ) ≤ Real.log 2 := by
    have := mul_le_mul_of_nonneg_left htR D.hκ
    linarith [D.hT]
  have hlam_lo : D.l0 / 2 ≤ lam D.l0 D.κ (t : ℝ) := by
    unfold lam
    have h1 : Real.exp (-Real.log 2) ≤ Real.exp (-D.κ * (t : ℝ)) :=
      Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have h3 : D.l0 * (1 / 2) ≤ D.l0 * Real.exp (-D.κ * (t : ℝ)) :=
      mul_le_mul_of_nonneg_left (h2 ▸ h1) D.hl0.le
    linarith
  have hlam_hi : lam D.l0 D.κ (t : ℝ) ≤ D.l0 := lam_le_l0 D.l0 D.κ (t : ℝ) D.hl0.le D.hκ ht0
  have hlam0 : 0 ≤ lam D.l0 D.κ (t : ℝ) := by linarith [D.hl0]
  have hpt : ∀ z : Fin k → Phase, h z ^ (256 / 255 : ℝ) *
      ENNReal.ofReal (wk I D.N hk D.l0 D.κ t z) ^ (-(1 / 255 : ℝ)) ≤
      ENNReal.ofReal (Real.exp (D.l0 * B / 255)) *
        (h z ^ (256 / 255 : ℝ) * ENNReal.ofReal (freeW I.geom D.l0 hk z)) := by
    intro z
    by_cases hz : z ∈ S
    · have hHk : (∑ i, ‖(z i).2‖ ^ 2) - B ≤ Hk I D.N z := by
        unfold Hk
        linarith [hB z hz]
      have hX : 0 ≤ ∑ i, ‖(z i).2‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hΩ : 0 < omegaFac I.geom hk z := omegaFac_pos I.geom hk z
      have hreal : (wk I D.N hk D.l0 D.κ t z) ^ (-(1 / 255 : ℝ)) ≤
          Real.exp (D.l0 * B / 255) * freeW I.geom D.l0 hk z := by
        have hwk : wk I D.N hk D.l0 D.κ t z =
            omegaFac I.geom hk z * Real.exp (lam D.l0 D.κ (t : ℝ) * Hk I D.N z) := rfl
        have hexp : Real.exp (lam D.l0 D.κ (t : ℝ) * Hk I D.N z * (-(1 / 255 : ℝ))) ≤
            Real.exp (D.l0 * B / 255) *
              Real.exp (-(D.l0 / 2) * ∑ i, ‖(z i).2‖ ^ 2 / 255) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.2
          have hY : ∑ i, ‖(z i).2‖ ^ 2 / 255 = (∑ i, ‖(z i).2‖ ^ 2) / 255 :=
            (Finset.sum_div _ _ _).symm
          rw [hY]
          have e1 : lam D.l0 D.κ (t : ℝ) * ((∑ i, ‖(z i).2‖ ^ 2) - B) ≤
              lam D.l0 D.κ (t : ℝ) * Hk I D.N z :=
            mul_le_mul_of_nonneg_left hHk hlam0
          have e2 : D.l0 / 2 * (∑ i, ‖(z i).2‖ ^ 2) ≤
              lam D.l0 D.κ (t : ℝ) * (∑ i, ‖(z i).2‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hlam_lo hX
          have e3 : lam D.l0 D.κ (t : ℝ) * B ≤ D.l0 * B :=
            mul_le_mul_of_nonneg_right hlam_hi hB0
          nlinarith
        unfold freeW
        rw [hwk, Real.mul_rpow hΩ.le (Real.exp_pos _).le, ← Real.exp_mul]
        calc omegaFac I.geom hk z ^ (-(1 / 255 : ℝ)) *
              Real.exp (lam D.l0 D.κ (t : ℝ) * Hk I D.N z * (-(1 / 255 : ℝ)))
            ≤ omegaFac I.geom hk z ^ (-(1 / 255 : ℝ)) *
              (Real.exp (D.l0 * B / 255) * Real.exp (-(D.l0 / 2) * ∑ i, ‖(z i).2‖ ^ 2 / 255)) :=
              mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hΩ.le _)
          _ = Real.exp (D.l0 * B / 255) *
              (omegaFac I.geom hk z ^ (-(1 / 255 : ℝ)) *
                Real.exp (-(D.l0 / 2) * ∑ i, ‖(z i).2‖ ^ 2 / 255)) := by ring
      calc h z ^ (256 / 255 : ℝ) * ENNReal.ofReal (wk I D.N hk D.l0 D.κ t z) ^ (-(1 / 255 : ℝ))
          = h z ^ (256 / 255 : ℝ) * ENNReal.ofReal ((wk I D.N hk D.l0 D.κ t z) ^ (-(1 / 255 : ℝ))) := by
            rw [ENNReal.ofReal_rpow_of_pos (wk_pos I D.N hk D.l0 D.κ (t : ℝ) z)]
        _ ≤ h z ^ (256 / 255 : ℝ) * ENNReal.ofReal (Real.exp (D.l0 * B / 255) * freeW I.geom D.l0 hk z) :=
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hreal) zero_le
        _ = ENNReal.ofReal (Real.exp (D.l0 * B / 255)) *
            (h z ^ (256 / 255 : ℝ) * ENNReal.ofReal (freeW I.geom D.l0 hk z)) := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
    · have hz0 : h z = 0 := hS0 z hz
      rw [hz0, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
      exact zero_le
  have hint : (∫⁻ z in Aset I.ε I.geom D.N D.A k, h z ^ (256 / 255 : ℝ) *
      ENNReal.ofReal (wk I D.N hk D.l0 D.κ t z) ^ (-(1 / 255 : ℝ))) ≤
      ENNReal.ofReal (Real.exp (D.l0 * B / 255)) *
        ∫⁻ z, h z ^ (256 / 255 : ℝ) * ENNReal.ofReal (freeW I.geom D.l0 hk z) := by
    calc _ ≤ ∫⁻ z, h z ^ (256 / 255 : ℝ) * ENNReal.ofReal (wk I D.N hk D.l0 D.κ t z) ^ (-(1 / 255 : ℝ)) :=
          setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (D.l0 * B / 255)) *
            (h z ^ (256 / 255 : ℝ) * ENNReal.ofReal (freeW I.geom D.l0 hk z)) := lintegral_mono hpt
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hfin : (ENNReal.ofReal (Real.exp (D.l0 * B / 255)) *
      ∫⁻ z, h z ^ (256 / 255 : ℝ) * ENNReal.ofReal (freeW I.geom D.l0 hk z)) ^ (255 / 256 : ℝ) =
      ENNReal.ofReal (Real.exp (D.l0 * B / 256)) *
        (∫⁻ z, h z ^ (256 / 255 : ℝ) * ENNReal.ofReal (freeW I.geom D.l0 hk z)) ^ (255 / 256 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),
      ← Real.exp_mul, show D.l0 * B / 255 * (255 / 256 : ℝ) = D.l0 * B / 256 by ring]
  calc _ ≤ ENNReal.ofReal (D.C0 ^ k) ^ (1 / 256 : ℝ) *
        (∫⁻ z in Aset I.ε I.geom D.N D.A k, h z ^ (256 / 255 : ℝ) *
          ENNReal.ofReal (wk I D.N hk D.l0 D.κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ) := hdual
    _ ≤ ENNReal.ofReal (D.C0 ^ k) ^ (1 / 256 : ℝ) *
        (ENNReal.ofReal (Real.exp (D.l0 * B / 255)) *
          ∫⁻ z, h z ^ (256 / 255 : ℝ) * ENNReal.ofReal (freeW I.geom D.l0 hk z)) ^ (255 / 256 : ℝ) := by
        gcongr
    _ = _ := by rw [hfin, mul_assoc]

end dualRelabel

end VPFPChaos.Stops
