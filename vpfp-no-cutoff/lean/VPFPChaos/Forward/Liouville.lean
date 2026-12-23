module

public import VPFPChaos.Forward.Defs
public import VPFPChaos.Infra.ODE.Measurability
public import VPFPChaos.Infra.ODE.Uniqueness
public import VPFPChaos.Infra.ODE.Antilip
public import CoulombCutoff.Infra.Flow.Liouville

/-!
# Volume preservation and reversal of the regularised path
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

section liouville

variable (I : Interaction) {N : ℕ} {ρ : ℝ}

/-- A regularised path is a translated Hamiltonian flow. Thus no
differentiation with respect to the initial condition is required. -/
theorem Phi_measurePreserving (hρ : 0 < ρ) (w : Fin N → C(ℝ≥0, Pos)) (r : ℝ≥0) :
    MeasurePreserving (Phi I N ρ w r) (volume : Measure (Config N)) volume := by
  obtain ⟨L,hF⟩ := forceReg_lipschitz (N := N) I hρ
  let E := Fin N → Pos
  let c := Real.sqrt (2 * I.σ)
  let F := forceReg I N ρ
  let e := MeasurableEquiv.arrowProdEquivProdArrow Pos Pos (Fin N)
  have hmp : MeasurePreserving e (volume : Measure (Config N)) (volume : Measure (E × E)) :=
    measurePreserving_arrowProdEquivProdArrow Pos Pos (Fin N) (fun _ => volume) (fun _ => volume)
  have hmp' : MeasurePreserving e.symm (volume : Measure (E × E)) (volume : Measure (Config N)) :=
    hmp.symm e
  let b (s : ℝ) : E := noiseInc c w s
  have hb : Continuous b := continuous_pi fun i => noiseInc_continuous c w i
  let C (s : ℝ) : E := ∫ u in (0:ℝ)..s, b u
  have hC (s : ℝ) : HasDerivAt C (b s) s :=
    intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable _ _)
      (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt
  have hC0 : C 0 = 0 := by simp [C]
  have hCc : Continuous C := continuous_iff_continuousAt.2 fun s => (hC s).continuousAt
  let G (s : ℝ) (X : E) : E := F (fun i => (X i + C s i, 0))
  have hGL (s : ℝ) : LipschitzWith L (G s) := by
    apply LipschitzWith.of_dist_le_mul
    intro X X'
    refine (hF.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.2)
    refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    rw [Prod.dist_eq, dist_add_right, dist_self, max_eq_left dist_nonneg]
    exact dist_le_pi_dist X X' i
  have hGc : Continuous (fun q : ℝ × E => G q.1 q.2) := by
    apply hF.continuous.comp
    apply continuous_pi
    intro i
    exact (((continuous_apply i).comp continuous_snd).add
      ((continuous_apply i).comp (hCc.comp continuous_fst))).prodMk continuous_const
  obtain ⟨φ,hφ⟩ := exists_flow_of_lipschitz_timedep (continuous_hamField hGc)
    (lipschitzWith_hamField hGL)
  have hhaar : (volume : Measure E).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin N => (volume : Measure Pos))
  have hpres := hamFlow_measurePreserving hGc hGL hφ (r : ℝ) 0
  let Y (z : Config N) (s : ℝ) : E × E :=
    ((e (solODE c F w z s)).1 - C s, (e (solODE c F w z s)).2)
  have hY0 (z : Config N) : Y z 0 = e z := by
    change ((e (solODE c F w z 0)).1 - C 0, (e (solODE c F w z 0)).2) = e z
    rw [(solODE_spec hF c w z).1, hC0, sub_zero]
  have hY (z : Config N) (s : ℝ) :
      HasDerivAt (Y z) (hamField G s (Y z s)) s := by
    have hd := (splitCLM N).hasFDerivAt.comp_hasDerivAt s ((solODE_spec hF c w z).2 s)
    have he : (fun t => splitCLM N (solODE c F w z t)) = fun t => e (solODE c F w z t) := by
      funext t; exact splitCLM_apply _
    change HasDerivAt (fun t => splitCLM N (solODE c F w z t)) _ s at hd
    rw [he] at hd
    have hda : HasDerivAt (fun t => (e (solODE c F w z t)).1)
        ((splitCLM N) (regField c F w s (solODE c F w z s))).1 s := hd.fst
    have hdb : HasDerivAt (fun t => (e (solODE c F w z t)).2)
        ((splitCLM N) (regField c F w s (solODE c F w z s))).2 s := hd.snd
    have h1 : HasDerivAt (Y z) (((splitCLM N) (regField c F w s (solODE c F w z s))).1 - b s,
      ((splitCLM N) (regField c F w s (solODE c F w z s))).2) s :=
      (hda.sub (hC s)).prodMk hdb
    have hf : G s (Y z s).1 = F (solODE c F w z s) := by
      apply forceReg_congr_pos
      intro i
      change (solODE c F w z s i).1 - C s i + C s i = _
      abel
    convert h1 using 1
    apply Prod.ext
    · funext i
      change (solODE c F w z s i).2 =
          (solODE c F w z s i).2 + noiseInc c w s i - b s i
      dsimp [b]; abel
    · exact hf
  have hEq (z : Config N) : Y z (r : ℝ) = φ (r : ℝ) 0 (e z) := by
    have heq := timedep_ode_unique (lipschitzWith_hamField hGL)
      (hY z) (hφ.deriv 0 (e z)) (by rw [hY0, hφ.self])
    exact congrFun heq r
  have hhaarP : (volume : Measure (E × E)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure E) (volume : Measure E)
  have htrans : MeasurePreserving (fun p : E × E => (C r,b r) + p) volume volume :=
    measurePreserving_add_left volume (C r,b r)
  have h := hmp'.comp (htrans.comp (hpres.comp hmp))
  convert h using 1
  funext z
  apply e.injective
  change e (Phi I N ρ w r z) = (C r,b r) + φ (r:ℝ) 0 (e z)
  rw [← hEq z]
  apply Prod.ext
  · funext i
    change (solODE c F w z r i).1 = C r i + ((solODE c F w z r i).1 - C r i)
    abel
  · funext i
    change (solODE c F w z r i).2 + noiseInc c w r i = b r i + (solODE c F w z r i).2
    dsimp [b]; abel

/-- The reversed noise increment on the reversal interval. -/
private theorem noiseInc_rev (c : ℝ) (w : Fin N → C(ℝ≥0, Pos)) (r : ℝ≥0)
    (s : ℝ) (hs : s ∈ Icc 0 (r:ℝ)) (i : Fin N) :
    noiseInc c (revNoise N r w) s i =
      noiseInc c w (r:ℝ) i - noiseInc c w ((r:ℝ)-s) i := by
  have hsr : s.toNNReal ≤ r := by
    have h : (s.toNNReal : ℝ) ≤ (r : ℝ) := by simpa [Real.coe_toNNReal _ hs.1] using hs.2
    exact_mod_cast h
  have he : r - s.toNNReal = ((r:ℝ)-s).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_sub hsr, Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ (sub_nonneg.mpr hs.2)]
  simp only [noiseInc, noiseAt, revNoise, ContinuousMap.coe_mk, Real.toNNReal_zero,
    max_eq_left hsr, max_eq_left (show (0:ℝ≥0) ≤ r from zero_le), tsub_zero, sub_self,
    Real.toNNReal_coe, he, smul_sub]
  abel

/-- Reversing the Brownian increment and flipping velocities reverses the
regularised trajectory on the closed reversal interval. -/
theorem Phi_reverse (hρ : 0 < ρ) (w : Fin N → C(ℝ≥0, Pos)) (r : ℝ≥0) (z : Config N)
    (a : ℝ≥0) (ha : a ≤ r) :
    Phi I N ρ w a z = flipV (Phi I N ρ (revNoise N r w) (r - a) (flipV (Phi I N ρ w r z))) := by
  obtain ⟨L,hF⟩ := forceReg_lipschitz (N := N) I hρ
  let c := Real.sqrt (2 * I.σ)
  let F := forceReg I N ρ
  let v := revNoise N r w
  let X := solODE c F w z
  let z₀ := flipV (Phi I N ρ w r z)
  let Y (s : ℝ) : Config N := fun i => ((X ((r:ℝ)-s) i).1,
    -(X ((r:ℝ)-s) i).2 - noiseInc c w r i)
  have hY0 : Y 0 = z₀ := by
    funext i
    change ((X ((r:ℝ)-0) i).1, -(X ((r:ℝ)-0) i).2 - noiseInc c w r i) =
      ((X r i).1, -((X r i).2 + noiseInc c w r i))
    rw [sub_zero]
    apply Prod.ext
    · rfl
    · dsimp; abel
  have hYc : Continuous Y := by
    have hX := solODE_continuous hF c w z
    apply continuous_pi
    intro i
    have h : Continuous (fun t : ℝ => X ((r:ℝ)-t) i) :=
      (continuous_apply i).comp (hX.comp (continuous_const.sub continuous_id))
    exact (continuous_fst.comp h).prodMk ((continuous_snd.comp h).neg.sub continuous_const)
  have hdY (s : ℝ) (hs : s ∈ Icc 0 (r:ℝ)) :
      HasDerivAt Y (regField c F v s (Y s)) s := by
    apply hasDerivAt_pi.2
    intro i
    have hd := ((hasDerivAt_pi.1 ((solODE_spec hF c w z).2 ((r:ℝ)-s))) i).comp_const_sub (r:ℝ) s
    have h1 : HasDerivAt (fun t => (X ((r:ℝ)-t) i).1)
        (-((X ((r:ℝ)-s) i).2 + noiseInc c w ((r:ℝ)-s) i)) s := hd.fst
    have h2 : HasDerivAt (fun t => (X ((r:ℝ)-t) i).2)
        (-(F (X ((r:ℝ)-s)) i)) s := hd.snd
    have h : HasDerivAt (fun t => Y t i)
        (-((X ((r:ℝ)-s) i).2 + noiseInc c w ((r:ℝ)-s) i), F (X ((r:ℝ)-s)) i) s := by
      have hh : HasDerivAt (fun t => -(X ((r:ℝ)-t) i).2 - noiseInc c w r i)
        (-(-(F (X ((r:ℝ)-s)) i))) s := (h2.neg).sub_const _
      rw [neg_neg] at hh
      exact h1.prodMk hh
    have hf : F (Y s) = F (X ((r:ℝ)-s)) :=
      forceReg_congr_pos I ρ (fun _ => rfl)
    convert h using 1
    apply Prod.ext
    · change -(X ((r:ℝ)-s) i).2 - noiseInc c w r i + noiseInc c v s i =
          -((X ((r:ℝ)-s) i).2 + noiseInc c w ((r:ℝ)-s) i)
      rw [noiseInc_rev c w r s hs i]
      abel
    · simp [regField, hf, X]
  let s : ℝ := (r:ℝ) - a
  have hs : s ∈ Icc 0 (r:ℝ) := ⟨sub_nonneg.mpr ha, sub_le_self _ a.2⟩
  have hgr := dist_le_of_trajectories_ODE (v := regField c F v) (K := 1+L)
    (f := Y) (g := solODE c F v z₀) (a := 0) (b := (r:ℝ)) (δ := 0)
    (regField_lipschitz hF c v) hYc.continuousOn
    (fun s hs => (hdY s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) (solODE_continuous hF c v z₀).continuousOn
    (fun s _ => ((solODE_spec hF c v z₀).2 s).hasDerivWithinAt)
    (le_of_eq (by rw [hY0, (solODE_spec hF c v z₀).1, dist_self]))
  have hYs : Y s = solODE c F v z₀ s := by
    have h := hgr s hs
    simp only [zero_mul] at h
    exact dist_le_zero.1 h
  have hsr : ((r:ℝ)-s) = (a:ℝ) := by dsimp [s]; ring
  have hsc : ((r-a : ℝ≥0) : ℝ) = s := NNReal.coe_sub ha
  funext i
  change ((X a i).1, (X a i).2 + noiseInc c w a i) =
    ((solODE c F v z₀ ((r-a : ℝ≥0):ℝ) i).1,
      -((solODE c F v z₀ ((r-a : ℝ≥0):ℝ) i).2 + noiseInc c v ((r-a : ℝ≥0):ℝ) i))
  rw [hsc, ← hYs]
  apply Prod.ext
  · simp [Y,hsr]
  · change (X a i).2 + noiseInc c w a i =
      -(-(X ((r:ℝ)-s) i).2 - noiseInc c w r i + noiseInc c v s i)
    rw [noiseInc_rev c w r s hs i, hsr]
    abel

end liouville

end VPFPChaos
