module

public import VPFPChaos.Tracking.H2.Close.StopBad

/-!
# H2 closing, step B2: the stopping time `ζ`

`ζ p` is the first hitting time of `trkH2c_Sset p.1` by `t ↦ (t, Zr t p)`, where `Zr` is the
regularised solution of `trkX2_regSolProc`. The set is the space-time bad set if the initial
restriction holds at the mark `p.1` and all of `ℝ × Config n` otherwise (so `ζ = 0`).
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin

/-- The mark-dependent closed set: the bad set if the initial restriction holds, else all. -/
noncomputable def trkH2c_Sset (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) (n : ℕ) (u : Config n) : Set (ℝ × Config n) :=
  if trkH2_initOK N M0 (fun i : Fin n => (u i).1) then trkH2c_space φ m N b T E n else univ

/-- The space-time path `t ↦ (t, Zr t p)` of the regularised solution. -/
noncomputable def trkH2c_Zc (I : Interaction) (n : ℕ) (ρ : ℝ) (t : ℝ≥0)
    (p : Samp (Config n) n) : ℝ × Config n :=
  ((t : ℝ), trkX2_regSolProc I n ρ p t)

/-- The stopping time `ζ`: the hitting time of `trkH2c_Sset` by `trkH2c_Zc`. -/
noncomputable def trkH2c_zeta (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) (I : Interaction) (n : ℕ) (ρ : ℝ) (p : Samp (Config n) n) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : trkH2c_Zc I n ρ t p ∈ trkH2c_Sset φ m N b M0 T E n p.1), (t : ℝ≥0∞)

/-- The initial restriction is a measurable condition on the mark. -/
lemma trkH2c_measurableSet_initOK (N : ℕ) (M0 : ℝ) (n : ℕ) :
    MeasurableSet {u : Config n | trkH2_initOK N M0 (fun i : Fin n => (u i).1)} := by
  have hinv : Measurable (trkH2_invLen : Pos → ℝ≥0∞) := by
    unfold trkH2_invLen
    exact Measurable.ite (measurableSet_eq_fun measurable_norm measurable_const)
      measurable_const (ENNReal.measurable_ofReal.comp measurable_norm.inv)
  have hpos : ∀ i : Fin n, Measurable fun u : Config n => (u i).1 := fun i =>
    measurable_fst.comp (measurable_pi_apply i)
  have hg : ∀ i : Fin n, Measurable fun u : Config n =>
      (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i, trkH2_invLen ((u i).1 - (u j).1) := by
    intro i
    refine Measurable.const_mul (Finset.measurable_sum _ fun j _ => ?_) _
    exact hinv.comp ((hpos i).sub (hpos j))
  have hset : {u : Config n | trkH2_initOK N M0 (fun i : Fin n => (u i).1)} =
      ⋂ i : Fin n, {u : Config n | (N : ℝ≥0∞)⁻¹ *
        ∑ j ∈ Finset.univ.erase i, trkH2_invLen ((u i).1 - (u j).1) ≤ ENNReal.ofReal M0} := by
    ext u; simp [trkH2_initOK]
  rw [hset]
  exact MeasurableSet.iInter fun i => measurableSet_le (hg i) measurable_const

/-- The mark-dependent set is closed for every mark. -/
lemma trkH2c_Sset_isClosed {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {N : ℕ} (hN : 1 ≤ N)
    (m b M0 : ℝ) {T : ℝ} {E : ℝ → Pos → Pos}
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2)) (n : ℕ) (u : Config n) :
    IsClosed (trkH2c_Sset φ m N b M0 T E n u) := by
  unfold trkH2c_Sset
  split_ifs
  · exact trkH2c_isClosed_space hφ hN m b hE n
  · exact isClosed_univ

/-- The set-valued measurability needed by the hitting lemma. -/
lemma trkH2c_Sset_infEDist_measurable (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) (n : ℕ) (z : ℝ × Config n) :
    Measurable fun u : Config n => Metric.infEDist z (trkH2c_Sset φ m N b M0 T E n u) := by
  have hfun : (fun u : Config n => Metric.infEDist z (trkH2c_Sset φ m N b M0 T E n u)) =
      fun u : Config n => if trkH2_initOK N M0 (fun i : Fin n => (u i).1)
        then Metric.infEDist z (trkH2c_space φ m N b T E n) else Metric.infEDist z univ := by
    funext u
    unfold trkH2c_Sset
    split_ifs <;> rfl
  rw [hfun]
  exact Measurable.ite (p := fun u : Config n => trkH2_initOK N M0 (fun i : Fin n => (u i).1))
    (trkH2c_measurableSet_initOK N M0 n) measurable_const measurable_const

/-- `ζ` is a stopping time for the filtration `filt`. -/
theorem trkH2c_zeta_isStopTime {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {N : ℕ} (hN : 1 ≤ N)
    (m b M0 T : ℝ) {E : ℝ → Pos → Pos}
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2)) (I : Interaction) {n : ℕ}
    {ρ : ℝ} (hρ : 0 < ρ) (μ : Measure (Config n)) [IsFiniteMeasure μ]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    IsStopTime (trkH2c_zeta φ m N b M0 T E I n ρ) := by
  have hZr : IsRegProcess (regKernel I ρ) id I.σ μ W
      (fun t p => trkX2_regSolProc I n ρ p t) :=
    trkX2_regSolProc_isRegProcess I hρ μ W hW measurable_id
  have hcont : ∀ p : Samp (Config n) n, Continuous fun t : ℝ≥0 => trkH2c_Zc I n ρ t p :=
    fun p => (NNReal.continuous_coe.comp continuous_id).prodMk (hZr.cont p)
  have hZ : ∀ t : ℝ≥0, Measurable[filt t] (trkH2c_Zc I n ρ t) := fun t => by
    show Measurable[filt t] fun p : Samp (Config n) n => ((t : ℝ), trkX2_regSolProc I n ρ p t)
    have hc : Measurable[filt t] (fun _ : Samp (Config n) n => (t : ℝ)) := measurable_const
    exact hc.prodMk (hZr.adapted t)
  exact isStopTime_hitting (E := ℝ × Config n) (trkH2c_Zc I n ρ) hZ hcont
    (trkH2c_Sset φ m N b M0 T E n) (trkH2c_Sset_isClosed hφ hN m b M0 hE n)
    (trkH2c_Sset_infEDist_measurable φ m N b M0 T E n)

end VPFPChaos.Tracking.H2.Close
