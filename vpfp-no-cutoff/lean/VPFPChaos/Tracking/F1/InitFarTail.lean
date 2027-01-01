module

public import VPFPChaos.Tracking.F1.InitMoment

/-!
# Block F1: far-tail bound for one centre of the initial restriction

This file gives measurability of the truncated kernel and its spatial mean, and
transfers the centred-sum tail estimate to the full `d+1`-particle product measure at one
fixed centre.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The truncated kernel is measurable. -/
lemma trkF1_cut_measurable (N : ℕ) : Measurable (trkF1_cut N) := by
  unfold trkF1_cut
  exact measurable_norm.inv.min measurable_const

/-- The mean truncated kernel `x ↦ ∫ trkF1_cut N (x - y) dν(y)` is measurable. -/
lemma trkF1_cut_mean_measurable {fIn : Phase → ℝ}
    [IsProbabilityMeasure (marginalX (initialMeasure fIn))] (N : ℕ) :
    Measurable (fun x : Pos => ∫ y : Pos, trkF1_cut N (x - y)
      ∂(marginalX (initialMeasure fIn))) := by
  haveI : IsFiniteMeasure (marginalX (initialMeasure fIn)) :=
    ⟨by rw [measure_univ]; simp⟩
  haveI : SFinite (marginalX (initialMeasure fIn)) := inferInstance
  have hjoint : Measurable (fun p : Pos × Pos => trkF1_cut N (p.1 - p.2)) :=
    (trkF1_cut_measurable N).comp (measurable_fst.sub measurable_snd)
  exact hjoint.stronglyMeasurable.integral_prod_right'.measurable

/-- Sum over the coordinates different from `i` as a sum over `Fin d`. -/
lemma trkF1_sum_erase_succAbove {α : Type*} [AddCommGroup α] {d : ℕ}
    (f : Fin (d + 1) → α) (i : Fin (d + 1)) :
    ∑ j ∈ Finset.univ.erase i, f j = ∑ k : Fin d, f (i.succAbove k) := by
  have htot := Fin.sum_univ_succAbove f i
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1))) f
    (Finset.mem_univ i)
  exact add_left_cancel (hsplit.trans htot)

/-- The far-event tail bound for one centre, at the level of the full `d+1`-particle
product measure. -/
theorem trkF1_pi_center_far_tail {fIn : Phase → ℝ} (hfm : Measurable fIn)
    [IsProbabilityMeasure (marginalX (initialMeasure fIn))]
    {Cρ m : ℝ} (hCρ : 0 ≤ Cρ) (hm : 3 < m)
    (hρ : ∀ x : Pos, trkF1_rho fIn x ≤
      ENNReal.ofReal (Cρ * (1 + ‖x‖ ^ 2) ^ (-(m / 2)))) :
    0 ≤ trkF1_centerKfar Cρ m ∧
      ∀ (d : ℕ) (N : ℕ), 0 < N → (d : ℝ) ≤ (N : ℝ) → ∀ (i : Fin (d + 1)),
        ∀ {t : ℝ}, 0 < t →
          (Measure.pi fun _ : Fin (d + 1) => marginalX (initialMeasure fIn))
            {X : Fin (d + 1) → Pos | t ≤ ∑ j ∈ Finset.univ.erase i,
              (trkF1_cut N (X i - X j) - ∫ y : Pos, trkF1_cut N (X i - y)
                ∂(marginalX (initialMeasure fIn)))}
          ≤ ENNReal.ofReal (trkF1_centerKfar Cρ m * (N : ℝ) ^ 2 / t ^ 4) := by
  classical
  obtain ⟨hKfar, hcenter⟩ := trkF1_center_sum_tail hfm hCρ hm hρ
  refine ⟨hKfar, ?_⟩
  intro d N hN hd i t ht
  let ν : Measure Pos := marginalX (initialMeasure fIn)
  let Pfull : Measure (Fin (d + 1) → Pos) := Measure.pi fun _ : Fin (d + 1) => ν
  let Ptail : Measure (Fin d → Pos) := Measure.pi fun _ : Fin d => ν
  let c : Pos → ℝ := fun x => ∫ y : Pos, trkF1_cut N (x - y) ∂ν
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Pos) i
  have hmp : MeasurePreserving e Pfull (ν.prod Ptail) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => ν) i
  let Sfull : Set (Fin (d + 1) → Pos) :=
    {X | t ≤ ∑ j ∈ Finset.univ.erase i, (trkF1_cut N (X i - X j) - c (X i))}
  let Spair : Set (Pos × (Fin d → Pos)) :=
    {p | t ≤ ∑ k : Fin d, (trkF1_cut N (p.1 - p.2 k) - c p.1)}
  have hSfull_pre : Sfull = e ⁻¹' Spair := by
    ext X
    simp only [Sfull, Spair, Set.mem_setOf_eq, Set.mem_preimage]
    have heX : e X = (X i, fun k : Fin d => X (i.succAbove k)) := by
      simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
      rfl
    rw [heX]
    change t ≤ ∑ j ∈ Finset.univ.erase i, (trkF1_cut N (X i - X j) - c (X i))
      ↔ t ≤ ∑ k : Fin d, (trkF1_cut N (X i - X (i.succAbove k)) - c (X i))
    rw [trkF1_sum_erase_succAbove (fun j => trkF1_cut N (X i - X j) - c (X i)) i]
  have hSpair_meas : MeasurableSet Spair := by
    have hc_meas : Measurable c := trkF1_cut_mean_measurable N
    have hF_meas : Measurable (fun p : Pos × (Fin d → Pos) =>
        ∑ k : Fin d, (trkF1_cut N (p.1 - p.2 k) - c p.1)) := by
      refine Finset.measurable_sum _ fun k _ => ?_
      have h1 : Measurable (fun p : Pos × (Fin d → Pos) => trkF1_cut N (p.1 - p.2 k)) :=
        (trkF1_cut_measurable N).comp
          (measurable_fst.sub ((measurable_pi_apply k).comp measurable_snd))
      have h2 : Measurable (fun p : Pos × (Fin d → Pos) => c p.1) := hc_meas.comp measurable_fst
      exact h1.sub h2
    exact measurableSet_le measurable_const hF_meas
  have hpre : Pfull Sfull = (ν.prod Ptail) Spair := by
    rw [hSfull_pre, ← Measure.map_apply hmp.measurable hSpair_meas, hmp.map_eq]
  have hspair_apply : (ν.prod Ptail) Spair
      = ∫⁻ x : Pos, Ptail (Prod.mk x ⁻¹' Spair) ∂ν := Measure.prod_apply hSpair_meas
  have hsec : ∀ x : Pos, Ptail (Prod.mk x ⁻¹' Spair)
      = Ptail {Y : Fin d → Pos | t ≤ ∑ j : Fin d, (trkF1_cut N (x - Y j) - c x)} := by
    intro x
    rfl
  have hbound_x : ∀ x : Pos, Ptail (Prod.mk x ⁻¹' Spair)
      ≤ ENNReal.ofReal (trkF1_centerKfar Cρ m * (N : ℝ) ^ 2 / t ^ 4) := by
    intro x
    rw [hsec x]
    exact hcenter N hN d hd x ht
  calc Pfull Sfull = (ν.prod Ptail) Spair := hpre
    _ = ∫⁻ x : Pos, Ptail (Prod.mk x ⁻¹' Spair) ∂ν := hspair_apply
    _ ≤ ∫⁻ _x : Pos, ENNReal.ofReal (trkF1_centerKfar Cρ m * (N : ℝ) ^ 2 / t ^ 4) ∂ν :=
        lintegral_mono hbound_x
    _ = ENNReal.ofReal (trkF1_centerKfar Cρ m * (N : ℝ) ^ 2 / t ^ 4) := by
        rw [lintegral_const, measure_univ, mul_one]

end VPFPChaos.Tracking.F1
