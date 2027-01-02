module

public import VPFPChaos.Tracking.H3.Close.FluxMainW

/-!
# H3 exterior profile: measurability inputs

Measurability of the exterior test integrand `G` and vector field `V` used in
the exchangeability pairing `trkH3W_extProfile_pairing`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H3

/-- The scalar exterior test integrand is measurable. -/
lemma trkH3W_G_meas
    {φ : Pos → ℝ} {a : ℝ} {k : ℕ} {α : ℝ} {u : ℝ → Phase → ℝ} {mfun : ℝ → ℝ}
    {t s : ℝ} {Y : (Fin k → Phase) → Pos} {i : Fin k}
    (hA_meas : Measurable (fun x : Pos => trkH3_A φ a x))
    (hu : Measurable (u s)) (hYm : Measurable Y) :
    Measurable (fun w : Fin (k + 1) → Phase =>
      inner ℝ (trkH3_A φ a ((w i.castSucc).1 - (w (Fin.last k)).1))
          (Y (fun j : Fin k => w j.castSucc)) *
        Real.exp (α * (u s (w (Fin.last k)) - mfun t))) := by
  have hfirst : Measurable (fun w : Fin (k + 1) → Phase => (w i.castSucc).1) :=
    (continuous_fst : Continuous fun p : Phase => p.1).measurable.comp
      (measurable_pi_apply i.castSucc)
  have hlast : Measurable (fun w : Fin (k + 1) → Phase => (w (Fin.last k)).1) :=
    (continuous_fst : Continuous fun p : Phase => p.1).measurable.comp
      (measurable_pi_apply (Fin.last k))
  have hA : Measurable (fun w : Fin (k + 1) → Phase =>
      trkH3_A φ a ((w i.castSucc).1 - (w (Fin.last k)).1)) :=
    hA_meas.comp (hfirst.sub hlast)
  have hpref : Measurable (fun w : Fin (k + 1) → Phase =>
      fun j : Fin k => w j.castSucc) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply j.castSucc
  have hY : Measurable (fun w : Fin (k + 1) → Phase =>
      Y (fun j : Fin k => w j.castSucc)) := hYm.comp hpref
  have hinner : Measurable (fun w : Fin (k + 1) → Phase =>
      inner ℝ (trkH3_A φ a ((w i.castSucc).1 - (w (Fin.last k)).1))
        (Y (fun j : Fin k => w j.castSucc))) :=
    continuous_inner.measurable.comp (hA.prodMk hY)
  have hu' : Measurable (fun w : Fin (k + 1) → Phase => u s (w (Fin.last k))) :=
    hu.comp (measurable_pi_apply (Fin.last k))
  have hexp : Measurable (fun w : Fin (k + 1) → Phase =>
      Real.exp (α * (u s (w (Fin.last k)) - mfun t))) :=
    Real.continuous_exp.measurable.comp ((hu'.sub measurable_const).const_mul α)
  exact hinner.mul hexp

/-- The vector exterior profile integrand is measurable. -/
lemma trkH3W_V_meas
    {φ : Pos → ℝ} {a : ℝ} {k : ℕ} {α : ℝ} {u : ℝ → Phase → ℝ} {mfun : ℝ → ℝ}
    {t s : ℝ} {hd1 : (Fin (k + 1) → Phase) → ℝ} {i : Fin k}
    (hA_meas : Measurable (fun x : Pos => trkH3_A φ a x))
    (hd1_meas : Measurable hd1) (hu : Measurable (u s)) :
    Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
      (hd1 (Fin.append p.1 p.2) *
          Real.exp (α * (u s ((Fin.append p.1 p.2) (Fin.last k)) - mfun t))) •
        trkH3_A φ a ((p.1 i).1 - (p.2 0).1)) := by
  have happ : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
      Fin.append p.1 p.2) := trkH3_append_measurable k 1
  have hdapp : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
      hd1 (Fin.append p.1 p.2)) := hd1_meas.comp happ
  have hlastPhase : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
      (Fin.append p.1 p.2) (Fin.last k)) :=
    (measurable_pi_apply (Fin.last k)).comp happ
  have huapp : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
      u s ((Fin.append p.1 p.2) (Fin.last k))) :=
    hu.comp hlastPhase
  have hcoef : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
      hd1 (Fin.append p.1 p.2) *
        Real.exp (α * (u s ((Fin.append p.1 p.2) (Fin.last k)) - mfun t))) :=
    hdapp.mul (Real.continuous_exp.measurable.comp
      ((huapp.sub measurable_const).const_mul α))
  have hpos : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
      trkH3_A φ a ((p.1 i).1 - (p.2 0).1)) := by
    have h1 : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) => (p.1 i).1) :=
      (continuous_fst : Continuous fun q : Phase => q.1).measurable.comp
        ((measurable_pi_apply i).comp measurable_fst)
    have h2 : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) => (p.2 0).1) :=
      (continuous_fst : Continuous fun q : Phase => q.1).measurable.comp
        ((measurable_pi_apply (0 : Fin 1)).comp measurable_snd)
    exact hA_meas.comp (h1.sub h2)
  exact hcoef.smul hpos

end VPFPChaos.Tracking.H3Close
