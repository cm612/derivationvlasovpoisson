module

public import VPFPChaos.Tracking.H4.Close.DAlive
public import VPFPChaos.Tracking.H4.Close.DWeight
public import VPFPChaos.Tracking.H2.Close.FinM2

/-!
# The regular objects along the sample path, with their measurability

For `p = (s, ω)` the time is clamped to `[0,t]`, and `R` is the regular process. The definitions
`trkH4d_Rcl`, `trkH4d_Wcl`, `trkH4d_srcCl`, `trkH4d_Vp` are the regular configuration, the killed
weight, the source and the flux vector of one label, as functions of `p`. They are jointly measurable.

Main declarations: `trkH2_Vfro`, `trkH4d_Rcl_meas`, `trkH4d_Wcl_meas`, `trkH4d_srcCl_meas`,
`trkH4d_Vp_meas`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface VPFPChaos.Tracking.H2.Close VPFPChaos.Tracking.H2

/-- The flux vector of label `i` at time `s` for the frozen configuration `z`:
`c_i + N^{-1} ∑_{j ≥ k} A(x_i - x_j)`; the summand of `trkH2_fluxAt`. -/
noncomputable def trkH2_Vfro (φ : Pos → ℝ) (N : ℕ) (E : ℝ → Pos → Pos) {n k : ℕ} (hk : k ≤ n)
    (i : Fin k) (s : ℝ) (z : Fin n → Phase) : Pos :=
  trkH2_c φ (trkH2_a N) N E (fun _ => z) s (Fin.castLE hk i)
    + (N : ℝ)⁻¹ • ∑ j : Fin n, if k ≤ (j : ℕ) then
        trkH2_A φ (trkH2_a N) ((z (Fin.castLE hk i)).1 - (z j).1) else 0

/-- The regular configuration at the clamped time. -/
noncomputable def trkH4d_Rcl (N n : ℕ) (hN0 : 0 < N) (hn : 0 < n) (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (p : ℝ × (Config n × Noise n)) : Config n :=
  trkH2a_R N n hN0 hn ν hν p.2 (max 0 (min t p.1)).toNNReal

/-- The killed weight at the clamped time. -/
noncomputable def trkH4d_Wcl (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    (n : ℕ) (hN0 : 0 < N) (hn : 0 < n) (ν : ℝ) (hν : 0 < ν) (k : ℕ)
    (Gfun : ℝ → Phase → Pos) (α t : ℝ) (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ)
    (p : ℝ × (Config n × Noise n)) : ℝ :=
  trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t (max 0 (min t p.1)) u mfun p.2

/-- The source at the regular configuration, clamped time. -/
noncomputable def trkH4d_srcCl (φ : Pos → ℝ) (N : ℕ) (ν : ℝ) (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ)
    (hk : k ≤ n) (α : ℝ) (Gfun : ℝ → Phase → Pos) (t : ℝ) (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    (p : ℝ × (Config n × Noise n)) : ℝ :=
  trkH2_sourceAt φ N ν E k hk α Gfun (max 0 (min t p.1)) (trkH4d_Rcl N n hN0 hn ν hν t p)

/-- The flux vector of label `i` at the regular configuration, clamped time. -/
noncomputable def trkH4d_Vp (φ : Pos → ℝ) (N : ℕ) (E : ℝ → Pos → Pos) {n k : ℕ} (hk : k ≤ n)
    (i : Fin k) (t : ℝ) (hN0 : 0 < N) (hn : 0 < n) (ν : ℝ) (hν : 0 < ν)
    (p : ℝ × (Config n × Noise n)) : Pos :=
  trkH2_Vfro φ N E hk i (max 0 (min t p.1)) (trkH4d_Rcl N n hN0 hn ν hν t p)

/-- The frozen flux vector is jointly measurable in the clamped time and the configuration. -/
lemma trkH2f_Vfro_meas {φ : Pos → ℝ} {N n k : ℕ} {E : ℝ → Pos → Pos} {t T : ℝ} (hk : k ≤ n)
    (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2)) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (i : Fin k) :
    Measurable (fun x : ℝ × (Fin n → Phase) =>
      trkH2_Vfro φ N E hk i (trkH2f_cl t x.1) x.2) := by
  have hc := trkH2f_c_meas (N := N) (n := n) (E := E) (t := t) (T := T) hφ hN hE ht0 htT
    (Fin.castLE hk i)
  have hsum : Measurable (fun x : ℝ × (Fin n → Phase) => ∑ j : Fin n,
      if k ≤ (j : ℕ) then trkH2_A φ (trkH2_a N) ((x.2 (Fin.castLE hk i)).1 - (x.2 j).1) else 0) := by
    refine Finset.measurable_sum _ fun j _ => ?_
    exact trkH2f_ite_meas _ ((trkH2f_A_meas hφ hN).comp
      ((trkH2f_coord_meas (Fin.castLE hk i)).sub (trkH2f_coord_meas j)))
  exact hc.add (hsum.const_smul ((N : ℝ)⁻¹))

/-- The regular configuration is jointly measurable. -/
lemma trkH4d_Rcl_meas {N n : ℕ} (hN0 : 0 < N) (hn : 0 < n) {ν t : ℝ} (hν : 0 < ν)
    (μ : Measure (Config n)) [IsFiniteMeasure μ] (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    Measurable (trkH4d_Rcl N n hN0 hn ν hν t) :=
  trkH4d_R_measurable hN0 hn hν μ W hW

/-- The killed weight is jointly measurable. -/
lemma trkH4d_Wcl_meas {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T t ν α : ℝ} {E : ℝ → Pos → Pos}
    {n k : ℕ} (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    (ht : 0 < t) (htT : t ≤ T) {mfun : ℝ → ℝ} (μ : Measure (Config n)) [IsFiniteMeasure μ]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    Measurable (trkH4d_Wcl φ m N b M0 T E n hN0 hn ν hν k Gfun α t u mfun) := by
  unfold trkH4d_Wcl
  exact trkH4d_wR_measurable' (k := k) hφ hN hE hN0 hn hν hB ht htT (mfun := mfun) μ W hW

/-- The source is jointly measurable. -/
lemma trkH4d_srcCl_meas {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T t ν α : ℝ} {E : ℝ → Pos → Pos}
    {n k : ℕ} (hk : k ≤ n) (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    (ht : 0 < t) (htT : t ≤ T) (μ : Measure (Config n)) [IsFiniteMeasure μ]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    Measurable (trkH4d_srcCl φ N ν E k hk α Gfun t hN0 hn hν) := by
  have hR := trkH4d_Rcl_meas (t := t) hN0 hn hν μ W hW
  have hs := trkH2f_source_meas (φ := φ) (N := N) (n := n) (k := k) (ν := ν) (t := t) (T := T)
    (α := α) (E := E) (u := u) (Gfun := Gfun) hk hφ hN hE ht htT hB
  have hcomp : Measurable (fun p : ℝ × (Config n × Noise n) =>
      trkH2_sourceAt φ N ν E k hk α Gfun (trkH2f_cl t (p.1)) ((p.1, trkH4d_Rcl N n hN0 hn ν hν t p).2)) :=
    hs.comp (measurable_fst.prodMk hR)
  exact hcomp

/-- The flux vector of label `i` is jointly measurable. -/
lemma trkH4d_Vp_meas {φ : Pos → ℝ} {N n k : ℕ} {E : ℝ → Pos → Pos} {t T : ℝ} (hk : k ≤ n)
    (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2)) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (i : Fin k) (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν)
    (μ : Measure (Config n)) [IsFiniteMeasure μ] (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    Measurable (trkH4d_Vp φ N E hk i t hN0 hn ν hν) := by
  have hR := trkH4d_Rcl_meas (t := t) hN0 hn hν μ W hW
  have hv := trkH2f_Vfro_meas (φ := φ) (N := N) (n := n) (k := k) (E := E) (t := t) (T := T)
    hk hφ hN hE ht0 htT i
  have hcomp : Measurable (fun p : ℝ × (Config n × Noise n) =>
      trkH2_Vfro φ N E hk i (trkH2f_cl t (p.1)) ((p.1, trkH4d_Rcl N n hN0 hn ν hν t p).2)) :=
    hv.comp (measurable_fst.prodMk hR)
  exact hcomp

end VPFPChaos.Tracking.H4.Close
