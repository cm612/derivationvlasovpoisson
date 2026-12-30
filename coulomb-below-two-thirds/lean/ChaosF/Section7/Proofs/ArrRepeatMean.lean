module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrRepeatFubini
public import ChaosF.Section7.Proofs.ArrRepeatGrid
public import ChaosF.Section7.Proofs.ArrRepeatShell
public import ChaosF.Section7.Proofs.ArrProbeCoarseMeas
public import ChaosF.Section7.Proofs.ArrVisitMean

/-! # Mean of the repeated-source majorant on the coarse pair event -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S6 S7
open scoped ENNReal

private noncomputable def arr_rep_constant (Cf cf : ℝ) : ℝ :=
  2^24 * (coarseMassK Cf cf + 4096*Cf*RepulsiveChaos.spatialBallConstant^2)

private theorem arr_rep_constant_nonneg {Cf cf : ℝ} (hC : 0 ≤ Cf) :
    0 ≤ arr_rep_constant Cf cf := by
  have := coarseMassK_nonneg Cf cf hC
  unfold arr_rep_constant
  positivity

private theorem arr_rep_slice {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    {pad Cf cf : ℝ} (hs : arr_RepSetup F L b pad Cf cf) (hn : 2 ≤ N)
    (G J : Finset ℝ) (hg : arr_RepGrid N G J) (j : Fin 3) (hj : j ≠ 2) (x y : Phase) :
    (∫⁻ z, arr_rep_majorant F L b j G J ![x,y,z] ∂RepulsiveChaos.markLaw F.E.f (L.I.from' b)) ≤
      ENNReal.ofReal (8192 * arr_rep_constant Cf cf * logScale N^2 *
        (charge N^2 * scTau N * L.I.h / scRf N)) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN _
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hN.le _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hlen : L.I.a ≤ L.I.b+L.I.h := by linarith [hs.order, hs.hpos]
  have hshort : 0 ≤ L.I.b+L.I.h-L.I.a := sub_nonneg.mpr hlen
  have hC := arr_rep_constant_nonneg (cf:=cf) hs.env.data.C_pos.le
  have hlog : 0 ≤ logScale N := (st_logScale_one hn).trans' zero_le_one
  have hbound (v : Phase) := arr_repeat_shell hs.env.data hs.env.flow hs.padded
    hs.start hlen hs.finish hs.inside hs.small x v (charge N) (scTau N) (scRf N)
    hq hτ hR G J hg.past hg.matrix
  have hscalar :
      (G.card:ℝ)*J.card*arr_rep_constant Cf cf*charge N^2*scTau N*(L.I.b+L.I.h-L.I.a)/scRf N ≤
      8192 * arr_rep_constant Cf cf * logScale N^2 * (charge N^2*scTau N*L.I.h/scRf N) := by
    calc
      _ ≤ (64*logScale N)*(64*logScale N)*arr_rep_constant Cf cf*charge N^2*scTau N*
          (2*L.I.h)/scRf N := by
        gcongr
        · exact hg.card
        · exact hg.card'
        · linarith only [hs.short]
      _ = _ := by ring
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hscalar)
  fin_cases j
  · exact hbound x
  · exact hbound y
  · exact (hj rfl).elim

theorem arr_rep_mean (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∃ n : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      n≤N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → arr_RepSetup F L b pad Cf cf →
      ∀ (G J : Finset ℝ), arr_RepGrid N G J → ∀ j : Fin 3, j ≠ 2 →
        Measurable (arr_rep_majorant F L b j G J) →
        MeasurableSet {w : Fin 2 → Phase | arr_rep_speed F L b (n:=0) (8*logScale N^2) w} →
        (N:ℝ≥0∞)^3 *
          (∫⁻ w in arr_probe_coarse N (n:=1) F (L.I.from' b) L.I.b L.T'
            (arr_rep_speed F L b (n:=1) (8*logScale N^2)),
            arr_rep_majorant F L b j G J w ∂Measure.pi fun _ : Fin 3 =>
              RepulsiveChaos.markLaw F.E.f (L.I.from' b)) ≤
        ENNReal.ofReal (C*logScale N^10*(N:ℝ)^3*(scTau N*scRf N^2)*
          (charge N^2*scTau N*L.I.h/scRf N)) := by
  obtain ⟨K,hK,n₁,hmean⟩ := arr_visit_mean P hP Bs T pad Cf cf
  obtain ⟨n₂,hwin⟩ := arr_probe_window P Bs T pad Cf cf
  let C := 131072*K*(max 0 (arr_rep_constant Cf cf)+1)
  have hC₀ : 0 ≤ max 0 (arr_rep_constant Cf cf) := le_max_left _ _
  refine ⟨C, by dsimp [C]; positivity, n₁+n₂, ?_⟩
  intro F N L b hn h hs G J hg j hj hH hspd
  let s := L.I.from' b
  let μ := RepulsiveChaos.markLaw F.E.f s
  let V := arr_probe_coarse N (n:=0) F s L.I.b L.T'
    (arr_rep_speed F L b (n:=0) (8*logScale N^2))
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hs.env.data.toDensData s hs.padded).1
  have hp := (hwin F N s (by omega) h).1
  have hV : MeasurableSet V := arr_probe_coarse_meas s P Bs T pad Cf cf h hp _ _ _ hspd
  let U := 2*logScale N^2
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hB : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by norm_num [eta])
  have hlog := one_le_pow₀ (n:=2) (st_logScale_one h.two)
  have hU : scBf N/4 ≤ U := by dsimp [U]; linarith
  have hVmass : (Measure.pi fun _ : Fin 2 => μ) V ≤
      ENNReal.ofReal (K*scTau N*scRf N^2*U^4) := by
    have hv := hmean F N s L.I.b L.T' (by omega) h U hU
    rw [show 4*U = 8*logScale N^2 by dsimp [U]; ring] at hv
    exact hv
  let A := 8192 * arr_rep_constant Cf cf * logScale N^2 *
    (charge N^2 * scTau N * L.I.h / scRf N)
  have hslice := arr_rep_slice F L b hs h.two G J hg j hj
  have hfub := arr_repeat_fubini μ V hV (arr_rep_majorant F L b j G J) hH (ENNReal.ofReal A) hslice
  refine (mul_le_mul' le_rfl (hfub.trans (mul_le_mul' le_rfl hVmass))).trans ?_
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hRf : 0 < scRf N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hN₁) _
  have hh := hs.hpos
  have hC := arr_rep_constant_nonneg (cf:=cf) hs.env.data.C_pos.le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (N:ℝ)^3)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (131072*K*arr_rep_constant Cf cf) * logScale N^10 * (N:ℝ)^3 *
        (scTau N*scRf N^2) * (charge N^2*scTau N*L.I.h/scRf N) := by dsimp [A,U]; ring
    _ ≤ _ := by
      have hconst : arr_rep_constant Cf cf ≤ max 0 (arr_rep_constant Cf cf) + 1 :=
        (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
      dsimp [C]
      gcongr

end ChaosF.Proofs
