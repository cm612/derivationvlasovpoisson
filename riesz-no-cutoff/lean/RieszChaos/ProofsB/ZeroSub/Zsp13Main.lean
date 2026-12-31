module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.ProofsB.ZeroSub.Zsp13Cont
public import RieszChaos.ProofsB.ZeroSub.Zsp13Meas
public import RieszChaos.ProofsB.ZeroSub.Zsp13Deriv

/-! # L13 `zsp_13_sweep`: the corrected likelihoods form a sweep -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- Negation of the kernel passes through the pair average. -/
theorem zsp13_pkA_neg {N : ℕ} (K : Phase → Phase → ℝ) (Z : Config N) :
    pairKernelAverage (fun x y => -K x y) Z = -pairKernelAverage K Z := by
  unfold pairKernelAverage
  have h : ∀ i j : Fin N, (if i < j then -K (Z i) (Z j) else 0) =
      -(if i < j then K (Z i) (Z j) else 0) := fun i j => by
    split_ifs <;> simp
  simp only [h, Finset.sum_neg_distrib, mul_neg]

/-- L13. Model: `ProcessCorrectedPath`, `ProcessEndpoint`, `OverlapSource` with `zpl_source`. -/
theorem zsp_13_sweep (hα1 : 1 < α) (hα2 : α ≤ maxSubcriticalAlpha) (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) (D : LinearisedData α T f) (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (P : ZsbArray D F χ) (hP : ZsbRegular P) (hb : ZspBasic D F) (hz : ZspBack D P)
    (ht : ZspTrace D P) (hr : ZspResidual D P S)
    {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N) {C : ConfigObservable N}
    (hC : SmoothSymmetricCorrection T (S N) C) :
    ZspSweepData D P R hR N hN (S N) C := by
  -- the sweep, with `F` and `G` the corrected likelihood and its derivative
  let A : VarSupSweep T N :=
    { F := fun t s z => zspF D P R hR N hN (S N) C t s z
      G := fun t s z => zspError D P R hR N hN (S N) C s t (S N s z)
      measurable := fun t _ hs => zsp13_F_meas H D P hP hb hf.hT hN S hS C hC hR t.2 hs
      continuous := fun t z hz' => zsp13_F_contOn H D P hP ht hN S hS C hC hR t.2 hz'
      deriv := fun t z hz' s hs => zsp13_deriv H hN D P S hS hr ht C hC hR
        ⟨hs.1, by linarith [hs.2, t.2.2]⟩ t.2 hs.2 hz' }
  refine ⟨A, fun t s z => rfl, fun t s z => rfl, fun z hz' => ?_⟩
  -- zero time: the observable and the pathlog ratio are trivial at `S 0 z = z`
  have hT0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hzero : pathLogRatio (S N) (F N) (F N 0) 0 z = 0 := by
    unfold pathLogRatio
    rw [(hS N).zero z]
    simp
  -- the physical kernel at time `0`
  have hPhys0 : ∀ t : ℝ, zspPhys D P R hR N hN 0 t = fun x y => (P R hR N hN).P 0 t x y := by
    intro t
    funext x y
    unfold zspPhys
    rw [D.frame.characteristics.identity 0 hT0 x, D.frame.characteristics.identity 0 hT0 y]
  -- the endpoint identity at `s = t` and `s = 0`
  have hend : ∀ t : processTimeInterval T,
      A.F t t z - A.F t 0 z =
        pathLogRatio (S N) (F N) (F N 0) t z - C t (S N t z) + C 0 z +
          pairKernelAverage (fun x y => (P R hR N hN).P 0 t x y) z -
          RieszChaos.m (-P_R (P R hR N hN).UR 0 t) := by
    intro t
    have ht' : (t : ℝ) ∈ processTimeInterval T := t.2
    have htP : (t : ℝ) ∈ profileTimeInterval T := ⟨ht'.1, by linarith [ht'.2]⟩
    have hdiag : pairKernelAverage (zspPhys D P R hR N hN t t) (S N t z) = 0 := by
      have hK : zspPhys D P R hR N hN t t = fun _ _ => 0 := by
        funext x y
        exact (hz R hR N hN t htP).1 _ _
      rw [hK]
      simp [pairKernelAverage]
    have hm0 : RieszChaos.m (-P_R (P R hR N hN).UR t t) = 0 :=
      ((ht R hR N hN).2 t ht').2.2
    have hAt : A.F t t z = pathLogRatio (S N) (F N) (F N 0) t z - C t (S N t z) := by
      show zspF D P R hR N hN (S N) C t t z = _
      unfold zspF
      rw [hdiag, hm0]
      ring
    have hA0 : A.F t 0 z = -C 0 z - pairKernelAverage (fun x y => (P R hR N hN).P 0 t x y) z +
        RieszChaos.m (-P_R (P R hR N hN).UR 0 t) := by
      show zspF D P R hR N hN (S N) C t 0 z = _
      unfold zspF
      rw [hzero, (hS N).zero z, hPhys0 t]
      ring
    rw [hAt, hA0]
    ring
  -- continuity in the endpoint time
  have hcontG : ContinuousOn (fun t : ℝ =>
      pathLogRatio (S N) (F N) (F N 0) t z - C t (S N t z) + C 0 z +
        pairKernelAverage (fun x y => (P R hR N hN).P 0 t x y) z -
        RieszChaos.m (-P_R (P R hR N hN).UR 0 t)) (Icc 0 T) := by
    have hpk0 := zsp13_pkavg_contOn D P hP R hR hN (a := fun _ => (0 : ℝ)) (b := id)
      (Y := fun _ => z) (u := Icc 0 T) continuousOn_const continuousOn_id continuousOn_const
      (fun _ _ => hT0) (fun x hx => ⟨hx.1, (by linarith [hx.2, hf.hT] : x ≤ T + 1)⟩)
    have hpk : ContinuousOn (fun t : ℝ => pairKernelAverage (fun x y => (P R hR N hN).P 0 t x y) z)
        (Icc 0 T) :=
      hpk0.congr fun t _ => by
        show pairKernelAverage (fun x y => (P R hR N hN).P 0 t x y) z =
          pairKernelAverage (zspPhys D P R hR N hN 0 t) z
        rw [hPhys0 t]
    have hm := (ht R hR N hN).1
    have hlog := zsp13_pathLog_contOn H hN (hS N) hz'
    have hCc := zsp13_C_contOn (hS N) hC hz'
    exact ((((hlog.sub hCc).add continuousOn_const).add hpk).sub hm)
  have hcont : Continuous (fun t : processTimeInterval T =>
      pathLogRatio (S N) (F N) (F N 0) t z - C t (S N t z) + C 0 z +
        pairKernelAverage (fun x y => (P R hR N hN).P 0 t x y) z -
        RieszChaos.m (-P_R (P R hR N hN).UR 0 t)) :=
    continuousOn_iff_continuous_restrict.mp hcontG
  refine ⟨?_, fun t => ?_⟩
  · exact hcont.congr fun t => (hend t).symm
  · rw [hend t, zsp13_pkA_neg]
    unfold A_t_R
    ring

end RieszChaos.ProofsB

