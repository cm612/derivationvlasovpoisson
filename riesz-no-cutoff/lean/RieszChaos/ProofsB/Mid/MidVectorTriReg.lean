module
public import RieszChaos.ProofsB.MshC1
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
/-- Vector-valued version of M4's scalar triangular time-integral
regularity, obtained by projecting onto Euclidean coordinates. -/
theorem mid_vector_tri_reg {α T L : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hL : 0<L) (β : ℝ→Phase→Phase→Pos)
    (hβc : Continuous (fun q : ℝ×Phase×Phase=>β q.1 q.2.1 q.2.2))
    (hβd : ∀ r w,DifferentiableAt ℝ (fun q : Phase×Phase=>β r q.1 q.2) w)
    (hβgc : Continuous (fun q : ℝ×Phase×Phase=>fderiv ℝ (fun w : Phase×Phase=>β q.1 w.1 w.2) q.2)) :
    ContDiffOn ℝ 1 (fun q : ℝ×Phase×Phase=>∫ u in (0:ℝ)..L,(1-u/L)•
      β (micClamp T (q.1+u)) (Φ (micClamp T (q.1+u)) q.1 q.2.1) (Φ (micClamp T (q.1+u)) q.1 q.2.2))
      (profileTimeInterval T ×ˢ (univ : Set (Phase×Phase))) := by
  apply contDiffOn_piLp'
  intro i
  let ℓ : Pos→L[ℝ]ℝ := EuclideanSpace.proj i
  let b (r : ℝ) (x y : Phase) := ℓ (β r x y)
  have hbC : Continuous (fun q : ℝ×Phase×Phase=>b q.1 q.2.1 q.2.2) := ℓ.continuous.comp hβc
  have hbD (s : ℝ) (w : Phase×Phase) :
      HasFDerivAt (fun q : Phase×Phase=>b s q.1 q.2)
        (ℓ.comp (fderiv ℝ (fun q : Phase×Phase=>β s q.1 q.2) w)) w :=
    ℓ.hasFDerivAt.comp w (hβd s w).hasFDerivAt
  have hbG : Continuous (fun q : ℝ×Phase×Phase=>fderiv ℝ (fun w : Phase×Phase=>b q.1 w.1 w.2) q.2) :=
    (continuous_const.clm_comp hβgc).congr (fun q=>(hbD q.1 q.2).fderiv.symm)
  have htri := msh_micTri_contDiffOn hα hb hframe hL hbC.continuousOn (fun s _ w=>(hbD s w).differentiableAt) hbG.continuousOn
  apply htri.congr
  intro q hq
  have hs := hq.1
  unfold micTriKernel
  let H (u : ℝ) := (1-u/L)•β (micClamp T (q.1+u)) (Φ (micClamp T (q.1+u)) q.1 q.2.1) (Φ (micClamp T (q.1+u)) q.1 q.2.2)
  have ht : Continuous (fun u : ℝ=>micClamp T (q.1+u)) := (micClamp_continuous T).comp (continuous_const.add continuous_id)
  have hflow (z : Phase) : ContinuousOn (fun u : ℝ=>Φ u q.1 z) (profileTimeInterval T) :=
    fun u hu=>(hframe.characteristics.deriv u hu q.1 hs z).continuousWithinAt
  have hφ (z : Phase) : Continuous (fun u : ℝ=>Φ (micClamp T (q.1+u)) q.1 z) :=
    (hflow z).comp_continuous ht (fun u=>micClamp_mem hb.hT _)
  have hH : Continuous H := by
    change Continuous (fun u : ℝ=>(1-u/L)•β (micClamp T (q.1+u)) (Φ (micClamp T (q.1+u)) q.1 q.2.1) (Φ (micClamp T (q.1+u)) q.1 q.2.2))
    exact (continuous_const.sub (continuous_id.div_const L)).smul
      (hβc.comp (ht.prodMk ((hφ q.2.1).prodMk (hφ q.2.2))))
  have he := ℓ.intervalIntegral_comp_comm (hH.intervalIntegrable (μ:=volume) 0 L)
  change ℓ (∫ u in (0:ℝ)..L,H u)=_
  have he' : (∫ u in (0:ℝ)..L,ℓ (H u))=ℓ (∫ u in (0:ℝ)..L,H u) := he
  rw [←he']
  apply intervalIntegral.integral_congr
  intro u hu
  unfold H b
  simp only [map_smul,smul_eq_mul]
end RieszChaos.ProofsB
