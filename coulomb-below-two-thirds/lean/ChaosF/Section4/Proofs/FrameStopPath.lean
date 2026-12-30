module
public import ChaosF.Section4.Proofs.BaseLik
public import ChaosF.Section4.Proofs.FrameStopMesh
public import ChaosF.Section4.Proofs.FrameStopGronwall
public import ChaosF.Section2.Proofs.LikLikelihoodDerivative

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped Interval

/-- Exact end-to-end decomposition of the likelihood, up to the
checked bounded rate error. -/
theorem frame_stop_path_decomp {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hcd : ChaosData E.T pad Cf cf E.f)
    {χ : ℝ→ℝ} (hχ : RadialCutoff χ) (N : ℕ) (hN : 2≤N)
    {Z : Config N} (hZ : Z∈General.goodInitial (E.K N)) {R : ℝ} (hR : 0≤R)
    (hRate : ∀ t∈Icc 0 E.T,∀ W : Config N,
      |General.likelihoodRate (E.K N) E.f t W-scoreSum E.f (E.K N) t W|≤R) :
    ∀ t∈Icc 0 E.T, |General.likelihood (E.K N) E.f t Z|≤
      |∫ u in (0:ℝ)..t,scoreSum E.f (nearK E χ N) u (General.flow (E.K N) u Z)|+
      |∫ u in (0:ℝ)..t,scoreSum E.f (fun x=>E.K N x-nearK E χ N x) u (General.flow (E.K N) u Z)|+R*t := by
  have hn : 1≤N := by omega
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hn0 _
  have hK := tested_core_flowKernel E.ζ hE.cut hε
  obtain ⟨hKc,hKo,hKb⟩ := frame_stop_kernel_bounds E hE hχ N hN (E.K N) (by simp)
  obtain ⟨hLc,hLo,hLb⟩ := frame_stop_kernel_bounds E hE hχ N hN (nearK E χ N) (by simp)
  let Q := fun u=>scoreSum E.f (E.K N) u (General.flow (E.K N) u Z)
  let Qn := fun u=>scoreSum E.f (nearK E χ N) u (General.flow (E.K N) u Z)
  let Qo := fun u=>scoreSum E.f (fun x=>E.K N x-nearK E χ N x) u (General.flow (E.K N) u Z)
  have hQc : ContinuousOn Q (Icc 0 E.T) := (frame_score_paths hE.data (VelData.of_chaos hcd) N hn (E.K N) (E.K N) hK hKc hKo
    (8*(N:ℝ)^2) (by positivity) hKb).2.1 Z
  have hQnc : ContinuousOn Qn (Icc 0 E.T) := (frame_stop_near_path hE hcd hχ N hN Z).1
  have hQoc : ContinuousOn Qo (Icc 0 E.T) := (frame_outer_score_paths_of hχ hE (VelData.of_chaos hcd) N hN).2.1 Z
  have hder := bl_ld_derivative hK hE.data hn
  have hL := frame_integrate_rate_error hE.data.T_pos.le hR
    (fun u=>General.likelihood (E.K N) E.f u Z)
    (fun u=>General.likelihoodRate (E.K N) E.f u (General.flow (E.K N) u Z))
    Q (hder.1 Z) (hder.2 Z hZ) hQc (fun u hu=>hRate u hu _)
  intro t ht
  have hsub : Icc 0 t⊆Icc 0 E.T := fun u hu=>⟨hu.1,hu.2.trans ht.2⟩
  have hi₁ : IntervalIntegrable Qn volume 0 t := (hQnc.mono hsub).intervalIntegrable_of_Icc ht.1
  have hi₂ : IntervalIntegrable Qo volume 0 t := (hQoc.mono hsub).intervalIntegrable_of_Icc ht.1
  have he : (∫ u in (0:ℝ)..t,Q u)=
      (∫ u in (0:ℝ)..t,Qn u)+(∫ u in (0:ℝ)..t,Qo u) := by
    rw [←intervalIntegral.integral_add hi₁ hi₂]
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u∈Icc 0 t := by simpa [uIcc_of_le ht.1] using hu
    have hs := frame_score_sub hcd hKc hLc hKo hLo (show 0≤8*(N:ℝ)^2 by positivity)
      hKb hLb (hsub hu') (General.flow (E.K N) u Z)
    change Qo u=Q u-Qn u at hs
    change Q u=Qn u+Qo u
    linarith
  have hb := hL t ht
  rw [he] at hb
  exact hb.trans (add_le_add (abs_add_le _ _) le_rfl)

/-- Enlarge the density constant to absorb the fixed core profile's
quantitative C³ bound, without restricting the original data. -/
theorem frame_stop_data_mono {T pad Cf cf Cf' : ℝ} {f : ℝ→Phase→ℝ}
    (hf : ChaosData T pad Cf cf f) (hC : Cf≤Cf') : ChaosData T pad Cf' cf f := by
  exact ⟨hf.T_pos,hf.pad_pos,hf.C_pos.trans_le hC,hf.c_pos,hf.smooth,hf.positive,hf.probability,
    hf.equation,fun t ht z j hj=>(hf.density_derivatives t ht z j hj).trans
      (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le),
    fun t ht z j hj=>(hf.field_score_derivatives t ht z j hj).trans hC⟩

end ChaosF.Proofs
