module

public import RieszChaos.ProofsB.Cut.MovingEndpoint
public import RieszChaos.ProofsB.Cut.MovingTaper
public import RieszChaos.ProofsB.Cut.AsmResidual

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter

noncomputable def cut_moving_integral (D : CutTrial) (n N : ℕ) (s : ℝ) (i j : Fin N)
    (Z : Config N) : ℝ :=
  ∫ u in (0:ℝ)..signH D.row N, fderiv ℝ (cut_moving_taper D n N i j (s+u))
    (s,Z) (1,RieszChaos.rieszParticleField D.α Z)

set_option maxHeartbeats 520000 in
theorem cut_moving_pair_transport (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N)
    (s : ℝ) (i j : Fin N) (Z : Config N) (hZ : IsCollisionFree Z) :
    let h := signH D.row N
    let L := cutL D.χ D.row (cut_raw D n N)
    HasDerivAt (fun t => ∫ u in (0:ℝ)..h, (1-u/h) * L t i j u (D.S N (t-s) Z))
      (-cut_raw D n N s i j 0 Z + cut_moving_integral D n N s i j Z) s := by
  intro h L
  let γ (t : ℝ) := (t, D.S N (t-s) Z)
  have hd : HasDerivAt (fun t => D.S N (t - s) Z) (RieszChaos.rieszParticleField D.α Z) s := by
    have hh := (D.hS N).deriv 0 Z hZ
    rw [(D.hS N).zero] at hh
    have h := hh.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
    simpa only [id_eq,one_smul,Function.comp_def] using h
  have hγ : HasDerivAt γ (1,RieszChaos.rieszParticleField D.α Z) s := (hasDerivAt_id s).prodMk hd
  have hγs : γ s = (s,Z) := by simp [γ,(D.hS N).zero]
  have H := cut_param_window_derivative (cut_moving_taper_regular D hf n hN ha i j) hγ h
  have he (t : ℝ) : (∫ u in (0:ℝ)..h, cut_moving_taper D n N i j (t+u) (γ t)) =
      ∫ u in (0:ℝ)..h, (1-u/h) * L t i j u (D.S N (t-s) Z) :=
    cut_moving_taper_eq D n hN i j (γ t)
  have hhi : cut_moving_taper D n N i j (s+h) (s,Z) = 0 := by
    simp only [cut_moving_taper,add_sub_cancel_left]
    rw [show h / signH D.row N = 1 from div_self (signH_pos D.row hN).ne',sub_self,zero_mul]
  have hlo : cut_moving_taper D n N i j s (s,Z) = cut_raw D n N s i j 0 Z := by
    have hraw := cut_moving_raw_eq D n N i j s 0 Z
    rw [add_zero] at hraw
    simp [cut_moving_taper,hraw,smoothExtend_eq_chi_of_nonneg D.hχ (le_refl (0:ℝ)),
      D.hχ.eq_one 0 le_rfl zero_le_one]
  simp only [he,hγs,hhi,hlo,zero_sub] at H
  exact H

end RieszChaos.ProofsB
