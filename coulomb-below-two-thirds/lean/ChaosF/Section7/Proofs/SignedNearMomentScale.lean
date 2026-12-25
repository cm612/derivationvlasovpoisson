module
public import ChaosF.Section7.Proofs.SignedNearScales
public import ChaosF.Section6.Proofs.CoarseScales

@[expose] public section
namespace ChaosF.S7
open S6 ChaosF.Proofs

/-- The raw near second moment may carry a fixed logarithm. This is
compatible with both frozen weighted moment budgets and the projection
correction, whose cost has the additional factor (1/\Gamma). -/
theorem signed_near_moment_scale {N : ℕ} (L : Restart N) (hL : L.Outer) (hN : 2 ≤ N)
    (K C : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C) :
    let q := charge N
    let h := L.I.h
    let A := L.sq
    let M := K*C*q^2*h*(1+|Real.log (rr L)|)^3
    1+|Real.log (rr L)| ≤ 2*logScale N ∧
      (N:ℝ)*M ≤ 8*K*C*logScale N^3*A^2 ∧
      (N:ℝ)*M/(T0 L) ≤ 8*K*C*logScale N^3*A/(scGam N) := by
  dsimp only
  have hx1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hx0 : (0:ℝ)<N := by linarith
  have hh : L.I.h = (N:ℝ)^(-0.219583:ℝ) := by rw [hL.1]; norm_num [sch1,powScale,eta]
  have hlam : scLam N = (N:ℝ)^(0.108759:ℝ) := by norm_num [scLam,powScale,eta]
  have hr : rr L = (N:ℝ)^(-0.4989675:ℝ) := by
    unfold rr dPlus
    rw [hlam,hh]
    change ((N:ℝ)*(N:ℝ)^(-0.219583:ℝ))^(-(1/2:ℝ))/(N:ℝ)^(0.108759:ℝ) = _
    nth_rw 1 [←Real.rpow_one (N:ℝ)]
    rw [←Real.rpow_add hx0,←Real.rpow_mul hx0.le,←Real.rpow_sub hx0]
    norm_num
  have hl₀ : 0≤Real.log (N:ℝ) := Real.log_nonneg hx1
  have hl : Real.log (N:ℝ)≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    rw [Real.log_mul (by norm_num) hx0.ne']
    linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  obtain ⟨_,_,_,_,_,_,hq,_,_,_,_,hlog,_⟩ := coarse_scale_bounds N hN
  have hlogr : 1+|Real.log (rr L)| ≤ 2*logScale N := by
    rw [hr,Real.log_rpow hx0,abs_mul,abs_of_nonneg hl₀,abs_of_nonpos (by norm_num : (-0.4989675:ℝ)≤0)]
    linarith
  have hh₀ : 0<L.I.h := by rw [hh]; positivity
  have hqp : 0<charge N := by unfold charge; positivity
  have hA : 0<L.sq := by unfold Restart.sq; positivity
  have hΓ : 0<scGam N := by unfold scGam powScale; positivity
  have hAq : L.sq^2=charge N*L.I.h := Real.sq_sqrt (by positivity)
  have hM : (N:ℝ)*(K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3) ≤ 8*K*C*logScale N^3*L.sq^2 := by
    calc
      _ = K*C*L.sq^2*(1+|Real.log (rr L)|)^3 := by
        rw [hAq]
        linear_combination (K*C*charge N*L.I.h*(1+|Real.log (rr L)|)^3)*hq
      _ ≤ K*C*L.sq^2*(2*logScale N)^3 := by gcongr
      _ = _ := by ring
  refine ⟨hlogr,hM,?_⟩
  unfold T0
  refine ((div_le_div_iff_of_pos_right (mul_pos hΓ hA)).mpr hM).trans_eq ?_
  field_simp

end ChaosF.S7
