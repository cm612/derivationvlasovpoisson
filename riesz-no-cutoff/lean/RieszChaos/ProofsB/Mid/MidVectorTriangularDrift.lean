module

public import RieszChaos.ProofsB.MicLagTri

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set Filter
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Exact vector-valued triangular-clock representation; unlike the
scalar primitive this uses scalar actions on the physical force. -/
theorem mid_vector_tri_repr (g : ℝ→Pos) (hg : Continuous g) {L : ℝ} (hL : 0<L) (r : ℝ) :
    ∫ u in (0:ℝ)..L,(1-u/L)•g (r+u) =
      L⁻¹ • ((r+L) • ((∫ t in (0:ℝ)..(r+L),g t)-(∫ t in (0:ℝ)..r,g t))-
        ((∫ t in (0:ℝ)..(r+L),t•g t)-(∫ t in (0:ℝ)..r,t•g t))) := by
  have hint (a b : ℝ) : IntervalIntegrable g volume a b := hg.intervalIntegrable a b
  have hint2 (a b : ℝ) : IntervalIntegrable (fun t : ℝ=>t•g t) volume a b :=
    (continuous_id.smul hg).intervalIntegrable a b
  have he : (fun u : ℝ=>(1-u/L)•g (r+u))=fun u=>(fun w=>(1-(w-r)/L)•g w) (r+u) := by
    funext u; simp
  rw [he,intervalIntegral.integral_comp_add_left (fun w=>(1-(w-r)/L)•g w) r,add_zero]
  have hh (w : ℝ) : (1-(w-r)/L)•g w=L⁻¹•((r+L)•g w-w•g w) := by
    rw [←sub_smul,smul_smul]
    congr 1
    field_simp
    ring
  have H := intervalIntegral.integral_congr (μ:=volume) (a:=r) (b:=r+L) (fun w _=>hh w)
  have hconst : Continuous (fun x : ℝ=>(r+L)•g x) := (continuous_const : Continuous (fun _ : ℝ=>r+L)).smul hg
  rw [H,intervalIntegral.integral_smul,
    intervalIntegral.integral_sub (f:=fun x=>(r+L)•g x) (g:=fun x=>x•g x) (hconst.intervalIntegrable r (r+L)) (hint2 _ _),
    intervalIntegral.integral_smul,intervalIntegral.integral_interval_sub_left (hint 0 (r+L)) (hint 0 r),
    intervalIntegral.integral_interval_sub_left (hint2 0 (r+L)) (hint2 0 r)]

/-- Exact vector clock differentiation: the raw centered impulse's
free transport derivative is U−R. No derivative of the force time
signal is assumed, only continuity. -/
theorem mid_vector_tri_drift (g : ℝ→Pos) (hg : Continuous g) {L : ℝ} (hL : 0<L) (s : ℝ) :
    HasDerivAt (fun r=>∫ u in (0:ℝ)..L,(1-u/L)•g (r+u))
      (L⁻¹•(∫ u in (0:ℝ)..L,g (s+u))-g s) s := by
  let G (r : ℝ) := ∫ t in (0:ℝ)..r,g t
  let H (r : ℝ) := ∫ t in (0:ℝ)..r,t•g t
  have hG (r : ℝ) : HasDerivAt G (g r) r := (hg.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hH (r : ℝ) : HasDerivAt H (r•g r) r := ((continuous_id.smul hg).integral_hasStrictDerivAt 0 r).hasDerivAt
  have hG' : HasDerivAt (fun r=>G (r+L)) (g (s+L)) s := by
    simpa only [one_smul,Function.comp_def,id_eq] using (hG (s+L)).scomp s ((hasDerivAt_id' s).add_const L)
  have hH' : HasDerivAt (fun r=>H (r+L)) ((s+L)•g (s+L)) s := by
    simpa only [one_smul,Function.comp_def,id_eq] using (hH (s+L)).scomp s ((hasDerivAt_id' s).add_const L)
  have hΨ := (((hasDerivAt_id' s).add_const L).smul (hG'.sub (hG s))).sub (hH'.sub (hH s))
  have he : (fun r=>∫ u in (0:ℝ)..L,(1-u/L)•g (r+u))=
      (fun r=>L⁻¹•((r+L)•(G (r+L)-G r)-(H (r+L)-H r))) :=
    funext (mid_vector_tri_repr g hg hL)
  rw [he]
  refine (hΨ.const_smul L⁻¹).congr_deriv ?_
  have hi : (∫ u in (0:ℝ)..L,g (s+u))=G (s+L)-G s := by
    rw [intervalIntegral.integral_comp_add_left g s,add_zero]
    exact (intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable 0 (s+L)) (hg.intervalIntegrable 0 s)).symm
  rw [hi]
  simp only [Pi.sub_apply,one_smul]
  have hcancel : (s+L)•(g (s+L)-g s)+(G (s+L)-G s)-((s+L)•g (s+L)-s•g s)=
      (G (s+L)-G s)-L•g s := by
    simp only [smul_sub,add_smul]
    abel
  rw [hcancel,smul_sub,smul_smul,inv_mul_cancel₀ hL.ne',one_smul]

end RieszChaos.ProofsB
