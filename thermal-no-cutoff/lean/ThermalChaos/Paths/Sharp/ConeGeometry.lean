module
public import ThermalChaos.Paths.Sharp.LowerAssembly
public import ThermalChaos.Infra.Torus.BoundsAssembly

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem sharp_coord_abs_le_norm (x : Pos) (i : Fin 3) : |x i|≤‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)]
  exact Finset.single_le_sum (fun j _=>sq_nonneg ‖x j‖) (Finset.mem_univ i)

theorem sharp_distance_small (g : Geometry) (x : Pos) (hx : ‖x‖<1/2) :
    distance g x 0=‖x‖ := by
  cases g with
  | trap w=>simp [distance]
  | torus =>
    unfold distance
    rw [sub_zero]
    have he : nearRepresentative x=x := by
      ext i
      change x i - (⌊x i+1/2⌋:ℤ)=x i
      have hi := (sharp_coord_abs_le_norm x i).trans_lt hx
      have hfloor : ⌊x i+1/2⌋=0 := by
        apply Int.floor_eq_zero_iff.mpr
        have hh := abs_lt.mp hi
        constructor <;> linarith
      rw [hfloor]
      simp
    rw [he]

theorem sharp_local_force (g : Geometry) (hg : ValidGeometry g) :
    ∃ R K : ℝ,0<R ∧ R≤1/2 ∧ 0<K ∧ ∀ x : Pos,0<‖x‖→‖x‖<R→
      ‖gradient (green g) x - (-(‖x‖⁻¹ ^ 3)) • x‖≤K := by
  cases g with
  | trap w =>
    refine ⟨1/4,1,by norm_num,by norm_num,by norm_num,?_⟩
    intro x hx _
    change ‖gradient invRadius x- (-(‖x‖⁻¹ ^ 3)) • x‖≤1
    rw [GreenProofs.gc_invRadius_gradient (norm_pos_iff.mp hx),sub_self,norm_zero]
    norm_num
  | torus =>
    obtain ⟨r,hr,hr',h,hh,hnear⟩ := GreenProofs.gb_torusGreen_spec.singular
    have hh2 : ContDiff ℝ 2 h := hh.of_le (by norm_num)
    have hhg := GreenProofs.gc_gradient_smooth isOpen_univ hh2.contDiffOn
    have hc : Continuous (gradient h) := continuousOn_univ.mp hhg.continuousOn
    obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Pos) r).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨r,max 1 K,hr,hr'.le,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
    intro x hx hxr
    have he : torusGreen =ᶠ[nhds x] (fun y=>invRadius y+h y) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hxr,
        (isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy hy'
      exact hnear y hy' hy
    have hgrad : gradient torusGreen x=gradient invRadius x+gradient h x := by
      rw [he.gradient_eq]
      unfold gradient
      change (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ (invRadius+h) x)=_
      rw [fderiv_add (GreenProofs.gc_hasFDerivAt_invRadius (norm_pos_iff.mp hx)).differentiableAt
        (hh2.differentiable (by norm_num) x),map_add]
    change ‖gradient torusGreen x - (-(‖x‖⁻¹ ^ 3)) • x‖≤max 1 K
    rw [hgrad,GreenProofs.gc_invRadius_gradient (norm_pos_iff.mp hx),add_sub_cancel_left]
    exact (hK x (by simpa [Metric.mem_closedBall,dist_zero_right] using hxr.le)).trans (le_max_right _ _)

theorem sharp_force_coord_neg (g : Geometry) (R K b : ℝ) (hb : 0<b)
    (hforce : ∀ x : Pos,0<‖x‖→‖x‖<R→‖gradient (green g) x - (-(‖x‖⁻¹ ^ 3)) • x‖≤K)
    (hR : 2*b<R) (hK : K*b^2≤1/32) (z : Pos) (hz : ‖z‖≤2*b) (hc : b/2≤z 0) :
    (gradient (green g) z) 0 ≤ -(1/(32*b^2)) := by
  have hz0 : 0<‖z‖ := by linarith [(le_abs_self (z 0)).trans (sharp_coord_abs_le_norm z 0)]
  have he := hforce z hz0 (hz.trans_lt hR)
  have hcoord := (sharp_coord_abs_le_norm (gradient (green g) z - (-(‖z‖⁻¹ ^ 3)) • z) 0).trans he
  have hcoord' := le_abs_self ((gradient (green g) z - (-(‖z‖⁻¹ ^ 3)) • z) 0)
  have hinv : (2*b)⁻¹≤‖z‖⁻¹ := (inv_le_inv₀ (by positivity) hz0).mpr hz
  have hp : (2*b)⁻¹^3≤‖z‖⁻¹^3 := pow_le_pow_left₀ (by positivity) hinv _
  have hh : 1/(16*b^2)≤‖z‖⁻¹^3*z 0 := by
    calc
      _=(2*b)⁻¹^3*(b/2) := by field_simp;ring
      _≤_ := mul_le_mul hp hc (by positivity) (by positivity)
  have hK' : K≤1/(32*b^2) := by
    apply (le_div_iff₀ (by positivity : 0<32*b^2)).mpr
    nlinarith
  have hterm : (gradient (green g) z) 0+‖z‖⁻¹^3*z 0≤K := by
    have hh' := hcoord'.trans hcoord
    change (gradient (green g) z) 0 - (-(‖z‖⁻¹ ^ 3)*z 0)≤K at hh'
    linarith
  have he' : 1/(16*b^2)=2*(1/(32*b^2)) := by ring
  rw [he'] at hh
  linarith

theorem sharp_force_coord_pos (g : Geometry) (R K b : ℝ) (hb : 0<b)
    (hforce : ∀ x : Pos,0<‖x‖→‖x‖<R→‖gradient (green g) x - (-(‖x‖⁻¹ ^ 3)) • x‖≤K)
    (hR : 2*b<R) (hK : K*b^2≤1/32) (z : Pos) (hz : ‖z‖≤2*b) (hc : z 0≤ -(b/2)) :
    1/(32*b^2)≤(gradient (green g) z) 0 := by
  have hz0 : 0<‖z‖ := by linarith [(neg_le_abs (z 0)).trans (sharp_coord_abs_le_norm z 0)]
  have he := hforce z hz0 (hz.trans_lt hR)
  have hcoord := (sharp_coord_abs_le_norm (gradient (green g) z - (-(‖z‖⁻¹ ^ 3)) • z) 0).trans he
  have hcoord' := neg_le_abs ((gradient (green g) z - (-(‖z‖⁻¹ ^ 3)) • z) 0)
  have hinv : (2*b)⁻¹≤‖z‖⁻¹ := (inv_le_inv₀ (by positivity) hz0).mpr hz
  have hp : (2*b)⁻¹^3≤‖z‖⁻¹^3 := pow_le_pow_left₀ (by positivity) hinv _
  have hh : 1/(16*b^2)≤‖z‖⁻¹^3*(-z 0) := by
    calc
      _=(2*b)⁻¹^3*(b/2) := by field_simp;ring
      _≤_ := mul_le_mul hp (by linarith) (by positivity) (by positivity)
  have hK' : K≤1/(32*b^2) := by
    apply (le_div_iff₀ (by positivity : 0<32*b^2)).mpr
    nlinarith
  have hterm : -((gradient (green g) z) 0+‖z‖⁻¹^3*z 0)≤K := by
    have hh' := hcoord'.trans hcoord
    change -((gradient (green g) z) 0 - (-(‖z‖⁻¹ ^ 3)*z 0))≤K at hh'
    linarith
  have he' : 1/(16*b^2)=2*(1/(32*b^2)) := by ring
  rw [he'] at hh
  linarith

theorem sharp_separation (g : Geometry) (R K b : ℝ) (hb : 0<b)
    (hforce : ∀ x : Pos,0<‖x‖→‖x‖<R→‖gradient (green g) x - (-(‖x‖⁻¹ ^ 3)) • x‖≤K)
    (hR : 2*b<R) (hK : K*b^2≤1/32) (z w : Pos) (hz : ‖z‖≤2*b) (hw : ‖w‖≤2*b)
    (hzc : b/2≤z 0) (hwc : w 0≤ -(b/2)) :
    b/16≤‖b^3 • gradient (green g) z-b^3 • gradient (green g) w‖ := by
  have hz' := sharp_force_coord_neg g R K b hb hforce hR hK z hz hzc
  have hw' := sharp_force_coord_pos g R K b hb hforce hR hK w hw hwc
  have h := (neg_le_abs ((b^3 • gradient (green g) z-b^3 • gradient (green g) w : Pos) 0)).trans
    (sharp_coord_abs_le_norm _ 0)
  change -(b^3*(gradient (green g) z) 0-b^3*(gradient (green g) w) 0)≤_ at h
  have he : b^3*(1/(32*b^2))=b/32 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hw' (pow_nonneg hb.le 3),mul_le_mul_of_nonneg_left hz' (pow_nonneg hb.le 3)]

end ThermalChaos.PathsProofs
