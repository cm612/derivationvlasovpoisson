module
public import RepulsiveChaos.Step.Rest.PriceTupleMoment
public import RepulsiveChaos.Step.Rest.PriceBinGeometry

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Upper dyadic one-edge price; the factor 32 accounts for both scales
being upper endpoints within a factor two. -/
noncomputable def onePrice (q r u : ℝ) : ℝ := 32*q^2/(r^2*u^3)

/-- Upper dyadic cross price for an ordered pair of distinct edges. -/
noncomputable def twoPrice (D q r u r' u' : ℝ) : ℝ :=
  32*D*q^2/(r^2*r'*u*u')

theorem onePrice_dominates (q r u r' u' : ℝ)
    (hr : 0<r) (hu : 0<u) (hr' : r≤r') (hu' : u≤u') (hr₂ : r'≤2*r) (hu₂ : u'≤2*u) :
    (q/(r*u))^2/u≤onePrice q r' u' := by
  have hrp := hr.trans_le hr'
  have hup := hu.trans_le hu'
  have hp : 0<r'^2*u'^3 := by positivity
  have hden : r'^2*u'^3≤32*(r^2*u^3) := by
    calc
      _ ≤ (2*r)^2*(2*u)^3 := mul_le_mul (pow_le_pow_left₀ (by linarith) hr₂ 2)
        (pow_le_pow_left₀ (by linarith) hu₂ 3) (by positivity) (by positivity)
      _ = _ := by ring
  unfold onePrice
  have he : (q/(r*u))^2/u=q^2/(r^2*u^3) := by field_simp
  rw [he]
  apply (div_le_div_iff₀ (by positivity) hp).mpr
  nlinarith [mul_le_mul_of_nonneg_left hden (sq_nonneg q)]

theorem twoPrice_dominates (D q r u s v r' u' s' v' : ℝ)
    (hD : 0≤D) (hr : 0<r) (hu : 0<u) (hs : 0<s) (hv : 0<v)
    (hr' : r≤r') (hu' : u≤u') (hs' : s≤s') (hv' : v≤v')
    (hr₂ : r'≤2*r) (hu₂ : u'≤2*u) (hs₂ : s'≤2*s) (hv₂ : v'≤2*v) :
    D*(q/(r*u))*(q/(s*v))/r≤twoPrice D q r' u' s' v' := by
  have hrp := hr.trans_le hr'
  have hup := hu.trans_le hu'
  have hsp := hs.trans_le hs'
  have hvp := hv.trans_le hv'
  have hden : r'^2*s'*u'*v'≤32*(r^2*s*u*v) := by
    calc
      _ ≤ (2*r)^2*(2*s)*(2*u)*(2*v) := by gcongr
      _ = _ := by ring
  have he : D*(q/(r*u))*(q/(s*v))/r=D*q^2/(r^2*s*u*v) := by field_simp
  rw [he]
  unfold twoPrice
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hden (show 0≤D*q^2 by positivity)]

/-- One-pair weighted expectation for one bin. -/
theorem one_price_moment {α : Type*} [MeasurableSpace α] [Nonempty α]
    (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ} (i j : Fin N) (hij : i≠j)
    (U : α → α → ℝ) (hU : Measurable (Function.uncurry U))
    (hU0 : ∀ z z',0≤U z z' ∧ U z z'≤1)
    (M D q r u : ℝ) (hM : 0≤M) (hDp : 0<D) (hr : 0<r) (hu : 0<u)
    (hm : ∀ z, (∫ y,U z y ∂μ)≤M*D*r^2*u^4) :
    (∫ Z,onePrice q r u*U (Z i) (Z j) ∂Measure.pi (fun _ : Fin N => μ))≤32*M*D*q^2*u := by
  rw [integral_const_mul,CoulombCutoff.integral_pi_pair μ hij U hU 1 (fun x y => by rw [abs_of_nonneg (hU0 _ _).1]; exact (hU0 _ _).2)]
  have hIm : Integrable (fun x => ∫ y,U x y ∂μ) μ :=
    Integrable.of_bound ((hU.stronglyMeasurable.integral_prod_right').aestronglyMeasurable) 1 (ae_of_all _ fun x => by
      have hi : Integrable (U x) μ := Integrable.of_bound
        (hU.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1 (ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (hU0 x y).1];exact (hU0 x y).2)
      rw [Real.norm_of_nonneg (integral_nonneg fun y => (hU0 x y).1)]
      exact (integral_mono hi (integrable_const 1) (fun y => (hU0 x y).2)).trans_eq (by simp))
  have hh : (∫ x,∫ y,U x y ∂μ ∂μ)≤M*D*r^2*u^4 :=
    (integral_mono hIm (integrable_const _) hm).trans_eq (by simp)
  refine (mul_le_mul_of_nonneg_left hh (by unfold onePrice;positivity)).trans_eq ?_
  unfold onePrice
  field_simp

/-- Shared-endpoint two-price moment, in the exact scale of the paper. -/
theorem shared_price_moment {α : Type*} [MeasurableSpace α] [Nonempty α]
    (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ} (i j k : Fin N)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (U V : α → α → ℝ) (hU : Measurable (Function.uncurry U)) (hV : Measurable (Function.uncurry V))
    (hU0 : ∀ z z',0≤U z z' ∧ U z z'≤1) (hV0 : ∀ z z',0≤V z z' ∧ V z z'≤1)
    (M D q r u s v : ℝ) (hM : 0≤M) (hD : 0<D) (hr : 0<r) (hu : 0<u) (hs : 0<s) (hv : 0<v)
    (hm : ∀ z, (∫ y,U z y ∂μ)≤M*D*r^2*u^4) (hn : ∀ z, (∫ y,V z y ∂μ)≤M*D*s^2*v^4) :
    (∫ Z,twoPrice D q r u s v*(U (Z i) (Z j)*V (Z i) (Z k)) ∂Measure.pi (fun _ : Fin N => μ))≤
      32*M^2*D^3*q^2*s*u^3*v^3 := by
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (price_shared_pair_moment μ i j k hij hik hjk U V hU hV hU0 hV0 _ _ hm hn)
    (by unfold twoPrice;positivity)).trans_eq ?_
  unfold twoPrice
  field_simp

/-- Disjoint-endpoint case includes the additional proximity factor P. -/
theorem disjoint_price_moment {α : Type*} [MeasurableSpace α] [Nonempty α]
    (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ} (i j k l : Fin N)
    (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l)
    (U V W : α → α → ℝ)
    (hU : Measurable (Function.uncurry U)) (hV : Measurable (Function.uncurry V)) (hW : Measurable (Function.uncurry W))
    (hU0 : ∀ z z',0≤U z z' ∧ U z z'≤1) (hV0 : ∀ z z',0≤V z z' ∧ V z z'≤1) (hW0 : ∀ z z',0≤W z z' ∧ W z z'≤1)
    (M D q r u s v P : ℝ) (hM : 0≤M) (hD : 0<D) (hr : 0<r) (hu : 0<u) (hs : 0<s) (hv : 0<v)
    (hm : ∀ z, (∫ y,U z y ∂μ)≤M*D*r^2*u^4) (hn : ∀ z, (∫ y,V z y ∂μ)≤M*D*s^2*v^4)
    (hp : ∀ z, (∫ y,W z y ∂μ)≤P) :
    (∫ Z,twoPrice D q r u s v*(U (Z i) (Z j)*V (Z k) (Z l)*W (Z i) (Z k)) ∂Measure.pi (fun _ : Fin N => μ))≤
      32*M^2*D^3*q^2*s*u^3*v^3*P := by
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (price_disjoint_pair_moment μ i j k l hij hik hil hjk hjl hkl U V W hU hV hW hU0 hV0 hW0 _ _ P hm hn hp)
    (by unfold twoPrice;positivity)).trans_eq ?_
  unfold twoPrice
  field_simp

/-- Bad product witness: upper bin product ≤8 L¹⁰ qD, so the two-pair
probability loses no inverse powers of the small radii. -/
theorem bad_product_probability_algebra (M D q r u s v L Umax : ℝ)
    (hM : 0≤M) (hD : 0<D) (hq : 0≤q) (hr : 0<r) (hu : 0<u) (hs : 0<s) (hv : 0<v)
    (hL : 0≤L) (hU : 0≤Umax) (huU : u≤Umax) (hvU : v≤Umax)
    (hprod : r*s*v≤8*L^10*q*D) :
    (M*D*r^2*u^4)*(M*D*s^2*v^4)≤64*M^2*D^4*q^2*L^20*Umax^6 := by
  have h1 := pow_le_pow_left₀ (show 0≤r*s*v by positivity) hprod 2
  have h2 := mul_le_mul (pow_le_pow_left₀ hu.le huU 4) (pow_le_pow_left₀ hv.le hvU 2) (by positivity) (by positivity)
  calc
    _ = M^2*D^2*(r*s*v)^2*(u^4*v^2) := by ring
    _ ≤ M^2*D^2*(8*L^10*q*D)^2*(Umax^4*Umax^2) := by gcongr
    _ = _ := by ring

end RepulsiveChaos.StepRest
