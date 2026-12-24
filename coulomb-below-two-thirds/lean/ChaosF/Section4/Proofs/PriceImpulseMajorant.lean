module
public import ChaosF.Section4.Proofs.FarBMean
public import ChaosF.Section4.Proofs.RatioDwell

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Instead of dyadic phase-box counting, dominate the pair price by an
inverse-cube time average at the core plus a single launch-time kernel.
The latter handles an arbitrarily shortened (even zero-length) step. -/
theorem price_impulse_majorant {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N) (hh : 0<I.h) (hh1 : I.h≤1)
    (hsm1 : Cf*I.h≤1/16) (hsm2 : Cf*I.h^2≤1/16)
    (back : Bool) (z z' : Phase) :
    I.h*I.pb E back z z'/I.pr E back z z' ≤
      64*I.h^2*(I.Bker E back (E.ε N) z z'+charge N/(max (E.ε N) ‖z.1-z'.1‖)^3) := by
  let r := I.pr E back z z'
  let u := I.pu E back z z'
  let s := I.from' back
  let ρ := ratioRho I E back z z'
  let X := fun t => (I.path E back t z).1-(I.path E back t z').1
  let V := fun t => (I.path E back t z).2-(I.path E back t z').2
  let τ := I.b-I.a
  obtain ⟨heR,hr,hmin,t₀,ht₀,hmin₀⟩ := ratio_price_min I E hE ht hN back z z'
  obtain ⟨_,hu,_,hV,_⟩ := ratio_time_gap_speed I E hE ht hN hh hh1 hsm1 hsm2 back z z'
  have he : 0<E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  have hru : r≤I.h*u := by
    have h : r/I.h≤u := le_max_right _ _
    simpa only [mul_comm] using (div_le_iff₀ hh).mp h
  have hq : 0≤charge N := by unfold charge; positivity
  have hτ : 0≤τ := sub_nonneg.mpr ht.order
  have hX₀ : ‖X t₀‖≤r := by rw [show r=ρ t₀ from hmin₀]; exact le_max_right _ _
  have hwin := miss_padded hE ht
  have hs := miss_from_mem ht back
  have hXd (t : ℝ) (hv : t∈Icc I.a I.b) : HasDerivAt X (V t) t :=
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hE.flow.deriv s (hwin hs) t (hwin hv) z)).sub
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hE.flow.deriv s (hwin hs) t (hwin hv) z'))
  have hXd' (t : ℝ) (hv : t∈Icc I.a I.b) : HasDerivWithinAt X (V t) (Icc I.a I.b) t := (hXd t hv).hasDerivWithinAt
  have hXlag (t : ℝ) (hv : t∈Icc I.a I.b) : ‖X t-X t₀‖≤2*u*|t-t₀| := by
    simpa only [Real.norm_eq_abs] using (convex_Icc I.a I.b).norm_image_sub_le_of_norm_hasDerivWithin_le hXd' hV ht₀ hv
  have hρ0 (t : ℝ) : 0<ρ t := he.trans_le (le_max_left _ _)
  have hρc : ContinuousOn ρ (Icc I.a I.b) :=
    continuousOn_const.sup' ((ratio_path_cont I E hE ht back z).fst.sub (ratio_path_cont I E hE ht back z').fst).norm
  have hInt : IntegrableOn (fun t => (ρ t^3)⁻¹) (Icc I.a I.b) volume :=
    ((hρc.pow 3).inv₀ (fun t _ => pow_ne_zero _ (hρ0 t).ne')).integrableOn_Icc
  let B := I.Bker E back (E.ε N) z z'
  have hB : B=charge N/I.h*(∫ t in Icc I.a I.b,(ρ t^3)⁻¹) := by
    unfold B Step.Bker
    rw [intervalIntegral.integral_of_le ht.order,←integral_Icc_eq_integral_Ioc]
    rfl
  have hB0 : 0≤B := by rw [hB]; exact mul_nonneg (div_nonneg hq hh.le) (setIntegral_nonneg measurableSet_Icc (fun t _ => inv_nonneg.mpr (pow_nonneg (hρ0 t).le _)))
  change I.h*(charge N/(r*u))/r≤64*I.h^2*(B+charge N/(max (E.ε N) ‖z.1-z'.1‖)^3)
  by_cases hlong : r/u≤τ
  · have hτpos : 0<τ := (div_pos hr hu).trans_le hlong
    have heq : I.a+τ=I.b := by unfold τ; ring
    have hocc := coarse_hit_occupation I.a τ r (2*u) hτpos hr (by positivity) X V
      (fun v hv => hXd v (by rwa [heq] at hv)) (fun v hv => hV v (by rwa [heq] at hv)) t₀ (by rwa [heq]) hX₀
    have hδ : r/(2*u)≤τ/2 := by
      have h := mul_le_mul_of_nonneg_left hlong (by norm_num : (0:ℝ)≤1/2)
      convert h using 1 <;> ring
    rw [min_eq_right hδ,heq] at hocc
    let S := {t∈Icc I.a I.b | ‖X t‖≤2*r}
    have hSm : MeasurableSet S := by
      let k := fun v : ℝ => max I.a (min v I.b)
      have hXc := ((ratio_path_cont I E hE ht back z).fst.sub (ratio_path_cont I E hE ht back z').fst).norm
      have hc : Continuous (fun v => ‖X (k v)‖) := hXc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) (fun v => ⟨le_max_left _ _,max_le ht.order (min_le_right _ _)⟩)
      have heq : S=Icc I.a I.b ∩ {v | ‖X (k v)‖≤2*r} := by ext v; simp only [S,mem_setOf_eq,mem_inter_iff]; constructor <;> rintro ⟨hv,hh'⟩ <;> exact ⟨hv,by simpa [k,min_eq_left hv.2,max_eq_right hv.1] using hh'⟩
      rw [heq]
      exact measurableSet_Icc.inter (measurableSet_le hc.measurable measurable_const)
    have hSsub : S⊆Icc I.a I.b := fun _ ht => ht.1
    have hSfin : volume S≠⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hSsub)
    have hSlower : r/(2*u)≤(volume S).toReal := by
      have h := ENNReal.toReal_mono hSfin hocc
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    have hρS (t : ℝ) (ht₁ : t∈S) : ρ t≤2*r := max_le (by linarith) ht₁.2
    have hint : r/(2*u)*((2*r)^3)⁻¹≤∫ t in Icc I.a I.b,(ρ t^3)⁻¹ := by
      calc
        _ ≤ (volume S).toReal*((2*r)^3)⁻¹ := mul_le_mul_of_nonneg_right hSlower (by positivity)
        _ = ∫ _t in S,((2*r)^3)⁻¹ := by rw [setIntegral_const,smul_eq_mul,measureReal_def]
        _ ≤ ∫ t in S,(ρ t^3)⁻¹ := setIntegral_mono_on (integrableOn_const hSfin) (hInt.mono_set hSsub) hSm
          (fun t ht₁ => inv_anti₀ (pow_pos (hρ0 t) _) (pow_le_pow_left₀ (hρ0 t).le (hρS t ht₁) _))
        _ ≤ _ := setIntegral_mono_set hInt (ae_of_all _ fun t => inv_nonneg.mpr (pow_nonneg (hρ0 t).le _)) hSsub.eventuallySubset
    have hb := mul_le_mul_of_nonneg_left hint (div_nonneg hq hh.le)
    rw [←hB] at hb
    have he' : I.h*(charge N/(r*u))/r = 16*I.h^2*(charge N/I.h*(r/(2*u)*((2*r)^3)⁻¹)) := by field_simp; norm_num
    rw [he']
    have hstat : 0≤charge N/(max (E.ε N) ‖z.1-z'.1‖)^3 := by positivity
    calc
      _ ≤ 16*I.h^2*B := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg I.h) hB0,mul_nonneg (sq_nonneg I.h) hstat]
  · have hshort : τ<r/u := lt_of_not_ge hlong
    have hlag : |s-t₀|≤τ := by unfold τ; exact abs_le.mpr ⟨by linarith [hs.1,ht₀.2],by linarith [hs.2,ht₀.1]⟩
    have hxx := (hXlag s hs).trans (mul_le_mul_of_nonneg_left hlag (by positivity : 0≤2*u))
    have hshort' : τ*u≤r := (le_div_iff₀ hu).mp hshort.le
    have hx : ‖X s‖≤3*r := by linarith [norm_sub_norm_le (X s) (X t₀)]
    have hself : X s=z.1-z'.1 := by unfold X Step.path s; rw [hE.flow.self _ (hwin hs),hE.flow.self _ (hwin hs)]
    rw [hself] at hx
    let ρs := max (E.ε N) ‖z.1-z'.1‖
    have hρs : 0<ρs := he.trans_le (le_max_left _ _)
    have hρs' : ρs≤3*r := max_le (by linarith) hx
    have hi : ((3*r)^3)⁻¹≤(ρs^3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hρs.le hρs' _)
    have hpt : I.h*(charge N/(r*u))/r≤27*I.h^2*(charge N/(3*r)^3) := by
      have h1 : r/u≤I.h := (div_le_iff₀ hu).mpr (by simpa [mul_comm] using hru)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0≤I.h*charge N/r^3 by positivity)
      convert h2 using 1 <;> field_simp <;> norm_num <;> ring
    calc
      _ ≤ _ := hpt
      _ ≤ 27*I.h^2*(charge N/ρs^3) := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hq) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg I.h) hB0,mul_nonneg (sq_nonneg I.h) (div_nonneg hq (by positivity : 0≤ρs^3))]
end ChaosF.Proofs
