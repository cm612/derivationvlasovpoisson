module
public import CoulombCutoff.Infra.VP.LocalIteration

@[expose] public section
namespace CoulombCutoff
open Set MeasureTheory

/-- For positive densities use the larger endpoint, not an
exponential of the log-Hölder constant. This supplies a linear
dependence on that constant. -/
theorem w1_abs_sub_le_log_mul_sum {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    |a-b|≤(a+b)*|Real.log a-Real.log b| := by
  have aux (x y : ℝ) (hx : 0<x) (hy : 0<y) (hyx : y≤x) :
      |x-y|≤(x+y)*|Real.log x-Real.log y| := by
    have he := Real.add_one_le_exp (Real.log y-Real.log x)
    rw [Real.exp_sub,Real.exp_log hy,Real.exp_log hx] at he
    have hm := (le_div_iff₀ hx).mp he
    have hl : 0≤Real.log x-Real.log y := sub_nonneg.mpr (Real.log_le_log hy hyx)
    rw [abs_of_nonneg (sub_nonneg.mpr hyx),abs_of_nonneg hl]
    calc
      _ ≤ x*(Real.log x-Real.log y) := by nlinarith only [hm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hl
  rcases le_total b a with h|h
  · exact aux a b ha hb h
  · rw [abs_sub_comm a b,abs_sub_comm (Real.log a) (Real.log b),add_comm]
    exact aux b a hb ha h

/-- Unlike the coarse log-Hölder estimate, the spatial density
Hölder constant is linear in H₀. This permits H₀ of order L. -/
theorem w1_velocityIntegral_holder_linear {F : Phase→ℝ} {R H γ : ℝ}
    (hγ : 0<γ) (hH : 0≤H)
    (hpos : ∀ z,0<F z) (hint : ∀ x,Integrable fun v=>F (x,v))
    (hR : ∀ x,∫ v,F (x,v)≤R)
    (hlog : ∀ z z' : Phase, ‖z-z'‖≤1→
      |Real.log (F z)-Real.log (F z')|≤H*‖z-z'‖^γ) :
    ∀ x y : Pos, |(∫ v,F (x,v))-(∫ v,F (y,v))|≤
      2*(1+H)*R*‖x-y‖^γ := by
  intro x y
  have hρ0 (q : Pos) : 0≤∫ v,F (q,v) := integral_nonneg fun v=>(hpos (q,v)).le
  have hR0 := (hρ0 x).trans (hR x)
  set r := ‖x-y‖ with hrdef
  have hr0 : 0≤r^γ := Real.rpow_nonneg (norm_nonneg _) _
  by_cases hr : r≤1
  · have hpt (v : Pos) : |F (x,v)-F (y,v)|≤H*r^γ*(F (x,v)+F (y,v)) := by
      have he : ‖((x,v):Phase)-(y,v)‖=r := by simp [Prod.norm_def,hrdef]
      have hL := hlog (x,v) (y,v) (by rwa [he])
      rw [he] at hL
      refine (w1_abs_sub_le_log_mul_sum (hpos _) (hpos _)).trans ?_
      calc
        _ ≤ (F (x,v)+F (y,v))*(H*r^γ) :=
          mul_le_mul_of_nonneg_left hL (by linarith [hpos (x,v),hpos (y,v)])
        _ = _ := by ring
    have hsub := (hint x).sub (hint y)
    have hadd := (hint x).add (hint y)
    calc
      _ = |∫ v,F (x,v)-F (y,v)| := by rw [integral_sub (hint x) (hint y)]
      _ ≤ ∫ v,|F (x,v)-F (y,v)| := abs_integral_le_integral_abs
      _ ≤ ∫ v,H*r^γ*(F (x,v)+F (y,v)) :=
        integral_mono hsub.abs (hadd.const_mul _) hpt
      _ = H*r^γ*((∫ v,F (x,v))+(∫ v,F (y,v))) := by
        rw [integral_const_mul,integral_add (hint x) (hint y)]
      _ ≤ H*r^γ*(2*R) :=
        mul_le_mul_of_nonneg_left (by linarith [hR x,hR y]) (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg hR0 hr0]
  · have h1 : 1≤r^γ := Real.one_le_rpow (lt_of_not_ge hr).le hγ.le
    calc
      _ ≤ (∫ v,F (x,v))+(∫ v,F (y,v)) := by
        rw [abs_le]; constructor <;> linarith [hρ0 x,hρ0 y]
      _ ≤ 2*R := by linarith [hR x,hR y]
      _ ≤ 2*(1+H)*R*1 := by nlinarith only [mul_nonneg hH hR0]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- A local iteration class with log-Hölder constant H has bounded
density and field and a derivative bound C(1+H), with C independent
of H and the datum. -/
theorem w1_class_linear_field_bound (A c α : ℝ) (hc : 0<c) (hα0 : 0<α) (hα1 : α<1) :
    ∃ C : ℝ,0<C ∧ ∀ (δ H : ℝ) (f : ℝ→Phase→ℝ),
      0≤H→IsLEClass δ A c H α f→∀ t x,
      |spatialDensity f t x|≤C ∧ ‖selfField 1 f t x‖≤C ∧
      ‖fderiv ℝ (selfField 1 f t) x‖≤C*(1+H) := by
  obtain ⟨Cκ,hCκ,hD⟩ := IsLEClass.density_bounds hc
  obtain ⟨D,hD0,hDfield⟩ := kernelConv_C1_holder hα0 hα1
  let M := Cκ*|A|
  let C := 1+M+(4*Real.pi*M+1)+D*(3*M+1)
  have hM0 : 0≤M := by positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro δ H f hH hf t x
  obtain ⟨hρ,hint,hmass,_⟩ := hD δ A H α f hf hα0 t
  have hMA : Cκ*A=M := by unfold M; rw [abs_of_pos hf.tail_const_pos]
  rw [hMA] at hρ
  have hR (x : Pos) : |spatialDensity f t x|≤M := by
    rw [abs_of_nonneg (hρ x).1]; exact (hρ x).2
  have hHρ (x y : Pos) : |spatialDensity f t x-spatialDensity f t y|≤2*(1+H)*M*‖x-y‖^α :=
    w1_velocityIntegral_holder_linear hα0 hH (hf.pos t)
      (hf.integrable_slice hc t) (fun x=>(hρ x).2) (hf.log_holder t) x y
  have hI : ∫ x, |spatialDensity f t x|=1 := by
    rw [←hmass]
    exact integral_congr_ae (ae_of_all _ fun x=>abs_of_nonneg (hρ x).1)
  have hE := norm_kernelConv_le_one (ω:=1) hint hR x
  have hde := (hDfield 1 (spatialDensity f t) M (2*(1+H)*M) hint hR hHρ).2.1 x
  simp only [hI,abs_one,one_mul,mul_one] at hE hde
  have hπ : 0≤4*Real.pi*M := by positivity
  have hDM : 0≤D*(3*M+1) := by positivity
  have h₁ : M≤C := by unfold C; linarith
  have h₂ : 4*Real.pi*M+1≤C := by unfold C; linarith
  have h₃ : D*(3*M+1)≤C := by unfold C; linarith
  refine ⟨(hR x).trans h₁,?_,?_⟩
  · rw [selfField_eq_kernelConv]
    exact hE.trans h₂
  · rw [selfField_eq_kernelConv]
    refine hde.trans ?_
    calc
      _ ≤ D*((3*M+1)*(1+H)) := by
        apply mul_le_mul_of_nonneg_left _ hD0
        nlinarith only [mul_nonneg hM0 hH,hH]
      _ = D*(3*M+1)*(1+H) := by ring
      _ ≤ C*(1+H) := mul_le_mul_of_nonneg_right h₃ (by positivity)

end CoulombCutoff
