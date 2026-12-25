module

public import ChaosF.Final.Proofs.ThdC

/-! # Part F, thermal data: the clause `free` of `PotData` (D4)

Here `S(t,z) = score f t z - gamma v` (`thdS`) and `Lam = log f`.  Proved: the velocity-slice derivatives of `S` as
second derivatives of `Lam` (`thd_inner_S`, `thd_H_formula`, `thd_Dyx_formula`), the third-derivative identities
(`thd_T_vv`, `thd_X_part` of `ThdC`), and the bound of `D_free D_v S` (`thd_free_bound`). -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- the thermal velocity field `S = score f - gamma v` as a function of the phase point. -/
noncomputable def thdS {γ : ℝ} (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : Pos := score f t z - γ • z.2

theorem thd_lam_hasFDerivAt {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {q : ℝ × Phase} (hq : q ∈ paddedWindow T pad ×ˢ (univ : Set Phase)) :
    HasFDerivAt (thdLam f) (fderiv ℝ (thdLam f) q) q := by
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  exact ((thd_lam_contDiffOn hf).contDiffAt (hopen.mem_nhds hq)).differentiableAt (by simp) |>.hasFDerivAt

/-- `D lam(q)(w_e) = d/dv_e log f`, i.e. the velocity-slice derivative of the logarithm. -/
theorem thd_lam_wv {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {t : ℝ} {z : Phase} (ht : (t, z) ∈ paddedWindow T pad ×ˢ (univ : Set Phase)) (e : Pos) :
    fderiv ℝ (thdLam f) (t, z) (thdWv e) = fderiv ℝ (fun u : Pos => Real.log (f t (z.1, u))) z.2 e := by
  have hΛ := thd_lam_hasFDerivAt hf ht
  have hinc : HasFDerivAt (fun w : Phase => (t, w)) (ContinuousLinearMap.inr ℝ ℝ Phase) z :=
    hasFDerivAt_prodMk_right t z
  have hinc2 : HasFDerivAt (fun u : Pos => (z.1, u)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hc := (hΛ.comp z.2 (hinc.comp z.2 hinc2))
  have key : fderiv ℝ (fun u : Pos => thdLam f (t, (z.1, u))) z.2 e = fderiv ℝ (thdLam f) (t, z) (thdWv e) := by
    have h := hc.fderiv
    have h2 := congrArg (fun L : Pos →L[ℝ] ℝ => L e) h
    exact h2.trans rfl
  exact key.symm

/-- Phase-level form of the velocity derivative: `inner (S (t,z)) e = -D lam(t,z)(w_e) - gamma <v,e>`. -/
theorem thd_inner_S {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {t : ℝ} {z : Phase} (ht : (t, z) ∈ paddedWindow T pad ×ˢ (univ : Set Phase)) (e : Pos) :
    inner ℝ (thdS (γ := γ) f t z) e = -(fderiv ℝ (thdLam f) (t, z) (thdWv e)) - γ * inner ℝ z.2 e := by
  rw [thd_lam_wv hf ht e]
  unfold thdS score
  rw [inner_sub_left, real_inner_smul_left, inner_neg_left, inner_gradient_left]


theorem thd_line_hasDerivAt (q w : ℝ × Phase) : HasDerivAt (fun s : ℝ => q + s • w) w 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q

/-- the derivative of the first derivative of `lam` along a line, in the direction `w`. -/
theorem thd_D1_line {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {q : ℝ × Phase} (hq : q ∈ paddedWindow T pad ×ˢ (univ : Set Phase)) (w : ℝ × Phase) :
    HasDerivAt (fun s : ℝ => fderiv ℝ (thdLam f) (q + s • w)) (fderiv ℝ (fderiv ℝ (thdLam f)) q w) 0 := by
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hΛd : ContDiffAt ℝ ∞ (thdLam f) q := (thd_lam_contDiffOn hf).contDiffAt (hopen.mem_nhds hq)
  have hD1d : HasFDerivAt (fderiv ℝ (thdLam f)) (fderiv ℝ (fderiv ℝ (thdLam f)) q) q :=
    ((hΛd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h0 : HasFDerivAt (fderiv ℝ (thdLam f)) (fderiv ℝ (fderiv ℝ (thdLam f)) q) ((fun s : ℝ => q + s • w) 0) := by
    simpa using hD1d
  convert (h0.comp (0 : ℝ) (thd_line_hasDerivAt q w).hasFDerivAt).hasDerivAt using 1 <;> simp [Function.comp_def]

/-- the velocity-velocity second derivative: `D^2 lam(q)(w_e', w_e) = -<D_v S(q)(e'), e> - gamma <e',e>`. -/
theorem thd_H_formula {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {t : ℝ} {z : Phase} (ht : (t, z) ∈ paddedWindow T pad ×ˢ (univ : Set Phase)) (e e' : Pos) :
    fderiv ℝ (fderiv ℝ (thdLam f)) (t, z) (thdWv e') (thdWv e)
      = -inner ℝ (fderiv ℝ (thdS (γ := γ) f t) z (0, e')) e - γ * inner ℝ e' e := by
  have hq : (t, z) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) := ht
  have hS : HasFDerivAt (thdS (γ := γ) f t) (fderiv ℝ (thdS (γ := γ) f t) z) z := by
    have hv := (thd_vel_thermal hf).slice t ht.1
    exact ((hv.differentiable (by norm_num)) z).hasFDerivAt
  set ζ : Phase := ((0 : Pos), e') with hζ
  have hl : HasDerivAt (fun s : ℝ => z + s • ζ) ζ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ζ).const_add z
  have hS' : HasFDerivAt (thdS (γ := γ) f t) (fderiv ℝ (thdS (γ := γ) f t) z) (z + (0 : ℝ) • ζ) := by
    simpa using hS
  have hA : HasDerivAt (fun s : ℝ => inner ℝ (thdS (γ := γ) f t (z + s • ζ)) e)
      (inner ℝ (fderiv ℝ (thdS (γ := γ) f t) z ζ) e) 0 := by
    have h1 := (hS'.comp (0 : ℝ) hl.hasFDerivAt).hasDerivAt
    have h2 := h1.inner ℝ (hasDerivAt_const (0 : ℝ) e)
    simpa using h2
  have hB1 := (thd_D1_line hf hq (thdWv e')).clm_apply (hasDerivAt_const (0 : ℝ) (thdWv e))
  have hB2 : HasDerivAt (fun s : ℝ => inner ℝ (z.2 + s • e') e) (inner ℝ e' e) 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).smul_const e').const_add z.2).inner ℝ (hasDerivAt_const (0 : ℝ) e)
    simpa using h1
  have hB : HasDerivAt (fun s : ℝ => -(fderiv ℝ (thdLam f) ((t, z) + s • thdWv e') (thdWv e))
      - γ * inner ℝ (z.2 + s • e') e) (-(fderiv ℝ (fderiv ℝ (thdLam f)) (t, z) (thdWv e') (thdWv e))
      - γ * inner ℝ e' e) 0 := by
    convert (hB1.neg).sub (hB2.const_mul γ) using 1
    simp
  have heq : (fun s : ℝ => inner ℝ (thdS (γ := γ) f t (z + s • ζ)) e) =ᶠ[𝓝 0]
      (fun s : ℝ => -(fderiv ℝ (thdLam f) ((t, z) + s • thdWv e') (thdWv e))
      - γ * inner ℝ (z.2 + s • e') e) := by
    filter_upwards [thd_line_mem hq (thdWv e')] with s hs
    have hpt : z + s • ζ = (z.1, z.2 + s • e') := by
      simp [hζ, Prod.ext_iff]
    have hpt2 : (t, z) + s • thdWv e' = (t, (z.1, z.2 + s • e')) := by
      simp [thdWv, Prod.ext_iff]
    have hs' : (t, (z.1, z.2 + s • e')) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) := by
      rw [← hpt2]; exact hs
    have h1 := thd_inner_S (t := t) (z := (z.1, z.2 + s • e')) hf hs' e
    rw [hpt, hpt2]
    exact h1
  have key := hA.unique (hB.congr_of_eventuallyEq heq)
  linarith [key]

/-- the position-velocity second derivative: `D^2 lam(q)(y_e, w_e') = -<D_x S(q)(e), e'>`. -/
theorem thd_Dyx_formula {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {t : ℝ} {z : Phase} (ht : (t, z) ∈ paddedWindow T pad ×ˢ (univ : Set Phase)) (e e' : Pos) :
    fderiv ℝ (fderiv ℝ (thdLam f)) (t, z) (thdYx e) (thdWv e')
      = -inner ℝ (fderiv ℝ (thdS (γ := γ) f t) z (e, 0)) e' := by
  have hq : (t, z) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) := ht
  have hS : HasFDerivAt (thdS (γ := γ) f t) (fderiv ℝ (thdS (γ := γ) f t) z) z := by
    have hv := (thd_vel_thermal hf).slice t ht.1
    exact ((hv.differentiable (by norm_num)) z).hasFDerivAt
  set ζ : Phase := (e, (0 : Pos)) with hζ
  have hl : HasDerivAt (fun s : ℝ => z + s • ζ) ζ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ζ).const_add z
  have hS' : HasFDerivAt (thdS (γ := γ) f t) (fderiv ℝ (thdS (γ := γ) f t) z) (z + (0 : ℝ) • ζ) := by
    simpa using hS
  have hA : HasDerivAt (fun s : ℝ => inner ℝ (thdS (γ := γ) f t (z + s • ζ)) e')
      (inner ℝ (fderiv ℝ (thdS (γ := γ) f t) z ζ) e') 0 := by
    have h1 := (hS'.comp (0 : ℝ) hl.hasFDerivAt).hasDerivAt
    have h2 := h1.inner ℝ (hasDerivAt_const (0 : ℝ) e')
    simpa using h2
  have hB1 := (thd_D1_line hf hq (thdYx e)).clm_apply (hasDerivAt_const (0 : ℝ) (thdWv e'))
  have hB : HasDerivAt (fun s : ℝ => -(fderiv ℝ (thdLam f) ((t, z) + s • thdYx e) (thdWv e'))
      - γ * inner ℝ z.2 e') (-(fderiv ℝ (fderiv ℝ (thdLam f)) (t, z) (thdYx e) (thdWv e'))) 0 := by
    convert hB1.neg.sub ((hasDerivAt_const (0 : ℝ) (inner ℝ z.2 e')).const_mul γ) using 1
    simp
  have heq : (fun s : ℝ => inner ℝ (thdS (γ := γ) f t (z + s • ζ)) e') =ᶠ[𝓝 0]
      (fun s : ℝ => -(fderiv ℝ (thdLam f) ((t, z) + s • thdYx e) (thdWv e'))
      - γ * inner ℝ z.2 e') := by
    filter_upwards [thd_line_mem hq (thdYx e)] with s hs
    have hpt : z + s • ζ = (z.1 + s • e, z.2) := by
      simp [hζ, Prod.ext_iff]
    have hpt2 : (t, z) + s • thdYx e = (t, (z.1 + s • e, z.2)) := by
      simp [thdYx, Prod.ext_iff]
    have hs' : (t, (z.1 + s • e, z.2)) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) := by
      rw [← hpt2]; exact hs
    have h1 := thd_inner_S (t := t) (z := (z.1 + s • e, z.2)) hf hs' e'
    rw [hpt, hpt2]
    simpa using h1
  have key := hA.unique (hB.congr_of_eventuallyEq heq)
  linarith [key]

end ChaosF.Thd
