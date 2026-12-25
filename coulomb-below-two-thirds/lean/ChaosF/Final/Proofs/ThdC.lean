module

public import ChaosF.Final.Proofs.ThdB

/-! # Part F, thermal data: transport identities for the third derivative of `log f` (for the clause `free`, D4)

Notation: `Lam = log f` on `ℝ × Phase`, `X(q) = (1, (v, E(t,x)))` the Vlasov field, `w_e = (0,(0,e))` a velocity direction,
`y_e = (0,(e,0))` a position direction.  Proved here: the equation along the field (`thd_lam_equation`), its differentiation in a
velocity direction (`thd_star`), the Schwarz symmetries of the derivatives of `Lam` (`thd_D2_symm`, `thd_D3_symm_ab`,
`thd_D3_symm_bc`), and the position-direction part of the third derivative along `X` (`thd_X_part`). -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- the logarithm of the datum, as a function on `ℝ × Phase`. -/
noncomputable def thdLam (f : ℝ → Phase → ℝ) (q : ℝ × Phase) : ℝ := Real.log (f q.1 q.2)


theorem thd_lam_contDiffOn {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) :
    ContDiffOn ℝ ∞ (thdLam f) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
  hf.smooth.log (fun q hq => (hf.positive q.1 hq.1 q.2).ne')

/-- symmetry of the second derivative of the log-density at a point of the window. -/
theorem thd_D2_symm {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {q : ℝ × Phase} (hq : q ∈ paddedWindow T pad ×ˢ (univ : Set Phase)) (a b : ℝ × Phase) :
    fderiv ℝ (fderiv ℝ (thdLam f)) q a b = fderiv ℝ (fderiv ℝ (thdLam f)) q b a := by
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hΛd : ContDiffAt ℝ ∞ (thdLam f) q := (thd_lam_contDiffOn hf).contDiffAt (hopen.mem_nhds hq)
  exact hΛd.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) a b

/-- symmetry of the third derivative in the two derivative directions. -/
theorem thd_D3_symm_ab {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {q : ℝ × Phase} (hq : q ∈ paddedWindow T pad ×ˢ (univ : Set Phase)) (a b c : ℝ × Phase) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) q a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) q b a c := by
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hΛd : ContDiffAt ℝ ∞ (thdLam f) q := (thd_lam_contDiffOn hf).contDiffAt (hopen.mem_nhds hq)
  have hD1 : ContDiffAt ℝ 2 (fderiv ℝ (thdLam f)) q := hΛd.fderiv_right (m := 2) (by norm_num)
  have hs := hD1.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  rw [hs a b]

/-- symmetry of the third derivative in the two value directions. -/
theorem thd_D3_symm_bc {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {q : ℝ × Phase} (hq : q ∈ paddedWindow T pad ×ˢ (univ : Set Phase)) (a b c : ℝ × Phase) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) q a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) q a c b := by
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  -- the second derivative is symmetric on a neighbourhood, so its derivative is too
  have hev : ∀ᶠ p in 𝓝 q, ∀ b c : ℝ × Phase, fderiv ℝ (fderiv ℝ (thdLam f)) p b c = fderiv ℝ (fderiv ℝ (thdLam f)) p c b :=
    Filter.eventually_of_mem (hopen.mem_nhds hq) (fun p hp b c => thd_D2_symm hf hp b c)
  have hD2 : HasFDerivAt (fderiv ℝ (fderiv ℝ (thdLam f))) (fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) q) q := by
    have hΛd : ContDiffAt ℝ ∞ (thdLam f) q := (thd_lam_contDiffOn hf).contDiffAt (hopen.mem_nhds hq)
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (thdLam f))) q :=
      (hΛd.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
    exact (h2.differentiableAt (by simp)).hasFDerivAt
  -- the derivative of `p |-> D2 p b c - D2 p c b`, which vanishes near q
  have hdiff : ∀ b c : ℝ × Phase, fderiv ℝ (fun p => fderiv ℝ (fderiv ℝ (thdLam f)) p b c) q a
      = fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) q a b c := by
    intro b c
    have h := ((hD2.clm_apply (hasFDerivAt_const b q)).clm_apply (hasFDerivAt_const c q))
    rw [h.fderiv]
    simp
  have he : (fun p => fderiv ℝ (fderiv ℝ (thdLam f)) p b c) =ᶠ[𝓝 q]
      (fun p => fderiv ℝ (fderiv ℝ (thdLam f)) p c b) := hev.mono fun p hp => hp b c
  rw [← hdiff b c, ← hdiff c b, he.fderiv_eq]
/-- the velocity field of the Vlasov flow in the phase space `ℝ × Phase` (time, position, velocity). -/
noncomputable def thdX (f : ℝ → Phase → ℝ) (q : ℝ × Phase) : ℝ × Phase := (1, (q.2.2, E f q.1 q.2.1))

/-- the velocity direction `(0,(0,e))` and the position direction `(0,(e,0))`. -/
def thdWv (e : Pos) : ℝ × Phase := (0, (0, e))
def thdYx (e : Pos) : ℝ × Phase := (0, (e, 0))


/-- The equation in the form used for the transport: `Dlam(q)(X(q)) = 0` on the window. -/
theorem thd_lam_equation {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {q : ℝ × Phase} (hq : q ∈ paddedWindow T pad ×ˢ (univ : Set Phase)) :
    fderiv ℝ (thdLam f) q (thdX f q) = 0 := by
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hF : HasFDerivAt (fun p : ℝ × Phase => f p.1 p.2) (fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) q) q :=
    ((hf.smooth.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hq)).hasFDerivAt
  have hL := hF.log (ne_of_gt (hf.positive q.1 hq.1 q.2))
  have h0 := hf.equation q.1 hq.1 q.2
  have hX : thdX f q = (1, (q.2.2, E f q.1 q.2.1)) := rfl
  change fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) q (thdX f q) = 0
  rw [hL.fderiv, hX]
  simp [h0]

theorem thdX_line (f : ℝ → Phase → ℝ) (q : ℝ × Phase) (e : Pos) (s : ℝ) :
    thdX f (q + s • thdWv e) = thdX f q + s • thdYx e := by
  simp [thdX, thdWv, thdYx]

/-- Differentiating the equation in the velocity direction `e` (a line argument, so no derivative of `E` is used):
`D^2 lam(q)(e_v, X(q)) = - D lam(q)(e_x)`. -/
theorem thd_star {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {q : ℝ × Phase} (hq : q ∈ paddedWindow T pad ×ˢ (univ : Set Phase)) (e : Pos) :
    fderiv ℝ (fderiv ℝ (thdLam f)) q (thdWv e) (thdX f q) = - fderiv ℝ (thdLam f) q (thdYx e) := by
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hΛd : ContDiffAt ℝ ∞ (thdLam f) q := (thd_lam_contDiffOn hf).contDiffAt (hopen.mem_nhds hq)
  have hD1 : ContDiffAt ℝ 1 (fderiv ℝ (thdLam f)) q := hΛd.fderiv_right (m := 1) (by simp)
  have hD1d : HasFDerivAt (fderiv ℝ (thdLam f)) (fderiv ℝ (fderiv ℝ (thdLam f)) q) q :=
    (hD1.differentiableAt (by simp)).hasFDerivAt
  have hℓ : HasDerivAt (fun s : ℝ => q + s • thdWv e) (thdWv e) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (thdWv e)).const_add q
  have hD1' : HasFDerivAt (fderiv ℝ (thdLam f)) (fderiv ℝ (fderiv ℝ (thdLam f)) q) (q + (0 : ℝ) • thdWv e) := by
    simpa using hD1d
  have hg1 := hD1'.comp_hasDerivAt (0 : ℝ) hℓ
  have hg2 : HasDerivAt (fun s : ℝ => thdX f q + s • thdYx e) (thdYx e) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (thdYx e)).const_add (thdX f q)
  have hg := hg1.clm_apply hg2
  -- the product vanishes near `0`
  have hzero : (fun s : ℝ => (fderiv ℝ (thdLam f) (q + s • thdWv e)) (thdX f q + s • thdYx e)) =ᶠ[𝓝 0]
      (fun _ => (0 : ℝ)) := by
    have hcont : Continuous (fun s : ℝ => q + s • thdWv e) := by fun_prop
    have hmem : (fun s : ℝ => q + s • thdWv e) ⁻¹' (paddedWindow T pad ×ˢ (univ : Set Phase)) ∈ 𝓝 (0 : ℝ) := by
      apply hcont.continuousAt.preimage_mem_nhds
      simpa using hopen.mem_nhds hq
    filter_upwards [hmem] with s hs
    have h1 := thd_lam_equation hf hs
    rw [thdX_line] at h1
    exact h1
  have h0 : HasDerivAt (fun s : ℝ => (fderiv ℝ (thdLam f) (q + s • thdWv e)) (thdX f q + s • thdYx e)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero
  have hval := hg.unique h0
  simp at hval
  linarith


/-- a neighbourhood of `0` of the parameters `s` with `q + s w` in the window. -/
theorem thd_line_mem {T pad : ℝ} {q : ℝ × Phase} (hq : q ∈ paddedWindow T pad ×ˢ (univ : Set Phase))
    (w : ℝ × Phase) : ∀ᶠ s in 𝓝 (0 : ℝ), q + s • w ∈ paddedWindow T pad ×ˢ (univ : Set Phase) := by
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hcont : Continuous (fun s : ℝ => q + s • w) := by fun_prop
  have := hcont.continuousAt (x := 0) |>.preimage_mem_nhds (by simpa using hopen.mem_nhds hq)
  exact this

/-- The position-direction part of the third derivative along the Vlasov field:
`D^3 lam(X; e_v, e'_v) = -D^2 lam(e'_v, e_x) - D^2 lam(e_v, e'_x)`. -/
theorem thd_X_part {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {q : ℝ × Phase} (hq : q ∈ paddedWindow T pad ×ˢ (univ : Set Phase)) (e e' : Pos) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) q (thdX f q) (thdWv e) (thdWv e')
      = - fderiv ℝ (fderiv ℝ (thdLam f)) q (thdWv e') (thdYx e)
        - fderiv ℝ (fderiv ℝ (thdLam f)) q (thdWv e) (thdYx e') := by
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hΛd : ContDiffAt ℝ ∞ (thdLam f) q := (thd_lam_contDiffOn hf).contDiffAt (hopen.mem_nhds hq)
  have hD1d : HasFDerivAt (fderiv ℝ (thdLam f)) (fderiv ℝ (fderiv ℝ (thdLam f)) q) q :=
    ((hΛd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hD2 : HasFDerivAt (fderiv ℝ (fderiv ℝ (thdLam f))) (fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) q) q := by
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (thdLam f))) q :=
      (hΛd.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
    exact (h2.differentiableAt (by simp)).hasFDerivAt
  -- step A: symmetries move the position-free slot
  have hA : fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) q (thdX f q) (thdWv e) (thdWv e')
      = fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) q (thdWv e') (thdWv e) (thdX f q) := by
    rw [thd_D3_symm_ab hf hq, thd_D3_symm_bc hf hq, thd_D3_symm_ab hf hq]
  -- step B: differentiate `D^2 lam(e_v, X) = - D lam(e_x)` in the direction `e'_v`
  have hB : fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) q (thdWv e') (thdWv e) (thdX f q)
      + fderiv ℝ (fderiv ℝ (thdLam f)) q (thdWv e) (thdYx e')
      = - fderiv ℝ (fderiv ℝ (thdLam f)) q (thdWv e') (thdYx e) := by
    have hline : ∀ w : ℝ × Phase, HasDerivAt (fun s : ℝ => q + s • w) w 0 := fun w => by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
    have hL : HasDerivAt (fun s : ℝ => fderiv ℝ (fderiv ℝ (thdLam f)) (q + s • thdWv e'))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) q (thdWv e')) 0 := by
      have h0 : HasFDerivAt (fun p => fderiv ℝ (fderiv ℝ (thdLam f)) p)
          (fderiv ℝ (fderiv ℝ (fderiv ℝ (thdLam f))) q) ((fun s : ℝ => q + s • thdWv e') 0) := by
        simpa using hD2
      have h2 := (h0.comp (0 : ℝ) (hline (thdWv e')).hasFDerivAt).hasDerivAt
      convert h2 using 1 <;> simp [Function.comp_def]
    have hL1 : ∀ w : ℝ × Phase, HasDerivAt (fun s : ℝ => fderiv ℝ (thdLam f) (q + s • w))
        (fderiv ℝ (fderiv ℝ (thdLam f)) q w) 0 := by
      intro w
      have h0 : HasFDerivAt (fderiv ℝ (thdLam f)) (fderiv ℝ (fderiv ℝ (thdLam f)) q) (q + (0 : ℝ) • w) := by
        rw [zero_smul, add_zero]; exact hD1d
      exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => q + s • w) (0 : ℝ) h0 (hline w)
    have hc := hL.clm_apply (hasDerivAt_const (0 : ℝ) (thdWv e))
    have hX : HasDerivAt (fun s : ℝ => thdX f q + s • thdYx e') (thdYx e') 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (thdYx e')).const_add (thdX f q)
    have hg := hc.clm_apply hX
    have hh : HasDerivAt (fun s : ℝ => -(fderiv ℝ (thdLam f) (q + s • thdWv e') (thdYx e)))
        (-(fderiv ℝ (fderiv ℝ (thdLam f)) q (thdWv e') (thdYx e))) 0 := by
      have h1 := ((hL1 (thdWv e')).clm_apply (hasDerivAt_const (0 : ℝ) (thdYx e))).neg
      convert h1 using 1 <;> simp
    have heq : (fun s : ℝ => fderiv ℝ (fderiv ℝ (thdLam f)) (q + s • thdWv e') (thdWv e)
          (thdX f q + s • thdYx e')) =ᶠ[𝓝 0]
        (fun s : ℝ => -(fderiv ℝ (thdLam f) (q + s • thdWv e') (thdYx e))) := by
      filter_upwards [thd_line_mem hq (thdWv e')] with s hs
      have h1 := thd_star hf hs e
      rw [thdX_line] at h1
      exact h1
    have key := hg.unique (hh.congr_of_eventuallyEq heq)
    simp only [zero_smul, add_zero, map_zero] at key
    linarith [key]
  linarith [hA, hB]

end ChaosF.Thd
