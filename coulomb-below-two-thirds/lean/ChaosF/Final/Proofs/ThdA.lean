module

public import ChaosF.Final.Proofs.ThdF7

/-! # Part F, thermal data (`I:thermal`, TeX L11717-11762): the potential and the transport identity

Source: `Coulomb-739.tex` L11717-11762.  For `ThermalData gamma T pad C c f` put
`rho_t(x) = int f_t(x,v) dv`, `U_t = |.|^(-1) * rho_t` (`pot`), and `u_t = log f_t + gamma (|v|^2/2 + U_t)` (`thdU`).

* `thd_pot_joint` (D1, analytic core, OPEN): `(t,x) |-> U_t(x)` is Frechet differentiable at `(s,x)` with derivative
  `(a,b) |-> a * dtPot + <-E, b>`, where `dtPot f s x = int K(x-y) . w f_s(y,w) dy dw` is `partial_t U` (TeX L11735).
* `thd_pot_grad` (D1, sign): `grad U_t = -E_t`, from `thd_pot_joint` (proved).
* `thd_char_u` (D2): along the reference characteristics, `d/ds u_s(phi_s(t,z)) = gamma * partial_t U_s(x(s))`,
  i.e. `D_0 u = gamma partial_t U` (proved from `thd_pot_joint` and the Vlasov equation).

Names carry the prefix `thd_`; the auxiliary definitions live in `ChaosF.Thd`. -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- D1 (analytic core, OPEN). The potential is jointly Frechet differentiable in `(t,x)` on the window,
with partial derivative `dtPot` in time and gradient `-E_t` in space.
Obstacle: differentiation of the Newtonian potential under the integral (the kernel `|x|^(-1)` is singular, the
derivative `|x|^(-2)` is only locally integrable) and the integration by parts in `v` that gives the time derivative
`-div_x int w f dw` of `rho` (needs the Vlasov equation integrated in `v` and decay of `f`). -/
theorem thd_pot_joint {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {s : ℝ}
    (hs : s ∈ paddedWindow T pad) (x : Pos) :
    HasFDerivAt (fun p : ℝ × Pos => pot f p.1 p.2)
      (dtPot f s x • ContinuousLinearMap.fst ℝ ℝ Pos + (innerSL ℝ (-(E f s x))).comp (ContinuousLinearMap.snd ℝ ℝ Pos))
      (s, x) :=
  thd_pot_joint_aux hf hs x

/-- D1 (sign convention): `grad U_t(x) = -E_t(x)`, where `E_t = K * rho_t` (`RepulsiveChaos.E`). -/
theorem thd_pot_grad {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {s : ℝ}
    (hs : s ∈ paddedWindow T pad) (x : Pos) :
    HasGradientAt (pot f s) (-(E f s x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (thd_pot_joint hf hs x).comp x (hasFDerivAt_prodMk_right s x)
  refine h.congr_fderiv ?_
  ext y
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- D2: along the reference characteristics `s |-> (x(s), v(s))` (`d/ds x = v`, `d/ds v = E(s,x)`), the total derivative of
`u` is `gamma` times the time derivative of the potential: `D_0 u = gamma partial_t U` (TeX L11735). -/
theorem thd_char_u {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t s : ℝ}
    (ht : t ∈ paddedWindow T pad) (hs : s ∈ paddedWindow T pad) (z : Phase) :
    HasDerivAt (fun r => thdU γ f r (φ r t z)) (γ * dtPot f s (φ s t z).1) s := by
  set w := φ s t z with hw
  have hcur : HasDerivAt (fun r => φ r t z) (w.2, E f s w.1) s := hφ.deriv t ht s hs z
  have hX : HasDerivAt (fun r => (φ r t z).1) w.2 s := by
    exact (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s hcur
  have hV : HasDerivAt (fun r => (φ r t z).2) (E f s w.1) s := by
    exact (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s hcur
  -- the density is constant along the characteristic: its logarithm has derivative zero
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hmemS : (s, w) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) := ⟨hs, mem_univ _⟩
  have hFd : HasFDerivAt (fun p : ℝ × Phase => f p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, w)) (s, w) :=
    ((hf.smooth.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hmemS)).hasFDerivAt
  have hc1 : HasDerivAt (fun r : ℝ => (r, φ r t z)) (1, (w.2, E f s w.1)) s :=
    (hasDerivAt_id s).prodMk hcur
  have hL := hFd.comp_hasDerivAt s hc1
  rw [hf.equation s hs w] at hL
  have hlog := hL.log (ne_of_gt (hf.positive s hs w))
  -- the potential along the characteristic
  have hG := (thd_pot_joint hf hs w.1).comp_hasDerivAt s ((hasDerivAt_id s).prodMk hX)
  have hN := hV.norm_sq
  have htot := hlog.add (((hN.div_const 2).add hG).const_mul γ)
  refine HasDerivAt.congr_deriv htot ?_
  have hL : (dtPot f s w.1 • ContinuousLinearMap.fst ℝ ℝ Pos + (innerSL ℝ) (-E f s w.1) ∘SL
      ContinuousLinearMap.snd ℝ ℝ Pos) (1, w.2) = dtPot f s w.1 - inner ℝ (E f s w.1) w.2 := by
    simp [innerSL_apply_apply, inner_neg_left, sub_eq_add_neg]
  have hi : inner ℝ (φ s t z).2 (E f s w.1) = inner ℝ (E f s w.1) w.2 := real_inner_comm _ _
  rw [hL, hi, zero_div, zero_add]
  ring
