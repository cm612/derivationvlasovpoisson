import RepulsiveChaos.Likelihood.Outer.Regularity
import RepulsiveChaos.Likelihood.TransportProof
import RepulsiveChaos.Stress.Rest.Growing.Defs

/-!
# Split of RS9 (`rescaled_score_exists`) into 17 lemmas

Notation.  `c = coreRadius δ N`, `W = bumpW δ N` (positive for `N ≥ 1`), `τ u = t₀ + c u / W`, `y = (c • z.1, W • z.2)` the physical phase point of the
rescaled point `z`, `s = score f` (so `s = -∇_v log f`), `L = log f`.
`g₀ (u,z) = -W⁻² L(τ u, y)`.  Then (chain rule, all for `τ u` in the padded window):
* `velGrad g₀ u z = W⁻¹ • s(τ u, y)`,
* `velHess g₀ u z = M(τ u, y)` where `M(t,y) := (fderiv ℝ (s t) y).comp inr = D_v s = -D_v² L` (the factors `W⁻¹ · W` cancel),
* `D_v (velHess g₀) = W • D_v M`,   `D_x (velGrad g₀) = (c/W) • D_x s`,
* `D(velHess g₀)(1,(z.2,0)) = (c/W) • DM(τ,y)(1,(y.2,0))` (the direction `(1,(z.2,0))` maps to `(c/W)(1,(W z.2,0)) = (c/W)(1,(y.2,0))`).

Transport identity (RS9(c), the one that has to be exactly right).  `RepulsiveData.equation` says `∂_t f + v·∇_x f + E·∇_v f = 0`; for `L = log f` (`f > 0`) the same
equation holds.  Write `T = ∂_t + v·∇_x`.  Differentiating once in `v_a`: `(T + E·∇_v) ∂_aL + ∂_{x_a}L = 0` (`E` does not depend on `v`, `∂_{v_a}(v·∇_x L) = ∂_{x_a}L + v·∇_x ∂_aL`).
Differentiating again in `v_b`: `(T + E·∇_v) ∂_a∂_bL + ∂_{x_b}∂_{v_a}L + ∂_{x_a}∂_{v_b}L = 0`.  With `M = D_v s = -D_v²L`, `S = D_x s` (`S_{ab} = ∂_{x_b} s_a = -∂_{x_b}∂_{v_a}L`):
`(T + E·∇_v) M = -(S + Sᵀ) = -2 Sym S` as matrices, i.e. for all `h k`:
`⟨DM(τ,y)(1,(y.2,0)) h, k⟩ = -⟨D_v M(τ,y)[E] h, k⟩ - ⟨S h, k⟩ - ⟨S k, h⟩`  (lemma `score_hessian_transport`).
Sanity checks (done by hand): free streaming `f = F(x - t v, v)`, Gaussian `F`, `E = 0`: `M = a t² + b`, `T M = 2 a t`, `S = -a t`: `T M = -(S+Sᵀ)`; `f = F(v - E t)`, `E` constant:
`M = -ℓ''(v - E t)`, `T M = E ℓ'''`, `E·∇_v M = -E ℓ'''`: `T M = -E·∇_v M`.  The factor `2` and the symmetrisation (both `⟨Sh,k⟩` and `⟨Sk,h⟩`) are as above; `-` signs as above.

What `RepulsiveData` gives (checked, nothing is missing): `smooth` (`C⁴` of `f` on the open set `paddedWindow × Phase`) and `positive` give `L` of class `C⁴`, hence `s` of class `C³`
(already proved: `outer_score_smooth`, `Likelihood/Outer/Regularity.lean`); `field_score_derivatives` with `j = 0,1,2` gives `‖E f t x‖ ≤ Cdata`, `‖D s‖ ≤ Cdata`, `‖D² s‖ ≤ Cdata` on the whole window;
`equation` gives the transport identity.  The `StressScore` constants: `‖velHess‖ ≤ Cdata`, `‖D_v velHess‖ ≤ W Cdata`, `(1+p.T)‖D_x velGrad‖ ≤ (c/W + t) Cdata`
(`p.T c/W = t ≤ blockH N ≤ 1`), `(1+p.T)‖D velHess (1,(z.2,0))‖ ≤ (c/W + t)(Cdata² + 2 Cdata)`; so `Cscore = 8 Cdata + 2 Cdata² + 1` works, with `N₀ = 1`
(`c/W = N^{-7/12 + 1.01 δ} ≤ 1`, `W ≤ 1`, `blockH N ≤ 1` for `N ≥ 1`, `δ ≤ 1/100`).  No regularity of `E` in `t` or `x` is used (`E` is only evaluated, never differentiated).
`RepulsiveData` does not give more than `C⁴`; none is needed: `StressScore` asks `g ∈ C³` (`velHess ∈ C¹`) and `f ∈ C⁴` gives `g ∈ C⁴`.
Library reuse: `outer_score_smooth`, `tp_score_eq_fderiv`, `tp_velInj`, `tp_score_continuousOn` (Likelihood/TransportProof.lean), `norm_iteratedFDeriv_fderiv`, `norm_iteratedFDeriv_one`.
No transport of derivatives of `log f` exists in Part D (`RepulsiveData.equation` is not used anywhere in `RepulsiveChaos/`), nor in Part A in this form (Part A uses `equation` for other statements only).
-/

namespace RepulsiveChaos.ScoreSplit
open MeasureTheory Set
open Classical

/-- The physical time of the rescaled time `u`. -/
noncomputable def tau (c W t₀ u : ℝ) : ℝ := t₀ + c * u / W

/-- The physical phase point of a rescaled phase point. -/
noncomputable def physPt (c W : ℝ) (z : Phase) : Phase := (c • z.1, W • z.2)

/-- `g₀ (u,z) = -W⁻² log f (τ u, physPt z)`  (the formula of RS9). -/
noncomputable def g0 (c W t₀ : ℝ) (f : ℝ → Phase → ℝ) (q : ℝ × Phase) : ℝ :=
  -(W ^ 2)⁻¹ * Real.log (f (tau c W t₀ q.1) (physPt c W q.2))

/-- `g = χ(u) g₀`. -/
noncomputable def gcut (c W t₀ : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (q : ℝ × Phase) : ℝ :=
  χ q.1 * g0 c W t₀ f q

/-- `M(t,y) = D_v s (t,y) = (fderiv (score f t) y) ∘ inr`  (`= -D_v² log f`). -/
noncomputable def scoreHess (f : ℝ → Phase → ℝ) (q : ℝ × Phase) : Pos →L[ℝ] Pos :=
  (fderiv ℝ (score f q.1) q.2).comp (ContinuousLinearMap.inr ℝ Pos Pos)

/-! ## (a) Time cut-off and regularity of `g = χ g₀` -/

/-- (SC1) Smooth cut-off: `χ = 1` on `[a-ε/2, b+ε/2]`, `χ = 0` outside `[a-ε, b+ε]`. [30 lines]
Route: `χ u = smoothTransition ((u-(a-ε))/(ε/2)) * smoothTransition (((b+ε)-u)/(ε/2))`; `Real.smoothTransition.contDiff`, `one_of_one_le`, `zero_of_nonpos`.  (Truth: `a ≤ b`, `ε > 0`.) -/
theorem timeCutoff_exists (a b ε : ℝ) (hε : 0 < ε) (hab : a ≤ b) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ u ∈ Icc (a - ε/2) (b + ε/2), χ u = 1) ∧
      ∀ u, u ∉ Icc (a - ε) (b + ε) → χ u = 0 := by
  sorry

/-- (SC2) `g₀` is `C⁴` on the open set where `τ u` lies in the padded window.  [40 lines]
Route: `g₀ = (-(W²)⁻¹) * (log ∘ f ∘ rmap)`, `rmap q = (τ q.1, physPt q.2)` is affine (`ContDiff`); `hf.smooth.log (hf.positive ..)` (`ContDiffOn.log`) composed by `ContDiffOn.comp` with
`MapsTo rmap U (paddedWindow ×ˢ univ)`; the set is open: preimage of the open `paddedWindow = Ioo` under a continuous map. -/
theorem g0_contDiffOn {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f) (c W t₀ : ℝ) :
    IsOpen {q : ℝ × Phase | tau c W t₀ q.1 ∈ paddedWindow T pad} ∧
    ContDiffOn ℝ 4 (g0 c W t₀ f) {q : ℝ × Phase | tau c W t₀ q.1 ∈ paddedWindow T pad} := by
  sorry

/-- (SC3) A smooth function times a `C^n` function that is supported inside the open set of regularity is globally `C^n`.  [30 lines]
Route: `contDiff_iff_contDiffAt`; at `x ∈ U`: `ContDiffAt.mul` (`hφ.contDiffAt`, `hh.contDiffAt (hU.mem_nhds hx)`); at `x ∉ U`: `x ∉ tsupport φ`, so `φ = 0` on a neighbourhood
(`not_mem_tsupport_iff_eventuallyEq`), and the product is `0` there (`contDiffAt_const.congr_of_eventuallyEq`). -/
theorem contDiff_mul_of_tsupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U)
    {h φ : E → ℝ} {n : ℕ} (hh : ContDiffOn ℝ n h U) (hφ : ContDiff ℝ n φ) (hs : tsupport φ ⊆ U) :
    ContDiff ℝ n (fun q => φ q * h q) := by
  sorry

/-- (SC4) `g = χ g₀` is globally `C³` (indeed `C⁴`) if `χ` is smooth and vanishes outside a closed time interval `[lo,hi]` on which `τ` stays in the padded window.  [30 lines]
Route: `g0_contDiffOn`, `contDiff_mul_of_tsupport` with `φ q = χ q.1` (`ContDiff.comp contDiff_fst`), `tsupport φ ⊆ Icc lo hi ×ˢ univ ⊆ U`
(`closure_minimal`, closedness of `Icc lo hi ×ˢ univ`). -/
theorem gcut_contDiff {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f) (c W t₀ lo hi : ℝ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ0 : ∀ u, u ∉ Icc lo hi → χ u = 0)
    (hwin : ∀ u ∈ Icc lo hi, tau c W t₀ u ∈ paddedWindow T pad) :
    ContDiff ℝ 4 (gcut c W t₀ f χ) := by
  sorry

/-- (SC5) Where `χ = 1`, the cut-off disappears from all the derivatives used by `StressScore`: for `a ≤ y.1 ≤ b`-slab `S = Ioo lo hi` with `χ = 1` on `S`,
`velGrad (gcut ..) y.1 y.2 = velGrad (g0 ..) y.1 y.2`, `velHess` likewise, and the three `fderiv`s of `StressScore` (of `velGrad` in `x`, of `velHess` in `v`, of `velHess` in `(t,z)`) agree at `y ∈ S × Phase`.  [40 lines]
Route: for `u ∈ S`, `gcut (u,w) = 1 * g0 (u,w)` for all `w` (`velGrad`, `velHess` depend on the slice only); `S × Phase` is open, so `Filter.EventuallyEq.fderiv_eq`. -/
theorem gcut_eq_g0_on_slab (c W t₀ : ℝ) (f : ℝ → Phase → ℝ) {χ : ℝ → ℝ} {lo hi : ℝ}
    (hχ1 : ∀ u ∈ Ioo lo hi, χ u = 1) (t : ℝ) (ht : t ∈ Ioo lo hi) (z : Phase) :
    velGrad (gcut c W t₀ f χ) t z = velGrad (g0 c W t₀ f) t z ∧
    velHess (gcut c W t₀ f χ) t z = velHess (g0 c W t₀ f) t z ∧
    fderiv ℝ (fun v => velHess (gcut c W t₀ f χ) t (z.1, v)) z.2 = fderiv ℝ (fun v => velHess (g0 c W t₀ f) t (z.1, v)) z.2 ∧
    fderiv ℝ (fun x => velGrad (gcut c W t₀ f χ) t (x, z.2)) z.1 = fderiv ℝ (fun x => velGrad (g0 c W t₀ f) t (x, z.2)) z.1 ∧
    fderiv ℝ (fun y : ℝ × Phase => velHess (gcut c W t₀ f χ) y.1 y.2) (t, z) =
      fderiv ℝ (fun y : ℝ × Phase => velHess (g0 c W t₀ f) y.1 y.2) (t, z) := by
  sorry

/-- (SC6) For `g ∈ C³`: `velGrad g` and `velHess g` are `C¹` jointly in `(t,z)`.  [60 lines]
Route: `velGrad g t z = (toDual).symm ((fderiv ℝ g (t,(z.1,·)))...)`: write `velGrad g = (toDual ℝ Pos).symm ∘ (precomposition with `inr∘inr`) ∘ fderiv ℝ g` as a composition of the `C²` map `fderiv ℝ g`
(`ContDiff.fderiv_right`) with a continuous linear map (`ContinuousLinearMap.compL`, as in `outer_score_smooth`); then `velHess g (t,z) = (fderiv ℝ (velGrad g) (t,z)).comp inr∘inr`
(by `HasFDerivAt.comp` as in `tp_score_eq_fderiv`), again `C¹`.  (Same statement as `RemovableSplit.velDerivs_contDiff` (RS2); prove once.) -/
theorem velDerivs_contDiff {g : ℝ × Phase → ℝ} (hg : ContDiff ℝ 3 g) :
    ContDiff ℝ 1 (fun z : ℝ × Phase => velGrad g z.1 z.2) ∧ ContDiff ℝ 1 (fun z : ℝ × Phase => velHess g z.1 z.2) := by
  sorry

/-! ## (b) Formulas for the derivatives of `g₀` and the `StressScore` bounds -/

/-- (SC7) `velGrad g₀ u z = W⁻¹ • s(τ u, physPt z)` for `τ u` in the padded window (`W > 0`).  [50 lines]
Route: `v ↦ g₀(u,(z.1,v)) = -W⁻² log f(τ, (c z.1, W v))`; `tp_score_eq_fderiv`-style chain rule: `HasFDerivAt (fun v => f τ (c z.1, W • v)) ((fderiv (f τ) y).comp inr ∘ (W • id))`,
`HasFDerivAt.log` (`f > 0`), then `gradient` of `v ↦ -W⁻² log f(...)` is `-W⁻² · W · ∇_v log f = W⁻¹ • score` (`tp_score_eq_fderiv` or directly `score := -gradient (log f)`);
use `gradient` of a composition with the scalar map `W • ·`: `gradient (fun v => φ (W • v)) v = W • gradient φ (W • v)` (`HasFDerivAt.comp`, `toDual`). -/
theorem velGrad_g0 {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f) {c W t₀ : ℝ} (hW : 0 < W)
    {u : ℝ} (hu : tau c W t₀ u ∈ paddedWindow T pad) (z : Phase) :
    velGrad (g0 c W t₀ f) u z = W⁻¹ • score f (tau c W t₀ u) (physPt c W z) := by
  sorry

/-- (SC8) `velHess g₀ u z = scoreHess f (τ u, physPt z)` (factors `W⁻¹ · W` cancel); `D_v velHess = W • D_v M`; `D_x velGrad = (c/W) • D_x s`; and the chain rule for the `(t,z)`-derivative
along `(1,(z.2,0))`.  [90 lines; split into the four statements below if needed]
Route: SC7 (valid for all `v`, so `v ↦ velGrad g₀ u (z.1,v) = W⁻¹ • s(τ,(c z.1, W v))`), `HasFDerivAt.comp` with the affine map `rmap`; `outer_score_smooth` gives differentiability of `s` (`ContDiffOn.differentiableOn`, `IsOpen`).
(i) formula for `velHess`; (ii) formula for `D_v velHess`; (iii) formula for `D_x velGrad`; (iv) `velHess g₀ = scoreHess f ∘ rmap` on the open set `{τ u ∈ window}`, hence `fderiv` along `(1,(z.2,0))` is
`(c/W) • fderiv (scoreHess f) (τ, physPt z) (1, ((physPt z).2, 0))` (derivative of `rmap` in this direction is `(c/W, (c • z.2, 0))`; `c • z.2`-component is `0` in the second slot: `(c/W)•(1,(W z.2,0))`). -/
theorem velHess_g0_formulas {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f) {c W t₀ : ℝ}
    (hc : 0 < c) (hW : 0 < W) {u : ℝ} (hu : tau c W t₀ u ∈ paddedWindow T pad) (z : Phase) :
    velHess (g0 c W t₀ f) u z = scoreHess f (tau c W t₀ u, physPt c W z) ∧
    fderiv ℝ (fun v => velHess (g0 c W t₀ f) u (z.1, v)) z.2 =
      W • fderiv ℝ (fun w : Pos => scoreHess f (tau c W t₀ u, ((physPt c W z).1, w))) (physPt c W z).2 ∧
    fderiv ℝ (fun x => velGrad (g0 c W t₀ f) u (x, z.2)) z.1 =
      (c / W) • fderiv ℝ (fun x : Pos => score f (tau c W t₀ u) (x, (physPt c W z).2)) (physPt c W z).1 ∧
    fderiv ℝ (fun y : ℝ × Phase => velHess (g0 c W t₀ f) y.1 y.2) (u, z) (1, (z.2, 0)) =
      (c / W) • fderiv ℝ (scoreHess f) (tau c W t₀ u, physPt c W z) (1, ((physPt c W z).2, 0)) := by
  sorry

/-- (SC9) Bounds from `field_score_derivatives` (`j = 0,1,2`): `‖E f t x‖ ≤ C`, `‖scoreHess f (t,y)‖ ≤ C`, `‖D_x s‖ ≤ C`, `‖D_v scoreHess‖ ≤ C`.  [60 lines]
Route: `hf.field_score_derivatives t ht (x,v) j`, `norm_iteratedFDeriv_zero`, `norm_iteratedFDeriv_one`, `norm_iteratedFDeriv_fderiv`; operator norms of the injections `inl`, `inr` are `≤ 1`
(`ContinuousLinearMap.opNorm_comp_le`, `opNorm_le_bound`, as in `tp_density_score_bound`).  Note `‖a‖ + ‖b‖ ≤ C` gives each term `≤ C`. -/
theorem score_derivative_bounds {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (y : Phase) :
    ‖E f t y.1‖ ≤ C ∧ ‖scoreHess f (t, y)‖ ≤ C ∧
    ‖fderiv ℝ (fun x : Pos => score f t (x, y.2)) y.1‖ ≤ C ∧
    ‖fderiv ℝ (fun w : Pos => scoreHess f (t, (y.1, w))) y.2‖ ≤ C := by
  sorry

/-! ## (c) The transport identity -/

/-- (SC10) The equation for `log f`: `D(log f)(t,z)(1,(z.2, E f t z.1)) = 0`.  [25 lines]
Route: `hf.equation t ht z`, `HasFDerivAt.log` (`(fderiv f)/f`), `hf.positive`, `ContDiffOn.differentiableOn` on the open set. -/
theorem log_equation {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) (t, z) (1, (z.2, E f t z.1)) = 0 := by
  sorry

/-- (SC11) First differentiation in `v`: with `L = log f`, `X = (1,(z.2,E))`, `k̃ = (0,(0,k))`, `k̂ = (0,(k,0))`:
`D²L(t,z)[k̃, X] + DL(t,z)[k̂] = 0`.  [60 lines]
Route: the function `w ↦ DL(t,(z.1,w))(1,(w, E f t z.1))` is identically `0` on `Pos` (SC10 at `(z.1,w)`; `E f t z.1` does not depend on `w`); differentiate it at `w = z.2` in the direction `k`
(`HasFDerivAt` of `w ↦ fderiv L (t,(z.1,w))` is `(fderiv (fderiv L)).comp(inr∘inr)`; apply to the fixed-in-`w` vector via `HasFDerivAt.clm_apply`; the vector `(1,(w,E))` has derivative `k̂`);
uniqueness of derivatives of the zero function (`HasFDerivAt.unique` / `fderiv_const`). -/
theorem log_vderiv1 {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) (k : Pos) :
    fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))) (t, z) (0, (0, k)) (1, (z.2, E f t z.1)) +
      fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) (t, z) (0, (k, 0)) = 0 := by
  sorry

/-- (SC12) Second differentiation in `v`: for `h k : Pos`,
`D³L[h̃,k̃,X] + D²L[k̃, ĥ] + D²L[h̃, k̂] = 0`  (`D³L[h̃,k̃,X] = ((T + E·∇_v) ∂_h∂_k L)`).  [70 lines]
Route: differentiate `w ↦ D²L(t,(z.1,w))[k̃, (1,(w,E))] + DL(t,(z.1,w))[k̂]` (identically `0` by SC11 at `(z.1,w)`) at `w = z.2` in the direction `h`; product rule for the three pieces
(`D³L`, the dependence of `X` on `w` gives `D²L[k̃,ĥ]`, and `D²L[h̃,k̂]` from `DL[k̂]`).  Needs `L ∈ C⁴`: `ContDiffAt ℝ 4 L (t,z)`. -/
theorem log_vderiv2 {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) (h k : Pos) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)))) (t, z) (0, (0, h)) (0, (0, k)) (1, (z.2, E f t z.1)) +
      fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))) (t, z) (0, (0, k)) (0, (h, 0)) +
      fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))) (t, z) (0, (0, h)) (0, (k, 0)) = 0 := by
  sorry

/-- (SC13) THE TRANSPORT IDENTITY for the score Hessian.  For `τ` in the padded window, `y = (x,v)`, `h k : Pos`, with `S = D_x s(τ,(·,v))(x)`:
`⟨DM(τ,y)(1,(v,0)) h, k⟩ = -⟨D_vM(τ,y)[E f τ x] h, k⟩ - ⟨S h, k⟩ - ⟨S k, h⟩`,
i.e. `(∂_t + v·∇_x) D_v s = -E·∇_v D_v s - (S + Sᵀ)`.  [100 lines]
Route: rewrite `⟨M(τ,y) h, k⟩ = -D²L[(0,(0,h)),(0,(0,k))]` (since `s = -∇_v L`, `tp_score_eq_fderiv`, i.e. `⟨s(t,y),k⟩ = -DL(t,y)(0,(0,k))`);
the left side is `-D³L[(1,(v,0)), h̃, k̃]` hence, by symmetry of the third derivative in the first two slots (`ContDiffAt.isSymmSndFDerivAt` for `D L` at order `3`), `= -D³L[h̃,k̃,(1,(v,0))]`;
`⟨D_vM[E] h,k⟩ = -D³L[(0,(0,E)),h̃,k̃]`; `⟨Sh,k⟩ = -D²L[ĥ,k̃]`, `⟨Sk,h⟩ = -D²L[k̂,h̃]`; sum of the vector fields `(1,(v,0)) + (0,(0,E)) = X`, so the claim is SC12
(`D³L` is linear in its last slot) plus symmetry of `D²L` (`isSymmSndFDerivAt`).  Uses `L ∈ C⁴` at `(τ,y)`. -/
theorem score_hessian_transport {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {τ : ℝ} (hτ : τ ∈ paddedWindow T pad) (y : Phase) (h k : Pos) :
    inner ℝ (fderiv ℝ (scoreHess f) (τ, y) (1, (y.2, 0)) h) k =
      - inner ℝ (fderiv ℝ (fun w : Pos => scoreHess f (τ, (y.1, w))) y.2 (E f τ y.1) h) k
      - inner ℝ (fderiv ℝ (fun x : Pos => score f τ (x, y.2)) y.1 h) k
      - inner ℝ (fderiv ℝ (fun x : Pos => score f τ (x, y.2)) y.1 k) h := by
  sorry

/-- (SC14) Norm of the material derivative of the score Hessian: `‖DM(τ,y)(1,(y.2,0))‖ ≤ C² + 2C`.  [50 lines]
Route: `ContinuousLinearMap.opNorm_le_bound`; for `h`, take `k = DM(..) h` in SC13: `‖DM h‖² ≤ (‖D_vM‖ ‖E‖ ‖h‖ + 2 ‖S‖ ‖h‖) ‖DM h‖` (Cauchy-Schwarz `real_inner_le_norm`, `ContinuousLinearMap.le_opNorm`),
the bounds from SC9; divide by `‖DM h‖` (the case `DM h = 0` is trivial). -/
theorem score_hessian_material_bound {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {τ : ℝ} (hτ : τ ∈ paddedWindow T pad) (y : Phase) :
    ‖fderiv ℝ (scoreHess f) (τ, y) (1, (y.2, 0))‖ ≤ C * C + 2 * C := by
  sorry

/-! ## Scales, and the parent -/

/-- (SC15) The scales for `N ≥ 1`, `0 ≤ δ ≤ 1/100`: `0 < c`, `0 < W`, `W ≤ 1`, `c/W ≤ 1`, `blockH N ≤ 1`.  [30 lines]
Route: `Real.rpow_pos_of_pos`; `Real.rpow_le_one_of_one_le_of_nonpos`; `c/W = N^{-2/3+δ-(-1/12-δ/100)}` (`Real.rpow_sub`), exponent `-7/12 + 101 δ/100 ≤ -7/12 + 101/10000 < 0`;
`blockH N = √(N^{-1/3}) ≤ 1` (`Real.sqrt_le_one`).  (Positivity of `c`, `W` is also `rs_core_pos'`, `rs_bump_pos'` of `Blocks/Scaling/Paths.lean`.) -/
theorem scales_le_one (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/100) (N : ℕ) (hN : 1 ≤ N) :
    0 < coreRadius δ N ∧ 0 < bumpW δ N ∧ bumpW δ N ≤ 1 ∧ coreRadius δ N / bumpW δ N ≤ 1 ∧ blockH N ≤ 1 := by
  sorry

/-- (SC16) The five `StressScore` bounds for `g₀`, for `u ∈ [0,p.T]` with `τ u ∈ [t₀, t₀+t] ⊂ [0,T] ⊂` window.  [60 lines]
Route: SC8 formulas, SC9, SC14, `scales_le_one` (`c/W ≤ 1`, `W ≤ 1`), `(1+p.T) c/W = c/W + t ≤ 2` since `p.T = t W/c` and `t ≤ blockH N ≤ 1`.  The sum of the four terms is
`≤ C + W C + 2 (C + C² + 2C) ≤ 8C + 2C²` (`‖velHess‖ ≤ C`, `‖D_v velHess‖ ≤ W C ≤ C`, `(1+pT)(c/W) ≤ 2`, `C ≥ 0` from `RepulsiveData.C_pos`). -/
theorem g0_stress_bounds {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {c W t₀ t pT : ℝ} (hc : 0 < c) (hW : 0 < W) (hW1 : W ≤ 1) (hcW : c / W ≤ 1) (ht1 : t ≤ 1) (ht0 : 0 ≤ t)
    (hpT : pT = t * W / c) (ht₀ : t₀ ∈ Icc 0 T) (ht₀t : t₀ + t ≤ T) {u : ℝ} (hu : u ∈ Icc 0 pT) (z : Phase) :
    ‖velHess (g0 c W t₀ f) u z‖ +
      ‖fderiv ℝ (fun v => velHess (g0 c W t₀ f) u (z.1, v)) z.2‖ +
      (1 + pT) * (‖fderiv ℝ (fun x => velGrad (g0 c W t₀ f) u (x, z.2)) z.1‖ +
        ‖fderiv ℝ (fun y : ℝ × Phase => velHess (g0 c W t₀ f) y.1 y.2) (u, z) (1, (z.2, 0))‖) ≤
      8 * C + 2 * C * C := by
  sorry

/-- (RS9) PARENT, statement unchanged; proved from SC1-SC16: `N₀ = 1`, `Cscore = 8 Cdata + 2 Cdata² + 1` (any constant `≥` the bound of SC16, `> 0`).  [100 lines]
Route: `scales_le_one`; `p.T = t W/c ≥ 0`; `ε := (pad/2) W/c`, `timeCutoff_exists 0 p.T ε` gives `χ`; `lo = -ε`, `hi = p.T + ε` with `τ(-ε) = t₀ - pad/2 > -pad`, `τ(p.T+ε) = t₀ + t + pad/2 < T + pad`
(`τ` increasing, `c/W > 0`); `g := gcut c W t₀ f χ`.  `StressScore`: (1) `ContDiff ℝ 1 g` from `gcut_contDiff` (`C⁴`, `ContDiff.of_le`); (2)-(3) `velDerivs_contDiff` (`C³`); (4) for `t ∈ [0,p.T]`: `t ∈ Ioo (-ε/2) (p.T+ε/2)`,
`gcut_eq_g0_on_slab` replaces `g` by `g₀` in the four norms, then `g0_stress_bounds`.  The identity on `[0,p.T]`: `χ u = 1` (`u ∈ Icc (0-ε/2) (p.T+ε/2)`), so `g (u,z) = 1 * g₀ (u,z)`, which is the stated formula by `rfl`. -/
theorem rescaled_score_exists (δ σ T pad Cdata cdata : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ Cscore : ℝ, 0 < Cscore ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (f : ℝ → Phase → ℝ), RepulsiveData T pad Cdata cdata f → ∀ (t₀ t : ℝ),
      t₀ ∈ Icc 0 T → t₀+t ≤ T → 0 ≤ t → t ≤ blockH N → ∀ p : StressParams, p.N = N → p.T = t*bumpW δ N/coreRadius δ N →
      ∃ g : ℝ × Phase → ℝ, StressScore p Cscore g ∧ ∀ u ∈ Icc 0 p.T, ∀ z : Phase,
        g (u,z) = -((bumpW δ N)^2)⁻¹*Real.log (f (t₀+coreRadius δ N*u/bumpW δ N) (coreRadius δ N • z.1,bumpW δ N • z.2)) := by
  sorry

end RepulsiveChaos.ScoreSplit
