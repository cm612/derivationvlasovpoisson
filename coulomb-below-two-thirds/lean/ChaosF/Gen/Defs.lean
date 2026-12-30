module

public import ChaosF.Setting.Basic
public import RepulsiveChaos.Likelihood.Average
public import RepulsiveChaos.Likelihood.TransportProof
public import RepulsiveChaos.Likelihood.Outer.Regularity
public import ChaosF.Section6.Proofs.LogLip

/-! # Part F, general velocity field: definitions and data classes

Source: `Coulomb-739.tex` L11596-11640 (`weak:result`: a potential `phi` in place of `-log f`), L11717-11758 (`I:thermal`).

The velocity field `s` of the pair weight is a parameter: `s = score f` (the headline programme), `s = grad_v phi` (weak form),
`s = score f - gamma v` (thermal).  The density `f` keeps its own data:

* `DensData`: the clauses of `eq:data` which concern `f` only (smoothness, positivity, probability, exponential bounds).
* `BaseData`: `ChaosData` with the bounds of the score only for the derivatives of order 1, 2, 3 (so that thermal data qualify).
* `VelData`: the bounds of the velocity field which the programme uses in place of those of the score.
* `PotData`: `s = grad_v h` (used only in the signed estimate of the work).

The Lipschitz bound of `log f` in the position is NOT a clause of `BaseData`: see `LogLipX`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos
open scoped ContDiff

/-! ## The kernels of a velocity field -/

/-- The uncentred pair kernel of a velocity field `s` (`pairScore` for `s = score f`). -/
noncomputable def pairS (s : ℝ → Phase → Pos) (K : Pos → Pos) (t : ℝ) (z z' : Phase) : ℝ :=
  inner ℝ (s t z - s t z') (K (z.1 - z'.1))

/-- The doubly centred kernel under the law of `f t` (`centredScore` for `s = score f`). -/
noncomputable def centredS (s : ℝ → Phase → Pos) (f : ℝ → Phase → ℝ) (K : Pos → Pos) (t : ℝ) : Phase → Phase → ℝ :=
  centreKernel (markLaw f t) (pairS s K t)

/-- `q sum_{i<j}` of the centred kernel (`scoreSum` for `s = score f`). -/
noncomputable def scoreSumS {N : ℕ} (s : ℝ → Phase → Pos) (f : ℝ → Phase → ℝ) (K : Pos → Pos) (t : ℝ) (Z : Config N) : ℝ :=
  charge N * pairSum Finset.univ (centredS s f K t) Z

noncomputable def primitivePS (s : ℝ → Phase → Pos) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (K : Pos → Pos) (N : ℕ) (τ t : ℝ) (z z' : Phase) : ℝ :=
  charge N * ∫ u in Icc 0 τ, (1 - u / τ) * centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z')

noncomputable def primitiveBS (s : ℝ → Phase → Pos) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (K : Pos → Pos) (N : ℕ) (τ t : ℝ) (z z' : Phase) : ℝ :=
  charge N * ∫ u in Icc 0 τ, τ⁻¹ * centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z')

/-- `J_s(t,x) = int f(t,x,v) s(t,x,v) dv` (TeX L11615); zero for `s = score f`. -/
noncomputable def velJ (s : ℝ → Phase → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  ∫ v : Pos, f t (x, v) • s t (x, v)

theorem pairS_score (f : ℝ → Phase → ℝ) (K : Pos → Pos) : pairS (score f) K = pairScore f K := rfl

theorem centredS_score (f : ℝ → Phase → ℝ) (K : Pos → Pos) : centredS (score f) f K = centredScore f K := rfl

theorem scoreSumS_score {N : ℕ} (f : ℝ → Phase → ℝ) (K : Pos → Pos) (t : ℝ) (Z : Config N) :
    scoreSumS (score f) f K t Z = scoreSum f K t Z := rfl

theorem primitivePS_score (f : ℝ → Phase → ℝ) : primitivePS (score f) f = primitiveP f := rfl

theorem primitiveBS_score (f : ℝ → Phase → ℝ) : primitiveBS (score f) f = primitiveB f := rfl

/-! ## The classes -/

/-- The bounds of a velocity field which the programme uses in place of those of the score (no gradient structure). -/
structure VelData (T pad C : ℝ) (s : ℝ → Phase → Pos) : Prop where
  cont : ContinuousOn (fun p : ℝ × Phase => s p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase))
  slice : ∀ t ∈ paddedWindow T pad, ContDiff ℝ 3 (s t)
  jets : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j (s t) z‖ ≤ C

/-- `s = grad_v h`.  No bound on `h` itself and none on `log f`; used only for the signed work on a fixed set. -/
structure PotData (T pad C : ℝ) (h : ℝ → Phase → ℝ) (s : ℝ → Phase → Pos) : Prop extends VelData T pad C s where
  grad : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, s t z = gradient (fun v : Pos => h t (z.1, v)) z.2
  smooth : ∀ t ∈ paddedWindow T pad, ContDiff ℝ (⊤ : ℕ∞) (h t)
  time : ∀ i ≤ 2, ContDiffOn ℝ 1 (fun p : ℝ × Phase => iteratedFDeriv ℝ i (h p.1) p.2)
    (paddedWindow T pad ×ˢ (univ : Set Phase))
  free : ∀ t ∈ paddedWindow T pad, ∀ (x v : Pos),
    ‖deriv (fun τ : ℝ => fderiv ℝ (fun w : Pos => s (t + τ) (x + τ • v, w)) v) 0‖ ≤ C

/-- The clauses of `eq:data` which concern the density only; all that the kernel lemmas need of `f`. -/
structure DensData (T pad C c : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  T_pos : 0 < T
  pad_pos : 0 < pad
  C_pos : 0 < C
  c_pos : 0 < c
  smooth4 : ContDiffOn ℝ 4 (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase))
  positive : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, 0 < f t z
  probability : ∀ t ∈ paddedWindow T pad, Integrable (f t) volume ∧ ∫ z, f t z = 1
  density_derivatives : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 3 →
    ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖))

/-- `ChaosData` without the bound of the score itself (only its derivatives of order 1, 2, 3). -/
structure BaseData (T pad C c : ℝ) (f : ℝ → Phase → ℝ) : Prop extends DensData T pad C c f where
  smooth : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase))
  equation : ∀ t ∈ paddedWindow T pad, ∀ z : Phase,
    fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (1, (z.2, E f t z.1)) = 0
  field_derivatives : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 3 →
    ‖iteratedFDeriv ℝ j (E f t) z.1‖ ≤ C
  score_derivatives : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), 1 ≤ j → j ≤ 3 →
    ‖iteratedFDeriv ℝ j (score f t) z‖ ≤ C

/-- `log f` is `C1`-Lipschitz in the position on `[0,T]`.  Proved for `ChaosData` (`ChaosData.logLipX`); for thermal data it
is TeX L11744-11758 (still to be proved), hence it is not a clause of `BaseData`. -/
def LogLipX (T C1 : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T, ∀ x x' v : Pos, |Real.log (f t (x, v)) - Real.log (f t (x', v))| ≤ C1 * ‖x - x'‖

/-! ## The score of a density -/

/-- The score is `C^3` jointly in time and phase (copy of `outer_score_smooth`, density hypotheses only). -/
theorem gen_score_contDiffOn {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) :
    ContDiffOn ℝ 3 (fun p : ℝ × Phase => score f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) := by
  let S := paddedWindow T pad ×ˢ (univ : Set Phase)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  let F : ℝ × Phase → ℝ := fun p => Real.log (f p.1 p.2)
  have hF : ContDiffOn ℝ 4 F S := hf.smooth4.log (fun p hp => (hf.positive _ hp.1 _).ne')
  let L : Pos →L[ℝ] ℝ × Phase :=
    (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)
  have hD : ContDiffOn ℝ 3 (fderiv ℝ F) S := hF.fderiv_of_isOpen hS (by norm_num)
  let W : (ℝ × Phase →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ Pos (ℝ × Phase) ℝ).flip L
  have hW : ContDiffOn ℝ 3 (fun p => -(InnerProductSpace.toDual ℝ Pos).symm (W (fderiv ℝ F p))) S :=
    ((InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (W.contDiff.comp_contDiffOn hD)).neg
  refine hW.congr ?_
  rintro ⟨t, x, v⟩ hp
  have hd : HasFDerivAt F (fderiv ℝ F (t, x, v)) (t, x, v) :=
    ((hF.contDiffAt (hS.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
  have hin : HasFDerivAt (fun w : Pos => (t, x, w)) L v :=
    (hasFDerivAt_prodMk_right t (x, v)).comp v (hasFDerivAt_prodMk_right x v)
  have he := (hd.comp v hin).fderiv
  change score f t (x, v) = -(InnerProductSpace.toDual ℝ Pos).symm (W (fderiv ℝ F (t, x, v)))
  unfold score gradient
  rw [show fderiv ℝ (fun w : Pos => Real.log (f t (x, w))) v = (fderiv ℝ F (t, x, v)).comp L from he]
  rfl

theorem gen_score_slice {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : ContDiff ℝ 3 (score f t) :=
  (gen_score_contDiffOn hf).comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩)

/-! ## Conversions -/

theorem DensData.of_repulsive {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (h : RepulsiveData T pad C c f) :
    DensData T pad C c f :=
  ⟨h.T_pos, h.pad_pos, h.C_pos, h.c_pos, h.smooth, h.positive, h.probability, h.density_derivatives⟩

theorem ChaosData.toBaseData {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (h : ChaosData T pad C c f) :
    BaseData T pad C c f where
  toDensData := DensData.of_repulsive h.toRepulsive
  smooth := h.smooth
  equation := h.equation
  field_derivatives t ht z j hj :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (h.field_score_derivatives t ht z j hj)
  score_derivatives t ht z j _ hj :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (h.field_score_derivatives t ht z j hj)

instance {T pad C c : ℝ} {f : ℝ → Phase → ℝ} : CoeOut (ChaosData T pad C c f) (BaseData T pad C c f) :=
  ⟨ChaosData.toBaseData⟩

instance {T pad C c : ℝ} {f : ℝ → Phase → ℝ} : CoeOut (BaseData T pad C c f) (DensData T pad C c f) :=
  ⟨BaseData.toDensData⟩

instance {T pad C c : ℝ} {f : ℝ → Phase → ℝ} : CoeOut (ChaosData T pad C c f) (DensData T pad C c f) :=
  ⟨fun h => DensData.of_repulsive h.toRepulsive⟩

theorem ChaosData.toDensData {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (h : ChaosData T pad C c f) :
    DensData T pad C c f :=
  DensData.of_repulsive h.toRepulsive

theorem ThermalData.toDensData {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (h : ThermalData γ T pad C c f) :
    DensData T pad C c f :=
  ⟨h.T_pos, h.pad_pos, h.C_pos, h.c_pos, h.smooth.of_le (by norm_cast), h.positive, h.probability,
    h.density_derivatives⟩

/-- `s = score f - gamma v` is a velocity field with the constant of the thermal data. -/
theorem VelData.of_thermal {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (h : ThermalData γ T pad C c f) :
    VelData T pad C (fun t w => score f t w - γ • w.2) where
  cont := (gen_score_contDiffOn h.toDensData).continuousOn.sub
    ((continuous_snd.comp continuous_snd).const_smul γ).continuousOn
  slice _ ht := (gen_score_slice h.toDensData ht).sub (contDiff_snd.const_smul γ)
  jets := h.thermal_score_derivatives

theorem VelData.of_repulsive {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (h : RepulsiveData T pad C c f) :
    VelData T pad C (score f) where
  cont := (gen_score_contDiffOn (DensData.of_repulsive h)).continuousOn
  slice _ ht := gen_score_slice (DensData.of_repulsive h) ht
  jets t ht z j hj := (le_add_of_nonneg_left (norm_nonneg _)).trans (h.field_score_derivatives t ht z j hj)

theorem VelData.of_chaos {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (h : ChaosData T pad C c f) :
    VelData T pad C (score f) :=
  VelData.of_repulsive h.toRepulsive

/-- Thermal data are base data, with the constant `C + |gamma|`. -/
theorem ThermalData.toBaseData {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (h : ThermalData γ T pad C c f) :
    BaseData T pad (C + |γ|) c f := by
  have hC : C ≤ C + |γ| := le_add_of_nonneg_right (abs_nonneg γ)
  have hd := h.toDensData
  refine
    { T_pos := h.T_pos, pad_pos := h.pad_pos, C_pos := h.C_pos.trans_le hC, c_pos := h.c_pos, smooth4 := hd.smooth4
      positive := h.positive, probability := h.probability
      density_derivatives := fun t ht z j hj =>
        (h.density_derivatives t ht z j hj).trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
      smooth := h.smooth, equation := h.equation
      field_derivatives := fun t ht z j hj => (h.field_derivatives t ht z j hj).trans hC
      score_derivatives := ?_ }
  intro t ht z j h1 hj
  have hv := VelData.of_thermal h
  let L : Phase →L[ℝ] Pos := γ • ContinuousLinearMap.snd ℝ Pos Pos
  have hsplit : score f t = (fun w : Phase => score f t w - γ • w.2) + (L : Phase → Pos) := by
    funext w
    simp [L]
  have hj' : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  have hL : ‖iteratedFDeriv ℝ j (L : Phase → Pos) z‖ ≤ |γ| := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have hLd : fderiv ℝ (L : Phase → Pos) = fun _ => L := funext fun _ => L.fderiv
    rw [hLd]
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      refine L.opNorm_le_bound (abs_nonneg γ) fun w => ?_
      change ‖γ • w.2‖ ≤ |γ| * ‖w‖
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_snd_le _) (abs_nonneg γ)
    | succ k =>
      rw [iteratedFDeriv_succ_const]
      simp
  rw [hsplit, iteratedFDeriv_add_apply ((hv.slice t ht).of_le hj').contDiffAt
    (L.contDiff.of_le le_top).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hv.jets t ht z j hj) hL)

/-- The Lipschitz bound of `log f` in the position, uniformly in the datum. -/
theorem ChaosData.logLipX (T pad C c : ℝ) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C c f → LogLipX T C1 f :=
  ChaosF.Proofs.log_lip_x T pad C c

theorem LogLipX.mono {T C C' : ℝ} {f : ℝ → Phase → ℝ} (h : LogLipX T C f) (hC : C ≤ C') : LogLipX T C' f :=
  fun t ht x x' v => (h t ht x x' v).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

/-- A positive constant for all data with `LogLipX T C`. -/
theorem logLipX_const (T C : ℝ) : ∃ C1 : ℝ, 0 < C1 ∧ ∀ f : ℝ → Phase → ℝ, LogLipX T C f → LogLipX T C1 f :=
  ⟨max C 1, lt_max_of_lt_right one_pos, fun _ h => h.mono (le_max_left _ _)⟩

/-- Used by conversions of proofs written for `ChaosData`. -/
theorem BaseData.toBaseData {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (h : BaseData T pad C c f) : BaseData T pad C c f := h

/-! ## Elementary facts of a velocity field -/

namespace VelData

variable {T pad C : ℝ} {s : ℝ → Phase → Pos}

theorem norm_le (hs : VelData T pad C s) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) : ‖s t z‖ ≤ C := by
  have h := hs.jets t ht z 0 (by norm_num)
  rwa [norm_iteratedFDeriv_zero] at h

theorem C_nonneg (hs : VelData T pad C s) {t : ℝ} (ht : t ∈ paddedWindow T pad) : 0 ≤ C :=
  (norm_nonneg _).trans (hs.norm_le ht 0)

theorem differentiable (hs : VelData T pad C s) {t : ℝ} (ht : t ∈ paddedWindow T pad) : Differentiable ℝ (s t) :=
  (hs.slice t ht).differentiable (by norm_num)

theorem lip (hs : VelData T pad C s) {t : ℝ} (ht : t ∈ paddedWindow T pad) (a b : Phase) :
    ‖s t a - s t b‖ ≤ C * ‖a - b‖ := by
  have hb : ∀ z : Phase, ‖fderiv ℝ (s t) z‖ ≤ C := fun z => by
    have h := hs.jets t ht z 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at h
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hs.differentiable ht x) (fun x _ => hb x)
    convex_univ (mem_univ b) (mem_univ a)

theorem continuous_slice (hs : VelData T pad C s) {t : ℝ} (ht : t ∈ paddedWindow T pad) : Continuous (s t) :=
  (hs.slice t ht).continuous

theorem measurable_slice (hs : VelData T pad C s) {t : ℝ} (ht : t ∈ paddedWindow T pad) : Measurable (s t) :=
  (hs.continuous_slice ht).measurable

theorem continuousOn_time (hs : VelData T pad C s) (z : Phase) :
    ContinuousOn (fun t : ℝ => s t z) (paddedWindow T pad) :=
  hs.cont.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, mem_univ _⟩)

theorem mono {C' : ℝ} (hs : VelData T pad C s) (h : C ≤ C') : VelData T pad C' s :=
  ⟨hs.cont, hs.slice, fun t ht z j hj => (hs.jets t ht z j hj).trans h⟩

end VelData

end ChaosF
