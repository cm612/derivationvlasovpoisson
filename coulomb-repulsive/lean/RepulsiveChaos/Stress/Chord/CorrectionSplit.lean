module

public import RepulsiveChaos.Stress.Chord.CorrectionLocal
public import RepulsiveChaos.Stress.Chord.Primitive

/-! # Part F-III. Splitting of the velocity term and the `Φ_b` derivative (F8–F12). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressChord

open MeasureTheory Set Filter Topology
open scoped ENNReal

section F8
variable {n d : ℕ}

theorem scaledN_swap {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) :
    scaledN a H τ j i = -scaledN a H τ i j := by
  unfold scaledN relN relR relX
  rw [show a.x (τ / H) j - a.x (τ / H) i = -(a.x (τ / H) i - a.x (τ / H) j) by abel,
    norm_neg, smul_neg]

theorem scaledForce_swap {n : ℕ} (p : StressParams) (a : StressPaths n) (H τ : ℝ) (i j : Fin n) :
    scaledForce p a H τ j i = scaledForce p a H τ i j := by
  unfold scaledForce scaledR relR relX
  rw [norm_sub_rev]

theorem scaledAccel_split {n : ℕ} (p : StressParams) (a : StressPaths n) (H τ : ℝ) (i : Fin n) :
    scaledAccel p a H τ i =
      ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), scaledForce p a H τ i j • scaledN a H τ i j +
        (H ^ 2)⁻¹ • a.f (τ / H) i := by
  unfold scaledAccel dimAccel
  rw [smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  unfold scaledForce scaledN scaledR
  congr 1
  ring

/-- F8: the velocity term of `Φ1'` splits into the external force and the pair forces. -/
theorem phi1_velocity_split (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) {H : ℝ}
    (hH : 1 ≤ H) (τ : ℝ) (c : FrameTests d) (b : Frame)
    (hd : ∀ i j, i ≠ j → 0 < scaledR a H τ i j) :
    (∑ i, inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledAccel p a H τ i))
        (gradient (c.test b) (frameZ a P H τ b i))) =
      extDeriv p a P H τ c b +
        ∑ i, ∑ j ∈ Finset.Ioi i, scaledForce p a H τ i j *
          (inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledN a H τ i j))
              (gradient (c.test b) (frameZ a P H τ b i)) -
            inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ j) (scaledN a H τ i j))
              (gradient (c.test b) (frameZ a P H τ b j))) := by
  set G : Fin n → Fin n → ℝ := fun i j => scaledForce p a H τ i j *
    inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledN a H τ i j))
      (gradient (c.test b) (frameZ a P H τ b i)) with hG
  have hGswap : ∀ i j, G j i = -(scaledForce p a H τ i j *
      inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ j) (scaledN a H τ i j))
        (gradient (c.test b) (frameZ a P H τ b j))) := by
    intro i j
    simp only [hG]
    rw [scaledForce_swap, scaledN_swap, map_neg, inner_neg_left, mul_neg]
  have hsum : ∑ i, inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledAccel p a H τ i))
        (gradient (c.test b) (frameZ a P H τ b i)) =
      extDeriv p a P H τ c b + ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), G i j := by
    unfold extDeriv
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [scaledAccel_split, map_add, map_sum, inner_add_left, sum_inner]
    simp only [map_smul, real_inner_smul_left, hG]
    rw [add_comm]
  rw [hsum]
  congr 1
  rw [← sum_pairs_reindex G]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hGswap i j]
  simp only [hG]
  ring

end F8

section F9helpers
variable {n d : ℕ}

theorem ac_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ → ℝ} {α β : ℝ}
    (h : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) α β) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, f i t) α β := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (ContDiffOn.absolutelyContinuousOnInterval (f := fun _ : ℝ => (0:ℝ)) (a := α) (b := β)
      contDiffOn_const)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ac_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : ℝ → E}
    {α β : ℝ} (hαβ : α ≤ β) (hx : AbsolutelyContinuousOnInterval x α β)
    (hy : AbsolutelyContinuousOnInterval y α β) :
    AbsolutelyContinuousOnInterval (fun t => inner ℝ (x t) (y t)) α β := by
  have hxy : AbsolutelyContinuousOnInterval (fun t => x t + y t) α β := hx.add hy
  have hsq : ∀ f : ℝ → E, AbsolutelyContinuousOnInterval f α β →
      AbsolutelyContinuousOnInterval (fun t => ‖f t‖ ^ 2) α β := fun f hf =>
    ac_comp_contDiffOn (f := fun z : E => ‖z‖ ^ 2) (U := univ) isOpen_univ
      (contDiff_norm_sq ℝ).contDiffOn hαβ hf (fun t _ => mem_univ _)
  have h := (((hsq _ hxy).sub (hsq _ hx)).sub (hsq _ hy)).const_mul (1 / 2 : ℝ)
  refine h.congr ?_
  intro t _
  simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply]
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (x t) (y t)]
  simp only [sq]
  ring

end F9helpers

section F9frame
variable {d : ℕ}

/-- The spatial projection followed by the time-zero embedding, as a continuous linear map. -/
noncomputable def stLin (P : CoordinateProj d) : Pos →L[ℝ] Space (d + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => spaceTimeVector 0 (projection P x)
      map_add' := fun x y => by
        ext k
        refine Fin.cases ?_ (fun j => ?_) k <;> simp [spaceTimeVector_apply, projection]
      map_smul' := fun c x => by
        ext k
        refine Fin.cases ?_ (fun j => ?_) k <;> simp [spaceTimeVector_apply, projection] }

theorem spaceTimeVector_eq_add_time (t : ℝ) (y : Space d) :
    spaceTimeVector t y = spaceTimeVector 0 y + t • spaceTimeVector 1 (0 : Space d) := by
  ext k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [spaceTimeVector_apply]

theorem frameZ_eq {n : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (i : Fin n) :
    frameZ a P H τ b i = stLin P (a.x (τ / H) i) +
      τ • (spaceTimeVector 1 (0 : Space d) - stLin P (frameVec b)) := by
  unfold frameZ
  rw [spaceTimeVector_eq_add_time τ, smul_sub]
  have h1 : spaceTimeVector 0 (projection P (a.x (τ / H) i - τ • frameVec b)) =
      stLin P (a.x (τ / H) i) - τ • stLin P (frameVec b) := by
    rw [← map_smul, ← map_sub]
    rfl
  rw [h1]
  abel

theorem frameH_eq {n : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (i : Fin n) :
    frameH a P H τ b i = stLin P (scaledV a H τ i) +
      (spaceTimeVector 1 (0 : Space d) - stLin P (frameVec b)) := by
  unfold frameH
  rw [spaceTimeVector_eq_add_time 1]
  have h1 : spaceTimeVector 0 (projection P (scaledV a H τ i - frameVec b)) =
      stLin P (scaledV a H τ i) - stLin P (frameVec b) := by
    rw [← map_sub]
    rfl
  rw [h1, one_smul]
  abel

theorem frameZ_hasDerivAt {n : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (i : Fin n) (hx : HasDerivAt (fun τ => a.x (τ / H) i) (scaledV a H τ i) τ) :
    HasDerivAt (fun τ => frameZ a P H τ b i) (frameH a P H τ b i) τ := by
  have e : (fun τ => frameZ a P H τ b i) = fun τ => stLin P (a.x (τ / H) i) +
      τ • (spaceTimeVector 1 (0 : Space d) - stLin P (frameVec b)) :=
    funext fun τ => frameZ_eq a P H τ b i
  rw [e, frameH_eq]
  have h1 := (stLin P).hasFDerivAt.comp_hasDerivAt τ hx
  have h2 : HasDerivAt (fun τ : ℝ => τ • (spaceTimeVector 1 (0 : Space d) - stLin P (frameVec b)))
      (spaceTimeVector 1 (0 : Space d) - stLin P (frameVec b)) τ := by
    simpa using (hasDerivAt_id τ).smul_const (spaceTimeVector 1 (0 : Space d) - stLin P (frameVec b))
  exact h1.add h2

theorem locA_eq_frameH {n : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (i : Fin n) :
    locA P b (scaledV a H τ i) = frameChi a H τ b i • frameH a P H τ b i := rfl

theorem inner_locA_quad (φ : Space (d + 1) → ℝ) {n : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (i : Fin n) :
    inner ℝ (locA P b (scaledV a H τ i))
        (fderiv ℝ (gradient φ) (frameZ a P H τ b i) (frameH a P H τ b i)) =
      kineticTerm a P H τ b φ i := by
  rw [locA_eq_frameH, kineticTerm, quad, real_inner_smul_left, real_inner_comm]

end F9frame


/-! F9 -/
section F9
variable {n d : ℕ}

theorem phi1_ac_deriv (p : StressParams) (a : StressPaths n) (ha : StressData p a) (P : CoordinateProj d)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) {φ : Space (d + 1) → ℝ}
    (hφ : AdmissibleTest φ) (b : Frame) :
    AbsolutelyContinuousOnInterval (fun τ => corrPhi1 a P H τ b φ) 0 (H * s) ∧
    ∀ᵐ τ, τ ∈ Ioo 0 (H * s) → HasDerivAt (fun τ => corrPhi1 a P H τ b φ)
      ((∑ i, kineticTerm a P H τ b φ i) +
        ∑ i, inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledAccel p a H τ i))
          (gradient φ (frameZ a P H τ b i))) τ := by
  have hH0 := speedScale_pos hH
  have hHs : 0 ≤ H * s := mul_nonneg hH0.le hs.1
  have hlocA1 : ContDiff ℝ 1 (locA P b) := (locA_contDiff P b).of_le (by simp)
  have hgrad1 : ContDiff ℝ 1 (gradient φ) := (gradient_contDiff hφ).of_le (by simp)
  have hdiffA : Differentiable ℝ (locA P b) := hlocA1.differentiable (by simp)
  have hdiffG : Differentiable ℝ (gradient φ) := hgrad1.differentiable (by simp)
  have hAC : ∀ i ∈ (Finset.univ : Finset (Fin n)), AbsolutelyContinuousOnInterval
      (fun τ => inner ℝ (locA P b (scaledV a H τ i)) (gradient φ (frameZ a P H τ b i))) 0 (H * s) := by
    intro i _
    have hV : AbsolutelyContinuousOnInterval (fun τ => locA P b (scaledV a H τ i)) 0 (H * s) :=
      ac_comp_contDiffOn (f := locA P b) (U := univ) isOpen_univ hlocA1.contDiffOn
        hHs (path_regularity p a ha hH hs i).1 (fun τ _ => mem_univ _)
    have hZ : AbsolutelyContinuousOnInterval (fun τ => frameZ a P H τ b i) 0 (H * s) := by
      have e : (fun τ => frameZ a P H τ b i) = fun τ => stLin P (a.x (τ / H) i) +
          τ • (spaceTimeVector 1 (0 : Space d) - stLin P (frameVec b)) :=
        funext fun τ => frameZ_eq a P H τ b i
      rw [e]
      have hx := (path_regularity p a ha hH hs i).2.2.1
      have hlin : AbsolutelyContinuousOnInterval
          (fun τ : ℝ => τ • (spaceTimeVector 1 (0 : Space d) - stLin P (frameVec b))) 0 (H * s) :=
        (contDiff_id.smul contDiff_const).contDiffOn.absolutelyContinuousOnInterval
      exact (ac_comp_contDiffOn (f := stLin P) (U := univ) isOpen_univ
        (stLin P).contDiff.contDiffOn hHs hx (fun τ _ => mem_univ _)).add hlin
    have hG : AbsolutelyContinuousOnInterval (fun τ => gradient φ (frameZ a P H τ b i)) 0 (H * s) :=
      ac_comp_contDiffOn (f := gradient φ) (U := univ) isOpen_univ
        hgrad1.contDiffOn hHs hZ (fun τ _ => mem_univ _)
    exact ac_inner hHs hV hG
  have hae : ∀ᵐ τ ∂(volume : Measure ℝ), ∀ i, τ ∈ Ioo 0 (H * s) →
      HasDerivAt (fun τ => scaledV a H τ i) (scaledAccel p a H τ i) τ :=
    ae_all_iff.2 fun i => (path_regularity p a ha hH hs i).2.1
  refine ⟨?_, ?_⟩
  · unfold corrPhi1
    exact ac_finset_sum Finset.univ hAC
  · filter_upwards [hae] with τ hτ hτI
    have hd : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasDerivAt
        (fun τ => inner ℝ (locA P b (scaledV a H τ i)) (gradient φ (frameZ a P H τ b i)))
        (kineticTerm a P H τ b φ i + inner ℝ
          (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledAccel p a H τ i))
          (gradient φ (frameZ a P H τ b i))) τ := by
      intro i _
      have hlA : HasFDerivAt (locA P b) (fderiv ℝ (locA P b) (scaledV a H τ i)) (scaledV a H τ i) :=
        (hdiffA (scaledV a H τ i)).hasFDerivAt
      have hV0 := hlA.comp_hasDerivAt τ (hτ i hτI)
      have hV : HasDerivAt (fun τ => locA P b (scaledV a H τ i))
          (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledAccel p a H τ i)) τ := hV0
      have hx : HasDerivAt (fun τ => a.x (τ / H) i) (scaledV a H τ i) τ :=
        (path_regularity p a ha hH hs i).2.2.2.1 τ hτI
      have hZ := frameZ_hasDerivAt a P H τ b i hx
      have hlG : HasFDerivAt (gradient φ) (fderiv ℝ (gradient φ) (frameZ a P H τ b i))
          (frameZ a P H τ b i) :=
        (hdiffG (frameZ a P H τ b i)).hasFDerivAt
      have hGd0 := hlG.comp_hasDerivAt τ hZ
      have hGd : HasDerivAt (fun τ => gradient φ (frameZ a P H τ b i))
          (fderiv ℝ (gradient φ) (frameZ a P H τ b i) (frameH a P H τ b i)) τ := hGd0
      have hin := HasDerivAt.inner ℝ hV hGd
      rw [inner_locA_quad] at hin
      exact hin
    have hsum := HasDerivAt.fun_sum hd
    rw [Finset.sum_add_distrib] at hsum
    unfold corrPhi1
    exact hsum

end F9


section F11helpers

theorem hasDerivAt_norm_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : ℝ → E} {X' : E} {τ : ℝ} (hX : HasDerivAt X X' τ) (h0 : X τ ≠ 0) :
    HasDerivAt (fun t => ‖X t‖) (inner ℝ ((‖X τ‖)⁻¹ • X τ) X') τ := by
  have h1 := hX.norm_sq
  have hn2 : ‖X τ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  have h2 := h1.sqrt hn2
  have hn : 0 < ‖X τ‖ := norm_pos_iff.2 h0
  have e1 : (fun t => Real.sqrt (‖X t‖ ^ 2)) = fun t => ‖X t‖ :=
    funext fun t => Real.sqrt_sq (norm_nonneg _)
  have h3 : HasDerivAt (fun t => ‖X t‖)
      (2 * inner ℝ (X τ) X' / (2 * Real.sqrt (‖X τ‖ ^ 2))) τ := by
    rw [← e1]; exact h2
  convert h3 using 1
  rw [Real.sqrt_sq (norm_nonneg _), real_inner_smul_left]
  field_simp

theorem scaledR_pos_of_mem {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) {i j : Fin n} (hij : i ≠ j) {t : ℝ}
    (ht : t ∈ Icc 0 (H * s)) : 0 < scaledR a H t i j := by
  have hH0 := speedScale_pos hH
  have h1 : t / H ∈ Icc 0 p.T :=
    ⟨div_nonneg ht.1 hH0.le, le_trans ((div_le_iff₀ hH0).2 (by rw [mul_comm]; exact ht.2)) hs.2⟩
  exact ha.distinct (t / H) h1 i j hij

theorem scaledR_hasDerivAt {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) {i j : Fin n} (hij : i ≠ j) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 (H * s)) :
    HasDerivAt (fun τ => scaledR a H τ i j) (inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)) τ := by
  have hX0 : a.x (τ / H) i - a.x (τ / H) j ≠ 0 := by
    have hp := scaledR_pos_of_mem ha hH hs hij (Ioo_subset_Icc_self hτ)
    intro h
    have : scaledR a H τ i j = 0 := by
      unfold scaledR relR relX; rw [h, norm_zero]
    linarith
  have hX' : HasDerivAt (fun τ => a.x (τ / H) i - a.x (τ / H) j)
      (scaledV a H τ i - scaledV a H τ j) τ :=
    ((path_regularity p a ha hH hs i).2.2.2.1 τ hτ).sub
      ((path_regularity p a ha hH hs j).2.2.2.1 τ hτ)
  have hd := hasDerivAt_norm_ne hX' hX0
  have hN : scaledN a H τ i j =
      (‖a.x (τ / H) i - a.x (τ / H) j‖)⁻¹ • (a.x (τ / H) i - a.x (τ / H) j) := rfl
  rw [hN]
  exact hd

end F11helpers

section F11
variable {n d : ℕ}

/-- F11: the `Φ2` part; product rule for `c(r_ij) ci_ij` under the F10 input `hci`. -/
theorem phi2_ac_deriv
    (hci : ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) (P : CoordinateProj d)
      {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d) (hc : c.Valid)
      {b : Frame} (hb : b ∈ c.frames) {i j : Fin n} (hij : i ≠ j),
      AbsolutelyContinuousOnInterval (fun τ => correctionIntegrand a P H τ c b i j) 0 (H * s) ∧
      ∀ᵐ τ, τ ∈ Ioo 0 (H * s) → HasDerivAt (fun τ => correctionIntegrand a P H τ c b i j)
        (ciDeriv p a P H τ (c.test b) b i j) τ)
    (p : StressParams) (a : StressPaths n) (ha : StressData p a) (P : CoordinateProj d)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d) (hc : c.Valid)
    {b : Frame} (hb : b ∈ c.frames) :
    AbsolutelyContinuousOnInterval (fun τ => corrPhi2 p a P H τ c b) 0 (H * s) ∧
    ∀ᵐ τ, τ ∈ Ioo 0 (H * s) → HasDerivAt (fun τ => corrPhi2 p a P H τ c b)
      (∑ i, ∑ j ∈ Finset.Ioi i,
        (deriv (correctionC p H) (scaledR a H τ i j) *
            inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) * correctionIntegrand a P H τ c b i j +
          correctionC p H (scaledR a H τ i j) * ciDeriv p a P H τ (c.test b) b i j)) τ := by

  have hH0 := speedScale_pos hH
  have hHs : 0 ≤ H * s := mul_nonneg hH0.le hs.1
  have hcf := (correction_primitive_facts p H ha.valid hH0).1
  have hpairAC : ∀ i j : Fin n, i ≠ j → AbsolutelyContinuousOnInterval
      (fun τ => correctionC p H (scaledR a H τ i j) * correctionIntegrand a P H τ c b i j) 0 (H * s) := by
    intro i j hij
    have hxi := (path_regularity p a ha hH hs i).2.2.1
    have hxj := (path_regularity p a ha hH hs j).2.2.1
    have hX0 : ∀ τ ∈ Icc (0:ℝ) (H * s), a.x (τ / H) i - a.x (τ / H) j ≠ 0 := by
      intro τ hτ h
      have hp := scaledR_pos_of_mem ha hH hs hij hτ
      have : scaledR a H τ i j = 0 := by
        unfold scaledR relR relX; rw [h, norm_zero]
      linarith
    have hR : AbsolutelyContinuousOnInterval (fun τ => scaledR a H τ i j) 0 (H * s) :=
      norm_ac_of_ac hHs hX0 (hxi.sub hxj)
    have hRc : AbsolutelyContinuousOnInterval (fun τ => correctionC p H (scaledR a H τ i j)) 0 (H * s) :=
      ac_comp_contDiffOn (f := correctionC p H) (U := Ioi 0) isOpen_Ioi hcf hHs hR
        (fun τ hτ => scaledR_pos_of_mem ha hH hs hij hτ)
    exact hRc.mul (hci p a ha P hH hs c hc hb hij).1
  have hpairD : ∀ i j : Fin n, ∀ᵐ τ, i ≠ j → τ ∈ Ioo 0 (H * s) → HasDerivAt
      (fun τ => correctionC p H (scaledR a H τ i j) * correctionIntegrand a P H τ c b i j)
      (deriv (correctionC p H) (scaledR a H τ i j) * inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) *
          correctionIntegrand a P H τ c b i j +
        correctionC p H (scaledR a H τ i j) * ciDeriv p a P H τ (c.test b) b i j) τ := by
    intro i j
    by_cases hij : i ≠ j
    · filter_upwards [(hci p a ha P hH hs c hc hb hij).2] with τ hτ hne hτI
      have hr := scaledR_hasDerivAt p a ha hH hs hij hτI
      have hpos := scaledR_pos_of_mem ha hH hs hij (Ioo_subset_Icc_self hτI)
      have hcr : HasDerivAt (correctionC p H) (deriv (correctionC p H) (scaledR a H τ i j))
          (scaledR a H τ i j) :=
        ((hcf.differentiableOn (by norm_num)).differentiableAt
          (isOpen_Ioi.mem_nhds hpos)).hasDerivAt
      have hcomp := hcr.comp τ hr
      have hprod := hcomp.mul (hτ hτI)
      exact hprod
    · exact Filter.Eventually.of_forall fun τ h => absurd h hij
  have hae := ae_all_iff.2 fun i => ae_all_iff.2 fun j => hpairD i j
  refine ⟨?_, ?_⟩
  · unfold corrPhi2
    exact ac_finset_sum Finset.univ fun i _ =>
      ac_finset_sum (Finset.Ioi i) fun j hj => hpairAC i j (Finset.mem_Ioi.1 hj).ne
  · filter_upwards [hae] with τ hτ hτI
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasDerivAt
        (fun τ => ∑ j ∈ Finset.Ioi i, correctionC p H (scaledR a H τ i j) *
          correctionIntegrand a P H τ c b i j)
        (∑ j ∈ Finset.Ioi i, (deriv (correctionC p H) (scaledR a H τ i j) *
            inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) * correctionIntegrand a P H τ c b i j +
          correctionC p H (scaledR a H τ i j) * ciDeriv p a P H τ (c.test b) b i j)) τ := by
      intro i _
      exact HasDerivAt.fun_sum fun j hj => hτ i j (Finset.mem_Ioi.1 hj).ne hτI
    have hall := HasDerivAt.fun_sum hi
    unfold corrPhi2
    exact hall


end F11

section F12
variable {n d : ℕ}

theorem corrPhi_ac_deriv
    (hci : ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) (P : CoordinateProj d)
      {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d) (hc : c.Valid)
      {b : Frame} (hb : b ∈ c.frames) {i j : Fin n} (hij : i ≠ j),
      AbsolutelyContinuousOnInterval (fun τ => correctionIntegrand a P H τ c b i j) 0 (H * s) ∧
      ∀ᵐ τ, τ ∈ Ioo 0 (H * s) → HasDerivAt (fun τ => correctionIntegrand a P H τ c b i j)
        (ciDeriv p a P H τ (c.test b) b i j) τ)
    (p : StressParams) (a : StressPaths n) (ha : StressData p a) (P : CoordinateProj d)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d) (hc : c.Valid)
    {b : Frame} (hb : b ∈ c.frames) :
    AbsolutelyContinuousOnInterval (fun τ => corrPhi p a P H τ c b) 0 (H * s) ∧
    ∀ᵐ τ, τ ∈ Ioo 0 (H * s) →
      HasDerivAt (fun τ => corrPhi p a P H τ c b) (corrDeriv p a P H τ c b) τ := by
  have hH1 : 1 ≤ H := by obtain ⟨_, _, h1, _⟩ := hH; exact h1
  obtain ⟨h1AC, h1D⟩ := phi1_ac_deriv p a ha P hH hs (hc b hb) b
  obtain ⟨h2AC, h2D⟩ := phi2_ac_deriv hci p a ha P hH hs c hc hb
  refine ⟨?_, ?_⟩
  · unfold corrPhi
    exact h1AC.add h2AC
  · filter_upwards [h1D, h2D] with τ h1 h2 hτI
    have hsum := (h1 hτI).add (h2 hτI)
    have hd : ∀ i j : Fin n, i ≠ j → 0 < scaledR a H τ i j := fun i j hij =>
      scaledR_pos_of_mem ha hH hs hij (Ioo_subset_Icc_self hτI)
    have h8 := phi1_velocity_split p a P hH1 τ c b hd
    unfold corrPhi
    convert hsum using 1
    unfold corrDeriv pairDeriv
    rw [h8]
    simp only [Finset.sum_add_distrib]
    ring

end F12

end RepulsiveChaos.StressChord
