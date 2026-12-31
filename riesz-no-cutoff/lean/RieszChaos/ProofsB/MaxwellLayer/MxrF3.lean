module

public import RieszChaos.ProofsB.MaxwellLayer.MxrF2

/-! # The Riesz field of a family of densities with rapid decay

For `g : ℝ → Phase → ℝ` with `MxrDecay T j g`, the densities `ρ_s = ∫ g_s(·,v) dv` and their Riesz
fields have derivatives that are jointly continuous in `(s,x)` on `[0,T+1] × Pos`, bounded by
`s^j` times a constant. Composition with the position projection gives `MxrField`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace
open RieszChaos

namespace RieszChaos.ProofsB.Mxw

open RieszChaos.ProofsB

/-- The velocity slices of the phase derivatives depend continuously on the velocity. -/
theorem mxr_slice_iter_cont {G : Phase → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (m : ℕ) (x : Pos) :
    Continuous (fun v : Pos => iteratedFDeriv ℝ m (fun x' : Pos => G (x', v)) x) := by
  have hcont_full : Continuous (fun v : Pos => iteratedFDeriv ℝ m G (x, v)) :=
    (hG.continuous_iteratedFDeriv (m := m) (by exact_mod_cast le_top)).comp
      (continuous_const.prodMk continuous_id)
  let Lmap : ContinuousMultilinearMap ℝ (fun _ : Fin m => Phase) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin m => Pos) ℝ :=
    ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin m => ContinuousLinearMap.inl ℝ Pos Pos)
  have hcont_p : Continuous (fun v : Pos =>
      (iteratedFDeriv ℝ m G (x, v)).compContinuousLinearMap
        (fun _ : Fin m => ContinuousLinearMap.inl ℝ Pos Pos)) :=
    Lmap.continuous.comp hcont_full
  refine hcont_p.congr (fun v => ?_)
  exact (iteratedFDeriv_slice_eq hG x v).symm

/-- The bounds of the phase derivatives of a family with rapid decay, in the form used below. -/
theorem mxr_fam_bounds {T : ℝ} {j : ℕ} {g : ℝ → Phase → ℝ} (hg : MxrDecay T j g) :
    ∃ Ci : ℕ → ℝ, (∀ i, 0 ≤ Ci i) ∧ ∀ i : ℕ, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ 16 * ‖iteratedFDeriv ℝ i (g s) z‖ ≤ Ci i * s ^ j := by
  choose Ci hC0 hC using fun i => hg.bound i 16
  exact ⟨Ci, hC0, fun i => hC i⟩

/-- The density of a family has the slice derivatives as derivatives. -/
theorem mxr_fam_density_iter {T : ℝ} {j : ℕ} {g : ℝ → Phase → ℝ} (hg : MxrDecay T j g)
    {Ci : ℕ → ℝ} (hCi0 : ∀ i, 0 ≤ Ci i)
    (hCi : ∀ i : ℕ, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ 16 * ‖iteratedFDeriv ℝ i (g s) z‖ ≤ Ci i * s ^ j)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (N : ℕ) :
    HasFTaylorSeriesUpTo (N : WithTop ℕ∞) (spatialDensity g s)
      (fun x i => ∫ v : Pos, iteratedFDeriv ℝ i (fun x' : Pos => g s (x', v)) x) := by
  have hB : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      japaneseBracket z ^ 16 * ‖iteratedFDeriv ℝ i (g s) z‖ ≤ C :=
    fun i => ⟨Ci i * s ^ j, mul_nonneg (hCi0 i) (pow_nonneg hs.1 j), fun z => hCi i s hs z⟩
  exact mxr_density_taylor (hg.smooth s hs) hB N

/-- The density of a family is smooth in the position variable. -/
theorem mxr_fam_density_contDiff {T : ℝ} {j : ℕ} {g : ℝ → Phase → ℝ} (hg : MxrDecay T j g)
    {Ci : ℕ → ℝ} (hCi0 : ∀ i, 0 ≤ Ci i)
    (hCi : ∀ i : ℕ, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ 16 * ‖iteratedFDeriv ℝ i (g s) z‖ ≤ Ci i * s ^ j)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ContDiff ℝ (⊤ : ℕ∞) (spatialDensity g s) := by
  rw [contDiff_infty]
  intro N
  exact (mxr_fam_density_iter hg hCi0 hCi hs N).contDiff

/-- The `m`-th derivative of a family density is the integral of the slice derivatives. -/
theorem mxr_fam_density_iteratedFDeriv_eq {T : ℝ} {j : ℕ} {g : ℝ → Phase → ℝ}
    (hg : MxrDecay T j g) {Ci : ℕ → ℝ} (hCi0 : ∀ i, 0 ≤ Ci i)
    (hCi : ∀ i : ℕ, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ 16 * ‖iteratedFDeriv ℝ i (g s) z‖ ≤ Ci i * s ^ j)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (m : ℕ) (x : Pos) :
    iteratedFDeriv ℝ m (spatialDensity g s) x =
      ∫ v : Pos, iteratedFDeriv ℝ m (fun x' : Pos => g s (x', v)) x :=
  ((mxr_fam_density_iter hg hCi0 hCi hs m).eq_iteratedFDeriv le_rfl x).symm

/-- The density derivatives of a family decay in position, uniformly in the time. -/
theorem mxr_fam_density_decay {T : ℝ} {j : ℕ} {g : ℝ → Phase → ℝ} (hg : MxrDecay T j g)
    {Ci : ℕ → ℝ} (hCi0 : ∀ i, 0 ≤ Ci i)
    (hCi : ∀ i : ℕ, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ 16 * ‖iteratedFDeriv ℝ i (g s) z‖ ≤ Ci i * s ^ j)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (m : ℕ) (x : Pos) :
    ‖iteratedFDeriv ℝ m (spatialDensity g s) x‖ ≤
      (Ci m * s ^ j) * (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) := by
  rw [mxr_fam_density_iteratedFDeriv_eq hg hCi0 hCi hs m x]
  exact mxr_density_iter_decay (hg.smooth s hs) m
    (mul_nonneg (hCi0 m) (pow_nonneg hs.1 j)) (fun z => hCi m s hs z) x

/-- Joint continuity of the density derivatives in time and position. -/
theorem mxr_fam_density_cont {T : ℝ} {j : ℕ} {g : ℝ → Phase → ℝ} (hg : MxrDecay T j g)
    {Ci : ℕ → ℝ} (hCi0 : ∀ i, 0 ≤ Ci i)
    (hCi : ∀ i : ℕ, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ 16 * ‖iteratedFDeriv ℝ i (g s) z‖ ≤ Ci i * s ^ j) (m : ℕ) :
    ContinuousOn (fun p : ℝ × Pos => iteratedFDeriv ℝ m (spatialDensity g p.1) p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
  set S := profileTimeInterval T ×ˢ (univ : Set Pos) with hS
  have hint4 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)
  let Tb : ℝ := (T + 1) ^ j
  have hbd : ∀ p ∈ S, ∀ v : Pos, ‖iteratedFDeriv ℝ m (fun x' : Pos => g p.1 (x', v)) p.2‖ ≤
      (Ci m * Tb) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by
    intro p hp v
    have hs := hp.1
    have hsT : p.1 ^ j ≤ Tb := pow_le_pow_left₀ hs.1 (by linarith [hs.2]) j
    have h := mxr_slice_iteratedFDeriv_le (hg.smooth p.1 hs) m (C := Ci m * p.1 ^ j)
      (mul_nonneg (hCi0 m) (pow_nonneg hs.1 j)) (fun z => hCi m p.1 hs z) p.2 v
    have hxle : (1 + ‖p.2‖ ^ 2) ^ (-(4 : ℝ)) ≤ 1 := by
      have hx1 : (1 : ℝ) ≤ 1 + ‖p.2‖ ^ 2 := by nlinarith [sq_nonneg ‖p.2‖]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
    have hv0 : 0 ≤ (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by positivity
    calc _ ≤ Ci m * p.1 ^ j * (1 + ‖p.2‖ ^ 2) ^ (-(4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := h
      _ ≤ Ci m * Tb * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by
          have hC0 := hCi0 m
          have hA : Ci m * p.1 ^ j * (1 + ‖p.2‖ ^ 2) ^ (-(4 : ℝ)) ≤ Ci m * Tb := by
            calc Ci m * p.1 ^ j * (1 + ‖p.2‖ ^ 2) ^ (-(4 : ℝ)) ≤ Ci m * p.1 ^ j * 1 :=
                  mul_le_mul_of_nonneg_left hxle (mul_nonneg hC0 (pow_nonneg hs.1 j))
              _ = Ci m * p.1 ^ j := mul_one _
              _ ≤ Ci m * Tb := mul_le_mul_of_nonneg_left hsT hC0
          exact mul_le_mul_of_nonneg_right hA hv0
  have hcont_v : ∀ p ∈ S, Continuous (fun v : Pos =>
      iteratedFDeriv ℝ m (fun x' : Pos => g p.1 (x', v)) p.2) :=
    fun p hp => mxr_slice_iter_cont (hg.smooth p.1 hp.1) m p.2
  have hpt : ∀ v : Pos, ContinuousOn (fun p : ℝ × Pos =>
      iteratedFDeriv ℝ m (fun x' : Pos => g p.1 (x', v)) p.2) S := by
    intro v
    have hmap : ContinuousOn (fun p : ℝ × Pos => ((p.1, (p.2, v)) : ℝ × Phase)) S :=
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
    have hcomp : ContinuousOn (fun p : ℝ × Pos => iteratedFDeriv ℝ m (g p.1) (p.2, v)) S :=
      (hg.cont m).comp hmap (fun p hp => ⟨hp.1, mem_univ _⟩)
    let Lmap : ContinuousMultilinearMap ℝ (fun _ : Fin m => Phase) ℝ →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin m => Pos) ℝ :=
      ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin m => ContinuousLinearMap.inl ℝ Pos Pos)
    have hL := Lmap.continuous.comp_continuousOn hcomp
    refine hL.congr (fun p hp => ?_)
    exact iteratedFDeriv_slice_eq (hg.smooth p.1 hp.1) p.2 v
  have hdom := continuousOn_of_dominated (μ := (volume : Measure Pos))
    (X := ℝ × Pos) (α := Pos) (G := ContinuousMultilinearMap ℝ (fun _ : Fin m => Pos) ℝ)
    (s := S)
    (F := fun p v => iteratedFDeriv ℝ m (fun x' : Pos => g p.1 (x', v)) p.2)
    (bound := fun v => (Ci m * Tb) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)))
    (fun p hp => (hcont_v p hp).aestronglyMeasurable)
    (fun p hp => Filter.Eventually.of_forall fun v => hbd p hp v)
    (hint4.const_mul (Ci m * Tb))
    (Filter.Eventually.of_forall fun v => hpt v)
  refine hdom.congr (fun p hp => ?_)
  exact mxr_fam_density_iteratedFDeriv_eq hg hCi0 hCi hp.1 m p.2

end RieszChaos.ProofsB.Mxw
