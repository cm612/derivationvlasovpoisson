module

public import RieszChaos.Proofs.BeInstance
public import RieszChaos.Proofs.BeIdentityB
public import RieszChaos.Proofs.BackwardErrorFlow
public import RieszChaos.Proofs.BeApplyCent

/-!
# The physical terminal kernel `q̃` of the regularised backward data (prefix `bf_`)

For a `RegularisedBackwardData` `D`, the physical kernel `q̃ s r z z' = q s r (Φ_{0,s} z) (Φ_{0,s} z')`
(with `q` the kernel of `bq_terminal`, see `be_terminal_data`) satisfies the hypotheses of
`be_static` uniformly for `s, r ∈ [0,T]`, and `backwardPhysicalKernel D s t` is its time integral.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace
open RieszChaos

namespace RieszChaos.Proofs

/-- A `[0,T]` point lies in the profile interval `[0,T+1]`. -/
theorem bf_mem_I {T : ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) : s ∈ profileTimeInterval T :=
  ⟨hs.1, by linarith [hs.2]⟩

/-- A Lipschitz bound gives a bound on the derivative. -/
theorem bf_fderiv_of_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x y, dist (g x) (g y) ≤ M * dist x y) (x : E) :
    ‖fderiv ℝ g x‖ ≤ M := by
  have hL : LipschitzWith M.toNNReal g :=
    LipschitzWith.of_dist_le_mul (fun x y => by rw [Real.coe_toNNReal _ hM]; exact h x y)
  have := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) hL
  calc ‖fderiv ℝ g x‖ ≤ (M.toNNReal : ℝ) := this
    _ = M := Real.coe_toNNReal _ hM

/-- The backward characteristic `Φ 0 s` is `C¹` in the phase variable for `s ∈ [0,T+1]`. -/
theorem bf_phys_contDiff {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ContDiff ℝ 1 (fun w : Phase => Φ 0 s w) := by
  have h := hframe.characteristics.contDiffOn_backward
  have hm : MapsTo (fun y : Phase => ((s, y) : ℝ × Phase)) univ
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun y _ => ⟨hs, mem_univ y⟩
  exact contDiffOn_univ.mp (h.comp (contDiffOn_const.prodMk contDiffOn_id) hm)

/-- Formula for the velocity gradient of a composed kernel `(z,z') ↦ K (Φ z) (Φ z')`. -/
theorem bf_beG_formula {Φ : Phase → Phase} (hΦ : ContDiff ℝ 1 Φ) {K : Phase → Phase → ℝ}
    (hK : Differentiable ℝ (fun p : Phase × Phase => K p.1 p.2)) (z z' : Phase) :
    beG (fun a b => K (Φ a) (Φ b)) z z' =
      (InnerProductSpace.toDual ℝ Pos).symm ((fderiv ℝ (fun p : Phase × Phase => K p.1 p.2)
        (Φ z, Φ z')).comp (((fderiv ℝ Φ z).comp (ContinuousLinearMap.inr ℝ Pos Pos)).prod 0)) := by
  have hA : HasFDerivAt (fun v : Pos => Φ (z.1, v))
      ((fderiv ℝ Φ z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    HasFDerivAt.comp (g := Φ) (f := fun v : Pos => (z.1, v)) z.2
      (hΦ.differentiable (by norm_num) z).hasFDerivAt (hasFDerivAt_prodMk_right z.1 z.2)
  have hB : HasFDerivAt (fun v : Pos => (Φ (z.1, v), Φ z'))
      (((fderiv ℝ Φ z).comp (ContinuousLinearMap.inr ℝ Pos Pos)).prod 0) z.2 :=
    hA.prodMk (hasFDerivAt_const _ _)
  have hD : HasFDerivAt (fun v : Pos => K (Φ (z.1, v)) (Φ z'))
      ((fderiv ℝ (fun p : Phase × Phase => K p.1 p.2) (Φ z, Φ z')).comp
        (((fderiv ℝ Φ z).comp (ContinuousLinearMap.inr ℝ Pos Pos)).prod 0)) z.2 :=
    HasFDerivAt.comp (g := fun p : Phase × Phase => K p.1 p.2)
      (f := fun v : Pos => (Φ (z.1, v), Φ z')) z.2 (hK (Φ z, Φ z')).hasFDerivAt hB
  unfold beG gradient
  rw [hD.fderiv]

/-- Uniform gradient bound for a composed kernel `(z,z') ↦ K (Φ z) (Φ z')`. -/
theorem bf_beG_bound {Φ : Phase → Phase} {K : Phase → Phase → ℝ} {Cd M : ℝ}
    (hCd : 0 ≤ Cd) (hM : 0 ≤ M) (hK : ContDiff ℝ 1 (fun p : Phase × Phase => K p.1 p.2))
    (hKb : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) p‖ ≤ Cd)
    (hΦL : ∀ x y, dist (Φ x) (Φ y) ≤ M * dist x y) (z z' : Phase) :
    ‖beG (fun a b => K (Φ a) (Φ b)) z z'‖ ≤ Cd * M := by
  have hKd : Differentiable ℝ (fun p : Phase × Phase => K p.1 p.2) :=
    hK.differentiable (by norm_num)
  have hKL : ∀ p p' : Phase × Phase, ‖K p.1 p.2 - K p'.1 p'.2‖ ≤ Cd * ‖p - p'‖ := fun p p' =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun q : Phase × Phase => K q.1 q.2)
      (fun x _ => hKd x) (fun x _ => hKb x) convex_univ (mem_univ p') (mem_univ p)
  have hsl : ∀ v w : Pos, dist (K (Φ (z.1, v)) (Φ z')) (K (Φ (z.1, w)) (Φ z'))
      ≤ (Cd * M) * dist v w := by
    intro v w
    rw [dist_eq_norm]
    have h1 := hKL (Φ (z.1, v), Φ z') (Φ (z.1, w), Φ z')
    have h2 : ‖(Φ (z.1, v), Φ z') - (Φ (z.1, w), Φ z')‖ ≤ M * dist v w := by
      rw [← dist_eq_norm, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      refine (hΦL _ _).trans ?_
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    have h3 : Cd * ‖(Φ (z.1, v), Φ z') - (Φ (z.1, w), Φ z')‖ ≤ Cd * (M * dist v w) :=
      mul_le_mul_of_nonneg_left h2 hCd
    calc ‖K (Φ (z.1, v)) (Φ z') - K (Φ (z.1, w)) (Φ z')‖
        ≤ Cd * ‖(Φ (z.1, v), Φ z') - (Φ (z.1, w), Φ z')‖ := h1
      _ ≤ Cd * (M * dist v w) := h3
      _ = (Cd * M) * dist v w := by ring
  have hgrad : beG (fun a b => K (Φ a) (Φ b)) z z' =
      (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ
        (fun v : Pos => K (Φ (z.1, v)) (Φ z')) z.2) := rfl
  rw [hgrad, LinearIsometryEquiv.norm_map]
  exact bf_fderiv_of_lip (mul_nonneg hCd hM) hsl z.2

/-- Joint continuity of the velocity gradient of a parametrised composed kernel. -/
theorem bf_beG_cont {Y : Type*} [TopologicalSpace Y] {Φ : Phase → Phase}
    (hΦ : ContDiff ℝ 1 Φ) {K : Y → Phase → Phase → ℝ}
    (hKdiff : ∀ y : Y, Differentiable ℝ (fun p : Phase × Phase => K y p.1 p.2))
    (hK : Continuous fun p : Y × (Phase × Phase) => K p.1 p.2.1 p.2.2)
    (hKd : Continuous fun p : Y × (Phase × Phase) =>
      fderiv ℝ (fun q : Phase × Phase => K p.1 q.1 q.2) p.2) :
    Continuous fun p : Y × (Phase × Phase) =>
      beG (fun a b => K p.1 (Φ a) (Φ b)) p.2.1 p.2.2 := by
  have hΦc : Continuous Φ := hΦ.continuous
  have hA : Continuous fun p : Y × (Phase × Phase) => fderiv ℝ Φ p.2.1 :=
    (hΦ.continuous_fderiv (by norm_num)).comp (continuous_fst.comp continuous_snd)
  have hL : Continuous fun p : Y × (Phase × Phase) =>
      ((fderiv ℝ Φ p.2.1).comp (ContinuousLinearMap.inr ℝ Pos Pos)).prod
        (0 : Pos →L[ℝ] Phase) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
      ((hA.clm_comp continuous_const).prodMk continuous_const)
  have hKd' : Continuous fun p : Y × (Phase × Phase) =>
      fderiv ℝ (fun q : Phase × Phase => K p.1 q.1 q.2) (Φ p.2.1, Φ p.2.2) :=
    hKd.comp (continuous_fst.prodMk ((hΦc.comp (continuous_fst.comp continuous_snd)).prodMk
      (hΦc.comp (continuous_snd.comp continuous_snd))))
  have e : (fun p : Y × (Phase × Phase) => beG (fun a b => K p.1 (Φ a) (Φ b)) p.2.1 p.2.2) =
      fun p => (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (fun q : Phase × Phase => K p.1 q.1 q.2) (Φ p.2.1, Φ p.2.2)).comp
          (((fderiv ℝ Φ p.2.1).comp (ContinuousLinearMap.inr ℝ Pos Pos)).prod 0)) :=
    funext fun p => bf_beG_formula hΦ (hKdiff p.1) p.2.1 p.2.2
  rw [e]
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp (hKd'.clm_comp hL)

/-- **The physical terminal kernel (`bf_q`).** For `D`, a constant `C` and a kernel `q̃` on
phase space (the physical representative of `bq_terminal`), the symmetry, `C¹` regularity,
uniform bounds of `q̃` and `beG q̃`, separate centring in `vlasovMeasure f s`, joint
continuity in the time variable, and the time-integral representation of
`backwardPhysicalKernel D s t`, all hold for `s, r, t ∈ [0,T]`. -/
theorem bf_q {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (D : RegularisedBackwardData α T f χ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ q : ℝ → ℝ → Phase → Phase → ℝ,
      (∀ s ∈ Icc (0 : ℝ) T, ∀ r ∈ Icc (0 : ℝ) T, ∀ z z' : Phase, q s r z z' = q s r z' z) ∧
      (∀ s ∈ Icc (0 : ℝ) T, ∀ r ∈ Icc (0 : ℝ) T,
        ContDiff ℝ 1 (fun p : Phase × Phase => q s r p.1 p.2)) ∧
      (∀ s ∈ Icc (0 : ℝ) T, ∀ r ∈ Icc (0 : ℝ) T, ∀ z z' : Phase,
        |q s r z z'| ≤ C ∧ ‖beG (q s r) z z'‖ ≤ C) ∧
      (∀ s ∈ Icc (0 : ℝ) T, ∀ r ∈ Icc (0 : ℝ) T, ∀ z : Phase,
        ∫ z', q s r z z' ∂(vlasovMeasure f s) = 0) ∧
      (∀ s ∈ Icc (0 : ℝ) T, Continuous fun p : ℝ × (Phase × Phase) => q s p.1 p.2.1 p.2.2) ∧
      (∀ s ∈ Icc (0 : ℝ) T, Continuous fun p : ℝ × (Phase × Phase) => beG (q s p.1) p.2.1 p.2.2) ∧
      (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z z' : Phase,
        backwardPhysicalKernel D s t z z' = ∫ r in s..t, q s r z z' ∂volume) := by
  obtain ⟨q0, hq0, hsymm0, hcent0, hpk0⟩ := be_terminal_data hα hbase hχ hR D
  obtain ⟨M, hM0, hM⟩ := bf_back_dist_le hbase D.base.frame
  obtain ⟨Cq, hCq0, hCq⟩ := hq0.bdd
  obtain ⟨Cd, hCd0, hCd⟩ := hq0.dbdd
  have hΦ : ∀ s ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun w : Phase => D.base.Φ 0 s w) :=
    fun s hs => bf_phys_contDiff D.base.frame (bf_mem_I hs)
  have hdiff : ∀ s r : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => q0 s r p.1 p.2) :=
    fun s r => hq0.diff (s, r)
  have hcont : ∀ s ∈ Icc (0 : ℝ) T, Continuous fun p : ℝ × (Phase × Phase) =>
      q0 s p.1 (D.base.Φ 0 s p.2.1) (D.base.Φ 0 s p.2.2) := by
    intro s hs
    have hΦc : Continuous (D.base.Φ 0 s) := (hΦ s hs).continuous
    exact hq0.cont.comp ((continuous_const.prodMk continuous_fst).prodMk
      ((hΦc.comp (continuous_fst.comp continuous_snd)).prodMk
        (hΦc.comp (continuous_snd.comp continuous_snd))))
  refine ⟨Cq + Cd * M, by positivity,
    fun s r z z' => q0 s r (D.base.Φ 0 s z) (D.base.Φ 0 s z'), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs r hr z z'
    exact hsymm0 s (bf_mem_I hs) r (bf_mem_I hr) _ _
  · intro s hs r hr
    exact (hdiff s r).comp (((hΦ s hs).comp contDiff_fst).prodMk ((hΦ s hs).comp contDiff_snd))
  · intro s hs r hr z z'
    refine ⟨(hCq (s, r) _ _).trans (by have := mul_nonneg hCd0 hM0; linarith), ?_⟩
    refine (bf_beG_bound (K := q0 s r) hCd0 hM0 (hdiff s r) (fun p => hCd (s, r) p)
      (fun x y => hM s hs x y) z z').trans (by have := mul_nonneg hCd0 hM0; linarith)
  · intro s hs r hr z
    have hsI := bf_mem_I hs
    have hrI := bf_mem_I hr
    have hm := D.base.frame.pushes_measure_backward s hsI
    have hc : Continuous fun w : Phase => q0 s r (D.base.Φ 0 s z) w :=
      (hq0.diff (s, r)).continuous.comp (continuous_const.prodMk continuous_id)
    have e : ∫ z', q0 s r (D.base.Φ 0 s z) (D.base.Φ 0 s z') ∂(vlasovMeasure f s) =
        ∫ w, q0 s r (D.base.Φ 0 s z) w ∂(vlasovMeasure f 0) := by
      rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hc.aestronglyMeasurable]
    rw [e]
    exact (hcent0 s hsI r hrI).1 (D.base.Φ 0 s z)
  · intro s hs
    exact hcont s hs
  · intro s hs
    have hKd : Continuous fun p : ℝ × (Phase × Phase) =>
        fderiv ℝ (fun q : Phase × Phase => q0 s p.1 q.1 q.2) p.2 :=
      hq0.dcont.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    have hK0 : Continuous fun p : ℝ × (Phase × Phase) => q0 s p.1 p.2.1 p.2.2 :=
      hq0.cont.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    exact bf_beG_cont (hΦ s hs) (K := fun r a b => q0 s r a b)
      (fun r => (hdiff s r).differentiable (by norm_num)) hK0 hKd
  · intro s hs t ht z z'
    unfold backwardPhysicalKernel
    exact hpk0 s (bf_mem_I hs) t (bf_mem_I ht) _ _

end RieszChaos.Proofs
