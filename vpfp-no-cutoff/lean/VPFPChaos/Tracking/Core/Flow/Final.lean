module

public import VPFPChaos.Tracking.Core.Flow.Succ
public import VPFPChaos.Tracking.Core.Interface

/-!
# The smoothness of the fixed-noise flow (`trkC_FlowSmooth`)

The reference field of the noise path `p` started at time `s` is a member of the family
`trkCF_Fam` indexed by `(p, s)`. Its endpoint map is `C^n` with uniform bounds by `trkCF_good_all`,
and the flow map differs from it by a constant shift in the velocity component.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core.Flow

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.S2
open scoped NNReal ENNReal

/-- The second component of the pair is smooth with all derivatives bounded by one. -/
theorem trkCF_snd_iter_le {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (j : ℕ) (hj : 1 ≤ j) (y : V × W) :
    ‖iteratedFDeriv ℝ j (fun p : V × W => p.2) y‖ ≤ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hf : fderiv ℝ (fun p : V × W => p.2) = fun _ => ContinuousLinearMap.snd ℝ V W := by
    funext q
    exact (ContinuousLinearMap.snd ℝ V W).fderiv
  rcases m with _ | k
  · rw [zero_add, norm_iteratedFDeriv_one, hf]
    exact trkCF_snd_le
  · rw [← norm_iteratedFDeriv_fderiv, hf, iteratedFDeriv_succ_const]
    simp

/-- Slices in the second factor: the derivative in the second variable at a fixed first
variable is bounded by the derivative of the function on the product. -/
theorem trkCF_slice2_le {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} {N : WithTop ℕ∞} (hf : ContDiff ℝ N f) (c : E) (z : F)
    (m : ℕ) (hm : (m : WithTop ℕ∞) ≤ N) :
    ‖iteratedFDeriv ℝ m (fun x : F => f (c, x)) z‖ ≤ ‖iteratedFDeriv ℝ m f (c, z)‖ := by
  set L : F →L[ℝ] E × F := ContinuousLinearMap.inr ℝ E F with hLdef
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
    simp [hLdef, Prod.norm_def]
  have hg : ContDiff ℝ N (fun p : E × F => f (p + (c, (0 : F)))) :=
    hf.comp (contDiff_id.add contDiff_const)
  have heq : (fun x : F => f (c, x)) = (fun p : E × F => f (p + (c, (0 : F)))) ∘ L := by
    funext x; simp [hLdef]
  rw [heq]
  refine (trkCF_iter_comp_clm_le L hL hg z m hm).trans (le_of_eq ?_)
  rw [iteratedFDeriv_comp_add_right]
  simp [hLdef]

theorem trkS2_clamp_mem {T : ℝ} (hT : 0 ≤ T) (r : ℝ) : trkS2_clamp 0 T r ∈ Icc (0 : ℝ) T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem trkS2_clamp_continuous (T : ℝ) : Continuous (fun r : ℝ => trkS2_clamp 0 T r) := by
  unfold trkS2_clamp
  fun_prop

/-- The transformed reference fields indexed by the noise path and the start time form a family
of order `k` on the phase space. -/
theorem trkS2_refField_family {T ν : ℝ} {E : ℝ → Pos → Pos} (hT : 0 ≤ T)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hEb : ∀ j : ℕ, ∃ M : ℝ, ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M) (k : ℕ) :
    trkCF_Fam k (fun i : C(ℝ≥0, Pos) × ℝ => trkS2_refField T ν E i.1 i.2) := by
  refine ⟨fun i y => ?_, fun i r => ?_, fun j hj1 _ => ?_⟩
  · have hcl := trkS2_clamp_continuous T
    have hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2) := hE.continuous
    show Continuous fun r : ℝ =>
      (y.2 + trkS2_noise ν i.1 i.2 (trkS2_clamp 0 T r), E (trkS2_clamp 0 T r) y.1)
    exact Continuous.prodMk (continuous_const.add ((trkS2_noise_continuous ν i.1 i.2).comp hcl))
      (hEc.comp (hcl.prodMk continuous_const))
  · have hEt : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => E (trkS2_clamp 0 T r) x) :=
      hE.comp (contDiff_const.prodMk contDiff_id)
    show ContDiff ℝ (⊤ : ℕ∞) (fun y : Phase =>
      (y.2 + trkS2_noise ν i.1 i.2 (trkS2_clamp 0 T r), E (trkS2_clamp 0 T r) y.1))
    exact (contDiff_snd.add contDiff_const).prodMk (hEt.comp contDiff_fst)
  · obtain ⟨ME, hME⟩ := hEb j
    refine ⟨1 + ME, fun i r y => ?_⟩
    have hEt : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => E (trkS2_clamp 0 T r) x) :=
      hE.comp (contDiff_const.prodMk contDiff_id)
    have hpair := trkCF_pair_le (f := fun y : Phase => y.2 + trkS2_noise ν i.1 i.2 (trkS2_clamp 0 T r))
      (g := fun y : Phase => E (trkS2_clamp 0 T r) y.1)
      (contDiff_snd.add contDiff_const) (hEt.comp contDiff_fst) y j
    have h1 : ‖iteratedFDeriv ℝ j
        (fun y : Phase => y.2 + trkS2_noise ν i.1 i.2 (trkS2_clamp 0 T r)) y‖ ≤ 1 := by
      rw [iteratedFDeriv_add_const_apply hj1]
      exact trkCF_snd_iter_le j hj1 y
    have h2 : ‖iteratedFDeriv ℝ j (fun y : Phase => E (trkS2_clamp 0 T r) y.1) y‖ ≤ ME := by
      have hc := trkCF_iter_comp_clm_le (ContinuousLinearMap.fst ℝ Pos Pos) trkCF_fst_le
        (g := fun x : Pos => E (trkS2_clamp 0 T r) x) hEt y j (by simp)
      have hs := trkCF_slice2_le hE (trkS2_clamp 0 T r) (y.1) j (by simp)
      have hb : ‖iteratedFDeriv ℝ j (fun x : Pos => E (trkS2_clamp 0 T r) x) y.1‖ ≤ ME :=
        hs.trans (hME _ ⟨trkS2_clamp_mem hT r, mem_univ _⟩)
      exact hc.trans hb
    show ‖iteratedFDeriv ℝ j (fun y : Phase =>
      (y.2 + trkS2_noise ν i.1 i.2 (trkS2_clamp 0 T r), E (trkS2_clamp 0 T r) y.1)) y‖ ≤ 1 + ME
    exact hpair.trans (add_le_add h1 h2)

/-- Smoothness of the fixed-noise flow with uniform bounds: the statement `trkC_FlowSmooth`. -/
theorem trkC_flowSmooth_proved : VPFPChaos.Tracking.Core.trkC_FlowSmooth := by
  intro T C₀ ν E hT hν0 hField hE hEb n
  have hFam := trkS2_refField_family (ν := ν) hT hE hEb (n + 1)
  obtain ⟨M, hM⟩ := trkCF_good_all n (Pos × Pos) (C(ℝ≥0, Pos) × ℝ)
    (fun i => trkS2_refField T ν E i.1 i.2) hFam T
  refine ⟨M, fun w s t hs hst htT => ?_⟩
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs, hst.trans htT⟩
  have htI : t ∈ Icc s T := ⟨hst, htT⟩
  have hsol : ∀ z : Phase, ∃ γ : ℝ → Phase,
      trkCF_IsSol (trkS2_refField T ν E w s) s t γ ∧ γ s = z ∧
        (fun z => trkS2_refFlow hField hT hν0 w s z t) z = γ t := by
    intro z
    have hspec := trkS2_refFlow_spec hField hT hν0 w hsT z
    refine ⟨trkS2_refFlow hField hT hν0 w s z, ⟨?_, ?_⟩, hspec.2.1, rfl⟩
    · exact hspec.1.2.1.mono (Icc_subset_Icc le_rfl htI.2)
    · intro u hu
      exact hspec.1.2.2.2 u ⟨hu.1, hu.2.trans htT⟩
  obtain ⟨hΦc, hΦb⟩ := hM (w, s) s t (fun z => trkS2_refFlow hField hT hν0 w s z t) hs hst htT hsol
  have hfm : trkS2_flowMap hField hT hν0 w s t =
      fun z => (fun z => trkS2_refFlow hField hT hν0 w s z t) z + (0, trkS2_noise ν w s t) := by
    funext z
    simp only [trkS2_flowMap]
    rw [dif_pos ⟨hsT, htI⟩]
    try dsimp only
    refine Prod.ext ?_ ?_ <;> simp
  refine ⟨?_, ?_⟩
  · rw [hfm]
    exact hΦc.add contDiff_const
  · intro j hj1 hjn z
    rw [hfm, iteratedFDeriv_add_const hj1]
    exact hΦb j hj1 hjn z

end VPFPChaos.Tracking.Core.Flow
