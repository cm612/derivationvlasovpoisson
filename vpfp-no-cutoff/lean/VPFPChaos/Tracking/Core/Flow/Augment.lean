module

public import VPFPChaos.Tracking.Core.Flow.Cutoff
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The augmented family on the phase-and-variation space

For a family `F` on `V`, the augmented field on `V × V` is `(y, η) ↦ (F y, D F(y) (χ η))` with the
cut-off `χ = trkCF_cut`. If `F` has derivatives of orders up to `k + 1` bounded, then the augmented
family has derivatives of orders up to `k` bounded. This file proves that, together with the
elementary iterated-derivative bounds it uses.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core.Flow

open Set Filter Topology

set_option linter.unusedSectionVars false

section Helpers

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Composition with a linear map of norm at most one does not increase iterated derivatives. -/
theorem trkCF_iter_comp_clm_le (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) {g : F → G} {N : WithTop ℕ∞}
    (hg : ContDiff ℝ N g) (x : E) (m : ℕ) (hm : (m : WithTop ℕ∞) ≤ N) :
    ‖iteratedFDeriv ℝ m (g ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ m g (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hg x hm]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin m, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL
  calc ‖iteratedFDeriv ℝ m g (L x)‖ * ∏ i : Fin m, ‖(fun _ : Fin m => L) i‖
      ≤ ‖iteratedFDeriv ℝ m g (L x)‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ m g (L x)‖ := mul_one _

/-- Slices of a function on a product: the iterated derivative in the first factor at fixed second
factor is bounded by the iterated derivative of the function on the product. -/
theorem trkCF_slice_le {f : E × F → G} {N : WithTop ℕ∞} (hf : ContDiff ℝ N f) (c : F) (z : E)
    (m : ℕ) (hm : (m : WithTop ℕ∞) ≤ N) :
    ‖iteratedFDeriv ℝ m (fun z : E => f (z, c)) z‖ ≤ ‖iteratedFDeriv ℝ m f (z, c)‖ := by
  set L : E →L[ℝ] E × F := ContinuousLinearMap.inl ℝ E F with hLdef
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
    simp [hLdef, Prod.norm_def]
  have hg : ContDiff ℝ N (fun p : E × F => f (p + ((0 : E), c))) :=
    hf.comp (contDiff_id.add contDiff_const)
  have heq : (fun z : E => f (z, c)) = (fun p : E × F => f (p + ((0 : E), c))) ∘ L := by
    funext z; simp [hLdef]
  rw [heq]
  refine (trkCF_iter_comp_clm_le L hL hg z m hm).trans (le_of_eq ?_)
  rw [iteratedFDeriv_comp_add_right]
  simp [hLdef]

/-- The norm of an iterated derivative of a pair is bounded by the sum of the components. -/
theorem trkCF_pair_le {f : E → F} {g : E → G} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : E) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun x => (f x, g x)) x‖ ≤
      ‖iteratedFDeriv ℝ m f x‖ + ‖iteratedFDeriv ℝ m g x‖ := by
  set L₁ : F →L[ℝ] F × G := ContinuousLinearMap.inl ℝ F G with hL₁
  set L₂ : G →L[ℝ] F × G := ContinuousLinearMap.inr ℝ F G with hL₂
  have hn1 : ‖L₁‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
    simp [hL₁, Prod.norm_def]
  have hn2 : ‖L₂‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
    simp [hL₂, Prod.norm_def]
  have hA : ContDiffAt ℝ m (fun x => L₁ (f x)) x :=
    ((L₁.contDiff.comp hf).contDiffAt).of_le (by exact_mod_cast le_top)
  have hB : ContDiffAt ℝ m (fun x => L₂ (g x)) x :=
    ((L₂.contDiff.comp hg).contDiffAt).of_le (by exact_mod_cast le_top)
  have heq : (fun x => (f x, g x)) = (fun x => L₁ (f x)) + (fun x => L₂ (g x)) := by
    funext y; simp [hL₁, hL₂]
  rw [heq, iteratedFDeriv_add_apply hA hB]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h1 := L₁.norm_iteratedFDeriv_comp_left (f := f) (x := x) (N := (⊤ : ℕ∞)) (n := m)
      hf.contDiffAt (by exact_mod_cast le_top)
    have h2 : ‖L₁‖ * ‖iteratedFDeriv ℝ m f x‖ ≤ 1 * ‖iteratedFDeriv ℝ m f x‖ :=
      mul_le_mul_of_nonneg_right hn1 (norm_nonneg _)
    exact h1.trans (h2.trans (le_of_eq (one_mul _)))
  · have h1 := L₂.norm_iteratedFDeriv_comp_left (f := g) (x := x) (N := (⊤ : ℕ∞)) (n := m)
      hg.contDiffAt (by exact_mod_cast le_top)
    have h2 : ‖L₂‖ * ‖iteratedFDeriv ℝ m g x‖ ≤ 1 * ‖iteratedFDeriv ℝ m g x‖ :=
      mul_le_mul_of_nonneg_right hn2 (norm_nonneg _)
    exact h1.trans (h2.trans (le_of_eq (one_mul _)))

/-- The first projection has norm at most one. -/
theorem trkCF_fst_le : ‖ContinuousLinearMap.fst ℝ E F‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
  simp [Prod.norm_def]

/-- The second projection has norm at most one. -/
theorem trkCF_snd_le : ‖ContinuousLinearMap.snd ℝ E F‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
  simp [Prod.norm_def]

end Helpers

section Aug

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The augmented field on `V × V`: the phase follows `F`, the variation follows the derivative of
`F` along the cut-off variation. -/
noncomputable def trkCF_aug {ι : Type*} (F : ι → ℝ → V → V) : ι → ℝ → V × V → V × V :=
  fun i r p => (F i r p.1, fderiv ℝ (F i r) p.1 (trkCF_cut p.2))

/-- If `F` has derivatives of orders `1, …, k + 1` bounded, the augmented family has derivatives of
orders `1, …, k` bounded. -/
theorem trkCF_aug_fam {k : ℕ} {ι : Type*} {F : ι → ℝ → V → V} (hF : trkCF_Fam (k + 1) F)
    (hk : 1 ≤ k) : trkCF_Fam k (trkCF_aug F) := by
  have hk2 : 2 ≤ k + 1 := by omega
  choose! Mf hMf using fun ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k + 1) => hF.bd ℓ h1 h2
  choose! Cf hCf using fun m => trkCF_cut_bdd (V := V) m
  have hfd : ∀ i r, ContDiff ℝ (⊤ : ℕ∞) (fun q : V => fderiv ℝ (F i r) q) :=
    fun i r => (hF.smooth i r).fderiv_right (by simp)
  have hfst : ContDiff ℝ (⊤ : ℕ∞) (fun q : V × V => q.1) := contDiff_fst
  have hsnd : ContDiff ℝ (⊤ : ℕ∞) (fun q : V × V => q.2) := contDiff_snd
  have hcut2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : V × V => trkCF_cut q.2) :=
    trkCF_cut_contDiff.comp hsnd
  refine ⟨fun i p => ?_, fun i r => ?_, fun j hj1 hjk => ?_⟩
  · exact (hF.cont i p.1).prodMk (trkCF_deriv_cont hF hk2 i p.1 (trkCF_cut p.2))
  · exact ((hF.smooth i r).comp hfst).prodMk
      ((((hfd i r).comp hfst)).clm_apply hcut2)
  · refine ⟨|Mf j| + ∑ l ∈ Finset.range (j + 1),
      (j.choose l : ℝ) * |Mf (l + 1)| * |Cf (j - l)|, fun i r p => ?_⟩
    have hf1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : V × V => F i r q.1) :=
      (hF.smooth i r).comp hfst
    have hf2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : V × V => fderiv ℝ (F i r) q.1 (trkCF_cut q.2)) :=
      ((hfd i r).comp hfst).clm_apply hcut2
    have hpair := trkCF_pair_le hf1 hf2 p j
    have hA : ‖iteratedFDeriv ℝ j (fun q : V × V => F i r q.1) p‖ ≤ |Mf j| := by
      have h1 := trkCF_iter_comp_clm_le (ContinuousLinearMap.fst ℝ V V)
        (trkCF_fst_le) (hF.smooth i r) p j (by exact_mod_cast le_top)
      have h2 := hMf j hj1 (by omega) i r p.1
      exact h1.trans (h2.trans (le_abs_self _))
    have hB : ‖iteratedFDeriv ℝ j (fun q : V × V => fderiv ℝ (F i r) q.1 (trkCF_cut q.2)) p‖ ≤
        ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * |Mf (l + 1)| * |Cf (j - l)| := by
      have hc := norm_iteratedFDeriv_clm_apply (f := fun q : V × V => fderiv ℝ (F i r) q.1)
        (g := fun q : V × V => trkCF_cut q.2) (N := (⊤ : ℕ∞)) (n := j)
        ((hfd i r).comp hfst) hcut2 p (by exact_mod_cast le_top)
      refine hc.trans (Finset.sum_le_sum fun l hl => ?_)
      have hl' : l ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      have ha : ‖iteratedFDeriv ℝ l (fun q : V × V => fderiv ℝ (F i r) q.1) p‖ ≤ |Mf (l + 1)| := by
        have h1 := trkCF_iter_comp_clm_le (ContinuousLinearMap.fst ℝ V V)
          (trkCF_fst_le) (hfd i r) p l (by exact_mod_cast le_top)
        rw [norm_iteratedFDeriv_fderiv] at h1
        exact h1.trans ((hMf (l + 1) (by omega) (by omega) i r p.1).trans (le_abs_self _))
      have hb : ‖iteratedFDeriv ℝ (j - l) (fun q : V × V => trkCF_cut q.2) p‖ ≤ |Cf (j - l)| := by
        have h1 := trkCF_iter_comp_clm_le (ContinuousLinearMap.snd ℝ V V)
          (trkCF_snd_le) trkCF_cut_contDiff p (j - l) (by simp)
        exact h1.trans ((hCf (j - l) p.2).trans (le_abs_self _))
      have hnn : 0 ≤ (j.choose l : ℝ) := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha hnn) hb (norm_nonneg _)
        (mul_nonneg hnn (le_trans (norm_nonneg _) ha))
    have hsum := add_le_add hA hB
    unfold trkCF_aug
    exact hpair.trans hsum

end Aug

end VPFPChaos.Tracking.Core.Flow
