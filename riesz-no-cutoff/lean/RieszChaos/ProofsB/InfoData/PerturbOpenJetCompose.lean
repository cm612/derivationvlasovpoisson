module
public import RieszChaos.ProofsB.InfoData.PerturbTimedJetH

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

/-- Compose a time-dependent smooth jet on an open domain with a
globally smooth map landing in that domain. This avoids extending
the vector field across the boundary by a discontinuous choice.
Only the extension map's positive derivatives need to be bounded. -/
theorem w1_open_jet_precomp_zero (m : ℕ) :
    ∀ {I V W V' : Type} [TopologicalSpace I]
      [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup V'] [NormedSpace ℝ V']
      (s : Set V) (hs : IsOpen s) (g : I→V→W) (L : V'→V),
      (∀ x,L x∈s) → ContDiff ℝ m L →
      (∃ R : ℝ,∀ j≤m,1≤j→∀ x,‖iteratedFDeriv ℝ j L x‖≤R) →
      (∀ i,ContDiffOn ℝ m (g i) s) →
      (∀ j≤m,ContinuousOn (fun p : I×V=>iteratedFDeriv ℝ j (g p.1) p.2) (univ×ˢ s)) →
      (∃ K : ℝ,∀ j≤m,∀ i y,y∈s→‖iteratedFDeriv ℝ j (g i) y‖≤K) →
      JetH unitW 0 m W (fun i x=>g i (L x)) := by
  induction m with
  | zero =>
    intro I V W V' _ _ _ _ _ _ _ s hs g L hmap hL hLb hg hcont hgb
    obtain ⟨K,hK⟩ := hgb
    have hcomp : Continuous (fun p : I×V'=>iteratedFDeriv ℝ 0 (g p.1) (L p.2)) :=
      continuousOn_univ.mp ((hcont 0 le_rfl).comp
        (continuous_fst.prodMk (hL.continuous.comp continuous_snd)).continuousOn
        (fun p _=>⟨mem_univ _,hmap _⟩))
    have hC : Continuous (fun p : I×V'=>g p.1 (L p.2)) := by
      refine ((continuousMultilinearCurryFin0 ℝ V W).continuous.comp hcomp).congr ?_
      intro p
      simp only [Function.comp_apply,iteratedFDeriv_zero_eq_comp,LinearIsometryEquiv.apply_symm_apply]
    have hbound (i : I) (x : V') : ‖g i (L x)‖≤max K 0 :=
      (by simpa using hK 0 le_rfl i (L x) (hmap x) : ‖g i (L x)‖≤K).trans (le_max_left _ _)
    refine ⟨hC,⟨max K 0,fun i x=>by simpa [unitW] using hbound i x⟩,2*max K 0,?_⟩
    intro i x y _
    simp only [Real.rpow_zero,mul_one,unitW]
    exact (norm_sub_le _ _).trans (by linarith [hbound i x,hbound i y])
  | succ m ih =>
    intro I V W V' _ _ _ _ _ _ _ s hs g L hmap hL hLb hg hcont hgb
    obtain ⟨K,hK⟩ := hgb
    obtain ⟨R,hR⟩ := hLb
    have hcomp : Continuous (fun p : I×V'=>iteratedFDeriv ℝ 0 (g p.1) (L p.2)) :=
      continuousOn_univ.mp ((hcont 0 (Nat.zero_le _)).comp
        (continuous_fst.prodMk (hL.continuous.comp continuous_snd)).continuousOn
        (fun p _=>⟨mem_univ _,hmap _⟩))
    have hC : Continuous (fun p : I×V'=>g p.1 (L p.2)) := by
      refine ((continuousMultilinearCurryFin0 ℝ V W).continuous.comp hcomp).congr ?_
      intro p
      simp only [Function.comp_apply,iteratedFDeriv_zero_eq_comp,LinearIsometryEquiv.apply_symm_apply]
    have hgd (i : I) (x : V') : DifferentiableAt ℝ (g i) (L x) :=
      ((hg i).contDiffAt (hs.mem_nhds (hmap x))).differentiableAt (by norm_num)
    have hLd : Differentiable ℝ L := hL.differentiable (by norm_num)
    have hD (i : I) (x : V') : fderiv ℝ (fun q=>g i (L q)) x=(fderiv ℝ (g i) (L x)).comp (fderiv ℝ L x) :=
      ((hgd i x).hasFDerivAt.comp x (hLd x).hasFDerivAt).fderiv
    have hKg (i : I) (x : V') : ‖fderiv ℝ (g i) (L x)‖≤max K 0 :=
      (by simpa only [norm_iteratedFDeriv_one] using hK 1 (by omega) i (L x) (hmap x) : _≤K).trans (le_max_left _ _)
    have hRL (x : V') : ‖fderiv ℝ L x‖≤max R 0 :=
      (by simpa only [norm_iteratedFDeriv_one] using hR 1 (by omega) le_rfl x : _≤R).trans (le_max_left _ _)
    refine ⟨hC,fun i x=>((hgd i x).hasFDerivAt.comp x (hLd x).hasFDerivAt).differentiableAt,
      ⟨max K 0*max R 0,?_⟩,?_⟩
    · intro i x
      rw [hD]
      simpa [unitW] using (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hKg i x) (hRL x) (norm_nonneg _) (le_max_right _ _))
    · have hg' (i : I) : ContDiffOn ℝ m (fderiv ℝ (g i)) s := by
        have hgs : ContDiffOn ℝ ((m:ℕ∞ω)+1) (g i) s := by exact_mod_cast hg i
        exact ((contDiffOn_succ_iff_fderiv_of_isOpen hs).mp hgs).2.2
      have hcont' (j : ℕ) (hj : j≤m) :
          ContinuousOn (fun p : I×V=>iteratedFDeriv ℝ j (fderiv ℝ (g p.1)) p.2) (univ×ˢ s) := by
        have H := hcont (j+1) (by omega)
        have H' := (continuousMultilinearCurryRightEquiv' ℝ j V W).continuous.comp_continuousOn H
        refine H'.congr ?_
        intro p hp
        simp only [Function.comp_apply,iteratedFDeriv_succ_eq_comp_right,LinearIsometryEquiv.apply_symm_apply]
      have hJg : JetH unitW 0 m (V→L[ℝ] W) (fun i x=>fderiv ℝ (g i) (L x)) :=
        ih s hs (fun i=>fderiv ℝ (g i)) L hmap (hL.of_le (by exact_mod_cast (Nat.le_succ m)))
          ⟨R,fun j hj h1 x=>hR j (by omega) h1 x⟩ hg' hcont'
          ⟨K,fun j hj i y hy=>by rw [norm_iteratedFDeriv_fderiv]; exact hK (j+1) (by omega) i y hy⟩
      have hL' : ContDiff ℝ m (fderiv ℝ L) := hL.fderiv_right (by norm_cast)
      have hJL : JetH (ι:=I) unitW 0 m (V'→L[ℝ] V) (fun _ x=>fderiv ℝ L x) :=
        jet_of_contDiff_zero (jet_unit_slow _) m hL'
          ⟨R,fun j hj x=>by rw [norm_iteratedFDeriv_fderiv,unitW,mul_one]; exact hR (j+1) (by omega) (by omega) x⟩
      have hJ := jet_prod (jet_unit_slow _) (jet_unit_slow _) (by norm_num : (0:ℝ)≤0)
        (by norm_num : (0:ℝ)≤1) m (ContinuousLinearMap.compL ℝ V' V W)
        (⟨max K 0,fun i x=>by simpa [unitW] using hKg i x⟩)
        (⟨max R 0,fun _ x=>by simpa [unitW] using hRL x⟩) hJg hJL
      have he : (fun i x=>fderiv ℝ (fun q=>g i (L q)) x)=
          (fun i x=>(ContinuousLinearMap.compL ℝ V' V W) (fderiv ℝ (g i) (L x)) (fderiv ℝ L x)) := by
        funext i x
        rw [hD]
        rfl
      rw [he]
      have hw : (fun y : V'=>unitW y*unitW y)=unitW := by funext y; simp [unitW]
      rw [hw] at hJ
      exact hJ

end RieszChaos.ProofsB
