module
public import RieszChaos.ProofsB.InfoData.PerturbSaturationEmbed
public import RieszChaos.ProofsB.InfoData.PerturbTimedCompositionJet

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

/-- Linear pullback and postcomposition on open domains: exact
derivative formula and same-order bound for norm-one maps. -/
theorem w1_timed_linear_jets {I E F G H : Type} [TopologicalSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (r : ℕ) (u : Set F) (hu : IsOpen u) (f : I→F→G)
    (hf : ∀ t,ContDiffOn ℝ r (f t) u)
    (hfc : ∀ j≤r,ContinuousOn (fun q : I×F=>iteratedFDeriv ℝ j (f q.1) q.2) (univ×ˢ u))
    (L : E→L[ℝ] F) (M : G→L[ℝ] H) (hL : ‖L‖≤1) (hM : ‖M‖≤1) :
    let s := L ⁻¹' u
    let g := fun t x=>M (f t (L x))
    (∀ t,ContDiffOn ℝ r (g t) s) ∧
    (∀ j≤r,ContinuousOn (fun q : I×E=>iteratedFDeriv ℝ j (g q.1) q.2) (univ×ˢ s)) ∧
    ∀ j≤r,∀ t x,x∈s→‖iteratedFDeriv ℝ j (g t) x‖≤‖iteratedFDeriv ℝ j (f t) (L x)‖ := by
  dsimp only
  let s := L ⁻¹' u
  let g := fun t x=>M (f t (L x))
  have hs : IsOpen s := hu.preimage L.continuous
  have hc (t : I) : ContDiffOn ℝ r (f t ∘ L) s :=
    (hf t).comp L.contDiff.contDiffOn (mapsTo_preimage _ _)
  have hg (t : I) : ContDiffOn ℝ r (g t) s := M.contDiff.comp_contDiffOn (hc t)
  have he (j : ℕ) (hj : j≤r) (t : I) (x : E) (hx : x∈s) :
      iteratedFDeriv ℝ j (g t) x=M.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ j (f t) (L x)).compContinuousLinearMap (fun _ : Fin j=>L)) := by
    change iteratedFDeriv ℝ j (M ∘ (f t ∘ L)) x=_
    rw [M.iteratedFDeriv_comp_left ((hc t).contDiffAt (hs.mem_nhds hx)) (by exact_mod_cast hj)]
    rw [←iteratedFDerivWithin_of_isOpen j hs hx,L.iteratedFDerivWithin_comp_right
      (hf t) hu.uniqueDiffOn hs.uniqueDiffOn hx (by exact_mod_cast hj),iteratedFDerivWithin_of_isOpen j hu hx]
  refine ⟨hg,?_,?_⟩
  · intro j hj
    have hcomp : ContinuousOn (fun q : I×E=>iteratedFDeriv ℝ j (f q.1) (L q.2)) (univ×ˢ s) :=
      (hfc j hj).comp (continuous_fst.prodMk (L.continuous.comp continuous_snd)).continuousOn
        (fun q hq=>⟨hq.1,hq.2⟩)
    have hcomp' := (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j=>L)).continuous.comp_continuousOn hcomp
    have hcomp'' := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j=>E) G H) M).continuous.comp_continuousOn hcomp'
    exact hcomp''.congr (fun q hq=>he j hj q.1 q.2 hq.2)
  · intro j hj t x hx
    rw [he j hj t x hx]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) hM).trans ?_
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

/-- Adding a linear velocity term to a nonlinear force keeps the
positive derivative estimate linear in the same-order force jet. -/
theorem w1_timed_add_linear_jets {I E F : Type} [TopologicalSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℕ) (s : Set E) (hs : IsOpen s) (f : I→E→F)
    (hf : ∀ t,ContDiffOn ℝ r (f t) s)
    (hfc : ∀ j≤r,ContinuousOn (fun q : I×E=>iteratedFDeriv ℝ j (f q.1) q.2) (univ×ˢ s))
    (B : E→L[ℝ] F) (hB : ‖B‖≤1) :
    let g := fun t x=> B x+f t x
    (∀ t,ContDiffOn ℝ r (g t) s) ∧
    (∀ j≤r,ContinuousOn (fun q : I×E=>iteratedFDeriv ℝ j (g q.1) q.2) (univ×ˢ s)) ∧
    ∀ j≤r,1≤j→∀ t x,x∈s→‖iteratedFDeriv ℝ j (g t) x‖≤1+‖iteratedFDeriv ℝ j (f t) x‖ := by
  dsimp only
  have he (j : ℕ) (hj : j≤r) (t : I) (x : E) (hx : x∈s) :
      iteratedFDeriv ℝ j (fun x=>B x+f t x) x=
        iteratedFDeriv ℝ j (fun x=>B x) x+iteratedFDeriv ℝ j (f t) x :=
    iteratedFDeriv_add_apply B.contDiff.contDiffAt ((hf t).of_le (by exact_mod_cast hj) |>.contDiffAt (hs.mem_nhds hx))
  refine ⟨fun t=>B.contDiff.contDiffOn.add (hf t),?_,?_⟩
  · intro j hj
    have hC : Continuous (fun q : I×E=>iteratedFDeriv ℝ j (fun x=>B x) q.2) :=
      (B.contDiff.continuous_iteratedFDeriv (show (j:ℕ∞ω)≤∞ by simp)).comp continuous_snd
    exact (hC.continuousOn.add (hfc j hj)).congr (fun q hq=>he j hj q.1 q.2 hq.2)
  · intro j hj hj1 t x hx
    rw [he j hj t x hx]
    exact (norm_add_le _ _).trans (add_le_add ((w1_linear_positive_jet B j hj1 x).trans hB) le_rfl)

end RieszChaos.ProofsB
