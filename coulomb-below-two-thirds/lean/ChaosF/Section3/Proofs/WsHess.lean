module

public import ChaosF.Section3.Proofs.WsDefs
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! # Part F, `sel:signed`: the Hessian kernel along the trajectory (prefix `ws_`), statement `ws_hess`

Physical time `u`, units `τ = u * (U/ε)`; `T = tf * (U/ε)`.  `M j τ = riesz ∘ H_g(u(τ), x_j(u(τ)), v_j(u(τ)))`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work RepulsiveChaos MeasureTheory Set Finset Filter Topology
open Classical

variable {N : ℕ}

/-! ## Algebra: `H_g` as a fixed linear map of the second derivative -/

/-- The curry isometry (copy of `cp_Lam`). -/
noncomputable def ws_Lam : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Pos) ℝ ≃ₗᵢ[ℝ]
    (Pos →L[ℝ] Pos →L[ℝ] ℝ) :=
  (continuousMultilinearCurryRightEquiv' ℝ 1 Pos ℝ).trans
    (continuousMultilinearCurryFin1 ℝ Pos (Pos →L[ℝ] ℝ))

lemma ws_iter_two (f : Pos → ℝ) (v : Pos) :
    fderiv ℝ (fun v₁ => fderiv ℝ f v₁) v = ws_Lam (iteratedFDeriv ℝ 2 f v) := by
  ext y z
  simp [ws_Lam, continuousMultilinearCurryFin1_apply, iteratedFDeriv_two_apply]

/-- The fixed linear map `L ↦ ((α, β) ↦ L ![(0,α), (0,β)])` from second derivatives on the phase space to `H_g`. -/
noncomputable def ws_Phi : (Phase [×2]→L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] Pos →L[ℝ] ℝ) :=
  (ws_Lam.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin 2 => ContinuousLinearMap.inr ℝ Pos Pos))

theorem ws_Hg_Phi {g : ℝ → Phase → ℝ} {u : ℝ} (hgu : ContDiff ℝ (⊤ : ℕ∞) (g u)) (x v : Pos) :
    Hg g u x v = ws_Phi (iteratedFDeriv ℝ 2 (g u) (x, v)) := by
  have hk : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => g u ((x, 0) + z)) :=
    hgu.comp (contDiff_const.add contDiff_id)
  have hf : (fun w : Pos => g u (x, w)) = (fun z : Phase => g u ((x, 0) + z)) ∘ (ContinuousLinearMap.inr ℝ Pos Pos) := by
    funext w
    simp
  have hcomp : iteratedFDeriv ℝ 2 (fun w : Pos => g u (x, w)) v =
      (iteratedFDeriv ℝ 2 (g u) (x, v)).compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ Pos Pos) := by
    rw [hf, ContinuousLinearMap.iteratedFDeriv_comp_right _ hk v (by simp), iteratedFDeriv_comp_add_left]
    congr 2
    simp
  unfold Hg Ag
  rw [ws_iter_two (fun w => g u (x, w)) v, hcomp]
  rfl

theorem ws_Hg_symm {g : ℝ → Phase → ℝ} {u : ℝ} (hgu : ContDiff ℝ (⊤ : ℕ∞) (g u)) (x v α β : Pos) :
    Hg g u x v α β = Hg g u x v β α := by
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun w => g u (x, w)) := hgu.comp (contDiff_const.prodMk contDiff_id)
  have hs := (hφ.contDiffAt (x := v)).isSymmSndFDerivAt (by simp)
  unfold Hg Ag
  exact hs α β

theorem ws_riesz_apply (f : Pos →L[ℝ] ℝ) (y : Pos) : inner ℝ (ws_riesz f) y = f y :=
  InnerProductSpace.toDual_symm_apply

theorem ws_riesz_norm (f : Pos →L[ℝ] ℝ) : ‖ws_riesz f‖ = ‖f‖ :=
  LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ Pos).symm f

theorem ws_riesz_sub (f g : Pos →L[ℝ] ℝ) : ws_riesz (f - g) = ws_riesz f - ws_riesz g :=
  map_sub _ f g

theorem ws_riesz_comp_norm (H : Pos →L[ℝ] Pos →L[ℝ] ℝ) : ‖ws_riesz.comp H‖ ≤ ‖H‖ := by
  have h1 : ‖ws_riesz‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => by rw [ws_riesz_norm, one_mul])
  calc ‖ws_riesz.comp H‖ ≤ ‖ws_riesz‖ * ‖H‖ := ws_riesz.opNorm_comp_le H
    _ ≤ 1 * ‖H‖ := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ‖H‖ := one_mul _

/-! ## Trajectory facts in the units -/

theorem ws_cl_eq_of_mem {P : Pars} {tf τ : ℝ} (hU : 0 < P.U) (hε : 0 < P.ε) (h : τ ∈ Ioo 0 (tf * (P.U / P.ε))) :
    wk_cl tf (τ * (P.ε / P.U)) = τ * (P.ε / P.U) :=
  wk_cl_eq (wk_time_mem hU hε (Ioo_subset_Icc_self h))

theorem ws_J_mem {P : Pars} {tf : ℝ} {J : Finset ℝ} {τ : ℝ} (hU : 0 < P.U) (hε : 0 < P.ε) (hτ : τ ∈ ws_J P tf J) :
    τ ∈ Ioo 0 (tf * (P.U / P.ε)) := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hτ
  obtain ⟨_, ht'⟩ := Finset.mem_filter.1 ht
  exact ⟨mul_pos ht'.1 (div_pos hU hε), mul_lt_mul_of_pos_right ht'.2 (div_pos hU hε)⟩

/-- The kernel map `L ↦ riesz ∘ Φ(L)`. -/
noncomputable def ws_Psi : (Phase [×2]→L[ℝ] ℝ) →L[ℝ] ws_Op :=
  (ContinuousLinearMap.compL ℝ Pos (Pos →L[ℝ] ℝ) Pos ws_riesz).comp ws_Phi

theorem ws_Psi_apply (L : Phase [×2]→L[ℝ] ℝ) : ws_Psi L = ws_riesz.comp (ws_Phi L) := rfl

/-- Chain rule along a trajectory in a `C¹` piece of the kernel. -/
theorem ws_chain {a b x y c : ℝ} (hab : a < b) (G : ℝ × Phase → Phase [×2]→L[ℝ] ℝ)
    (hG : ContDiffOn ℝ 1 G (Icc a b ×ˢ Set.univ)) (Z Z' : ℝ → Phase)
    (hZ : ∀ τ ∈ Icc x y, HasDerivWithinAt Z (Z' τ) (Icc x y) τ) (hZ' : ContinuousOn Z' (Icc x y))
    (hmap : ∀ τ ∈ Icc x y, τ * c ∈ Icc a b) :
    (∀ τ ∈ Icc x y, HasDerivWithinAt (fun σ => ws_Psi (G (σ * c, Z σ)))
      (ws_Psi (fderivWithin ℝ G (Icc a b ×ˢ Set.univ) (τ * c, Z τ) (c, Z' τ))) (Icc x y) τ) ∧
    ContinuousOn (fun τ => ws_Psi (fderivWithin ℝ G (Icc a b ×ˢ Set.univ) (τ * c, Z τ) (c, Z' τ))) (Icc x y) := by
  have hS : UniqueDiffOn ℝ (Icc a b ×ˢ (Set.univ : Set Phase)) := UniqueDiffOn.prod (uniqueDiffOn_Icc hab) uniqueDiffOn_univ
  have hdiff : ∀ p ∈ Icc a b ×ˢ (univ : Set Phase),
      HasFDerivWithinAt G (fderivWithin ℝ G (Icc a b ×ˢ Set.univ) p) (Icc a b ×ˢ Set.univ) p := fun p hp =>
    (hG.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
  have hmemS : ∀ τ ∈ Icc x y, (τ * c, Z τ) ∈ Icc a b ×ˢ (univ : Set Phase) := fun τ hτ =>
    ⟨hmap τ hτ, mem_univ _⟩
  have hf : ∀ τ ∈ Icc x y, HasDerivWithinAt (fun σ : ℝ => (σ * c, Z σ)) ((c, Z' τ)) (Icc x y) τ := fun τ hτ =>
    (((hasDerivAt_id' τ).mul_const c).hasDerivWithinAt.congr_deriv (one_mul c)).prodMk (hZ τ hτ)
  refine ⟨fun τ hτ => ?_, ?_⟩
  · have h0 := (hdiff _ (hmemS τ hτ)).comp_hasDerivWithinAt τ (hf τ hτ) (fun σ hσ => hmemS σ hσ)
    exact (ws_Psi.hasFDerivAt (x := G (τ * c, Z τ))).comp_hasDerivWithinAt τ h0
  · have hcD : ContinuousOn (fun p : ℝ × Phase => fderivWithin ℝ G (Icc a b ×ˢ Set.univ) p)
        (Icc a b ×ˢ Set.univ) := hG.continuousOn_fderivWithin hS (by norm_num)
    have hZc : ContinuousOn Z (Icc x y) := fun τ hτ => (hZ τ hτ).continuousWithinAt
    have hpt : ContinuousOn (fun τ : ℝ => (τ * c, Z τ)) (Icc x y) :=
      ((by fun_prop : ContinuousOn (fun τ : ℝ => τ * c) (Icc x y))).prodMk hZc
    have hcomp : ContinuousOn (fun τ => fderivWithin ℝ G (Icc a b ×ˢ Set.univ) (τ * c, Z τ)) (Icc x y) :=
      hcD.comp hpt (fun τ hτ => hmemS τ hτ)
    exact ws_Psi.continuous.comp_continuousOn (hcomp.clm_apply (continuousOn_const.prodMk hZ'))

/-! ## Pieces: `H_g` is `C¹` along the trajectory between jump times -/

section Pieces

variable {ζ : ℝ → ℝ} {P : Pars} {Δ C₀ delta : ℝ} {D : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ}
  {γ : ℝ → Config N} {tf : ℝ}

/-- The piece clause of `ws_PKer`. -/
theorem ws_piece_C1 [ProfileFamily] (hζ : Cutoff ζ) (hgN : ProfileFamily.g N sigmaStar = cutG ζ sigmaStar)
    (hd : Work.Data ζ P Δ C₀ D A entry γ tf) {g : ℝ → Phase → ℝ} {J : Finset ℝ} (hT : Test tf g J)
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ tf * (P.U / P.ε))
    (hdis : Disjoint (Ioo x y) (ws_J P tf J : Set ℝ)) (j : Fin A.card) :
    ∃ K K' : ℝ → ws_Op, (∀ t ∈ Icc x y, HasDerivWithinAt K (K' t) (Icc x y) t) ∧ ContinuousOn K' (Icc x y) ∧
      EqOn K (ws_M P γ tf g (wk_emb A) j) (Ioo x y) := by
  have hU : 0 < P.U := hd.pos.1
  have hε : 0 < P.ε := hd.pos.2.1
  have hc : 0 < P.ε / P.U := div_pos hε hU
  have hyc : y * (P.ε / P.U) ≤ tf := by
    have h := mul_le_mul_of_nonneg_right hy hc.le
    rwa [show tf * (P.U / P.ε) * (P.ε / P.U) = tf by field_simp] at h
  have hxc : 0 ≤ x * (P.ε / P.U) := mul_nonneg hx hc.le
  have hab : x * (P.ε / P.U) < y * (P.ε / P.U) := mul_lt_mul_of_pos_right hxy hc
  have hdisj : Disjoint (Ioo (x * (P.ε / P.U)) (y * (P.ε / P.U))) (J : Set ℝ) := by
    rw [Set.disjoint_left]
    intro u hu huJ
    have huTf : u ∈ Ioo 0 tf := ⟨lt_of_le_of_lt hxc hu.1, lt_of_lt_of_le hu.2 hyc⟩
    have hτc : u * (P.U / P.ε) * (P.ε / P.U) = u := by field_simp
    have hτ : u * (P.U / P.ε) ∈ Ioo x y :=
      ⟨lt_of_mul_lt_mul_right (by rw [hτc]; exact hu.1) hc.le,
        lt_of_mul_lt_mul_right (by rw [hτc]; exact hu.2) hc.le⟩
    refine Set.disjoint_left.1 hdis hτ ?_
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_coe.1 huJ, huTf⟩, rfl⟩)
  obtain ⟨G, hG, hGid⟩ := hT.time 2 le_rfl _ _ hxc hab hyc hdisj
  have hmap : ∀ τ ∈ Icc x y, τ * (P.ε / P.U) ∈ Icc (x * (P.ε / P.U)) (y * (P.ε / P.U)) := fun τ hτ =>
    ⟨mul_le_mul_of_nonneg_right hτ.1 hc.le, mul_le_mul_of_nonneg_right hτ.2 hc.le⟩
  have hmapT : ∀ τ ∈ Icc x y, τ * (P.ε / P.U) ∈ Icc 0 tf := fun τ hτ =>
    ⟨mul_nonneg (hx.trans hτ.1) hc.le, (hmap τ hτ).2.trans hyc⟩
  set Z : ℝ → Phase := fun σ => γ (σ * (P.ε / P.U)) (wk_emb A j) with hZdef
  set Z' : ℝ → Phase := fun τ => ((P.ε / P.U) • (γ (τ * (P.ε / P.U)) (wk_emb A j)).2,
    (P.ε / P.U) • wk_total ζ P.ε (γ (τ * (P.ε / P.U))) (wk_emb A j)) with hZ'def
  have hZ : ∀ τ ∈ Icc x y, HasDerivWithinAt Z (Z' τ) (Icc x y) τ := by
    intro τ hτ
    have hp := hd.system.position (wk_emb A j) (mem_univ _) _ (hmapT τ hτ)
    have hv := wk_velocity hd (wk_emb A j) _ (hmapT τ hτ)
    have hf : HasDerivWithinAt (fun σ : ℝ => σ * (P.ε / P.U)) (P.ε / P.U) (Icc x y) τ :=
      (((hasDerivAt_id' τ).mul_const (P.ε / P.U)).hasDerivWithinAt.congr_deriv (one_mul _))
    exact (hp.scomp τ hf (fun σ hσ => hmapT σ hσ)).prodMk (hv.scomp τ hf (fun σ hσ => hmapT σ hσ))
  have hZ'cont : ContinuousOn Z' (Icc x y) := by
    have hVc : ContinuousOn (fun u => (γ u (wk_emb A j)).2) (Icc 0 tf) := fun u hu =>
      (wk_velocity hd (wk_emb A j) u hu).continuousWithinAt
    have hWc : ContinuousOn (fun u => wk_total ζ P.ε (γ u) (wk_emb A j)) (Icc 0 tf) :=
      wk_total_cont hζ hd (wk_emb A j)
    have hm : ContinuousOn (fun τ : ℝ => τ * (P.ε / P.U)) (Icc x y) := by fun_prop
    exact ((continuous_const_smul (P.ε / P.U)).comp_continuousOn (hVc.comp hm hmapT)).prodMk
      ((continuous_const_smul (P.ε / P.U)).comp_continuousOn (hWc.comp hm hmapT))
  obtain ⟨hK, hK'⟩ := ws_chain hab G hG Z Z' hZ hZ'cont hmap
  refine ⟨fun σ => ws_Psi (G (σ * (P.ε / P.U), Z σ)),
    fun τ => ws_Psi (fderivWithin ℝ G (Icc (x * (P.ε / P.U)) (y * (P.ε / P.U)) ×ˢ univ) (τ * (P.ε / P.U), Z τ) (P.ε / P.U, Z' τ)),
    hK, hK', ?_⟩
  intro σ hσ
  have hσT : σ ∈ Ioo 0 (tf * (P.U / P.ε)) := ⟨lt_of_le_of_lt hx hσ.1, lt_of_lt_of_le hσ.2 hy⟩
  have hσu : σ * (P.ε / P.U) ∈ Ioo (x * (P.ε / P.U)) (y * (P.ε / P.U)) :=
    ⟨mul_lt_mul_of_pos_right hσ.1 hc, mul_lt_mul_of_pos_right hσ.2 hc⟩
  unfold ws_M
  rw [ws_cl_eq_of_mem hU hε hσT]
  show ws_riesz.comp (ws_Phi (G (σ * (P.ε / P.U), Z σ))) = _
  rw [hGid _ hσu, ws_Hg_Phi (hT.smooth _)]

/-- Symmetry of `ws_M`. -/
theorem ws_M_symm {g : ℝ → Phase → ℝ} {J : Finset ℝ} (hT : Test tf g J) {n : ℕ} (e : Fin n → Fin N) (j : Fin n)
    (τ : ℝ) (x y : Pos) :
    inner ℝ (ws_M P γ tf g e j τ x) y = inner ℝ x (ws_M P γ tf g e j τ y) := by
  have hs := ws_Hg_symm (hT.smooth (wk_cl tf (τ * (P.ε / P.U)))) (γ (wk_cl tf (τ * (P.ε / P.U))) (e j)).1
    (γ (wk_cl tf (τ * (P.ε / P.U))) (e j)).2 x y
  unfold ws_M
  simp only [ContinuousLinearMap.comp_apply]
  rw [ws_riesz_apply, ← real_inner_comm, ws_riesz_apply]
  exact hs

/-- Bound of `ws_M`. -/
theorem ws_M_bound {g : ℝ → Phase → ℝ} {J : Finset ℝ} (hd : Work.Data ζ P Δ C₀ D A entry γ tf) (hN : 2 ≤ N) (hT : Test tf g J)
    {Cg : ℝ} (hCg : ∀ u ∈ Icc 0 tf, ∀ x v, Box N (2 * D) x v → ‖Hg g u x v‖ + P.U * ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ Cg)
    (j : Fin A.card) (τ : ℝ) (hτ : τ ∈ Ioo 0 (tf * (P.U / P.ε))) :
    ‖ws_M P γ tf g (wk_emb A) j τ‖ ≤ Cg := by
  have hτc : τ * (P.ε / P.U) ∈ Icc 0 tf := wk_time_mem hd.pos.1 hd.pos.2.1 (Ioo_subset_Icc_self hτ)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hpow : ∀ x : Pos, ‖x‖ ≤ (N : ℝ) ^ (D : ℝ) → ‖x‖ ≤ (N : ℝ) ^ ((2 * D : ℕ) : ℝ) := fun x hx =>
    hx.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) D]))
  have hb := hd.box (wk_emb A j) _ hτc
  have hbox : Box N (2 * D) (γ (τ * (P.ε / P.U)) (wk_emb A j)).1 (γ (τ * (P.ε / P.U)) (wk_emb A j)).2 :=
    ⟨hpow _ ((norm_fst_le _).trans hb), hpow _ ((norm_snd_le _).trans hb)⟩
  have h1 := hCg _ hτc _ _ hbox
  unfold ws_M
  rw [wk_cl_eq hτc]
  exact (ws_riesz_comp_norm _).trans ((le_add_of_nonneg_right (mul_nonneg hd.pos.1.le (norm_nonneg _))).trans h1)

end Pieces

end ChaosF.Proofs
