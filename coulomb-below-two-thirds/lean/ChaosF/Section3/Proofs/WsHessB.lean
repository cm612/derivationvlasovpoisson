module

public import ChaosF.Section3.Proofs.WsPhiD

/-! # Part F, `sel:signed`: derivative and jump bound of the kernel along the trajectory (FILE WsHessB)

Prefixes `wh_` (helpers, copied from the earlier draft without the `ContinuousLinearMap.hasFDerivAt`
on `Pos →L Pos →L ℝ`), `wj_` (piece lemma). Final names are `ws_piece_deriv` and `ws_jump_bound`
after the primes are dropped. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work RepulsiveChaos MeasureTheory Set Finset Filter Topology
open Classical

variable {N : ℕ}

section Helpers

theorem wh_gap (S : Finset ℝ) {τ : ℝ} (hτ : τ ∉ S) :
    ∃ δ > 0, Disjoint (Ioo (τ - δ) (τ + δ)) (S : Set ℝ) := by
  have hopen : IsOpen ((S : Set ℝ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen τ (by simpa using hτ)
  refine ⟨δ, hδ, Set.disjoint_left.2 fun s hs hsS => ?_⟩
  have hmem : s ∈ Metric.ball τ δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hs.1, hs.2]
  exact hball hmem hsS

theorem wh_cc {P : Pars} (hU : 0 < P.U) (hε : 0 < P.ε) (t : ℝ) :
    t * (P.U / P.ε) * (P.ε / P.U) = t := by
  have h1 := hU.ne'
  have h2 := hε.ne'
  field_simp

theorem wh_fdW_eq {G : ℝ × Phase → Phase [×2]→L[ℝ] ℝ} {a b : ℝ} {p : ℝ × Phase} (hp : p.1 ∈ Ioo a b) :
    fderivWithin ℝ G (Icc a b ×ˢ (univ : Set Phase)) p = fderiv ℝ G p :=
  fderivWithin_of_mem_nhds (prod_mem_nhds (Icc_mem_nhds hp.1 hp.2) univ_mem)

theorem wh_cont_slice {F : ℝ × Phase → Phase [×2]→L[ℝ] ℝ} {a b t : ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ (univ : Set Phase))) (ht : t ∈ Icc a b) (z : Phase) :
    ContinuousWithinAt (fun u => F (u, z)) (Icc a b) t := by
  have hf : ContinuousWithinAt (fun u : ℝ => (u, z)) (Icc a b) t :=
    continuousWithinAt_id.prodMk continuousWithinAt_const
  exact ContinuousWithinAt.comp (f := fun u : ℝ => (u, z)) (hF (t, z) ⟨ht, mem_univ _⟩) hf
    (fun u hu => ⟨hu, mem_univ _⟩)

/-- The limit from the right of a function which agrees with a continuous one on `Ioo a b`. -/
theorem wh_limR {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E} {a b : ℝ} (hab : a < b)
    (hc : ContinuousWithinAt g (Icc a b) a) (heq : EqOn f g (Ioo a b)) :
    limUnder (𝓝[>] a) f = g a := by
  have h1 : Tendsto g (𝓝[>] a) (𝓝 (g a)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hab]
    exact (hc.mono Ioo_subset_Icc_self).tendsto
  have h2 : Tendsto f (𝓝[>] a) (𝓝 (g a)) :=
    Filter.Tendsto.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) fun σ hσ => (heq hσ).symm) h1
  exact h2.limUnder_eq

/-- The limit from the left of a function which agrees with a continuous one on `Ioo c a`. -/
theorem wh_limL {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E} {c a : ℝ} (hca : c < a)
    (hc : ContinuousWithinAt g (Icc c a) a) (heq : EqOn f g (Ioo c a)) :
    limUnder (𝓝[<] a) f = g a := by
  have h1 : Tendsto g (𝓝[<] a) (𝓝 (g a)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hca]
    exact (hc.mono Ioo_subset_Icc_self).tendsto
  have h2 : Tendsto f (𝓝[<] a) (𝓝 (g a)) :=
    Filter.Tendsto.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hca) fun σ hσ => (heq hσ).symm) h1
  exact h2.limUnder_eq

theorem wh_Hg_eq {g : ℝ → Phase → ℝ} {a b : ℝ} {G : ℝ × Phase → Phase [×2]→L[ℝ] ℝ}
    (hGid : ∀ u ∈ Ioo a b, ∀ z, G (u, z) = iteratedFDeriv ℝ 2 (g u) z)
    (hsm : ∀ u, ContDiff ℝ (⊤ : ℕ∞) (g u)) {u : ℝ} (hu : u ∈ Ioo a b) (x v : Pos) :
    Hg g u x v = ws_Phi (G (u, (x, v))) := by
  rw [ws_Hg_Phi (hsm u) x v, hGid u hu]

theorem wh_psi_norm (L : Phase [×2]→L[ℝ] ℝ) : ‖ws_Psi L‖ ≤ ‖ws_Phi L‖ := by
  rw [ws_Psi_apply]
  exact ws_riesz_comp_norm _

theorem wj_norm_split {c : ℝ} (hc : 0 ≤ c) (a b : Phase [×2]→L[ℝ] ℝ) :
    ‖c • ws_Psi a + ws_Psi b‖ ≤ c * ‖ws_Phi a‖ + ‖ws_Phi b‖ :=
  calc ‖c • ws_Psi a + ws_Psi b‖ ≤ ‖c • ws_Psi a‖ + ‖ws_Psi b‖ := norm_add_le _ _
    _ = c * ‖ws_Psi a‖ + ‖ws_Psi b‖ := by rw [norm_smul, Real.norm_of_nonneg hc]
    _ ≤ c * ‖ws_Phi a‖ + ‖ws_Phi b‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (wh_psi_norm a) hc) (wh_psi_norm b)

end Helpers

section Pieces

variable {ζ : ℝ → ℝ} {P : Pars} {Δ C₀ delta : ℝ} {D : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ}
  {γ : ℝ → Config N} {tf : ℝ}

/-- The velocity part of the time derivative of the trajectory, in the units. -/
noncomputable def wj_Zd (ζ : ℝ → ℝ) (P : Pars) (γ : ℝ → Config N) (l : Fin N) (τ : ℝ) : Phase :=
  ((P.ε / P.U) • (γ (τ * (P.ε / P.U)) l).2, (P.ε / P.U) • wk_total ζ P.ε (γ (τ * (P.ε / P.U))) l)

theorem wj_mul_le {P : Pars} {tf y : ℝ} (hU : 0 < P.U) (hε : 0 < P.ε) (hy : y ≤ tf * (P.U / P.ε)) :
    y * (P.ε / P.U) ≤ tf := by
  have h := mul_le_mul_of_nonneg_right hy (div_pos hε hU).le
  rwa [wh_cc hU hε tf] at h

/-- The physical interval of a piece is free of the jump times. -/
theorem wj_phys {P : Pars} {tf : ℝ} {J : Finset ℝ} {x y : ℝ} (hU : 0 < P.U) (hε : 0 < P.ε) (hx : 0 ≤ x)
    (hy : y ≤ tf * (P.U / P.ε)) (hdis : Disjoint (Ioo x y) (ws_J P tf J : Set ℝ)) :
    Disjoint (Ioo (x * (P.ε / P.U)) (y * (P.ε / P.U))) (J : Set ℝ) := by
  have hc : 0 < P.ε / P.U := div_pos hε hU
  have hyc : y * (P.ε / P.U) ≤ tf := wj_mul_le hU hε hy
  have hxc : 0 ≤ x * (P.ε / P.U) := mul_nonneg hx hc.le
  rw [Set.disjoint_left]
  intro u hu huJ
  have huTf : u ∈ Ioo 0 tf := ⟨lt_of_le_of_lt hxc hu.1, lt_of_lt_of_le hu.2 hyc⟩
  have hτ1 : x < u * (P.U / P.ε) := by
    have h : x * (P.ε / P.U) < u * (P.U / P.ε) * (P.ε / P.U) := by
      rw [wh_cc hU hε u]; exact hu.1
    exact lt_of_mul_lt_mul_right h hc.le
  have hτ2 : u * (P.U / P.ε) < y := by
    have h : u * (P.U / P.ε) * (P.ε / P.U) < y * (P.ε / P.U) := by
      rw [wh_cc hU hε u]; exact hu.2
    exact lt_of_mul_lt_mul_right h hc.le
  exact Set.disjoint_left.1 hdis ⟨hτ1, hτ2⟩
    (Finset.mem_coe.2 (Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_coe.1 huJ, huTf⟩, rfl⟩))

/-- The curve of particle `j` and its derivative, in the units. -/
theorem wj_Zfacts [ProfileFamily] (hζ : Cutoff ζ) (hd : Work.Data ζ P Δ C₀ D A entry γ tf) (x y : ℝ)
    (hsub : ∀ τ ∈ Icc x y, τ * (P.ε / P.U) ∈ Icc 0 tf) (j : Fin A.card) :
    (∀ τ ∈ Icc x y, HasDerivWithinAt (fun σ : ℝ => γ (σ * (P.ε / P.U)) (wk_emb A j))
      (wj_Zd ζ P γ (wk_emb A j) τ) (Icc x y) τ) ∧
    ContinuousOn (fun τ : ℝ => wj_Zd ζ P γ (wk_emb A j) τ) (Icc x y) := by
  constructor
  · intro τ hτ
    have hp := hd.system.position (wk_emb A j) (mem_univ _) _ (hsub τ hτ)
    have hv := wk_velocity hd (wk_emb A j) _ (hsub τ hτ)
    have hf : HasDerivWithinAt (fun σ : ℝ => σ * (P.ε / P.U)) (P.ε / P.U) (Icc x y) τ :=
      (((hasDerivAt_id' τ).mul_const (P.ε / P.U)).hasDerivWithinAt.congr_deriv (one_mul _))
    exact (hp.scomp τ hf (fun σ hσ => hsub σ hσ)).prodMk (hv.scomp τ hf (fun σ hσ => hsub σ hσ))
  · have hVc : ContinuousOn (fun u => (γ u (wk_emb A j)).2) (Icc 0 tf) := fun u hu =>
      (wk_velocity hd (wk_emb A j) u hu).continuousWithinAt
    have hWc : ContinuousOn (fun u => wk_total ζ P.ε (γ u) (wk_emb A j)) (Icc 0 tf) :=
      wk_total_cont hζ hd (wk_emb A j)
    have hm : ContinuousOn (fun τ : ℝ => τ * (P.ε / P.U)) (Icc x y) := by fun_prop
    exact ((continuous_const_smul (P.ε / P.U)).comp_continuousOn (hVc.comp hm hsub)).prodMk
      ((continuous_const_smul (P.ε / P.U)).comp_continuousOn (hWc.comp hm hsub))

/-- The `C¹` piece of the kernel with its explicit derivative `riesz ∘ Φ(D G (c, Z'))`. -/
theorem wj_piece [ProfileFamily] (hζ : Cutoff ζ) (hd : Work.Data ζ P Δ C₀ D A entry γ tf) {g : ℝ → Phase → ℝ}
    {J : Finset ℝ} (hT : Test tf g J) (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ tf * (P.U / P.ε))
    (hdis : Disjoint (Ioo x y) (ws_J P tf J : Set ℝ)) (j : Fin A.card) :
    ∃ G : ℝ × Phase → Phase [×2]→L[ℝ] ℝ,
      ContDiffOn ℝ 1 G (Icc (x * (P.ε / P.U)) (y * (P.ε / P.U)) ×ˢ (univ : Set Phase)) ∧
      (∀ u ∈ Ioo (x * (P.ε / P.U)) (y * (P.ε / P.U)), ∀ z, G (u, z) = iteratedFDeriv ℝ 2 (g u) z) ∧
      (∀ τ ∈ Icc x y, HasDerivWithinAt
        (fun σ : ℝ => ws_Psi (G (σ * (P.ε / P.U), γ (σ * (P.ε / P.U)) (wk_emb A j))))
        (ws_Psi (fderivWithin ℝ G (Icc (x * (P.ε / P.U)) (y * (P.ε / P.U)) ×ˢ (univ : Set Phase))
          (τ * (P.ε / P.U), γ (τ * (P.ε / P.U)) (wk_emb A j)) (P.ε / P.U, wj_Zd ζ P γ (wk_emb A j) τ)))
        (Icc x y) τ) ∧
      ContinuousOn (fun τ : ℝ => ws_Psi (fderivWithin ℝ G (Icc (x * (P.ε / P.U)) (y * (P.ε / P.U)) ×ˢ (univ : Set Phase))
          (τ * (P.ε / P.U), γ (τ * (P.ε / P.U)) (wk_emb A j)) (P.ε / P.U, wj_Zd ζ P γ (wk_emb A j) τ))) (Icc x y) ∧
      EqOn (ws_M P γ tf g (wk_emb A) j)
        (fun σ : ℝ => ws_Psi (G (σ * (P.ε / P.U), γ (σ * (P.ε / P.U)) (wk_emb A j)))) (Ioo x y) := by
  have hU : 0 < P.U := hd.pos.1
  have hε : 0 < P.ε := hd.pos.2.1
  have hc : 0 < P.ε / P.U := div_pos hε hU
  have hyc : y * (P.ε / P.U) ≤ tf := wj_mul_le hU hε hy
  have hxc : 0 ≤ x * (P.ε / P.U) := mul_nonneg hx hc.le
  have hab : x * (P.ε / P.U) < y * (P.ε / P.U) := mul_lt_mul_of_pos_right hxy hc
  obtain ⟨G, hG, hGid⟩ := hT.time 2 le_rfl _ _ hxc hab hyc (wj_phys hU hε hx hy hdis)
  have hmap : ∀ τ ∈ Icc x y, τ * (P.ε / P.U) ∈ Icc (x * (P.ε / P.U)) (y * (P.ε / P.U)) := fun τ hτ =>
    ⟨mul_le_mul_of_nonneg_right hτ.1 hc.le, mul_le_mul_of_nonneg_right hτ.2 hc.le⟩
  have hsub : ∀ τ ∈ Icc x y, τ * (P.ε / P.U) ∈ Icc 0 tf := fun τ hτ =>
    ⟨mul_nonneg (hx.trans hτ.1) hc.le, (hmap τ hτ).2.trans hyc⟩
  obtain ⟨hZ, hZ'⟩ := wj_Zfacts hζ hd x y hsub j
  obtain ⟨hK, hK'⟩ := ws_chain hab G hG (fun σ => γ (σ * (P.ε / P.U)) (wk_emb A j))
    (wj_Zd ζ P γ (wk_emb A j)) hZ hZ' hmap
  refine ⟨G, hG, hGid, hK, hK', ?_⟩
  intro σ hσ
  have hσT : σ ∈ Ioo 0 (tf * (P.U / P.ε)) := ⟨lt_of_le_of_lt hx hσ.1, lt_of_lt_of_le hσ.2 hy⟩
  have hσu : σ * (P.ε / P.U) ∈ Ioo (x * (P.ε / P.U)) (y * (P.ε / P.U)) :=
    ⟨mul_lt_mul_of_pos_right hσ.1 hc, mul_lt_mul_of_pos_right hσ.2 hc⟩
  symm
  unfold ws_M
  rw [ws_cl_eq_of_mem hU hε hσT]
  show ws_riesz.comp (ws_Phi (G (σ * (P.ε / P.U), γ (σ * (P.ε / P.U)) (wk_emb A j)))) = _
  rw [hGid _ hσu, ws_Hg_Phi (hT.smooth _)]

/-- The limit from the right of the `H_g` at a fixed point, through a `C¹` extension. -/
theorem wj_Hg_limR {g : ℝ → Phase → ℝ} {a b : ℝ} {G : ℝ × Phase → Phase [×2]→L[ℝ] ℝ} (hab : a < b)
    (hG : ContDiffOn ℝ 1 G (Icc a b ×ˢ (univ : Set Phase)))
    (hGid : ∀ u ∈ Ioo a b, ∀ z, G (u, z) = iteratedFDeriv ℝ 2 (g u) z)
    (hsm : ∀ u, ContDiff ℝ (⊤ : ℕ∞) (g u)) (x v : Pos) :
    limUnder (𝓝[>] a) (fun u => Hg g u x v) = ws_Phi (G (a, (x, v))) := by
  have hc : ContinuousWithinAt (fun u => ws_Phi (G (u, (x, v)))) (Icc a b) a :=
    ws_Phi.continuous.continuousAt.comp_continuousWithinAt (wh_cont_slice hG.continuousOn ⟨le_rfl, hab.le⟩ (x, v))
  have heq : EqOn (fun u => Hg g u x v) (fun u => ws_Phi (G (u, (x, v)))) (Ioo a b) :=
    fun u hu => wh_Hg_eq hGid hsm hu x v
  exact wh_limR hab hc heq

/-- The limit from the left of the `H_g` at a fixed point, through a `C¹` extension. -/
theorem wj_Hg_limL {g : ℝ → Phase → ℝ} {c a : ℝ} {G : ℝ × Phase → Phase [×2]→L[ℝ] ℝ} (hca : c < a)
    (hG : ContDiffOn ℝ 1 G (Icc c a ×ˢ (univ : Set Phase)))
    (hGid : ∀ u ∈ Ioo c a, ∀ z, G (u, z) = iteratedFDeriv ℝ 2 (g u) z)
    (hsm : ∀ u, ContDiff ℝ (⊤ : ℕ∞) (g u)) (x v : Pos) :
    limUnder (𝓝[<] a) (fun u => Hg g u x v) = ws_Phi (G (a, (x, v))) := by
  have hc : ContinuousWithinAt (fun u => ws_Phi (G (u, (x, v)))) (Icc c a) a :=
    ws_Phi.continuous.continuousAt.comp_continuousWithinAt (wh_cont_slice hG.continuousOn ⟨hca.le, le_rfl⟩ (x, v))
  have heq : EqOn (fun u => Hg g u x v) (fun u => ws_Phi (G (u, (x, v)))) (Ioo c a) :=
    fun u hu => wh_Hg_eq hGid hsm hu x v
  exact wh_limL hca hc heq

/-- The derivative clause of `ws_PKer` at a point off the jumps, with the bound of `ws_Q`. -/
theorem ws_piece_deriv [ProfileFamily] (hζ : Cutoff ζ) (hgN : ProfileFamily.g N sigmaStar = cutG ζ sigmaStar)
    (hd : Work.Data ζ P Δ C₀ D A entry γ tf) (hd2 : 2 ≤ N) {g : ℝ → Phase → ℝ} {J : Finset ℝ} (hT : Test tf g J)
    {Cg : ℝ} (hCg : ∀ u ∈ Icc 0 tf, ∀ x v, Box N (2 * D) x v → ‖Hg g u x v‖ + P.U * ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ Cg)
    (j : Fin A.card) (τ : ℝ) (hτ : τ ∈ Ioo 0 (tf * (P.U / P.ε))) (hJ : τ ∉ ws_J P tf J) :
    HasDerivAt (ws_M P γ tf g (wk_emb A) j) (deriv (ws_M P γ tf g (wk_emb A) j) τ) τ ∧
      ‖deriv (ws_M P γ tf g (wk_emb A) j) τ‖ ≤
        ws_Q P γ tf g (wk_emb A) j τ + Cg * ‖dimAccel (wk_params N P tf D delta C₀) (wk_apaths ζ P A γ tf) τ j‖ := by
  have hU : 0 < P.U := hd.pos.1
  have hε : 0 < P.ε := hd.pos.2.1
  have hc : 0 < P.ε / P.U := div_pos hε hU
  obtain ⟨δ, hδ, hgap⟩ := wh_gap (ws_J P tf J) hJ
  obtain ⟨η, hη0, hη1, hη2, hη3⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ / 2 ∧ η ≤ τ ∧ η ≤ tf * (P.U / P.ε) - τ :=
    ⟨min (δ / 2) (min τ (tf * (P.U / P.ε) - τ)), lt_min (half_pos hδ) (lt_min hτ.1 (sub_pos.2 hτ.2)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hdis : Disjoint (Ioo (τ - η) (τ + η)) (ws_J P tf J : Set ℝ) :=
    Disjoint.mono_left (Ioo_subset_Ioo (by linarith) (by linarith)) hgap
  obtain ⟨G, hG, hGid, hK, -, hMeq⟩ :=
    wj_piece hζ hd hT (τ - η) (τ + η) (by linarith) (by linarith) (by linarith) hdis j
  have hτc : τ * (P.ε / P.U) ∈ Ioo ((τ - η) * (P.ε / P.U)) ((τ + η) * (P.ε / P.U)) :=
    ⟨mul_lt_mul_of_pos_right (by linarith) hc, mul_lt_mul_of_pos_right (by linarith) hc⟩
  have hD : HasDerivAt (fun σ : ℝ => ws_Psi (G (σ * (P.ε / P.U), γ (σ * (P.ε / P.U)) (wk_emb A j))))
      (ws_Psi (fderivWithin ℝ G (Icc ((τ - η) * (P.ε / P.U)) ((τ + η) * (P.ε / P.U)) ×ˢ (univ : Set Phase))
        (τ * (P.ε / P.U), γ (τ * (P.ε / P.U)) (wk_emb A j)) (P.ε / P.U, wj_Zd ζ P γ (wk_emb A j) τ))) τ :=
    (hK τ ⟨by linarith, by linarith⟩).hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))
  rw [wh_fdW_eq (G := G) (a := (τ - η) * (P.ε / P.U)) (b := (τ + η) * (P.ε / P.U))
    (p := (τ * (P.ε / P.U), γ (τ * (P.ε / P.U)) (wk_emb A j))) hτc] at hD
  have hMD : HasDerivAt (ws_M P γ tf g (wk_emb A) j)
      (ws_Psi (fderiv ℝ G (τ * (P.ε / P.U), γ (τ * (P.ε / P.U)) (wk_emb A j)) (P.ε / P.U, wj_Zd ζ P γ (wk_emb A j) τ))) τ :=
    hD.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) fun σ hσ => hMeq hσ)
  have hdv : deriv (ws_M P γ tf g (wk_emb A) j) τ =
      ws_Psi (fderiv ℝ G (τ * (P.ε / P.U), γ (τ * (P.ε / P.U)) (wk_emb A j)) (P.ε / P.U, wj_Zd ζ P γ (wk_emb A j) τ)) :=
    hMD.deriv
  rw [hdv]
  refine ⟨hMD, ?_⟩
  have hdec : (P.ε / P.U, wj_Zd ζ P γ (wk_emb A j) τ) =
      (P.ε / P.U) • ((1 : ℝ), ((γ (τ * (P.ε / P.U)) (wk_emb A j)).2, (0 : Pos))) +
        ((0 : ℝ), ((0 : Pos), (P.ε / P.U) • wk_total ζ P.ε (γ (τ * (P.ε / P.U))) (wk_emb A j))) := by
    simp [wj_Zd, Prod.smul_mk, Prod.mk_add_mk]
  have hlin : ws_Psi (fderiv ℝ G (τ * (P.ε / P.U), γ (τ * (P.ε / P.U)) (wk_emb A j))
        (P.ε / P.U, wj_Zd ζ P γ (wk_emb A j) τ)) =
      (P.ε / P.U) • ws_Psi (fderiv ℝ G (τ * (P.ε / P.U), γ (τ * (P.ε / P.U)) (wk_emb A j))
        ((1 : ℝ), ((γ (τ * (P.ε / P.U)) (wk_emb A j)).2, (0 : Pos)))) +
      ws_Psi (fderiv ℝ G (τ * (P.ε / P.U), γ (τ * (P.ε / P.U)) (wk_emb A j))
        ((0 : ℝ), ((0 : Pos), (P.ε / P.U) • wk_total ζ P.ε (γ (τ * (P.ε / P.U))) (wk_emb A j)))) := by
    rw [hdec]
    simp only [map_add, map_smul]
  have hQ : ws_Q P γ tf g (wk_emb A) j τ = (P.ε / P.U) * ‖ws_Phi (fderiv ℝ G
      (τ * (P.ε / P.U), γ (τ * (P.ε / P.U)) (wk_emb A j)) ((1 : ℝ), ((γ (τ * (P.ε / P.U)) (wk_emb A j)).2, (0 : Pos))))‖ := by
    unfold ws_Q
    rw [ws_cl_eq_of_mem hU hε hτ, ws_DHg_eq hT.smooth hτc hG hGid]
  have hτc' : τ * (P.ε / P.U) ∈ Icc 0 tf := wk_time_mem hU hε (Ioo_subset_Icc_self hτ)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hpow : ∀ x : Pos, ‖x‖ ≤ (N : ℝ) ^ (D : ℝ) → ‖x‖ ≤ (N : ℝ) ^ ((2 * D : ℕ) : ℝ) := fun x hx =>
    hx.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) D]))
  have hb := hd.box (wk_emb A j) _ hτc'
  have hbox : Box N (2 * D) (γ (τ * (P.ε / P.U)) (wk_emb A j)).1 (γ (τ * (P.ε / P.U)) (wk_emb A j)).2 :=
    ⟨hpow _ ((norm_fst_le _).trans hb), hpow _ ((norm_snd_le _).trans hb)⟩
  have h1 := hCg _ hτc' _ _ hbox
  have h3 : P.U * ‖iteratedFDeriv ℝ 3 (fun v => g (τ * (P.ε / P.U)) ((γ (τ * (P.ε / P.U)) (wk_emb A j)).1, v))
      ((γ (τ * (P.ε / P.U)) (wk_emb A j)).2)‖ ≤ Cg := by
    linarith [norm_nonneg (Hg g (τ * (P.ε / P.U)) (γ (τ * (P.ε / P.U)) (wk_emb A j)).1
      (γ (τ * (P.ε / P.U)) (wk_emb A j)).2)]
  have hb2 : ‖ws_Phi (fderiv ℝ G (τ * (P.ε / P.U), γ (τ * (P.ε / P.U)) (wk_emb A j))
      ((0 : ℝ), ((0 : Pos), (P.ε / P.U) • wk_total ζ P.ε (γ (τ * (P.ε / P.U))) (wk_emb A j))))‖ ≤
      ‖iteratedFDeriv ℝ 3 (fun v => g (τ * (P.ε / P.U)) ((γ (τ * (P.ε / P.U)) (wk_emb A j)).1, v))
        ((γ (τ * (P.ε / P.U)) (wk_emb A j)).2)‖ *
      ‖(P.ε / P.U) • wk_total ζ P.ε (γ (τ * (P.ε / P.U))) (wk_emb A j)‖ :=
    ws_Phi_vel hT.smooth hτc hG hGid _ _ _
  have hA := wk_A_accel (delta := delta) hgN hd τ ⟨hτ.1.le, hτ.2.le⟩ j
  have hUA : P.U * ‖dimAccel (wk_params N P tf D delta C₀) (wk_apaths ζ P A γ tf) τ j‖ =
      (P.ε / P.U) * ‖wk_total ζ P.ε (γ (τ * (P.ε / P.U))) (wk_emb A j)‖ := by
    rw [hA, norm_smul, Real.norm_of_nonneg (div_pos hε (pow_pos hU 2)).le]
    field_simp
  have hfin : ‖iteratedFDeriv ℝ 3 (fun v => g (τ * (P.ε / P.U)) ((γ (τ * (P.ε / P.U)) (wk_emb A j)).1, v))
      ((γ (τ * (P.ε / P.U)) (wk_emb A j)).2)‖ *
      ‖(P.ε / P.U) • wk_total ζ P.ε (γ (τ * (P.ε / P.U))) (wk_emb A j)‖ ≤
      Cg * ‖dimAccel (wk_params N P tf D delta C₀) (wk_apaths ζ P A γ tf) τ j‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, ← hUA]
    have h4 := mul_le_mul_of_nonneg_right h3
      (norm_nonneg (dimAccel (wk_params N P tf D delta C₀) (wk_apaths ζ P A γ tf) τ j))
    linarith [h4]
  rw [hlin]
  refine (wj_norm_split hc.le _ _).trans ?_
  rw [hQ]
  linarith [hb2, hfin]

/-- The one-sided limits of `ws_M` at a jump time are the `riesz` images of the one-sided limits of `H_g`. -/
theorem ws_jump_bound [ProfileFamily] (hζ : Cutoff ζ) (hd : Work.Data ζ P Δ C₀ D A entry γ tf) {g : ℝ → Phase → ℝ}
    {J : Finset ℝ} (hT : Test tf g J) (t : ℝ) (ht : t ∈ J) (htf : t ∈ Ioo 0 tf) (j : Fin A.card) :
    ws_jumpNorm (ws_M P γ tf g (wk_emb A)) j (t * (P.U / P.ε)) ≤
      ‖jump g t (γ t (wk_emb A j)).1 (γ t (wk_emb A j)).2‖ := by
  have hU : 0 < P.U := hd.pos.1
  have hε : 0 < P.ε := hd.pos.2.1
  have hc : 0 < P.ε / P.U := div_pos hε hU
  have hτ0c : t * (P.U / P.ε) * (P.ε / P.U) = t := wh_cc hU hε t
  have hτ0 : 0 < t * (P.U / P.ε) := mul_pos htf.1 (div_pos hU hε)
  have hτ0T : t * (P.U / P.ε) < tf * (P.U / P.ε) := mul_lt_mul_of_pos_right htf.2 (div_pos hU hε)
  have hmemS : t * (P.U / P.ε) ∈ ws_J P tf J := Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨ht, htf⟩, rfl⟩
  obtain ⟨δ, hδ, hgap⟩ := wh_gap ((ws_J P tf J).erase (t * (P.U / P.ε))) (Finset.notMem_erase _ _)
  obtain ⟨η, hη0, hη1, hη2, hη3⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ / 2 ∧ η ≤ t * (P.U / P.ε) ∧
      η ≤ tf * (P.U / P.ε) - t * (P.U / P.ε) :=
    ⟨min (δ / 2) (min (t * (P.U / P.ε)) (tf * (P.U / P.ε) - t * (P.U / P.ε))),
      lt_min (half_pos hδ) (lt_min hτ0 (sub_pos.2 hτ0T)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hdisR : Disjoint (Ioo (t * (P.U / P.ε)) (t * (P.U / P.ε) + η)) (ws_J P tf J : Set ℝ) := by
    rw [Set.disjoint_left]
    intro σ hσ hσS
    have hne : σ ∈ (ws_J P tf J).erase (t * (P.U / P.ε)) :=
      Finset.mem_erase.2 ⟨hσ.1.ne', Finset.mem_coe.1 hσS⟩
    exact Set.disjoint_left.1 hgap ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ (Finset.mem_coe.2 hne)
  have hdisL : Disjoint (Ioo (t * (P.U / P.ε) - η) (t * (P.U / P.ε))) (ws_J P tf J : Set ℝ) := by
    rw [Set.disjoint_left]
    intro σ hσ hσS
    have hne : σ ∈ (ws_J P tf J).erase (t * (P.U / P.ε)) :=
      Finset.mem_erase.2 ⟨hσ.2.ne, Finset.mem_coe.1 hσS⟩
    exact Set.disjoint_left.1 hgap ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ (Finset.mem_coe.2 hne)
  obtain ⟨GR, hGR, hGRid, hKR, -, hMR⟩ :=
    wj_piece hζ hd hT (t * (P.U / P.ε)) (t * (P.U / P.ε) + η) hτ0.le (by linarith) (by linarith) hdisR j
  obtain ⟨GLf, hGL, hGLid, hKL, -, hML⟩ :=
    wj_piece hζ hd hT (t * (P.U / P.ε) - η) (t * (P.U / P.ε)) (by linarith) (by linarith) (by linarith) hdisL j
  -- one-sided limits of `ws_M` in the units
  have hcR : ContinuousWithinAt
      (fun σ : ℝ => ws_Psi (GR (σ * (P.ε / P.U), γ (σ * (P.ε / P.U)) (wk_emb A j))))
      (Icc (t * (P.U / P.ε)) (t * (P.U / P.ε) + η)) (t * (P.U / P.ε)) :=
    (hKR (t * (P.U / P.ε)) ⟨le_rfl, by linarith⟩).continuousWithinAt
  have hRlim : limUnder (𝓝[>] (t * (P.U / P.ε))) (ws_M P γ tf g (wk_emb A) j) =
      ws_Psi (GR (t, γ t (wk_emb A j))) := by
    have h := wh_limR (by linarith : t * (P.U / P.ε) < t * (P.U / P.ε) + η) hcR hMR
    rw [h]
    show ws_Psi (GR (t * (P.U / P.ε) * (P.ε / P.U), γ (t * (P.U / P.ε) * (P.ε / P.U)) (wk_emb A j))) = _
    rw [hτ0c]
  have hcL : ContinuousWithinAt
      (fun σ : ℝ => ws_Psi (GLf (σ * (P.ε / P.U), γ (σ * (P.ε / P.U)) (wk_emb A j))))
      (Icc (t * (P.U / P.ε) - η) (t * (P.U / P.ε))) (t * (P.U / P.ε)) :=
    (hKL (t * (P.U / P.ε)) ⟨by linarith, le_rfl⟩).continuousWithinAt
  have hLlim : limUnder (𝓝[<] (t * (P.U / P.ε))) (ws_M P γ tf g (wk_emb A) j) =
      ws_Psi (GLf (t, γ t (wk_emb A j))) := by
    have h := wh_limL (by linarith : t * (P.U / P.ε) - η < t * (P.U / P.ε)) hcL hML
    rw [h]
    show ws_Psi (GLf (t * (P.U / P.ε) * (P.ε / P.U), γ (t * (P.U / P.ε) * (P.ε / P.U)) (wk_emb A j))) = _
    rw [hτ0c]
  -- the physical endpoints
  have htR : t < (t * (P.U / P.ε) + η) * (P.ε / P.U) := by
    have h := mul_lt_mul_of_pos_right (by linarith : t * (P.U / P.ε) < t * (P.U / P.ε) + η) hc
    rwa [hτ0c] at h
  have htL : (t * (P.U / P.ε) - η) * (P.ε / P.U) < t := by
    have h := mul_lt_mul_of_pos_right (by linarith : t * (P.U / P.ε) - η < t * (P.U / P.ε)) hc
    rwa [hτ0c] at h
  rw [hτ0c] at hGR hGRid hGL hGLid
  have hJR : limUnder (𝓝[>] t) (fun u => Hg g u (γ t (wk_emb A j)).1 (γ t (wk_emb A j)).2) =
      ws_Phi (GR (t, γ t (wk_emb A j))) :=
    wj_Hg_limR htR hGR hGRid (hT.smooth) (γ t (wk_emb A j)).1 (γ t (wk_emb A j)).2
  have hJL : limUnder (𝓝[<] t) (fun u => Hg g u (γ t (wk_emb A j)).1 (γ t (wk_emb A j)).2) =
      ws_Phi (GLf (t, γ t (wk_emb A j))) :=
    wj_Hg_limL htL hGL hGLid (hT.smooth) (γ t (wk_emb A j)).1 (γ t (wk_emb A j)).2
  have hjump : jump g t (γ t (wk_emb A j)).1 (γ t (wk_emb A j)).2 =
      ws_Phi (GR (t, γ t (wk_emb A j))) - ws_Phi (GLf (t, γ t (wk_emb A j))) := by
    unfold jump
    rw [hJR, hJL]
  have hsplit : ws_Psi (GR (t, γ t (wk_emb A j))) - ws_Psi (GLf (t, γ t (wk_emb A j))) =
      ws_riesz.comp (jump g t (γ t (wk_emb A j)).1 (γ t (wk_emb A j)).2) := by
    rw [hjump, ws_Psi_apply, ws_Psi_apply, ContinuousLinearMap.comp_sub]
  unfold ws_jumpNorm
  rw [hRlim, hLlim, hsplit]
  exact ws_riesz_comp_norm _

end Pieces

end ChaosF.Proofs
