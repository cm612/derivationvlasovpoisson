module

public import ChaosF.Section3.Proofs.WsHess

/-! # Part F, `sel:signed`: derivatives through `ws_Phi` (FILE WsPhiD, prefix `ws_`)

The map `ws_Phi` is differentiated through `ws_Psi` and the inverse Riesz map, with explicit types. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work Set Filter Topology

theorem ws_clm_line {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {f : ℝ → F}
    {f' : F} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun z => L (f z)) (L f') x := L.hasFDerivAt.comp_hasDerivAt x h

theorem ws_fd_line {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : F → G} {φ' : F →L[ℝ] G} {v : F}
    (h : HasFDerivAt φ φ' v) (w : F) : HasDerivAt (fun t : ℝ => φ (v + t • w)) (φ' w) 0 := by
  have h2 : HasDerivAt (fun h : ℝ => v + h • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v
  have h' : HasFDerivAt φ φ' ((fun h : ℝ => v + h • w) 0) := by simpa using h
  exact h'.comp_hasDerivAt (0:ℝ) h2

/-- The inverse of the Riesz map on the values. -/
noncomputable def ws_unR : ws_Op →L[ℝ] (Pos →L[ℝ] Pos →L[ℝ] ℝ) :=
  ContinuousLinearMap.compL ℝ Pos Pos (Pos →L[ℝ] ℝ) (innerSL ℝ)

theorem ws_unR_Psi (L : Phase [×2]→L[ℝ] ℝ) : ws_unR (ws_Psi L) = ws_Phi L := by
  ext y z
  change inner ℝ (ws_riesz (ws_Phi L y)) z = _
  exact ws_riesz_apply _ _

theorem ws_Psi_line {f : ℝ → Phase [×2]→L[ℝ] ℝ} {f' : Phase [×2]→L[ℝ] ℝ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun z => ws_Psi (f z)) (ws_Psi f') x :=
  (ws_Psi.hasFDerivAt (x := f x)).comp_hasDerivAt x h

theorem ws_Phi_line {f : ℝ → Phase [×2]→L[ℝ] ℝ} {f' : Phase [×2]→L[ℝ] ℝ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun z => ws_Phi (f z)) (ws_Phi f') x := by
  have h1 := ws_clm_line (F := ws_Op) (G := Pos →L[ℝ] Pos →L[ℝ] ℝ) ws_unR (ws_Psi_line h)
  simpa only [ws_unR_Psi] using h1

/-- `D H_g` on an open piece. -/
theorem ws_DHg_eq {g : ℝ → Phase → ℝ} (hg : ∀ u, ContDiff ℝ (⊤ : ℕ∞) (g u)) {a b u : ℝ} (hu : u ∈ Ioo a b)
    {G : ℝ × Phase → Phase [×2]→L[ℝ] ℝ} (hG : ContDiffOn ℝ 1 G (Icc a b ×ˢ Set.univ))
    (hGg : ∀ u ∈ Ioo a b, ∀ z, G (u, z) = iteratedFDeriv ℝ 2 (g u) z) (x v : Pos) :
    DHg g u x v = ws_Phi (fderiv ℝ G (u, (x, v)) (1, (v, 0))) := by
  have hn : Icc a b ×ˢ (Set.univ : Set Phase) ∈ 𝓝 (u, (x, v)) :=
    prod_mem_nhds (Icc_mem_nhds hu.1 hu.2) univ_mem
  have hd : HasFDerivAt G (fderiv ℝ G (u, (x, v))) (u, (x, v)) :=
    ((hG.contDiffAt hn).differentiableAt (by norm_num)).hasFDerivAt
  have hl : HasDerivAt (fun h : ℝ => ((u + h, (x + h • v, v)) : ℝ × Phase)) (1, (v, 0)) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => u + h) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add u
    have h2 : HasDerivAt (fun h : ℝ => x + h • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
    exact h1.prodMk (h2.prodMk (hasDerivAt_const (0:ℝ) v))
  have hd' : HasFDerivAt G (fderiv ℝ G (u, (x, v))) ((fun h : ℝ => ((u + h, (x + h • v, v)) : ℝ × Phase)) 0) := by
    simpa using hd
  have hc := ws_Phi_line (hd'.comp_hasDerivAt (0:ℝ) hl)
  have he : (fun h : ℝ => Hg g (u + h) (x + h • v) v) =ᶠ[𝓝 0]
      fun h => ws_Phi ((G ∘ fun h : ℝ => ((u + h, (x + h • v, v)) : ℝ × Phase)) h) := by
    have hev : ∀ᶠ h : ℝ in 𝓝 0, u + h ∈ Ioo a b := by
      have : Tendsto (fun h : ℝ => u + h) (𝓝 0) (𝓝 (u + 0)) := (continuous_const.add continuous_id).tendsto 0
      rw [add_zero] at this
      exact this (Ioo_mem_nhds hu.1 hu.2)
    filter_upwards [hev] with h hh
    rw [Function.comp_apply, hGg _ hh, ws_Hg_Phi (hg _)]
  exact (hc.congr_of_eventuallyEq he).deriv

/-- The velocity part of the derivative of `H_g` on an open piece. -/
theorem ws_Phi_vel {g : ℝ → Phase → ℝ} (hg : ∀ u, ContDiff ℝ (⊤ : ℕ∞) (g u)) {a b u : ℝ} (hu : u ∈ Ioo a b)
    {G : ℝ × Phase → Phase [×2]→L[ℝ] ℝ} (hG : ContDiffOn ℝ 1 G (Icc a b ×ˢ Set.univ))
    (hGg : ∀ u ∈ Ioo a b, ∀ z, G (u, z) = iteratedFDeriv ℝ 2 (g u) z) (x v w : Pos) :
    ‖ws_Phi (fderiv ℝ G (u, (x, v)) (0, (0, w)))‖ ≤ ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ * ‖w‖ := by
  have hn : Icc a b ×ˢ (Set.univ : Set Phase) ∈ 𝓝 (u, (x, v)) :=
    prod_mem_nhds (Icc_mem_nhds hu.1 hu.2) univ_mem
  have hd : HasFDerivAt G (fderiv ℝ G (u, (x, v))) (u, (x, v)) :=
    ((hG.contDiffAt hn).differentiableAt (by norm_num)).hasFDerivAt
  have hl : HasDerivAt (fun h : ℝ => ((u, (x, v + h • w)) : ℝ × Phase)) (0, (0, w)) 0 := by
    have h2 : HasDerivAt (fun h : ℝ => v + h • w) w 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v
    exact (hasDerivAt_const (0:ℝ) u).prodMk ((hasDerivAt_const (0:ℝ) x).prodMk h2)
  have hd' : HasFDerivAt G (fderiv ℝ G (u, (x, v))) ((fun h : ℝ => ((u, (x, v + h • w)) : ℝ × Phase)) 0) := by
    simpa using hd
  have hc := ws_Phi_line (hd'.comp_hasDerivAt (0:ℝ) hl)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun y => g u (x, y)) := (hg u).comp (contDiff_const.prodMk contDiff_id)
  have hsl : ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ (fun y => fderiv ℝ (fun y => g u (x, y)) y) y) :=
    (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hc2 := ws_fd_line (F := Pos) (G := Pos →L[ℝ] Pos →L[ℝ] ℝ) (φ := fun y => Hg g u x y)
    (hsl.differentiable (by simp) v).hasFDerivAt w
  have he : (fun h : ℝ => Hg g u x (v + h • w)) =
      fun h => ws_Phi ((G ∘ fun h : ℝ => ((u, (x, v + h • w)) : ℝ × Phase)) h) := by
    funext h
    simp only [Function.comp_apply]
    rw [hGg _ hu, ws_Hg_Phi (hg _)]
  rw [he] at hc2
  rw [hc.unique hc2]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (le_of_eq ?_)
  congr 1
  have h1 : iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v = iteratedFDeriv ℝ (2 + 1) (fun v => g u (x, v)) v := rfl
  rw [h1, ← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]

end ChaosF.Proofs
