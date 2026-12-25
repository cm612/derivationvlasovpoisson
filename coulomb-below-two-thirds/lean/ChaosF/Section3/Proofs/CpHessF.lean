module

public import ChaosF.Section3.Proofs.CpHessB
public import ChaosF.Section3.Proofs.CpTransB

/-! # Part F, Section 3: the time derivative of the velocity Hessian (FILE CpHessF, prefix `cp_`)

For `u` not a jump time, `D_v² g` along the characteristic `(u + h, x + h v)` with velocity `v`
has derivative `s² Σ_m Σ_e Σ (P1 + P2 + P3)`-Hessians over the active slabs (`cp_d0`). Each box
is handled by `cp_comm` and `cp_b1`; the active set is locally constant (`cp_active_ev`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- Hessian (velocity) of a finite sum of smooth functions, in the form of `fderiv`. -/
lemma cp_hf_sum {ι : Type*} (S : Finset ι) (g : ι → Pos → ℝ)
    (hg : ∀ j ∈ S, ContDiff ℝ (⊤ : ℕ∞) (g j)) (z : Pos) :
    fderiv ℝ (fun y => fderiv ℝ (fun y' => ∑ j ∈ S, g j y') y) z
      = ∑ j ∈ S, fderiv ℝ (fun y => fderiv ℝ (g j) y) z := by
  have hdiff : ∀ j ∈ S, ∀ y : Pos, DifferentiableAt ℝ (g j) y := fun j hj y =>
    ((hg j hj).differentiable (by simp)) y
  have h1 : (fun y => fderiv ℝ (fun y' => ∑ j ∈ S, g j y') y)
      = fun y => ∑ j ∈ S, fderiv ℝ (g j) y := by
    funext y
    exact (HasFDerivAt.fun_sum (fun j hj => (hdiff j hj y).hasFDerivAt)).fderiv
  have hd : ∀ j ∈ S, DifferentiableAt ℝ (fun y => fderiv ℝ (g j) y) z := fun j hj =>
    (((hg j hj).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)) z
  rw [h1]
  exact (HasFDerivAt.fun_sum (fun j hj => (hd j hj).hasFDerivAt)).fderiv

/-- Hessian of a scalar multiple. -/
lemma cp_hf_smul (c : ℝ) (g : Pos → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : Pos) :
    fderiv ℝ (fun y => fderiv ℝ (fun y' => c * g y') y) z
      = c • fderiv ℝ (fun y => fderiv ℝ g y) z := by
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ g y) z :=
    ((hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)) z
  have h1 : (fun y => fderiv ℝ (fun y' => c * g y') y) = fun y => c • fderiv ℝ g y := by
    funext y
    have hc : (fun y' => c * g y') = c • g := by
      funext y'
      simp [smul_eq_mul]
    rw [hc, fderiv_const_smul ((hg.differentiable (by simp)) y) c]
  rw [h1]
  exact (hd.hasFDerivAt.const_smul c).fderiv

/-- Hessian of a double finite sum, scaled by `c`. -/
lemma cp_hf_sumsum (c : ℝ) (F : Finset ℕ) (𝒞 : ℕ → Finset cp_Lat) (f : ℕ → cp_Lat → Pos → ℝ)
    (hf : ∀ m ∈ F, ∀ e ∈ 𝒞 m, ContDiff ℝ (⊤ : ℕ∞) (f m e)) (z : Pos) :
    fderiv ℝ (fun y => fderiv ℝ (fun y' => c * ∑ m ∈ F, ∑ e ∈ 𝒞 m, f m e y') y) z
      = c • ∑ m ∈ F, ∑ e ∈ 𝒞 m, fderiv ℝ (fun y => fderiv ℝ (f m e) y) z := by
  have h0 : (fun y' => c * ∑ m ∈ F, ∑ e ∈ 𝒞 m, f m e y')
      = fun y' => ∑ m ∈ F, ∑ e ∈ 𝒞 m, c * f m e y' := by
    funext y'
    simp only [Finset.mul_sum]
  rw [h0, cp_hf_sum F (fun m y => ∑ e ∈ 𝒞 m, c * f m e y)
    (fun m hm => ContDiff.sum fun e he => contDiff_const.mul (hf m hm e he)) z, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [cp_hf_sum (𝒞 m) (fun e y => c * f m e y)
    (fun e he => contDiff_const.mul (hf m hm e he)) z, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  exact cp_hf_smul c (f m e) (hf m hm e he) z

/-- The norm of the velocity Hessian is the second iterated derivative. -/
lemma cp_hess_norm (g : Pos → ℝ) (z : Pos) :
    ‖fderiv ℝ (fun v₁ => fderiv ℝ g v₁) z‖ = ‖iteratedFDeriv ℝ 2 g z‖ := by
  calc ‖fderiv ℝ (fun v₁ => fderiv ℝ g v₁) z‖ = ‖iteratedFDeriv ℝ 1 (fderiv ℝ g) z‖ :=
        (norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ g) (x := z)).symm
    _ = ‖iteratedFDeriv ℝ (1 + 1) g z‖ := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1)
    _ = ‖iteratedFDeriv ℝ 2 g z‖ := rfl

/-- One box: the velocity Hessian of the box term has derivative `P1 + P2 + P3` (Hessian). -/
lemma cp_box_hess {ε U a w σ u : ℝ} (hε : 0 < ε) (hU : U ≠ 0) (e : cp_Lat) (x v Xd Vd : Pos)
    (Xf Vf : ℝ → Pos) (hX : HasDerivAt Xf Xd u) (hV : HasDerivAt Vf Vd u) :
    HasDerivAt (fun h : ℝ => fderiv ℝ (fun y => fderiv ℝ
        (fun v' => cp_Term ε U a w σ e (u + h, Xf (u + h), Vf (u + h)) (x + h • v, v')) y) v)
      (fderiv ℝ (fun y => fderiv ℝ (fun v₂ =>
        cp_P1 ε U a w σ u e x (Xf u) (Vf u) v v₂ + cp_P2 ε U a w σ u e x (Xf u) (Vf u) Xd v v₂
          + cp_P3 ε U a w σ u e x (Xf u) (Vf u) Vd v₂) y) v) 0 := by
  classical
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) (cp_Phi ε U a w σ e) := by
    have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun pz : ((ℝ × Pos × Pos) × Pos) × Pos =>
        ((pz.1.1, (pz.1.2, pz.2)) : (ℝ × Pos × Pos) × (Pos × Pos))) := by
      fun_prop
    have h := (cp_Term_smooth hε hU a w σ e).comp hmap
    exact h
  set q : ℝ → (ℝ × Pos × Pos) × Pos := fun h => ((u + h, Xf (u + h), Vf (u + h)), x + h • v)
    with hqdef
  have hq : HasDerivAt q (((1 : ℝ), Xd, Vd), v) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => u + h) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add u
    have h2 : HasDerivAt (fun h : ℝ => Xf (u + h)) Xd 0 := by
      have h' : HasDerivAt Xf Xd (0 + u) := by rw [zero_add]; exact hX
      simpa [add_comm] using h'.comp_add_const 0 u
    have h2' : HasDerivAt (fun h : ℝ => Vf (u + h)) Vd 0 := by
      have h' : HasDerivAt Vf Vd (0 + u) := by rw [zero_add]; exact hV
      simpa [add_comm] using h'.comp_add_const 0 u
    have h3 : HasDerivAt (fun h : ℝ => x + h • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    exact (h1.prodMk (h2.prodMk h2')).prodMk h3
  have hc := cp_comm (E := (ℝ × Pos × Pos) × Pos) (P := Pos) hΦ hq v
  have hfun : (fun v' => fderiv ℝ (cp_Phi ε U a w σ e) (q 0, v')
      ((((1 : ℝ), Xd, Vd), v), (0 : Pos)))
      = fun v' => cp_P1 ε U a w σ u e x (Xf u) (Vf u) v v'
          + cp_P2 ε U a w σ u e x (Xf u) (Vf u) Xd v v'
          + cp_P3 ε U a w σ u e x (Xf u) (Vf u) Vd v' := by
    funext v'
    have hq0 : q 0 = ((u, Xf u, Vf u), x) := by simp [hqdef]
    rw [hq0]
    exact cp_b1 hε hU e x (Xf u) (Vf u) Xd Vd v v'
  rw [hfun] at hc
  exact hc

/-- Derivative of a double finite sum, for an abstract normed codomain. -/
lemma cp_hasDerivAt_sumsum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι κ : Type*}
    (S : Finset ι) (T : ι → Finset κ) (A : ι → κ → ℝ → F) (A' : ι → κ → F) (x : ℝ)
    (h : ∀ i ∈ S, ∀ k ∈ T i, HasDerivAt (A i k) (A' i k) x) :
    HasDerivAt (fun y => ∑ i ∈ S, ∑ k ∈ T i, A i k y) (∑ i ∈ S, ∑ k ∈ T i, A' i k) x :=
  HasDerivAt.fun_sum fun i hi => HasDerivAt.fun_sum fun k hk => h i hi k hk

/-- Derivative of the velocity Hessian of the double sum (the statement `cp_d0`). -/
theorem cp_d0 {ε U s w : ℝ} (hε : 0 < ε) (hU : U ≠ 0) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos) (Xd Vd : ℕ → cp_Lat → Pos)
    (u : ℝ) (x v : Pos) (hu : ∀ m ∈ M, u ≠ σ m ∧ u ≠ σ' m)
    (hX : ∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (X m e) (Xd m e) u)
    (hV : ∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (V m e) (Vd m e) u) :
    Work.DHg (fun u z => cp_g ε U s w M σ σ' a 𝒞 X V u z.1 z.2) u x v
      = s ^ 2 • ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m,
          fderiv ℝ (fun v₁ => fderiv ℝ (fun v₂ =>
            cp_P1 ε U (a m) w (σ m) u e x (X m e u) (V m e u) v v₂
              + cp_P2 ε U (a m) w (σ m) u e x (X m e u) (V m e u) (Xd m e) v v₂
              + cp_P3 ε U (a m) w (σ m) u e x (X m e u) (V m e u) (Vd m e) v₂) v₁) v := by
  classical
  have hDef : Work.DHg (fun u z => cp_g ε U s w M σ σ' a 𝒞 X V u z.1 z.2) u x v
      = deriv (fun h : ℝ => fderiv ℝ (fun y => fderiv ℝ
          (fun v' => cp_g ε U s w M σ σ' a 𝒞 X V (u + h) (x + h • v) v') y) v) 0 := rfl
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ), M.filter (fun m => u + h ∈ Ico (σ m) (σ' m))
      = M.filter (fun m => u ∈ Ico (σ m) (σ' m)) := by
    have hall : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ m ∈ M,
        (u + h ∈ Ico (σ m) (σ' m) ↔ u ∈ Ico (σ m) (σ' m)) :=
      (Filter.eventually_all_finset M).2 fun m hm => cp_active_ev (hu m hm).1 (hu m hm).2
    filter_upwards [hall] with h hh
    exact Finset.filter_congr fun m hm => hh m hm
  have hTS : (fun h : ℝ => fderiv ℝ (fun y => fderiv ℝ
        (fun v' => cp_g ε U s w M σ σ' a 𝒞 X V (u + h) (x + h • v) v') y) v)
      =ᶠ[𝓝 0] (fun h : ℝ => s ^ 2 • ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)),
          ∑ e ∈ 𝒞 m, fderiv ℝ (fun y => fderiv ℝ (fun v' =>
            cp_Term ε U (a m) w (σ m) e (u + h, X m e (u + h), V m e (u + h)) (x + h • v, v')) y) v) := by
    filter_upwards [hev] with h hh
    have hg : ∀ (t : ℝ) (y v' : Pos), cp_g ε U s w M σ σ' a 𝒞 X V t y v'
        = s ^ 2 * ∑ m ∈ M.filter (fun m => t ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m,
            cp_Term ε U (a m) w (σ m) e (t, X m e t, V m e t) (y, v') :=
      fun t y v' => cp_g_eq_sum ε U s w M σ σ' a 𝒞 X V t (y, v')
    simp only [hg, hh]
    refine cp_hf_sumsum (s ^ 2) (M.filter (fun m => u ∈ Ico (σ m) (σ' m))) 𝒞
      (fun m e y' => cp_Term ε U (a m) w (σ m) e (u + h, X m e (u + h), V m e (u + h))
        (x + h • v, y')) (fun m _ e _ => ?_) v
    exact (cp_Term_slice hε hU (a m) w (σ m) e _).comp (contDiff_const.prodMk contDiff_id)
  have hbox : ∀ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∀ e ∈ 𝒞 m,
      HasDerivAt (fun h : ℝ => fderiv ℝ (fun y => fderiv ℝ (fun v' =>
          cp_Term ε U (a m) w (σ m) e (u + h, X m e (u + h), V m e (u + h)) (x + h • v, v')) y) v)
        (fderiv ℝ (fun y => fderiv ℝ (fun v₂ =>
          cp_P1 ε U (a m) w (σ m) u e x (X m e u) (V m e u) v v₂
            + cp_P2 ε U (a m) w (σ m) u e x (X m e u) (V m e u) (Xd m e) v v₂
            + cp_P3 ε U (a m) w (σ m) u e x (X m e u) (V m e u) (Vd m e) v₂) y) v) 0 := by
    intro m hm e he
    exact cp_box_hess (a := a m) (σ := σ m) (w := w) hε hU e x v (Xd m e) (Vd m e)
      (X m e) (V m e) (hX m (Finset.mem_filter.1 hm).1 e he) (hV m (Finset.mem_filter.1 hm).1 e he)
  have hD : HasDerivAt (fun h : ℝ => s ^ 2 • ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)),
          ∑ e ∈ 𝒞 m, fderiv ℝ (fun y => fderiv ℝ (fun v' =>
            cp_Term ε U (a m) w (σ m) e (u + h, X m e (u + h), V m e (u + h)) (x + h • v, v')) y) v)
      (s ^ 2 • ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m,
          fderiv ℝ (fun v₁ => fderiv ℝ (fun v₂ =>
            cp_P1 ε U (a m) w (σ m) u e x (X m e u) (V m e u) v v₂
              + cp_P2 ε U (a m) w (σ m) u e x (X m e u) (V m e u) (Xd m e) v v₂
              + cp_P3 ε U (a m) w (σ m) u e x (X m e u) (V m e u) (Vd m e) v₂) v₁) v) 0 :=
    by
      have hsum := cp_hasDerivAt_sumsum (M.filter (fun m => u ∈ Ico (σ m) (σ' m))) 𝒞
        (fun m e h => fderiv ℝ (fun y => fderiv ℝ (fun v' =>
            cp_Term ε U (a m) w (σ m) e (u + h, X m e (u + h), V m e (u + h)) (x + h • v, v')) y) v)
        (fun m e => fderiv ℝ (fun v₁ => fderiv ℝ (fun v₂ =>
            cp_P1 ε U (a m) w (σ m) u e x (X m e u) (V m e u) v v₂
              + cp_P2 ε U (a m) w (σ m) u e x (X m e u) (V m e u) (Xd m e) v v₂
              + cp_P3 ε U (a m) w (σ m) u e x (X m e u) (V m e u) (Vd m e) v₂) v₁) v) 0
        (fun m hm e he => hbox m hm e he)
      exact hsum.const_smul (s ^ 2)
  rw [hDef, hTS.deriv_eq, hD.deriv]

end ChaosF.Proofs
