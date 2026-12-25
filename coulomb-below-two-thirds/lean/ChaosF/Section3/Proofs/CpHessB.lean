module

public import ChaosF.Section3.Proofs.CpHessA
public import ChaosF.Section3.Proofs.CpComm
public import ChaosF.Section3.Proofs.CpTime

/-! # Part F, Section 3: the explicit velocity-derivative of one box term (FILE CpHessB, prefix `cp_`)

For one box `e` of one slab, `Φ((u, X, V), x), v)` is the term `cp_Term` of `cp_comm`. Its
parameter derivative in the direction `((1, Xd, Vd), v₀)` (the curve `h ↦ (u+h, X+h Xd, V+h Vd),
x + h v₀`) at velocity `v` is `P1 v + P2 v + P3 v` (`cp_b1`), where
`P1 = -(aw)⁻¹ ℓ(v) ⟪G, J(v-V)⟫` with `ℓ(v) = D mx_be(P v + c)[(v - v₀, 0)]`,
`P2 = be(v) ⟪DG(x-X)(v₀-Xd), J(v-V)⟫` and `P3 = -be(v) ⟪G, DJ(v-V) Vd⟫`. -/

@[expose] public section

namespace ChaosF.Proofs

open ContinuousLinearMap Filter Topology

/-- The one-box term as a function of the parameter `((u, X, V), x)` and the velocity `v`. -/
noncomputable def cp_Phi (ε U a w σ : ℝ) (e : cp_Lat) : ((ℝ × Pos × Pos) × Pos) × Pos → ℝ :=
  fun pz => cp_Term ε U a w σ e pz.1.1 (pz.1.2, pz.2)

/-- First piece `P1` of the parameter derivative of the velocity Hessian of one box term. -/
noncomputable def cp_P1 (ε U a w σ u : ℝ) (e : cp_Lat) (x X V v₀ v : Pos) : ℝ :=
  -((a * w)⁻¹) * fderiv ℝ mx_be (cp_P a w σ u v + cp_c a w e x) (v - v₀, (0 : Pos)) *
    inner ℝ (mx_G ε (x - X)) (mx_J U (v - V))

/-- Second piece `P2` (the position derivative of `G`, in direction `v₀ - Xd`). -/
noncomputable def cp_P2 (ε U a w σ u : ℝ) (e : cp_Lat) (x X V Xd v₀ v : Pos) : ℝ :=
  cp_be a w σ u e x v * inner ℝ (fderiv ℝ (mx_G ε) (x - X) (v₀ - Xd)) (mx_J U (v - V))

/-- Third piece `P3` (the source velocity `Vd`). -/
noncomputable def cp_P3 (ε U a w σ u : ℝ) (e : cp_Lat) (x X V Vd v : Pos) : ℝ :=
  -(cp_be a w σ u e x v * inner ℝ (mx_G ε (x - X)) (fderiv ℝ (mx_J U) (v - V) Vd))

/-- The parameter derivative of the velocity Hessian of one box term, explicitly (`P1+P2+P3`). -/
theorem cp_b1 {ε U a w σ u : ℝ} (hε : 0 < ε) (hU : U ≠ 0) (e : cp_Lat) (x X V Xd Vd v₀ v : Pos) :
    fderiv ℝ (cp_Phi ε U a w σ e) (((u, X, V), x), v) ((((1 : ℝ), Xd, Vd), v₀), (0 : Pos)) =
      cp_P1 ε U a w σ u e x X V v₀ v + cp_P2 ε U a w σ u e x X V Xd v₀ v +
        cp_P3 ε U a w σ u e x X V Vd v := by
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) (cp_Phi ε U a w σ e) := by
    have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun pz : ((ℝ × Pos × Pos) × Pos) × Pos =>
        ((pz.1.1, (pz.1.2, pz.2)) : (ℝ × Pos × Pos) × (Pos × Pos))) := by
      fun_prop
    have h := (cp_Term_smooth hε hU a w σ e).comp hmap
    exact h
  have hline : HasDerivAt (fun t : ℝ => (((u, X, V), x), v) +
      t • ((((1 : ℝ), Xd, Vd), v₀), (0 : Pos)))
      ((((1 : ℝ), Xd, Vd), v₀), (0 : Pos)) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const
      ((((1 : ℝ), Xd, Vd), v₀), (0 : Pos))).const_add (((u, X, V), x), v)
    simp only [id, one_smul] at h
    exact h
  have hdiff : HasFDerivAt (cp_Phi ε U a w σ e)
      (fderiv ℝ (cp_Phi ε U a w σ e) (((u, X, V), x), v)) (((u, X, V), x), v) :=
    ((hΦ.differentiable (by simp)) _).hasFDerivAt
  have hchain := hdiff.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hline (by simp)
  have hfun : (fun t : ℝ => cp_Phi ε U a w σ e ((((u, X, V), x), v) +
      t • ((((1 : ℝ), Xd, Vd), v₀), (0 : Pos)))) =
      fun t : ℝ => cp_be a w σ (u + t) e (x + t • v₀) v *
        inner ℝ (mx_G ε (x + t • v₀ - (X + t • Xd))) (mx_J U (v - (V + t • Vd))) := by
    funext t
    simp [cp_Phi, cp_Term]
  simp only [Function.comp_def] at hchain
  rw [hfun] at hchain
  have hA : ∀ t : ℝ, cp_P a w σ (u + t) v + cp_c a w e (x + t • v₀) =
      (cp_P a w σ u v + cp_c a w e x) + t • ((a * w)⁻¹ • (v₀ - v), (0 : Pos)) := by
    intro t
    rw [cp_P_apply, cp_P_apply]
    unfold cp_c
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub]
      module
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_zero, add_zero]
  have e2 : (fun t : ℝ => cp_be a w σ (u + t) e (x + t • v₀) v *
        inner ℝ (mx_G ε (x + t • v₀ - (X + t • Xd))) (mx_J U (v - (V + t • Vd)))) =
      fun t : ℝ => mx_be ((cp_P a w σ u v + cp_c a w e x) + t • ((a * w)⁻¹ • (v₀ - v), (0 : Pos))) *
        inner ℝ (mx_G ε (x + t • v₀ - (X + t • Xd))) (mx_J U (v - (V + t • Vd))) := by
    funext t
    rw [cp_be_eq, hA t]
  rw [e2] at hchain
  have hmx : HasDerivAt (fun t : ℝ => mx_be ((cp_P a w σ u v + cp_c a w e x) +
      t • ((a * w)⁻¹ • (v₀ - v), (0 : Pos))))
      (fderiv ℝ mx_be (cp_P a w σ u v + cp_c a w e x) ((a * w)⁻¹ • (v₀ - v), (0 : Pos))) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (cp_P a w σ u v + cp_c a w e x) +
        t • ((a * w)⁻¹ • (v₀ - v), (0 : Pos))) ((a * w)⁻¹ • (v₀ - v), (0 : Pos)) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const
        ((a * w)⁻¹ • (v₀ - v), (0 : Pos))).const_add (cp_P a w σ u v + cp_c a w e x)
      simp only [id, one_smul] at h
      exact h
    exact (mx_be_contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq
      (x := (0 : ℝ)) h1 (by simp)
  have hy : HasDerivAt (fun t : ℝ => x + t • v₀ - (X + t • Xd)) (v₀ - Xd) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add x).sub
      (((hasDerivAt_id (0 : ℝ)).smul_const Xd).const_add X)
    simp only [id, one_smul] at h
    exact h
  have hz : HasDerivAt (fun t : ℝ => v - (V + t • Vd)) (-Vd) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).smul_const Vd).const_add V).const_sub v)
    simpa using h
  have hG : HasDerivAt (fun t : ℝ => mx_G ε (x + t • v₀ - (X + t • Xd)))
      (fderiv ℝ (mx_G ε) (x - X) (v₀ - Xd)) 0 :=
    (mx_G_differentiableAt hε (x - X)).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hy
      (by simp)
  have hJ : HasDerivAt (fun t : ℝ => mx_J U (v - (V + t • Vd)))
      (fderiv ℝ (mx_J U) (v - V) (-Vd)) 0 :=
    ((mx_J_contDiff hU).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq
      (x := (0 : ℝ)) hz (by simp)
  have hI := HasDerivAt.inner ℝ hG hJ
  have hprod := hmx.mul hI
  have hD := hchain.unique hprod
  rw [hD]
  have hδ : ((a * w)⁻¹ • (v₀ - v), (0 : Pos)) = (-(a * w)⁻¹) • (v - v₀, (0 : Pos)) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, smul_eq_mul]
      module
    · simp
  simp only [cp_P1, cp_P2, cp_P3, cp_be_eq, hδ, map_smul, smul_eq_mul, zero_smul, add_zero,
    sub_zero, map_neg, inner_neg_right]
  ring_nf

end ChaosF.Proofs
