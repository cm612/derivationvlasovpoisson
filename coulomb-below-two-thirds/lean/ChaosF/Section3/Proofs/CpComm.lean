module

public import ChaosF.MathlibImports

/-! # Part F, Section 3: commuting a parameter derivative with the velocity Hessian
(FILE CpComm, prefix `cp_`, abstract, no physics)

For a smooth `Φ : E × P → ℝ` (`p ∈ E` a parameter, `v ∈ P` the velocity) and a curve `q` with
`HasDerivAt q q' 0`, the derivative at `h = 0` of the velocity Hessian `D_v² Φ(q h, v₀)` equals
the velocity Hessian at `v₀` of the scalar function `v ↦ D_pΦ(q 0, v)[q']` (`cp_comm`). The proof
is the chain rule for the restriction `cp_Theta` of a bilinear form on `E × P` to `P`, together
with the symmetry of third derivatives (`cp_D3_s12`, `cp_D3_s23`). -/

@[expose] public section

namespace ChaosF.Proofs

open ContinuousLinearMap Filter Topology

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The restriction of a bilinear form `T` on `E × P` to `P`: `η ζ ↦ T (ι η) (ι ζ)` with
`ι = inr`, as a continuous linear map of `T`. -/
noncomputable def cp_Theta (ι : P →L[ℝ] (E × P)) :
    ((E × P) →L[ℝ] ((E × P) →L[ℝ] ℝ)) →L[ℝ] (P →L[ℝ] (P →L[ℝ] ℝ)) :=
  (compL ℝ P ((E × P) →L[ℝ] ℝ) (P →L[ℝ] ℝ) (ContinuousLinearMap.precomp ℝ ι)).comp
    (ContinuousLinearMap.precomp ((E × P) →L[ℝ] ℝ) ι)

lemma cp_Theta_apply (ι : P →L[ℝ] (E × P)) (T : (E × P) →L[ℝ] ((E × P) →L[ℝ] ℝ))
    (η ζ : P) : cp_Theta ι T η ζ = T (ι η) (ι ζ) := by
  simp [cp_Theta]

/-- Partial derivative in the velocity variable as a restriction of the full derivative. -/
lemma cp_slice {Φ : E × P → ℝ} (hΦ : Differentiable ℝ Φ) (p : E) (v : P) :
    fderiv ℝ (fun v' => Φ (p, v')) v = (fderiv ℝ Φ (p, v)).comp (inr ℝ E P) := by
  have h1 : HasFDerivAt (fun v' : P => (p, v')) (inr ℝ E P) v := hasFDerivAt_prodMk_right p v
  exact ((hΦ (p, v)).hasFDerivAt.comp v h1).fderiv

/-- The velocity Hessian of a smooth `Φ(p, ·)` at `v₀` is the restriction of `D²Φ(p, v₀)`. -/
lemma cp_hg_identity {Φ : E × P → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (p : E) (v₀ : P) :
    fderiv ℝ (fun v => fderiv ℝ (fun v' => Φ (p, v')) v) v₀ =
      cp_Theta (inr ℝ E P) (fderiv ℝ (fderiv ℝ Φ) (p, v₀)) := by
  set ι := inr ℝ E P with hι
  set Ξ : ((E × P) →L[ℝ] ℝ) →L[ℝ] (P →L[ℝ] ℝ) := ContinuousLinearMap.precomp ℝ ι with hΞ
  have hΞapp : ∀ S : (E × P) →L[ℝ] ℝ, Ξ S = S.comp ι := fun S => by
    rw [hΞ]; rfl
  have hDF : Differentiable ℝ (fderiv ℝ Φ) :=
    (hΦ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  have hfun : (fun v => fderiv ℝ (fun v' => Φ (p, v')) v) = fun v => Ξ (fderiv ℝ Φ (p, v)) := by
    funext v
    rw [cp_slice (hΦ.differentiable (by simp)) p v, hΞapp]
  have hDiff : HasFDerivAt (fun v : P => fderiv ℝ Φ (p, v))
      ((fderiv ℝ (fderiv ℝ Φ) (p, v₀)).comp ι) v₀ := by
    have h1 : HasFDerivAt (fun v : P => (p, v)) ι v₀ := hasFDerivAt_prodMk_right p v₀
    exact (hDF (p, v₀)).hasFDerivAt.comp v₀ h1
  have hcomp : HasFDerivAt (fun v => Ξ (fderiv ℝ Φ (p, v)))
      (Ξ.comp ((fderiv ℝ (fderiv ℝ Φ) (p, v₀)).comp ι)) v₀ :=
    Ξ.hasFDerivAt.comp v₀ hDiff
  rw [hfun, hcomp.fderiv]
  ext η ζ
  simp [cp_Theta_apply, hΞapp]

/-- Third-derivative symmetry in the first two slots, from the symmetry of `D²(DΦ)`. -/
lemma cp_D3_s12 {Φ : E × P → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (z : E × P)
    (a b c : E × P) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) z a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) z b a c := by
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ Φ) := hΦ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hsym := (hF.contDiffAt (x := z)).isSymmSndFDerivAt
    (by simp [minSmoothness_of_isRCLikeNormedField])
  have := congrArg (fun M => M c) (hsym a b)
  simpa using this

/-- Third-derivative symmetry in the last two slots, from the symmetry of `D²Φ`. -/
lemma cp_D3_s23 {Φ : E × P → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (z : E × P)
    (a b c : E × P) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) z a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) z a c b := by
  set R := fderiv ℝ (fderiv ℝ Φ) with hR
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ Φ) := hΦ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hRd : Differentiable ℝ R := (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable
    (by simp)
  -- the function `z' ↦ R z' b c` is `L ∘ R` for a fixed continuous linear `L`
  have hev : ∀ (b c : E × P), fderiv ℝ (fun z' => R z' b c) z a = fderiv ℝ R z a b c := by
    intro b c
    have hL : (fun z' => R z' b c) = ((apply ℝ ℝ c).comp (apply ℝ ((E × P) →L[ℝ] ℝ) b)) ∘ R := by
      funext z'
      rfl
    rw [hL, ((((apply ℝ ℝ c).comp (apply ℝ ((E × P) →L[ℝ] ℝ) b)).hasFDerivAt.comp z
      (hRd z).hasFDerivAt).fderiv)]
    rfl
  have hfun : (fun z' => R z' b c) = fun z' => R z' c b := by
    funext z'
    exact ((hΦ.contDiffAt (x := z')).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField])) b c
  have := congrArg (fun g => fderiv ℝ g z a) hfun
  rw [hev, hev] at this
  exact this

/-- Full symmetry used in `cp_comm`: `D³Φ[c][a][b] = D³Φ[a][b][c]`. -/
lemma cp_D3_perm {Φ : E × P → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (z : E × P) (a b c : E × P) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) z c a b = fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) z a b c := by
  rw [cp_D3_s12 hΦ z c a b, cp_D3_s23 hΦ z a c b]

/-- The second velocity derivative of `z ↦ D_zΦ(z) c` at `z`, applied to `a` and `b`. -/
lemma cp_fderiv_fc {Φ : E × P → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (c : E × P) (z a b : E × P) :
    fderiv ℝ (fderiv ℝ (fun z' => fderiv ℝ Φ z' c)) z a b =
      fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) z a b c := by
  set R := fderiv ℝ (fderiv ℝ Φ) with hR
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ Φ) := hΦ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hDF : Differentiable ℝ (fderiv ℝ Φ) := hF.differentiable (by simp)
  have hRd : Differentiable ℝ R := (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable
    (by simp)
  set ev : ((E × P) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ c with hev
  set Λ : ((E × P) →L[ℝ] ((E × P) →L[ℝ] ℝ)) →L[ℝ] ((E × P) →L[ℝ] ℝ) :=
    compL ℝ (E × P) ((E × P) →L[ℝ] ℝ) ℝ ev with hΛ
  have hG1 : fderiv ℝ (fun z' => fderiv ℝ Φ z' c) = fun z' => Λ (R z') := by
    funext z'
    have h := (ev.hasFDerivAt.comp z' (hDF z').hasFDerivAt).fderiv
    have h' : fderiv ℝ (fun z'' => fderiv ℝ Φ z'' c) z' = ev.comp (R z') := h
    rw [h']
    rfl
  have hΛR : HasFDerivAt (⇑Λ ∘ R) (Λ.comp (fderiv ℝ R z)) z :=
    Λ.hasFDerivAt.comp z (hRd z).hasFDerivAt
  rw [hG1]
  change fderiv ℝ (⇑Λ ∘ R) z a b = _
  rw [hΛR.fderiv]
  rfl

/-- Chain rule for a differentiable map along a curve through `(q h, v₀)`. -/
lemma cp_hasDerivAt_curve {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {R : E × P → G} (hRd : Differentiable ℝ R) {c : ℝ → E × P} {c' : E × P}
    (hc : HasDerivAt c c' 0) :
    HasDerivAt (fun h => R (c h)) (fderiv ℝ R (c 0) c') 0 :=
  (hRd (c 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc

/-- A continuous linear map applied to a curve. -/
lemma cp_hasDerivAt_clm {M N : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] (L : M →L[ℝ] N) {f : ℝ → M} {f' : M}
    (hf : HasDerivAt f f' 0) : HasDerivAt (fun h => L (f h)) (L f') 0 :=
  L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf

/-- Commuting the parameter derivative with the velocity Hessian of a smooth `Φ`. -/
theorem cp_comm {Φ : E × P → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) {q : ℝ → E} {q' : E}
    (hq : HasDerivAt q q' 0) (v₀ : P) :
    HasDerivAt (fun h : ℝ => fderiv ℝ (fun v => fderiv ℝ (fun v' => Φ (q h, v')) v) v₀)
      (fderiv ℝ (fun v => fderiv ℝ (fun v' => fderiv ℝ Φ (q 0, v') (q', 0)) v) v₀) 0 := by
  set ι := inr ℝ E P with hι
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ Φ) := hΦ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hRd : Differentiable ℝ (fderiv ℝ (fderiv ℝ Φ)) :=
    (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  have hfun : (fun h : ℝ => fderiv ℝ (fun v => fderiv ℝ (fun v' => Φ (q h, v')) v) v₀)
      = fun h => cp_Theta ι (fderiv ℝ (fderiv ℝ Φ) (q h, v₀)) := by
    funext h
    exact cp_hg_identity hΦ (q h) v₀
  set c : E × P := (q', 0) with hcdef
  have hc : HasDerivAt (fun h => (q h, v₀)) c 0 :=
    hq.prodMk (hasDerivAt_const 0 v₀)
  have hR1 : HasDerivAt (fun h => fderiv ℝ (fderiv ℝ Φ) (q h, v₀))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) (q 0, v₀) c) 0 :=
    cp_hasDerivAt_curve (G := (E × P) →L[ℝ] ((E × P) →L[ℝ] ℝ)) hRd hc
  have hchain : HasDerivAt (fun h => cp_Theta ι (fderiv ℝ (fderiv ℝ Φ) (q h, v₀)))
      (cp_Theta ι (fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) (q 0, v₀) c)) 0 :=
    cp_hasDerivAt_clm (M := (E × P) →L[ℝ] ((E × P) →L[ℝ] ℝ))
      (N := P →L[ℝ] (P →L[ℝ] ℝ)) (cp_Theta ι) hR1
  rw [hfun]
  convert hchain using 1
  have hFc : ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ Φ z c) := hF.clm_apply contDiff_const
  have h1 := cp_hg_identity hFc (q 0) v₀
  change _ = cp_Theta ι (fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) (q 0, v₀) c)
  rw [h1]
  congr 1
  refine ContinuousLinearMap.ext (fun a => ContinuousLinearMap.ext (fun b => ?_))
  rw [cp_fderiv_fc hΦ c (q 0, v₀) a b]
  exact (cp_D3_perm hΦ (q 0, v₀) a b c).symm

end ChaosF.Proofs
