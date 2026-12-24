module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

@[expose] public section

namespace ChaosF.Proofs
open Set

private theorem cd_weighted_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) (u v : E) :
    ‖(1-θ)•u + θ•v‖  ≤  (1-θ)*‖u‖+θ*‖v‖ := by
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hθ.2),abs_of_nonneg hθ.1]

theorem convexity_defect_hessian_proof {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E  →  ℝ) (hφ : ContDiff ℝ 2 φ)
    (hconv : ConvexOn ℝ univ φ) (hlip : LipschitzWith 1 φ)
    (Zi Zj : ℝ  →  E) (hZi : ContDiff ℝ 2 Zi) (hZj : ContDiff ℝ 2 Zj)
    {θ : ℝ} (hθ : θ  ∈  Icc (0 : ℝ) 1) (τ : ℝ) :
    have Zθ : ℝ  →  E := fun τ => (1 - θ) • Zj τ + θ • Zi τ
    have z : ℝ  →  ℝ := fun τ => (1 - θ) * φ (Zj τ) + θ * φ (Zi τ) - φ (Zθ τ)
    have K : (ℝ  →  E)  →  ℝ  →  ℝ := fun Z τ =>
      iteratedFDeriv ℝ 2 φ (Z τ) ![deriv Z τ, deriv Z τ]
    0  ≤  z τ ∧ z τ  ≤  2 * θ * (1 - θ) * ‖Zi τ - Zj τ‖ ∧
      |deriv z τ|  ≤  2 * max ‖deriv Zi τ‖ ‖deriv Zj τ‖ ∧
      K Zθ τ  ≤  (1 - θ) * K Zj τ + θ * K Zi τ - deriv (deriv z) τ +
        2 * (‖deriv (deriv Zi) τ‖ + ‖deriv (deriv Zj) τ‖) := by
  let Z := fun s=> (1-θ)•Zj s + θ•Zi s
  let z := fun s=> (1-θ)*φ (Zj s)+θ*φ (Zi s)-φ (Z s)
  let K := fun (W:ℝ → E) s=>iteratedFDeriv ℝ 2 φ (W s) ![deriv W s, deriv W s]
  let a := 1-θ
  let b := θ
  have ha : 0 ≤ a := sub_nonneg.mpr hθ.2
  have hb : 0 ≤ b := hθ.1
  have hab : a+b=1 := by unfold a b; ring
  have hZ : ContDiff ℝ 2 Z := (hZj.const_smul _).add (hZi.const_smul _)
  have hL (x:E) : ‖fderiv ℝ φ x‖  ≤  1 := by simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=x) hlip
  have hnorm (x u : E) : |fderiv ℝ φ x u| ≤ ‖u‖ := by
    rw [←Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa using mul_le_mul_of_nonneg_right (hL x) (norm_nonneg u))
  have hderZ : deriv Z τ = a•deriv Zj τ+b•deriv Zi τ := by
    have hd1 := (hZj.differentiable (by norm_num) τ).hasDerivAt
    have hd2 := (hZi.differentiable (by norm_num) τ).hasDerivAt
    exact ((hd1.const_smul a).add (hd2.const_smul b)).deriv
  have h2Z : deriv (deriv Z) τ = a•deriv (deriv Zj) τ+b•deriv (deriv Zi) τ := by
    simp only [←iteratedDeriv_one] -- replace by iteratedDeriv 2 identity below
    have he : iteratedDeriv 2 Z τ = a•iteratedDeriv 2 Zj τ+b•iteratedDeriv 2 Zi τ := by
      change iteratedDeriv 2 ((fun s=>a•Zj s)+(fun s=>b•Zi s)) τ = _
      rw [iteratedDeriv_add (hZj.contDiffAt.const_smul _) (hZi.contDiffAt.const_smul _)]
      change iteratedDeriv 2 (a • Zj) τ + iteratedDeriv 2 (b • Zi) τ = _
      rw [iteratedDeriv_const_smul hZj.contDiffAt,iteratedDeriv_const_smul hZi.contDiffAt]
    simpa [iteratedDeriv_succ,iteratedDeriv_one] using he
  have hfirst (W:ℝ → E) (hW:ContDiff ℝ 2 W) :
      deriv (φ  ∘  W) τ = fderiv ℝ φ (W τ) (deriv W τ) :=
    ((hφ.differentiable (by norm_num) (W τ)).hasFDerivAt.comp_hasDerivAt τ
      ((hW.differentiable (by norm_num) τ).hasDerivAt)).deriv
  have hsecond (W:ℝ → E) (hW:ContDiff ℝ 2 W) :
      iteratedDeriv 2 (φ  ∘  W) τ = K W τ + fderiv ℝ φ (W τ) (deriv (deriv W) τ) := by
    rw [iteratedDeriv_vcomp_two hφ.contDiffAt hW.contDiffAt]
    have he : ![deriv W τ, deriv W τ]=(fun _ : Fin 2=>deriv W τ) := by
      funext i; fin_cases i <;> rfl
    simp [K,he,iteratedDeriv_succ,iteratedDeriv_one]
  have hjc : ContDiff ℝ 2 (φ ∘ Zj) := hφ.comp hZj
  have hic : ContDiff ℝ 2 (φ ∘ Zi) := hφ.comp hZi
  have hzc : ContDiff ℝ 2 (φ ∘ Z) := hφ.comp hZ
  have hz1 : deriv z τ = a * fderiv ℝ φ (Zj τ) (deriv Zj τ)
      +b * fderiv ℝ φ (Zi τ) (deriv Zi τ)-fderiv ℝ φ (Z τ) (deriv Z τ) := by
    have h1 := ((hjc.differentiable (by norm_num) τ).hasDerivAt.const_mul a).add
      ((hic.differentiable (by norm_num) τ).hasDerivAt.const_mul b)
    have h2 := h1.sub ((hzc.differentiable (by norm_num) τ).hasDerivAt)
    have hh := h2.deriv
    change deriv z τ = _ at hh
    simpa [hfirst _ hZj,hfirst _ hZi,hfirst _ hZ] using hh
  have hz2 : deriv (deriv z) τ = a*(K Zj τ+fderiv ℝ φ (Zj τ) (deriv (deriv Zj) τ))
      +b*(K Zi τ+fderiv ℝ φ (Zi τ) (deriv (deriv Zi) τ))
      -(K Z τ+fderiv ℝ φ (Z τ) (deriv (deriv Z) τ)) := by
    have he : iteratedDeriv 2 z τ = _ := calc
      _ = a*iteratedDeriv 2 (φ  ∘  Zj) τ + b*iteratedDeriv 2 (φ  ∘  Zi) τ-iteratedDeriv 2 (φ  ∘  Z) τ := by
        let fj := fun s=>a*(φ ∘ Zj) s
        let fi := fun s=>b*(φ ∘ Zi) s
        let ft := φ ∘ Z
        have hfj : ContDiff ℝ 2 fj := by simpa [fj,smul_eq_mul,Function.comp_def] using (hjc.const_smul a)
        have hfi : ContDiff ℝ 2 fi := by simpa [fi,smul_eq_mul,Function.comp_def] using (hic.const_smul b)
        have hfa : ContDiff ℝ 2 (fj+fi) := hfj.add hfi
        change iteratedDeriv 2 ((fj+fi)-ft) τ = _
        rw [iteratedDeriv_sub (f:=fj+fi) (g:=ft) hfa.contDiffAt hzc.contDiffAt,
            iteratedDeriv_add (f:=fj) (g:=fi) hfj.contDiffAt hfi.contDiffAt]
        have hfj' : iteratedDeriv 2 fj τ=a*iteratedDeriv 2 (φ ∘ Zj) τ := by
          change iteratedDeriv 2 (a • (φ ∘ Zj)) τ = _
          rw [iteratedDeriv_const_smul hjc.contDiffAt]
          rfl
        have hfi' : iteratedDeriv 2 fi τ=b*iteratedDeriv 2 (φ ∘ Zi) τ := by
          change iteratedDeriv 2 (b • (φ ∘ Zi)) τ = _
          rw [iteratedDeriv_const_smul hic.contDiffAt]
          rfl
        rw [hfj',hfi']
      _ = _ := by rw [hsecond _ hZj,hsecond _ hZi,hsecond _ hZ]
    simpa [iteratedDeriv_succ,iteratedDeriv_one] using he
  have hZdiffj : Zj τ-Z τ = b•(Zj τ-Zi τ) := by
    change Zj τ-((1-θ)•Zj τ+θ•Zi τ)=θ•(Zj τ-Zi τ)
    module
  have hZdiffi : Zi τ-Z τ = a•(Zi τ-Zj τ) := by
    change Zi τ-((1-θ)•Zj τ+θ•Zi τ)=(1-θ)•(Zi τ-Zj τ)
    module
  have h1 : φ (Zj τ)-φ (Z τ)  ≤  b*‖Zi τ-Zj τ‖ := by
    have h := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hlip.norm_sub_le (Zj τ) (Z τ))
    rw [hZdiffj,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb,norm_sub_rev] at h
    exact h
  have h2 : φ (Zi τ)-φ (Z τ)  ≤  a*‖Zi τ-Zj τ‖ := by
    have h := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hlip.norm_sub_le (Zi τ) (Z τ))
    rw [hZdiffi,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha] at h
    exact h
  have hz0 : 0 ≤ z τ := by
    have h := hconv.2 (mem_univ (Zj τ)) (mem_univ (Zi τ)) ha hb hab
    change φ (Z τ) ≤ a*φ (Zj τ)+b*φ (Zi τ) at h
    change 0 ≤ a*φ (Zj τ)+b*φ (Zi τ)-φ (Z τ)
    linarith
  have hupper : z τ  ≤  2*θ*(1-θ)*‖Zi τ-Zj τ‖ := by
    change a*φ (Zj τ)+b*φ (Zi τ)-φ (Z τ) ≤ 2*b*a*‖Zi τ-Zj τ‖
    nlinarith [mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_left h2 hb]
  have hweighted : ∀ u v : ℝ, a*u+b*v ≤ max u v := by
    intro u v
    have := mul_le_mul_of_nonneg_left (le_max_left u v) ha
    have := mul_le_mul_of_nonneg_left (le_max_right u v) hb
    nlinarith
  have hDZ : ‖deriv Z τ‖ ≤ a*‖deriv Zj τ‖+b*‖deriv Zi τ‖ := by
    rw [hderZ]; exact cd_weighted_norm θ hθ _ _
  have hDDZ : ‖deriv (deriv Z) τ‖ ≤ a*‖deriv (deriv Zj) τ‖+b*‖deriv (deriv Zi) τ‖ := by
    rw [h2Z]; exact cd_weighted_norm θ hθ _ _
  have hzfirst : |deriv z τ| ≤ 2*max ‖deriv Zi τ‖ ‖deriv Zj τ‖ := by
    rw [hz1]
    have hbnd := abs_add_le (a*fderiv ℝ φ (Zj τ) (deriv Zj τ)+b*fderiv ℝ φ (Zi τ) (deriv Zi τ)) (-fderiv ℝ φ (Z τ) (deriv Z τ))
    rw [←sub_eq_add_neg,abs_neg] at hbnd
    have habs := abs_add_le (a*fderiv ℝ φ (Zj τ) (deriv Zj τ)) (b*fderiv ℝ φ (Zi τ) (deriv Zi τ))
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at habs
    have h3 := mul_le_mul_of_nonneg_left (hnorm (Zj τ) (deriv Zj τ)) ha
    have h4 := mul_le_mul_of_nonneg_left (hnorm (Zi τ) (deriv Zi τ)) hb
    have h5 := hnorm (Z τ) (deriv Z τ)
    have hw := hweighted ‖deriv Zj τ‖ ‖deriv Zi τ‖
    rw [max_comm] at hw
    linarith
  have hzlast : K Z τ ≤ a*K Zj τ+b*K Zi τ-deriv (deriv z) τ+
      2*(‖deriv (deriv Zi) τ‖+‖deriv (deriv Zj) τ‖) := by
    rw [hz2]
    have hj := abs_le.mp (hnorm (Zj τ) (deriv (deriv Zj) τ))
    have hi := abs_le.mp (hnorm (Zi τ) (deriv (deriv Zi) τ))
    have ht := abs_le.mp (hnorm (Z τ) (deriv (deriv Z) τ))
    have ha1 : a ≤ 1 := by linarith
    have hb1 : b ≤ 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hj.1 ha,mul_le_mul_of_nonneg_left hi.1 hb,
      mul_le_mul_of_nonneg_right ha1 (norm_nonneg (deriv (deriv Zj) τ)),
      mul_le_mul_of_nonneg_right hb1 (norm_nonneg (deriv (deriv Zi) τ))]
  exact ⟨hz0,hupper,hzfirst,hzlast⟩

end ChaosF.Proofs
