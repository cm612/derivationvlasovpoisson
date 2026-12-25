module

public import RieszChaos.ProofsB.Dense.TransverseScalar
public import RieszChaos.Setting.Prelude
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Uniform transverse pairs in a fixed velocity box -/

@[expose] public section
namespace RieszChaos.Proofs
open Set
open scoped InnerProductSpace RealInnerProductSpace

noncomputable def dense_vec (a b c : ℝ) : Pos :=
  WithLp.toLp 2 ![a,b,c]

theorem dense_vec_norm_sq (a b c : ℝ) : ‖dense_vec a b c‖^2 = a^2+b^2+c^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dense_vec,Fin.sum_univ_succ,Fin.sum_univ_two]
  ring

/-- A uniform, nonzero transverse score difference for all bounded
differentiable perturbations of the radial background log density.
The direction is intentionally left unnormalized, of norm sqrt 5. -/
theorem dense_transverse_velocity (A : ℝ) (hA : 0≤A) (u : Pos→ℝ)
    (hu : Differentiable ℝ u) (hbu : ∀ v, |u v|≤A) :
    let g := fun v : Pos=>-Real.sqrt (1+‖v‖^2)+u v
    ∃ v v' e : Pos, ‖e‖^2=5 ∧ ⟪e,v-v'⟫_ℝ=0 ∧
      1≤‖v-v'‖ ∧ ‖v‖≤(8000:ℝ)*(A+1) ∧ ‖v'‖≤(8000:ℝ)*(A+1) ∧
      (1:ℝ)/8 ≤ fderiv ℝ g v' e-fderiv ℝ g v e := by
  dsimp only
  let a := 32*(A+1)
  let R := 100*a
  let e := dense_vec 2 1 0
  let W (s : ℝ) := dense_vec R 0 0+s • e
  let W' (s : ℝ) := dense_vec 0 (2*R) 0+s • e
  have hR : 0<R := by dsimp [R,a]; positivity
  have hW (s : ℝ) : W s=dense_vec (R+2*s) s 0 := by
    ext i
    fin_cases i <;> simp [W,e,dense_vec,mul_comm]
  have hW' (s : ℝ) : W' s=dense_vec (2*s) (2*R+s) 0 := by
    ext i
    fin_cases i <;> simp [W',e,dense_vec,mul_comm]
  have hdW (s : ℝ) : HasDerivAt W e s := by
    simpa only [W,id_eq,one_smul] using ((hasDerivAt_id s).smul_const e).const_add (dense_vec R 0 0)
  have hdW' (s : ℝ) : HasDerivAt W' e s := by
    simpa only [W',id_eq,one_smul] using ((hasDerivAt_id s).smul_const e).const_add (dense_vec 0 (2*R) 0)
  obtain ⟨s,hs,hscore⟩ := dense_transverse_scalar A hA (u ∘ W) (u ∘ W')
    (hu.comp fun s=>(hdW s).differentiableAt) (hu.comp fun s=>(hdW' s).differentiableAt)
    (fun s=>hbu (W s)) (fun s=>hbu (W' s))
  let g := fun v : Pos=>-Real.sqrt (1+‖v‖^2)+u v
  have hg : Differentiable ℝ g := by
    have hp : Differentiable ℝ (fun v : Pos=>1+‖v‖^2) := by
      simp_rw [← real_inner_self_eq_norm_sq]
      have hc : Differentiable ℝ (fun _ : Pos => (1:ℝ)) := by fun_prop
      exact hc.add (Differentiable.inner ℝ differentiable_id differentiable_id)
    have hsqrt := hp.sqrt (fun v=>(show 0<1+‖v‖^2 by positivity).ne')
    exact hsqrt.neg.add hu
  have he : dense_transverse_trace R (u ∘ W) (u ∘ W') = fun q=>g (W q)-g (W' q) := by
    funext q
    have h1 : ‖W q‖^2=(R+2*q)^2+q^2 := by rw [hW,dense_vec_norm_sq]; ring
    have h2 : ‖W' q‖^2=(2*q)^2+(2*R+q)^2 := by rw [hW',dense_vec_norm_sq]; ring
    simp only [dense_transverse_trace,g,Function.comp_apply]
    rw [h1,h2]
    ring
  have hd := (((hg (W s)).hasFDerivAt.comp_hasDerivAt s (hdW s)).sub
    ((hg (W' s)).hasFDerivAt.comp_hasDerivAt s (hdW' s))).deriv
  have hvec : W s-W' s=dense_vec R (-2*R) 0 := by
    rw [hW,hW']
    ext i
    fin_cases i <;> simp [dense_vec] <;> ring
  have habs : |s|≤a := abs_le.mpr ⟨hs.1.le,hs.2.le⟩
  have ha1 : 1≤a := by dsimp [a]; linarith only [hA]
  have hbd1 : ‖W s‖≤(8000:ℝ)*(A+1) := by
    have hright : 0≤(8000:ℝ)*(A+1) := by positivity
    apply (sq_le_sq₀ (norm_nonneg _) hright).mp
    rw [hW,dense_vec_norm_sq]
    have hs2 := pow_le_pow_left₀ (abs_nonneg s) habs 2
    rw [sq_abs] at hs2
    have hsa := (mul_le_mul_of_nonneg_left (abs_le.mp habs).2 hR.le)
    dsimp [R,a] at *
    nlinarith only [hsa,hs2,sq_nonneg A,hA]
  have hbd2 : ‖W' s‖≤(8000:ℝ)*(A+1) := by
    have hright : 0≤(8000:ℝ)*(A+1) := by positivity
    apply (sq_le_sq₀ (norm_nonneg _) hright).mp
    rw [hW',dense_vec_norm_sq]
    have hs2 := pow_le_pow_left₀ (abs_nonneg s) habs 2
    rw [sq_abs] at hs2
    have hsa := mul_le_mul_of_nonneg_left (abs_le.mp habs).2 hR.le
    dsimp [R,a] at *
    nlinarith only [hsa,hs2,sq_nonneg A,hA]
  refine ⟨W s,W' s,e,?_ ,?_ ,?_ ,hbd1,hbd2,?_⟩
  · change ‖dense_vec 2 1 0‖^2=5
    rw [dense_vec_norm_sq]
    norm_num
  · rw [hvec]
    change ⟪dense_vec 2 1 0,dense_vec R (-2*R) 0⟫_ℝ=0
    simp [PiLp.inner_apply,dense_vec,Fin.sum_univ_succ,Fin.sum_univ_two,Real.inner_apply]
    ring
  · apply (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
    rw [hvec,dense_vec_norm_sq]
    have hR1 : 1≤R := by dsimp [R]; linarith only [ha1]
    nlinarith only [hR1,sq_nonneg (R-1)]
  · rw [he] at hscore
    change deriv (g ∘ W - g ∘ W') s ≤ -(1:ℝ)/8 at hscore
    rw [hd] at hscore
    linarith only [hscore]

end RieszChaos.Proofs
