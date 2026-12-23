module

public import VPFPChaos.Occupation.GradientBound

/-! Pointwise and weighted bounds for the relative generator of the occupation test. -/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Set Real
open VPFPChaos.Hierarchy (rStarE Dd)
open scoped ENNReal
open InnerProductSpace
open scoped Topology

/-- In the occupation regime the mutual-force strength is of order
at most the three-halves power of the shell scale. -/
theorem occ_force_strength_le {c h : ℝ} (hc : 0 ≤ c) {N : ℕ} (hN : 0 < N)
    (hh : bR N ≤ h) :
    2*c/(N : ℝ) ≤ 2*c*h^(3/2 : ℝ) := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hB : 0 ≤ bR N := Real.rpow_nonneg hNp.le _
  have hpow := Real.rpow_le_rpow hB hh (by norm_num : (0:ℝ) ≤ 3/2)
  have he : (bR N)^(3/2 : ℝ) = (N : ℝ)⁻¹ := by
    rw [bR,← Real.rpow_mul hNp.le]
    norm_num
    exact Real.rpow_neg_one _
  rw [he] at hpow
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Outside the inner shell the angular generator bound is uniform
in the angular width. The occupation scale itself supplies the
smallness factor required by the pointwise angular generator estimate. -/
theorem occ_angular_generator_le {c σ r0 : ℝ}
    (hc : 0 < c) (hσ : 0 < σ) (hr0 : 0 < r0) :
    ∃ K > 0, ∀ {a d : ℝ}, 0 < a → d ≠ 0 → ∀ ε : ℝ, |ε| ≤ 1 →
      ∀ {z : Pos}, z ≠ 0 → ‖z‖ ≤ 1 → a ≤ 2*c*‖z‖^(3/2 : ℝ) → ∀ u : Pos,
      max (pairOp ε a σ (angPhi a d σ r0) z u) 0 ≤
        K*(1+|-inner ℝ z u/‖z‖|)*(‖z‖^(7/8 : ℝ))⁻¹ *
          angGbd d σ ‖z‖ (-inner ℝ z u/‖z‖)
            (‖z‖^2*‖u‖^2-(inner ℝ z u)^2) := by
  obtain ⟨⟨K1,h1⟩,⟨K2,h2⟩⟩ := angEta_deriv_bdd
  obtain ⟨Kd,hd⟩ := angH0_deriv_bdd
  obtain ⟨Kh,hKh0,hKh⟩ := exists_abs_h0_h0''_le
  obtain ⟨K,hK1,hKs⟩ := exists_abs_s_h0'_le
  obtain ⟨Kc,hKc⟩ := angChi_deriv_bdd r0 hr0
  let B := angKT σ Kc K1 K2 Kd Kh K (2*c)
  have hB : 0 ≤ B := angKT_nonneg hσ.le ((abs_nonneg _).trans (hKc 0))
    ((abs_nonneg _).trans (h1 0)) ((abs_nonneg _).trans (h2 0))
    ((abs_nonneg _).trans (hd 0)) hKh0 (zero_le_one.trans hK1) (by positivity)
  refine ⟨13*B+1,by positivity,?_⟩
  intro a d ha hd0 ε hε z hz hr1 hle u
  let r := ‖z‖
  let s := -inner ℝ z u/r
  let Q := ‖z‖^2*‖u‖^2-(inner ℝ z u)^2
  have hr : 0 < r := norm_pos_iff.mpr hz
  have ht := angTheta_pos (s := s) hr hσ.le hd0
  have hq : 0 ≤ Q := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z u) 2
    rw [sq_abs,mul_pow] at hh
    exact sub_nonneg.mpr hh
  have hτ : angA σ r s / angTheta d σ r s ≤ 1 := by
    rw [div_le_one ht, angTheta_eq_add]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hsmall : a*(angA σ r s / angTheta d σ r s) ≤ 2*c*r^(5/4 : ℝ) := by
    refine (mul_le_of_le_one_right ha.le hτ).trans (hle.trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num))
      (by positivity)
  rw [pairOp_angPP ha hσ hd0 hr0.ne' ε hz]
  have hle' := angPP_le_G hσ ha.le hd0 hr hr1 hq hε hKc h1 h2 hd hKh
    (fun t => hKs r t hr) (zero_le_one.trans hK1) (by positivity : 0 ≤ 2*c) hsmall
  refine hle'.trans ?_
  change 13*B*(1+|s|)*angGbd d σ r s Q*(r^(7/8 : ℝ))⁻¹ ≤
    (13*B+1)*(1+|s|)*(r^(7/8 : ℝ))⁻¹*angGbd d σ r s Q
  have hG := angGbd_nonneg (s := s) (q := Q) hr hσ.le hd0
  calc
    _ = 13*B*(1+|s|)*(r^(7/8 : ℝ))⁻¹*angGbd d σ r s Q := by ring
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_right zero_le_one


/-- Evaluation at a fixed direction commutes with differentiating a
continuous-linear-map-valued function. -/
private theorem occ_eval_fderiv {F : Pos → Pos →L[ℝ] ℝ} {x : Pos}
    (hF : DifferentiableAt ℝ F x) (e : Pos) :
    fderiv ℝ (fun y => F y e) x = (ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ F x) :=
  ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x hF.hasFDerivAt).fderiv

/-- Directional diagonal Hessian product rule, obtained by differentiating
the first product rule on a neighborhood. -/
private theorem occ_second_mul_diag {f g : Pos → ℝ} {x : Pos}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (e : Pos) :
    fderiv ℝ (fderiv ℝ (fun y => f y * g y)) x e e =
      f x * fderiv ℝ (fderiv ℝ g) x e e +
      g x * fderiv ℝ (fderiv ℝ f) x e e +
      2 * (fderiv ℝ f x e) * (fderiv ℝ g x e) := by
  have hfd : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfgc : ContDiffAt ℝ 2 (fun y => f y * g y) x := hf.mul hg
  have hfg' : DifferentiableAt ℝ (fderiv ℝ (fun y => f y * g y)) x :=
    (hfgc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let F := fun y => fderiv ℝ f y e
  let G := fun y => fderiv ℝ g y e
  have hFd : HasFDerivAt F ((ContinuousLinearMap.apply ℝ ℝ e).comp
      (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x hf'.hasFDerivAt
  have hGd : HasFDerivAt G ((ContinuousLinearMap.apply ℝ ℝ e).comp
      (fderiv ℝ (fderiv ℝ g) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x hg'.hasFDerivAt
  have hloc : (fun y => fderiv ℝ (fun v => f v * g v) y e) =ᶠ[𝓝 x]
      (fun y => f y * G y + g y * F y) := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    have hm : HasFDerivAt (fun v => f v * g v)
        (f y • fderiv ℝ g y + g y • fderiv ℝ f y) y :=
      (hfy.differentiableAt (by norm_num)).hasFDerivAt.mul
        (hgy.differentiableAt (by norm_num)).hasFDerivAt
    rw [hm.fderiv]
    rfl
  have hmp := (hfd.hasFDerivAt.mul hGd).add (hgd.hasFDerivAt.mul hFd)
  have hle := congrArg (fun L : Pos →L[ℝ] ℝ => L e)
    ((occ_eval_fderiv hfg' e).symm.trans (hloc.fderiv_eq.trans hmp.fderiv))
  change fderiv ℝ (fderiv ℝ (fun y => f y * g y)) x e e =
    (f x * fderiv ℝ (fderiv ℝ g) x e e + fderiv ℝ g x e * fderiv ℝ f x e) +
    (g x * fderiv ℝ (fderiv ℝ f) x e e + fderiv ℝ f x e * fderiv ℝ g x e) at hle
  rw [hle]
  ring

/-- The relative velocity Laplacian obeys the two-term product rule
with the Euclidean gradient as its cross term. -/
theorem occ_laplacian_mul {f g : Pos → ℝ} {x : Pos} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    Laplacian.laplacian (fun y => f y * g y) x =
      f x * Laplacian.laplacian g x + g x * Laplacian.laplacian f x +
        2 * inner ℝ (gradient f x) (gradient g x) := by
  let e := stdOrthonormalBasis ℝ Pos
  have he (p : Pos → ℝ) : Laplacian.laplacian p x =
      ∑ i, fderiv ℝ (fderiv ℝ p) x (e i) (e i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,e]
  rw [he,he,he]
  simp_rw [occ_second_mul_diag hf hg, Finset.sum_add_distrib, ← Finset.mul_sum,
    mul_assoc]
  congr 2
  rw [← e.sum_inner_mul_inner (gradient f x) (gradient g x), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain hF := (hf.differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt.fderiv
  obtain hG := (hg.differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt.fderiv
  rw [hF,hG]
  simp [InnerProductSpace.toDual]


/-- Diagonal second derivative for composition with a real scalar map. -/
private theorem occ_second_comp_diag {f : Pos → ℝ} {g : ℝ → ℝ} {x : Pos}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x)) (e : Pos) :
    fderiv ℝ (fderiv ℝ (fun y => g (f y))) x e e =
      deriv g (f x) * fderiv ℝ (fderiv ℝ f) x e e +
      deriv (deriv g) (f x) * (fderiv ℝ f x e)^2 := by
  have hfd : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg' : DifferentiableAt ℝ (deriv g) (f x) :=
    (hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hgf : ContDiffAt ℝ 2 (fun y => g (f y)) x := hg.comp x hf
  have hgf' : DifferentiableAt ℝ (fderiv ℝ (fun y => g (f y))) x :=
    (hgf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let F := fun y => fderiv ℝ f y e
  let G := fun y => deriv g (f y)
  have hFd : HasFDerivAt F ((ContinuousLinearMap.apply ℝ ℝ e).comp
      (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x hf'.hasFDerivAt
  have hGd : HasFDerivAt G (deriv (deriv g) (f x) • fderiv ℝ f x) x :=
    hg'.hasDerivAt.comp_hasFDerivAt x hfd.hasFDerivAt
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 g (f y) :=
    hfd.continuousAt.eventually (hg.eventually (by simp))
  have hloc : (fun y => fderiv ℝ (fun v => g (f v)) y e) =ᶠ[𝓝 x]
      (fun y => G y * F y) := by
    filter_upwards [hf.eventually (by simp),hev] with y hfy hgy
    have hm : HasFDerivAt (fun v => g (f v))
        (deriv g (f y) • fderiv ℝ f y) y :=
      (hgy.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt y
        (hfy.differentiableAt (by norm_num)).hasFDerivAt
    rw [hm.fderiv]
    rfl
  have hle := congrArg (fun L : Pos →L[ℝ] ℝ => L e)
    ((occ_eval_fderiv hgf' e).symm.trans (hloc.fderiv_eq.trans (hGd.mul hFd).fderiv))
  change fderiv ℝ (fderiv ℝ (fun y => g (f y))) x e e =
    deriv g (f x) * fderiv ℝ (fderiv ℝ f) x e e +
      fderiv ℝ f x e * (deriv (deriv g) (f x) * fderiv ℝ f x e) at hle
  rw [hle]
  ring

/-- Scalar chain rule for the velocity Laplacian. -/
theorem occ_laplacian_comp {f : Pos → ℝ} {g : ℝ → ℝ} {x : Pos}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x)) :
    Laplacian.laplacian (fun y => g (f y)) x =
      deriv g (f x) * Laplacian.laplacian f x +
        deriv (deriv g) (f x) * ‖gradient f x‖^2 := by
  let e := stdOrthonormalBasis ℝ Pos
  have he (p : Pos → ℝ) : Laplacian.laplacian p x =
      ∑ i, fderiv ℝ (fderiv ℝ p) x (e i) (e i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,e]
  rw [he,he]
  simp_rw [occ_second_comp_diag hf hg, Finset.sum_add_distrib,← Finset.mul_sum]
  congr 2
  rw [← e.sum_sq_norm_inner_left (gradient f x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hf.differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt.fderiv]
  simp [InnerProductSpace.toDual,Real.norm_eq_abs,sq_abs]

/-- Three dimensions give the constant six in the Laplacian of
the squared velocity norm. -/
theorem occ_laplacian_norm_sq (u : Pos) :
    Laplacian.laplacian (fun v : Pos => ‖v‖^2) u = 6 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,fderiv_norm_sq]
  let M : Pos →L[ℝ] Pos →L[ℝ] ℝ := innerSL ℝ
  have hm : (2 • (⇑M : Pos → Pos →L[ℝ] ℝ)) = ⇑((2 : ℝ) • M) := by
    funext v
    simp [two_smul]
  have he : fderiv ℝ (2 • (⇑M : Pos → Pos →L[ℝ] ℝ)) u = (2 : ℝ) • M := by
    rw [hm]
    exact ((2 : ℝ) • M).hasFDerivAt.fderiv
  change ∑ i : Fin (Module.finrank ℝ Pos),
    (((fderiv ℝ (2 • (⇑M : Pos → Pos →L[ℝ] ℝ)) u : Pos →L[ℝ] Pos →L[ℝ] ℝ)
      (stdOrthonormalBasis ℝ Pos i)) : Pos →L[ℝ] ℝ) (stdOrthonormalBasis ℝ Pos i) = 6
  rw [he]
  have hp (i : Fin (Module.finrank ℝ Pos)) :
      ((2 : ℝ) • M) (stdOrthonormalBasis ℝ Pos i)
        (stdOrthonormalBasis ℝ Pos i) = 2 := by
    change (2 : ℝ) * inner ℝ (stdOrthonormalBasis ℝ Pos i) (stdOrthonormalBasis ℝ Pos i) = 2
    rw [real_inner_self_eq_norm_sq,(stdOrthonormalBasis ℝ Pos).orthonormal.1 i,one_pow,mul_one]
  simp_rw [hp]
  norm_num [Pos,finrank_euclideanSpace]


/-- Product rule for a pair of differentiable scalar functions, stated
in terms of their gradients. -/
private theorem occ_grad_mul {f g : Pos → ℝ} {x : Pos}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y * g y) x = f x • gradient g x + g x • gradient f x := by
  have h : HasGradientAt (f*g) (f x • gradient g x + g x • gradient f x) x := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    simpa only [map_add,map_smul] using hf.hasGradientAt.hasFDerivAt.mul hg.hasGradientAt.hasFDerivAt
  exact h.gradient

/-- Addition rule for the gradients. -/
private theorem occ_grad_add {f g : Pos → ℝ} {x : Pos}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y + g y) x = gradient f x + gradient g x := by
  have h : HasGradientAt (f+g) (gradient f x + gradient g x) x := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    simpa only [map_add] using hf.hasGradientAt.hasFDerivAt.add hg.hasGradientAt.hasFDerivAt
  exact h.gradient

/-- The relative generator's product rule: only velocity derivatives
enter the quadratic cross term. -/
theorem occ_pairOp_mul (ε a σ : ℝ) (f g : Pos → Pos → ℝ) (z u : Pos)
    (hfz : DifferentiableAt ℝ (fun v => f v u) z)
    (hgz : DifferentiableAt ℝ (fun v => g v u) z)
    (hfu : ContDiffAt ℝ 2 (f z) u) (hgu : ContDiffAt ℝ 2 (g z) u) :
    pairOp ε a σ (fun y v => f y v * g y v) z u =
      f z u * pairOp ε a σ g z u + g z u * pairOp ε a σ f z u +
        4*σ*inner ℝ (gradient (f z) u) (gradient (g z) u) := by
  have hF : DifferentiableAt ℝ (f z) u := hfu.differentiableAt (by norm_num)
  have hG : DifferentiableAt ℝ (g z) u := hgu.differentiableAt (by norm_num)
  unfold pairOp
  rw [occ_grad_mul hfz hgz,occ_grad_mul hF hG,occ_laplacian_mul hfu hgu]
  simp only [inner_add_right,real_inner_smul_right]
  ring

/-- The relative generator commutes with adding two locally smooth
profiles. -/
theorem occ_pairOp_add (ε a σ : ℝ) (f g : Pos → Pos → ℝ) (z u : Pos)
    (hfz : DifferentiableAt ℝ (fun v => f v u) z)
    (hgz : DifferentiableAt ℝ (fun v => g v u) z)
    (hfu : ContDiffAt ℝ 2 (f z) u) (hgu : ContDiffAt ℝ 2 (g z) u) :
    pairOp ε a σ (fun y v => f y v + g y v) z u =
      pairOp ε a σ f z u + pairOp ε a σ g z u := by
  have hF : DifferentiableAt ℝ (f z) u := hfu.differentiableAt (by norm_num)
  have hG : DifferentiableAt ℝ (g z) u := hgu.differentiableAt (by norm_num)
  unfold pairOp
  have hp : Laplacian.laplacian (fun v => f z v + g z v) u =
      Laplacian.laplacian (f z) u + Laplacian.laplacian (g z) u := hfu.laplacian_add hgu
  rw [occ_grad_add hfz hgz,occ_grad_add hF hG,hp]
  simp only [inner_add_right]
  ring


/-- The constant shift does not change the radial Laplacian or gradient. -/
private theorem occ_radial_base (b : ℝ) (u : Pos) :
    Laplacian.laplacian (fun v : Pos => ‖v‖^2+b) u = 6 ∧
    gradient (fun v : Pos => ‖v‖^2+b) u = (2 : ℝ) • u := by
  have hc : ContDiffAt ℝ 2 (fun _ : Pos => b) u := contDiffAt_const
  have hn : ContDiffAt ℝ 2 (fun v : Pos => ‖v‖^2) u := (contDiff_norm_sq ℝ).contDiffAt
  constructor
  · have he : Laplacian.laplacian (fun v : Pos => ‖v‖^2+b) u =
        Laplacian.laplacian (fun v : Pos => ‖v‖^2) u + Laplacian.laplacian (fun _ : Pos => b) u :=
      hn.laplacian_add hc
    rw [he,occ_laplacian_norm_sq,InnerProductSpace.laplacian_const]
    change (6 : ℝ)+0 = 6
    norm_num
  · apply HasGradientAt.gradient
    apply hasGradientAt_iff_hasFDerivAt.mpr
    rw [map_smul]
    change HasFDerivAt (fun v : Pos => ‖v‖^2+b) ((2 : ℝ) • innerSL ℝ u) u
    simpa only [two_smul] using (hasStrictFDerivAt_norm_sq u).hasFDerivAt.add_const b

/-- Radial power Laplacian for the positive shifted velocity norm. -/
private theorem occ_laplacian_radial_rpow (b p : ℝ) (u : Pos) (hb : 0 < ‖u‖^2+b) :
    Laplacian.laplacian (fun v : Pos => (‖v‖^2+b)^p) u =
      (6*p)*(‖u‖^2+b)^(p-1) + (4*p*(p-1))*‖u‖^2*(‖u‖^2+b)^(p-2) := by
  let f := fun v : Pos => ‖v‖^2+b
  let g := fun s : ℝ => s^p
  have hf : ContDiffAt ℝ 2 f u := (contDiff_norm_sq ℝ).contDiffAt.add contDiffAt_const
  have hg : ContDiffAt ℝ 2 g (f u) := contDiffAt_id.rpow_const_of_ne hb.ne'
  have hbase := occ_radial_base b u
  change Laplacian.laplacian (fun v => g (f v)) u = _
  rw [occ_laplacian_comp hf hg, hbase.1, hbase.2]
  simp only [g,Real.deriv_rpow_const',deriv_const_mul_field,Real.deriv_rpow_const,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  change p*(‖u‖^2+b)^(p-1)*6 + p*((p-1)*(‖u‖^2+b)^((p-1)-1))*(2*‖u‖)^2 = _
  rw [show p-1-1 = p-2 by ring]
  ring

/-- Exact Laplacian of the softened reciprocal. -/
theorem occ_lap_qy_formula {y : ℝ} (hy : 0 < y) (u : Pos) :
    Laplacian.laplacian (qy y) u = -3*(qy y u)^3+3*‖u‖^2*(qy y u)^5 := by
  let b := y^(2*(1/16 : ℝ))
  let B := ‖u‖^2+b
  let q := qy y u
  have hb : 0 < b := Real.rpow_pos_of_pos hy _
  have hB : 0 < B := add_pos_of_nonneg_of_pos (sq_nonneg _) hb
  have h3 : q^3 = B^(-(3/2 : ℝ)) := by
    change (B^(-(1/2 : ℝ)))^3 = _
    rw [← Real.rpow_mul_natCast hB.le]
    norm_num
  have h5 : q^5 = B^(-(5/2 : ℝ)) := by
    change (B^(-(1/2 : ℝ)))^5 = _
    rw [← Real.rpow_mul_natCast hB.le]
    norm_num
  change Laplacian.laplacian (fun v : Pos => (‖v‖^2+b)^(-(1/2 : ℝ))) u = _
  rw [occ_laplacian_radial_rpow b (-(1/2 : ℝ)) u hB,h3,h5]
  change (6*(-(1/2 : ℝ)))*B^(-(1/2 : ℝ)-1) +
    (4*(-(1/2 : ℝ))*(-(1/2 : ℝ)-1))*‖u‖^2*B^(-(1/2 : ℝ)-2) = _
  norm_num

/-- The softened reciprocal Laplacian retains three powers of the reciprocal. -/
theorem occ_lap_qy_le_q {y : ℝ} (hy : 0 < y) (u : Pos) :
    |Laplacian.laplacian (qy y) u| ≤ 3*(qy y u)^3 := by
  let q := qy y u
  obtain ⟨hq,hqu⟩ := occ_qy_nonneg_mul_le y hy.le u
  have he : Laplacian.laplacian (qy y) u = -3*q^3+3*‖u‖^2*q^5 := occ_lap_qy_formula hy u
  have hsq : (‖u‖*q)^2 ≤ 1 := pow_le_one₀ (mul_nonneg (norm_nonneg _) hq) hqu
  have hterm : 3*‖u‖^2*q^5 ≤ 3*q^3 := by
    rw [show 3*‖u‖^2*q^5 = (3*q^3)*(‖u‖*q)^2 by ring]
    exact mul_le_of_le_one_right (by positivity) hsq
  rw [he,abs_of_nonpos (show -3*q^3+3*‖u‖^2*q^5 ≤ 0 by linarith only [hterm])]
  change _ ≤ 3*q^3
  have hnon : 0 ≤ 3*‖u‖^2*q^5 := by positivity
  linarith only [hnon]

/-- The softened reciprocal Laplacian is bounded by the fixed smoothing scale. -/
theorem occ_lap_qy_le {y : ℝ} (hy : 0 < y) (u : Pos) :
    |Laplacian.laplacian (qy y) u| ≤ 3*y^(-(3/16 : ℝ)) := by
  refine (occ_lap_qy_le_q hy u).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (pow_le_pow_left₀ (occ_qy_nonneg_mul_le y hy.le u).1 (occ_qy_le_scale hy u) 3).trans_eq ?_
  rw [← Real.rpow_mul_natCast hy.le]
  norm_num

/-- Quantitative Laplacian bound of the Japanese bracket. -/
theorem occ_lap_jb_le (u : Pos) : |Laplacian.laplacian jb u| ≤ 4 := by
  let B := ‖u‖^2+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := le_add_of_nonneg_left (sq_nonneg _)
  have he : jb = fun v : Pos => (‖v‖^2+1)^(1/2 : ℝ) := by
    funext v
    rw [jb,Real.sqrt_eq_rpow,add_comm]
  rw [he,occ_laplacian_radial_rpow 1 (1/2) u hB]
  change |(6*(1/2 : ℝ))*B^((1/2:ℝ)-1) +
    (4*(1/2 : ℝ)*((1/2 : ℝ)-1))*‖u‖^2*B^((1/2:ℝ)-2)| ≤ _
  have h₁ : B^(-(1/2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hB1 (by norm_num)
  have h₂ : ‖u‖^2*B^(-(3/2 : ℝ)) ≤ 1 := by
    have hp := Real.rpow_nonneg hB.le (-(3/2 : ℝ))
    calc
      _ ≤ B*B^(-(3/2 : ℝ)) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp
      _ = B^(-(1/2 : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one B]
        rw [← Real.rpow_add hB]
        norm_num
      _ ≤ _ := h₁
  norm_num at *
  apply abs_le.mpr
  constructor <;>
    linarith only [h₁,h₂,Real.rpow_nonneg hB.le (-(1/2 : ℝ)),
      mul_nonneg (sq_nonneg ‖u‖) (Real.rpow_nonneg hB.le (-(3/2 : ℝ)))]


/-- Absolute scalar product bound for the Laplacian. -/
private theorem occ_abs_laplacian_mul {f g : Pos → ℝ} {u : Pos}
    (hf : ContDiffAt ℝ 2 f u) (hg : ContDiffAt ℝ 2 g u) :
    |Laplacian.laplacian (fun v => f v*g v) u| ≤
      |f u| * |Laplacian.laplacian g u| + |g u| * |Laplacian.laplacian f u| +
        2*‖gradient f u‖*‖gradient g u‖ := by
  rw [occ_laplacian_mul hf hg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have h := abs_add_le (f u * Laplacian.laplacian g u) (g u * Laplacian.laplacian f u)
  rw [abs_mul,abs_mul] at h
  exact add_le_add h
    (show 2 * |inner ℝ (gradient f u) (gradient g u)| ≤ _ by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num))

/-- The softened reciprocal is smooth in velocity. -/
private theorem occ_qy_contDiffAt {y : ℝ} (hy : 0 < y) (u : Pos) :
    ContDiffAt ℝ 2 (qy y) u := by
  unfold qy
  exact ((contDiff_norm_sq ℝ).contDiffAt.add contDiffAt_const).rpow_const_of_ne
    ((add_pos_of_nonneg_of_pos (sq_nonneg ‖u‖) (Real.rpow_pos_of_pos hy _)).ne')

/-- The Japanese bracket is smooth in velocity. -/
private theorem occ_jb_contDiffAt (u : Pos) : ContDiffAt ℝ 2 jb u := by
  unfold jb
  exact (contDiffAt_const.add (contDiff_norm_sq ℝ).contDiffAt).sqrt (by positivity)

/-- The Laplacian of a linear projection vanishes. -/
private theorem occ_lap_inner (z u : Pos) :
    Laplacian.laplacian (fun v => inner ℝ z v) u = 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  have he : fderiv ℝ (fun v => inner ℝ z v) = fun _ => innerSL ℝ z :=
    funext fun v => (innerSL ℝ z).hasFDerivAt.fderiv
  simp [he]

/-- Exact gradient of a fixed Euclidean projection. -/
private theorem occ_grad_inner (z u : Pos) : gradient (fun v => inner ℝ z v) u = z := by
  apply HasGradientAt.gradient
  exact hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ z).hasFDerivAt

/-- The softened reciprocal's first derivative retains two powers of
the reciprocal. -/
private theorem occ_grad_qy_le_q {h : ℝ} (hh : 0 < h) (u : Pos) :
    ‖gradient (qy h) u‖ ≤ (qy h u)^2 := by
  obtain ⟨hq,h₁⟩ := occ_qy_nonneg_mul_le h hh.le u
  rw [(occ_hasGradient_qy hh u).gradient,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (pow_nonneg hq _)]
  calc
    _ = (‖u‖*qy h u)*(qy h u)^2 := by ring
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) h₁

/-- The softened scalar projection has the expected quadratic
reciprocal bound for its velocity Laplacian. -/
theorem occ_lap_projection_le {h : ℝ} (hh : 0 < h) (z u : Pos) :
    |Laplacian.laplacian (fun v => inner ℝ z v * qy h v) u| ≤ 5*‖z‖*(qy h u)^2 := by
  let q := qy h u
  have hL : ContDiffAt ℝ 2 (fun v => inner ℝ z v) u := (innerSL ℝ z).contDiff.contDiffAt
  have hb := occ_abs_laplacian_mul hL (occ_qy_contDiffAt hh u)
  rw [occ_lap_inner,abs_zero,mul_zero,add_zero,occ_grad_inner] at hb
  obtain ⟨hq,hqu⟩ := occ_qy_nonneg_mul_le h hh.le u
  refine hb.trans ?_
  change _ ≤ 5*‖z‖*q^2
  calc
    _ ≤ (‖z‖*‖u‖)*(3*q^3) + 2*‖z‖*q^2 := by
      exact add_le_add (mul_le_mul (abs_real_inner_le_norm z u) (occ_lap_qy_le_q hh u)
        (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left (occ_grad_qy_le_q hh u) (by positivity))
    _ = (3*‖z‖*q^2)*(‖u‖*q) + 2*‖z‖*q^2 := by ring
    _ ≤ _ := by
      have he := mul_le_of_le_one_right (show 0 ≤ 3*‖z‖*q^2 by positivity) hqu
      linarith only [he]

/-- The diffusion cost of the inner occupation profile is controlled by
three powers of its soft velocity scale. -/
theorem occ_lap_inner_le {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1)
    (z u : Pos) (hr : ‖z‖ ≤ 4*h) :
    |Laplacian.laplacian (occU h z) u| ≤ 144*h*jb u*h^(-(3/16 : ℝ)) := by
  let q := qy h u
  let p := h^(-(1/16 : ℝ))
  let P := fun v => inner ℝ z v * qy h v
  let A := fun v => jb v * qy h v
  let B := fun v => 5*h - P v
  have hP : ContDiffAt ℝ 2 P u := (innerSL ℝ z).contDiff.contDiffAt.mul (occ_qy_contDiffAt hh u)
  have hA : ContDiffAt ℝ 2 A u := (occ_jb_contDiffAt u).mul (occ_qy_contDiffAt hh u)
  have hB : ContDiffAt ℝ 2 B u := contDiffAt_const.sub hP
  have hp1 : 1 ≤ p := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh h₁ (by norm_num)
  have hp : 0 ≤ p := zero_le_one.trans hp1
  have hq : 0 ≤ q := (occ_qy_nonneg_mul_le h hh.le u).1
  have hqp : q ≤ p := occ_qy_le_scale hh u
  have hqu : ‖u‖*q ≤ 1 := (occ_qy_nonneg_mul_le h hh.le u).2
  have hj1 : 1 ≤ jb u := by
    have he : Real.sqrt (1:ℝ) ≤ Real.sqrt (1+‖u‖^2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    simpa only [jb,Real.sqrt_one] using he
  have hj : 0 ≤ jb u := (jb_pos _).le
  have hp2 : 1 ≤ p^2 := one_le_pow₀ hp1
  have hp13 : p ≤ p^3 := by
    calc p = p*1 := (mul_one _).symm
         _ ≤ p*p^2 := mul_le_mul_of_nonneg_left hp2 hp
         _ = _ := by ring
  have hp23 : p^2 ≤ p^3 := by
    calc p^2 = p^2*1 := (mul_one _).symm
         _ ≤ p^2*p := mul_le_mul_of_nonneg_left hp1 (sq_nonneg _)
         _ = _ := by ring
  have haq : |A u| ≤ jb u*p := by
    change |jb u*q| ≤ _
    rw [abs_of_nonneg (mul_nonneg hj hq)]
    exact mul_le_mul_of_nonneg_left hqp hj
  have hbq : |B u| ≤ 9*h := by
    have ht : |P u| ≤ 4*h := by
      change |inner ℝ z u*q| ≤ _
      rw [abs_mul,abs_of_nonneg hq]
      calc
        _ ≤ (‖z‖*‖u‖)*q := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) hq
        _ ≤ ‖z‖ := by rw [mul_assoc]; exact mul_le_of_le_one_right (norm_nonneg _) hqu
        _ ≤ _ := hr
    have htri := abs_sub (5*h) (P u)
    rw [abs_of_nonneg (by positivity : 0 ≤ 5*h)] at htri
    exact htri.trans (by linarith only [ht])
  have hag : ‖gradient A u‖ ≤ 2*jb u*p^2 := by
    have hjd := (occ_jb_contDiffAt u).differentiableAt (by norm_num)
    have hqd := (occ_qy_contDiffAt hh u).differentiableAt (by norm_num)
    unfold A
    rw [occ_grad_mul hjd hqd]
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hj,abs_of_nonneg hq]
      have hq2 := (occ_grad_qy_le_q hh u).trans (pow_le_pow_left₀ hq hqp 2)
      have hdp : q ≤ jb u*p^2 :=
        hqp.trans (by
          have he := mul_le_mul_of_nonneg_right hp1 hp
          rw [one_mul, ← pow_two] at he
          exact he.trans ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hj1 (sq_nonneg _))))
      have hjq := (mul_le_mul_of_nonneg_left (occ_grad_jb_le_one u) hq).trans_eq (mul_one _)
      have hx := add_le_add (mul_le_mul_of_nonneg_left hq2 hj) (hjq.trans hdp)
      linarith only [hx]
  have hbg : ‖gradient B u‖ ≤ 8*h*p := by
    have hPd := hP.differentiableAt (by norm_num)
    have he : HasGradientAt B (-gradient P u) u := by
      apply hasGradientAt_iff_hasFDerivAt.mpr
      simpa only [map_neg] using hPd.hasGradientAt.hasFDerivAt.const_sub (5*h)
    rw [he.gradient,norm_neg]
    refine (occ_grad_projection_le hh z u).trans ?_
    exact mul_le_mul (by linarith only [hr]) hqp hq (by positivity)
  have haL : |Laplacian.laplacian A u| ≤ 9*jb u*p^3 := by
    refine (occ_abs_laplacian_mul (occ_jb_contDiffAt u) (occ_qy_contDiffAt hh u)).trans ?_
    rw [abs_of_nonneg hj,abs_of_nonneg hq]
    have hq3 := (occ_lap_qy_le_q hh u).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqp 3) (by norm_num))
    have h₁' := mul_le_mul_of_nonneg_left hq3 hj
    have h₂' := mul_le_mul hqp (occ_lap_jb_le u) (abs_nonneg _) hp
    have h₃' := mul_le_mul
      (mul_le_mul_of_nonneg_left (occ_grad_jb_le_one u) (by norm_num : (0:ℝ) ≤ 2))
      ((occ_grad_qy_le_q hh u).trans (pow_le_pow_left₀ hq hqp 2)) (norm_nonneg _) (by norm_num)
    have hA1 : p^3 ≤ jb u*p^3 :=
      (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hj1 (pow_nonneg hp _))
    linarith only [h₁',h₂',h₃',hp13,hp23,hA1]
  have hbL : |Laplacian.laplacian B u| ≤ 20*h*p^2 := by
    have he : Laplacian.laplacian B u = 0 - Laplacian.laplacian P u := by
      have h0 : ContDiffAt ℝ 2 (fun _ : Pos => 5*h) u := contDiffAt_const
      have h := h0.laplacian_sub hP
      rw [InnerProductSpace.laplacian_const] at h
      exact h
    rw [he,zero_sub,abs_neg]
    refine (occ_lap_projection_le hh z u).trans ?_
    exact mul_le_mul (by linarith only [hr]) (pow_le_pow_left₀ hq hqp _) (sq_nonneg _) (by positivity)
  have he : p^3 = h^(-(3/16 : ℝ)) := by unfold p; rw [← Real.rpow_mul_natCast hh.le]; norm_num
  rw [← he]
  change |Laplacian.laplacian (fun v => A v*B v) u| ≤ _
  refine (occ_abs_laplacian_mul hA hB).trans ?_
  have hx := add_le_add (add_le_add
    (mul_le_mul haq hbL (abs_nonneg _) (mul_nonneg hj hp))
    (mul_le_mul hbq haL (abs_nonneg _) (by positivity)))
    (mul_le_mul (mul_le_mul_of_nonneg_left hag (by norm_num : (0:ℝ) ≤ 2))
      hbg (norm_nonneg _) (by positivity))
  refine hx.trans ?_
  have hpos : 0 ≤ h*jb u*p^3 := by positivity
  nlinarith only [hpos]


/-- The transport part of the inner test is an exact negative quadratic
velocity fraction. -/
theorem occ_inner_transport (h : ℝ) (z u : Pos) :
    inner ℝ u (gradient (fun w => occU h w u) z) =
      -(jb u * ‖u‖^2 * (qy h u)^2) := by
  let q := qy h u
  let j := jb u
  have h1 : HasFDerivAt (fun w : Pos => inner ℝ w u) (innerSL ℝ u) z := by
    have he : (fun w : Pos => inner ℝ w u) = fun w => inner ℝ u w := by
      funext w; exact real_inner_comm _ _
    rw [he]
    exact (innerSL ℝ u).hasFDerivAt
  have h2 := (h1.mul_const q).const_sub (5*h)
  have h3 := h2.const_mul (j*q)
  have hf : (fun w => occU h w u) = fun w => (j*q) * (5*h - inner ℝ w u*q) := rfl
  rw [hf]
  have hg : HasGradientAt (fun w : Pos => (j*q) * (5*h-inner ℝ w u*q))
      ((-(j*q*q)) • u) z := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    rw [map_smul]
    change HasFDerivAt _ ((-(j*q*q)) • innerSL ℝ u) z
    have h4 : ((j*q) • -(q • innerSL ℝ u)) = (-(j*q*q)) • innerSL ℝ u := by
      ext v
      change (j*q) * (-(q * inner ℝ u v)) = -(j*q*q)*inner ℝ u v
      ring
    rw [← h4]
    exact h3
  rw [hg.gradient,real_inner_smul_right,real_inner_self_eq_norm_sq]
  change -(j*q*q)*‖u‖^2 = -(j*‖u‖^2*q^2)
  ring

/-- The generator applied to the inner profile is its exact transport
term plus uniformly bounded drift and diffusion costs. -/
theorem occ_inner_pairOp_le {ε a σ h : ℝ} (hε : |ε| ≤ 1) (ha : 0 ≤ a) (hσ : 0 ≤ σ)
    (hh : 0 < h) (hh1 : h ≤ 1) (z u : Pos) (hz : z ≠ 0) (hr : ‖z‖ ≤ 4*h) :
    pairOp ε a σ (occU h) z u ≤ -(jb u * ‖u‖^2 * (qy h u)^2) +
      ((26+288*σ)*jb u*h^(1-(3/16 : ℝ)))*(1+a/‖z‖^2) := by
  let r := ‖z‖
  let V := fun v => occU h z v
  let E := h^(1-(3/16 : ℝ))
  have hr0 : 0 < r := norm_pos_iff.mpr hz
  have hE : 0 ≤ E := Real.rpow_nonneg hh.le _
  have hj : 0 ≤ jb u := (jb_pos _).le
  have hsc : h * h^(-(3/16 : ℝ)) = E := by
    unfold E
    conv_lhs => arg 1; rw [← Real.rpow_one h]
    rw [← Real.rpow_add hh]
    congr 1
  have hgrad : ‖gradient V u‖ ≤ 26*E*jb u :=
    (occ_grad_inner_pointwise hh hh1 z u hr).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num)) (by norm_num))
        hj)
  have hlap : |Laplacian.laplacian V u| ≤ 144*jb u*E := by
    refine (occ_lap_inner_le hh hh1 z u hr).trans_eq ?_
    rw [← hsc]
    ring
  have hforce : ε*a/r^3 * inner ℝ z (gradient V u) ≤ 26*E*jb u*(a/r^2) := by
    have hinner := abs_real_inner_le_norm z (gradient V u)
    calc
      _ ≤ |ε*a/r^3 * inner ℝ z (gradient V u)| := le_abs_self _
      _ = |ε| * a/r^3 * |inner ℝ z (gradient V u)| := by
        rw [abs_mul,abs_div,abs_mul,abs_of_nonneg ha,abs_of_nonneg (pow_nonneg hr0.le _)]
      _ ≤ (1*a/r^3) * (r*(26*E*jb u)) := by
        have h := hinner.trans (mul_le_mul_of_nonneg_left hgrad hr0.le)
        have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hε ha) (pow_nonneg hr0.le 3)
        exact mul_le_mul h1 h (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hdiff : 2*σ*Laplacian.laplacian V u ≤ 288*σ*jb u*E :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlap) (by positivity)).trans_eq (by ring)
  unfold pairOp
  rw [occ_inner_transport]
  change _ + ε*a/r^3 * inner ℝ z (gradient V u) + 2*σ*Laplacian.laplacian V u ≤
    -(jb u * ‖u‖^2 * (qy h u)^2) + ((26+288*σ)*jb u*E)*(1+a/r^2)
  have hn : 0 ≤ 288*σ*jb u*E*(a/r^2) := by positivity
  have hp : 0 ≤ 26*jb u*E := by positivity
  nlinarith only [hforce,hdiff,hn,hp]

/-- Outside the small-velocity ball the transport fraction is at least
one half. -/
theorem occ_inner_transport_fraction {h : ℝ} (hh : 0 < h) (u : Pos)
    (hu : h^(1/16 : ℝ) ≤ ‖u‖) : (1/2 : ℝ) ≤ ‖u‖^2 * (qy h u)^2 := by
  let b := h^(2*(1/16 : ℝ))
  let r := ‖u‖^2
  have h0 : 0 < r+b := add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.rpow_pos_of_pos hh _)
  have hb : b ≤ r := by
    have he := pow_le_pow_left₀ (Real.rpow_nonneg hh.le (1/16 : ℝ)) hu 2
    rw [← Real.rpow_mul_natCast hh.le] at he
    simpa only [b,r,show (1/16 : ℝ)*(2:ℕ) = 2*(1/16 : ℝ) by norm_num] using he
  have he : (qy h u)^2 = (r+b)⁻¹ := by
    change ((r+b)^(-(1/2 : ℝ)))^2 = _
    rw [← Real.rpow_mul_natCast h0.le]
    norm_num
    exact Real.rpow_neg_one _
  rw [he,← div_eq_mul_inv]
  apply (le_div_iff₀ h0).mpr
  linarith only [hb]

/-- The cutoff times the inner generator, plus the target occupation
source, is controlled by the inner costs and the low-velocity ball. -/
theorem occ_inner_generator_residual_le {ε a σ h : ℝ} (hε : |ε| ≤ 1) (ha : 0 ≤ a)
    (hσ : 0 ≤ σ) (hh : 0 < h) (hh1 : h ≤ 1) (z u : Pos) (hz : z ≠ 0)
    (hr : ‖z‖ ≤ 4*h) :
    max (occCut (‖z‖/h) * pairOp ε a σ (occU h) z u +
      (1/2 : ℝ)*jb u*(if ‖z‖ ≤ 2*h then 1 else 0)) 0 ≤
    ((26+288*σ)*jb u*h^(1-(3/16 : ℝ)))*(1+a/‖z‖^2) +
      (1/2 : ℝ)*jb u*(if ‖u‖ ≤ h^(1/16 : ℝ) then 1 else 0) := by
  let χ := occCut (‖z‖/h)
  let T := jb u * ‖u‖^2 * (qy h u)^2
  let B := ((26+288*σ)*jb u*h^(1-(3/16 : ℝ)))*(1+a/‖z‖^2)
  have hχ : 0 ≤ χ := Real.smoothTransition.nonneg _
  have hχ1 : χ ≤ 1 := Real.smoothTransition.le_one _
  have hj : 0 ≤ jb u := (jb_pos _).le
  have hT : 0 ≤ T := mul_nonneg (mul_nonneg hj (sq_nonneg _)) (sq_nonneg _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hl : χ * pairOp ε a σ (occU h) z u ≤ -χ*T+B := by
    refine (mul_le_mul_of_nonneg_left (occ_inner_pairOp_le hε ha hσ hh hh1 z u hz hr) hχ).trans ?_
    change χ*(-T+B) ≤ _
    have h := mul_le_of_le_one_left hB hχ1
    linarith only [h]
  have hb : 0 ≤ (1/2 : ℝ)*jb u*(if ‖u‖ ≤ h^(1/16 : ℝ) then 1 else 0) := by
    split <;> positivity
  change max (χ * pairOp ε a σ (occU h) z u + (1/2 : ℝ)*jb u*(if ‖z‖ ≤ 2*h then 1 else 0)) 0 ≤ B + _
  apply max_le
  · by_cases hu : ‖u‖ ≤ h^(1/16 : ℝ)
    · rw [ite_eq_left hu,mul_one]
      have hsrc : (1/2 : ℝ)*jb u*(if ‖z‖ ≤ 2*h then 1 else 0) ≤ (1/2 : ℝ)*jb u := by
        split <;> simp [hj]
      have hχT : 0 ≤ χ*T := mul_nonneg hχ hT
      exact (add_le_add hl hsrc).trans (by linarith only [hχT])
    · rw [ite_eq_right hu,mul_zero,add_zero]
      by_cases hrad : ‖z‖ ≤ 2*h
      · rw [ite_eq_left hrad,mul_one]
        have h1 : χ = 1 := occCut_eq_one ((div_le_iff₀ hh).2 hrad)
        have hT' : (1/2 : ℝ)*jb u ≤ T := by
          have ht := mul_le_mul_of_nonneg_left
            (occ_inner_transport_fraction hh u (le_of_not_ge hu)) hj
          unfold T
          linarith only [ht]
        rw [h1,one_mul] at hl ⊢
        simp only [neg_one_mul] at hl
        linarith only [hl,hT']
      · rw [ite_eq_right hrad,mul_zero,add_zero]
        have hχT : 0 ≤ χ*T := mul_nonneg hχ hT
        linarith only [hl,hχT]
  · exact add_nonneg hB hb


/-- The Gaussian compensation factor has its standard radial
velocity Laplacian. -/
theorem occ_lap_exp_sq (β : ℝ) (u : Pos) :
    Laplacian.laplacian (fun v : Pos => Real.exp (β*‖v‖^2)) u =
      (6*β+4*β^2*‖u‖^2)*Real.exp (β*‖u‖^2) := by
  let f := fun v : Pos => ‖v‖^2
  let g := fun s : ℝ => Real.exp (β*s)
  have hf : ContDiffAt ℝ 2 f u := (contDiff_norm_sq ℝ).contDiffAt
  have hg : ContDiffAt ℝ 2 g (f u) := (contDiffAt_const.mul contDiffAt_id).exp
  have hge (s : ℝ) : HasDerivAt g (β*Real.exp (β*s)) s := by
    have he := ((hasDerivAt_id s).const_mul β).exp
    simpa only [id_eq,mul_one,mul_comm] using he
  have hd : deriv g = fun s => β*g s := funext fun s => (hge s).deriv
  have hdd : deriv (deriv g) (f u) = β*(β*g (f u)) := by
    rw [hd]
    exact ((hge (f u)).const_mul β).deriv
  have hgrad : gradient f u = (2 : ℝ) • u := by
    simpa only [add_zero,f] using (occ_radial_base 0 u).2
  change Laplacian.laplacian (fun v => g (f v)) u = _
  rw [occ_laplacian_comp hf hg,hdd,hd,occ_laplacian_norm_sq,hgrad,norm_smul]
  norm_num [Real.norm_eq_abs,g,f]
  ring

/-- Longitudinal localization of the transport and mixed derivative
terms in the outer occupation shell. -/
noncomputable def occStrip (r s : ℝ) : ℝ := (1 + |s| / r^(1/16 : ℝ))⁻¹ ^ (2 : ℕ)

/-- Control of the softened reciprocal using just the longitudinal
component. -/
theorem occ_qy_longitudinal {r s : ℝ} (hr : 0 < r) (u : Pos) (hs : |s| ≤ ‖u‖) :
    qy r u ≤ 2 / (|s|+r^(1/16 : ℝ)) := by
  let q := qy r u
  let w := r^(1/16 : ℝ)
  have hw : 0 < w := Real.rpow_pos_of_pos hr _
  obtain ⟨hq,hqu⟩ := occ_qy_nonneg_mul_le r hr.le u
  have hqs : |s| * q ≤ 1 := (mul_le_mul_of_nonneg_right hs hq).trans hqu
  have hqw : w*q ≤ 1 := by
    have hql : q ≤ w⁻¹ := (occ_qy_le_scale hr u).trans_eq (Real.rpow_neg hr.le _)
    exact (mul_le_mul_of_nonneg_left hql hw.le).trans_eq (mul_inv_cancel₀ hw.ne')
  apply (le_div_iff₀ (add_pos_of_nonneg_of_pos (abs_nonneg _) hw)).mpr
  change q*(|s|+w) ≤ 2
  nlinarith only [hqs,hqw]

/-- The longitudinal strip absorbs the apparent extra radial cost
of the velocity derivative of the soft reciprocal. -/
theorem occ_grad_qy_strip {r s : ℝ} (hr : 0 < r) (u : Pos) (hs : |s| ≤ ‖u‖) :
    ‖gradient (qy r) u‖ ≤ 4*r^(-(1/8 : ℝ))*occStrip r s := by
  let w := r^(1/16 : ℝ)
  have hw : 0 < w := Real.rpow_pos_of_pos hr _
  have hsw : 0 < |s|+w := add_pos_of_nonneg_of_pos (abs_nonneg _) hw
  refine (occ_grad_qy_le_q hr u).trans ?_
  have he := pow_le_pow_left₀ (occ_qy_nonneg_mul_le r hr.le u).1 (occ_qy_longitudinal hr u hs) 2
  refine he.trans_eq ?_
  have hwr : r^(-(1/8 : ℝ)) = w⁻¹^2 := by
    unfold w
    rw [← Real.rpow_neg hr.le,← Real.rpow_mul_natCast hr.le]
    norm_num
  rw [hwr]
  change (2/(|s|+w))^2 = 4*w⁻¹^2*(1+|s|/w)⁻¹^2
  have hdiv : 1+|s|/w = (|s|+w)/w := by field_simp; ring
  rw [hdiv,inv_div]
  field_simp
  norm_num

/-- Spatial gradient of the radially varying soft reciprocal. -/
private theorem occ_spatial_grad_qy {z u : Pos} (hz : z ≠ 0) :
    gradient (fun w => qy ‖w‖ u) z =
      (-(1/16 : ℝ) * ‖z‖^(-(15/8 : ℝ)) * (qy ‖z‖ u)^3) • z := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let f := fun w : Pos => ‖w‖^2
  let F := fun w : Pos => ‖u‖^2+(f w)^(1/16 : ℝ)
  have hF0 : 0 < F z := add_pos_of_nonneg_of_pos (sq_nonneg _)
    (Real.rpow_pos_of_pos (sq_pos_of_pos hr) _)
  have hrepr : (fun w => qy ‖w‖ u) = fun w => (F w)^(-(1/2 : ℝ)) := by
    funext w
    unfold qy F f
    rw [← Real.rpow_natCast ‖w‖ 2,← Real.rpow_mul (norm_nonneg w)]
    norm_num
  have hf : HasFDerivAt f ((2:ℝ) • innerSL ℝ z) z := by
    simpa only [two_smul] using (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hF := (hf.rpow_const (p := (1/16 : ℝ)) (Or.inl (sq_pos_of_pos hr).ne')).const_add (‖u‖^2)
  have h := hF.rpow_const (p := -(1/2 : ℝ)) (Or.inl hF0.ne')
  rw [hrepr]
  apply HasGradientAt.gradient
  apply hasGradientAt_iff_hasFDerivAt.mpr
  rw [map_smul]
  change HasFDerivAt _ ((-(1/16 : ℝ) * ‖z‖^(-(15/8 : ℝ)) * (qy ‖z‖ u)^3) • innerSL ℝ z) z
  have hq : (qy ‖z‖ u)^3 = (F z)^(-(3/2 : ℝ)) := by
    rw [show qy ‖z‖ u = (F z)^(-(1/2 : ℝ)) from congrFun hrepr z,
      ← Real.rpow_mul_natCast hF0.le]
    norm_num
  have hb : (f z)^((1/16 : ℝ)-1) = ‖z‖^(-(15/8 : ℝ)) := by
    unfold f
    rw [← Real.rpow_natCast,← Real.rpow_mul hr.le]
    norm_num
  have hcoef : (-(1/2 : ℝ) * (F z)^(-(1/2 : ℝ)-1)) *
      (((1/16 : ℝ) * (f z)^((1/16 : ℝ)-1))*2) =
      -(1/16 : ℝ) * ‖z‖^(-(15/8 : ℝ)) * (qy ‖z‖ u)^3 := by
    rw [hq,hb]
    norm_num
    ring
  rw [smul_smul (a₁ := ((1/16 : ℝ) * (f z)^((1/16 : ℝ)-1))),smul_smul,hcoef] at h
  exact h


/-- The spatial drift on the soft reciprocal carries the longitudinal
strip factor. Its apparent inverse-radius singularity is integrable
after using that factor. -/
theorem occ_spatial_transport_qy_le {z u : Pos} (hz : z ≠ 0) :
    |inner ℝ u (gradient (fun w => qy ‖w‖ u) z)| ≤
      (‖z‖)⁻¹ * occStrip ‖z‖ (-inner ℝ z u/‖z‖) := by
  let r := ‖z‖
  let s := -inner ℝ z u/r
  let q := qy r u
  let w := r^(1/16 : ℝ)
  let T := occStrip r s
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hw : 0 < w := Real.rpow_pos_of_pos hr _
  have hs : |s| ≤ ‖u‖ := by
    rw [show s = -inner ℝ z u/r from rfl,abs_div,abs_neg,abs_of_pos hr]
    exact (div_le_iff₀ hr).mpr ((abs_real_inner_le_norm z u).trans_eq (mul_comm _ _))
  obtain ⟨hq,hqu⟩ := occ_qy_nonneg_mul_le r hr.le u
  have hqs : |s| * q ≤ 1 := (mul_le_mul_of_nonneg_right hs hq).trans hqu
  have hzabs : |inner ℝ u z| = r*|s| := by
    rw [show s = -inner ℝ z u/r from rfl,abs_div,abs_neg,abs_of_pos hr,real_inner_comm u z]
    field_simp
  have hq2 : q^2 ≤ 4*r^(-(1/8 : ℝ))*T := by
    have hl : q^2 ≤ (2/(|s|+w))^2 :=
      pow_le_pow_left₀ hq (occ_qy_longitudinal hr u hs) 2
    have hEq : (2/(|s|+w))^2 = 4*r^(-(1/8 : ℝ))*T := by
      have hwr : r^(-(1/8 : ℝ)) = w⁻¹^2 := by
        unfold w
        rw [← Real.rpow_neg hr.le,← Real.rpow_mul_natCast hr.le]
        norm_num
      rw [hwr]
      change _ = 4*w⁻¹^2*(1+|s|/w)⁻¹^2
      have he : 1+|s|/w = (|s|+w)/w := by field_simp; ring
      rw [he,inv_div]
      field_simp
      norm_num
    exact hl.trans_eq hEq
  have hT : 0 ≤ T := by dsimp [T,occStrip]; positivity
  rw [occ_spatial_grad_qy hz,real_inner_smul_right,abs_mul,hzabs]
  change |-(1/16 : ℝ)*r^(-(15/8 : ℝ))*q^3| *(r*|s|) ≤ r⁻¹*T
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg hr.le _),
    abs_of_nonneg (pow_nonneg hq _),show |-(1/16 : ℝ)| = 1/16 by norm_num]
  calc
    _ = ((1/16 : ℝ)*(r^(-(15/8 : ℝ))*r)) * q^2 * (|s| * q) := by ring
    _ ≤ ((1/16 : ℝ)*(r^(-(15/8 : ℝ))*r)) * q^2 :=
      mul_le_of_le_one_right (by positivity) hqs
    _ ≤ ((1/16 : ℝ)*(r^(-(15/8 : ℝ))*r)) * (4*r^(-(1/8 : ℝ))*T) :=
      mul_le_mul_of_nonneg_left hq2 (by positivity)
    _ = (1/4 : ℝ)*r⁻¹*T := by
      have he : r^(-(15/8 : ℝ))*r*r^(-(1/8 : ℝ)) = r⁻¹ := by
        conv_lhs => arg 1; arg 2; rw [← Real.rpow_one r]
        rw [← Real.rpow_add hr,← Real.rpow_add hr]
        norm_num
        exact Real.rpow_neg_one _
      rw [← he]
      ring
    _ ≤ _ := by
      have hh : 0 ≤ r⁻¹*T := mul_nonneg (inv_nonneg.mpr hr.le) hT
      rw [mul_assoc]
      exact mul_le_of_le_one_left hh (by norm_num)


/-- The two types of integrable outer radial costs. -/
noncomputable def occOuterWeight (r s : ℝ) : ℝ :=
  r^(-(15/16 : ℝ)) + r⁻¹*occStrip r s

/-- The nonlocalized radial powers used below are all dominated by
the first term of the outer radial cost. -/
private theorem occ_radial_le {r t : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (ht : t ≤ 15/16) :
    r^(-t) ≤ r^(-(15/16 : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_ge hr hr1 (neg_le_neg ht)

/-- The relative generator bound on the radially softened reciprocal. -/
theorem occ_pairOp_qy_le {ε a σ c : ℝ} (hε : |ε| ≤ 1) (ha : 0 ≤ a) (hσ : 0 ≤ σ)
    (hc : 0 ≤ c) {z u : Pos} (hz : z ≠ 0) (hr1 : ‖z‖ ≤ 1)
    (ha' : a ≤ 2*c*‖z‖^(3/2 : ℝ)) :
    |pairOp ε a σ (fun y v => qy ‖y‖ v) z u| ≤
      (1+2*c+6*σ)*occOuterWeight ‖z‖ (-inner ℝ z u/‖z‖) := by
  let r := ‖z‖
  let s := -inner ℝ z u/r
  let T := occStrip r s
  let R := r^(-(15/16 : ℝ))
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hR : 0 ≤ R := Real.rpow_nonneg hr.le _
  have hT : 0 ≤ r⁻¹*T := mul_nonneg (inv_nonneg.mpr hr.le) (sq_nonneg _)
  have hgrad := occ_grad_qy_le_scale hr u
  have hlap := occ_lap_qy_le hr u
  have hf : |ε*a/r^3*inner ℝ z (gradient (qy r) u)| ≤ 2*c*R := by
    have hi := (abs_real_inner_le_norm z (gradient (qy r) u)).trans
      (mul_le_mul_of_nonneg_left hgrad hr.le)
    calc
      _ = |ε| * a/r^3*|inner ℝ z (gradient (qy r) u)| := by
        rw [abs_mul,abs_div,abs_mul,abs_of_nonneg ha,abs_of_nonneg (pow_nonneg hr.le _)]
      _ ≤ (1*a/r^3)*(r*r^(-(1/8 : ℝ))) := by
        exact mul_le_mul
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hε ha) (pow_nonneg hr.le _))
          hi (abs_nonneg _) (by positivity)
      _ = a/r^2*r^(-(1/8 : ℝ)) := by field_simp
      _ ≤ (2*c*r^(3/2 : ℝ))/r^2*r^(-(1/8 : ℝ)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha' (sq_nonneg _))
          (Real.rpow_nonneg hr.le _)
      _ = 2*c*r^(-(5/8 : ℝ)) := by
        have hr2 : (r^2)⁻¹ = r^(-(2:ℝ)) := by rw [Real.rpow_neg hr.le,Real.rpow_two]
        rw [div_eq_mul_inv (2*c*r^(3/2:ℝ)) (r^2),hr2]
        have he : r^(3/2 : ℝ)*r^(-(2:ℝ))*r^(-(1/8 : ℝ)) = r^(-(5/8 : ℝ)) := by
          rw [← Real.rpow_add hr,← Real.rpow_add hr]
          norm_num
        rw [← he]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (occ_radial_le hr hr1 (by norm_num)) (by positivity)
  have hd : 2*σ*|Laplacian.laplacian (qy r) u| ≤ 6*σ*R := by
    refine (mul_le_mul_of_nonneg_left hlap (by positivity)).trans ?_
    have h := mul_le_mul_of_nonneg_left (occ_radial_le hr hr1 (by norm_num : (3/16:ℝ) ≤ 15/16))
      (show 0 ≤ 6*σ by positivity)
    nlinarith only [h]
  unfold pairOp
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (2*σ),abs_of_nonneg (by positivity : 0 ≤ 2*σ)]
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  change |inner ℝ u (gradient (fun w => qy ‖w‖ u) z)| + _ + _ ≤
    (1+2*c+6*σ)*(R + r⁻¹*T)
  have ht := occ_spatial_transport_qy_le (z := z) (u := u) hz
  refine (add_le_add (add_le_add ht hf) hd).trans ?_
  nlinarith only [hR,hT,mul_nonneg hc hT,mul_nonneg hσ hT]

/-- Norm of the gradient of the velocity-only exponential factor. -/
private theorem occ_grad_exp_sq (β : ℝ) (u : Pos) :
    gradient (fun v : Pos => Real.exp (β*‖v‖^2)) u =
      (2*β*Real.exp (β*‖u‖^2)) • u := by
  have hD : HasFDerivAt (fun v : Pos => β*‖v‖^2) (β • ((2:ℝ) • innerSL ℝ u)) u := by
    simpa only [two_smul] using (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul β
  have he := hD.exp
  apply HasGradientAt.gradient
  apply hasGradientAt_iff_hasFDerivAt.mpr
  rw [map_smul]
  change HasFDerivAt _ ((2*β*Real.exp (β*‖u‖^2)) • innerSL ℝ u) u
  have hcoef : Real.exp (β*‖u‖^2)*(β*2) = 2*β*Real.exp (β*‖u‖^2) := by ring
  rw [smul_smul β,smul_smul,hcoef] at he
  exact he

/-- Pointwise drift and diffusion bound for the velocity-only exponential. -/
theorem occ_pairOp_exp_sq_le {ε a σ c β : ℝ} (hε : |ε| ≤ 1) (ha : 0 ≤ a)
    (hσ : 0 ≤ σ) (_hc : 0 ≤ c) (hβ : 0 ≤ β) {z u : Pos} (hz : z ≠ 0)
    (hr1 : ‖z‖ ≤ 1) (ha' : a ≤ 2*c*‖z‖^(3/2 : ℝ)) :
    |pairOp ε a σ (fun _ v => Real.exp (β*‖v‖^2)) z u| ≤
      (4*β*c+12*σ*β+8*σ*β^2)*(jb u)^2*Real.exp (β*‖u‖^2)*‖z‖^(-(1/2 : ℝ)) := by
  let r := ‖z‖
  let E := Real.exp (β*‖u‖^2)
  let J := (jb u)^2
  let R := r^(-(1/2 : ℝ))
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hR : 1 ≤ R := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by norm_num)
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hJe : J = 1+‖u‖^2 := by unfold J jb; exact Real.sq_sqrt (by positivity)
  have hJ1 : 1 ≤ J := by rw [hJe]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hJ2 : ‖u‖^2 ≤ J := by rw [hJe]; exact le_add_of_nonneg_left zero_le_one
  have hJu : ‖u‖ ≤ J := by rw [hJe]; nlinarith [sq_nonneg (‖u‖-(1/2 : ℝ))]
  have hJ : 0 ≤ J := sq_nonneg _
  have haR : a/r^2 ≤ 2*c*R := by
    refine (div_le_div_of_nonneg_right ha' (sq_nonneg _)).trans_eq ?_
    rw [show (2*c*r^(3/2:ℝ))/r^2 = (2*c*r^(3/2:ℝ))*(r^2)⁻¹ from div_eq_mul_inv _ _,
      ← Real.rpow_natCast r 2,← Real.rpow_neg hr.le,mul_assoc,← Real.rpow_add hr]
    norm_num [R]
  unfold pairOp
  rw [(hasGradientAt_const z (Real.exp (β*‖u‖^2))).gradient,inner_zero_right,zero_add,
    occ_lap_exp_sq,occ_grad_exp_sq]
  rw [real_inner_smul_right]
  refine (abs_add_le _ _).trans ?_
  have hf : |ε*a/r^3*((2*β*E)*inner ℝ z u)| ≤ 4*β*c*J*E*R := by
    rw [abs_mul,abs_mul (2*β*E),abs_div,abs_mul ε a,abs_of_nonneg ha,
      abs_of_nonneg (pow_nonneg hr.le _),abs_of_nonneg (by positivity : 0 ≤ 2*β*E)]
    calc
      _ ≤ (1*a/r^3)*((2*β*E)*(r*J)) := by
        have h0 := (abs_real_inner_le_norm z u).trans (mul_le_mul_of_nonneg_left hJu hr.le)
        gcongr
      _ = (2*β*J*E)*(a/r^2) := by field_simp
      _ ≤ (2*β*J*E)*(2*c*R) := mul_le_mul_of_nonneg_left haR (by positivity)
      _ = _ := by ring
  have hd : |2*σ*((6*β+4*β^2*‖u‖^2)*E)| ≤ (12*σ*β+8*σ*β^2)*J*E*R := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*σ*((6*β+4*β^2*‖u‖^2)*E))]
    calc
      _ ≤ 2*σ*((6*β*J+4*β^2*J)*E) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add
          (le_mul_of_one_le_right (show 0 ≤ 6*β by positivity) hJ1)
          (mul_le_mul_of_nonneg_left hJ2 (show 0 ≤ 4*β^2 by positivity))) hE)
          (by positivity)
      _ = (12*σ*β+8*σ*β^2)*J*E := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hR
  change _ ≤ (4*β*c+12*σ*β+8*σ*β^2)*J*E*R
  exact (add_le_add hf hd).trans_eq (by ring)


/-- A constant commutes with the relative generator on a locally smooth
profile. -/
private theorem occ_pairOp_const_mul (ε a σ c : ℝ) (f : Pos → Pos → ℝ) (z u : Pos)
    (hfz : DifferentiableAt ℝ (fun v => f v u) z) (hfu : ContDiffAt ℝ 2 (f z) u) :
    pairOp ε a σ (fun y v => c*f y v) z u = c * pairOp ε a σ f z u := by
  have hc : ContDiffAt ℝ 2 (fun _ : Pos => c) u := contDiffAt_const
  have h := occ_pairOp_mul ε a σ (fun _ _ => c) f z u (differentiableAt_const c) hfz hc hfu
  have h0 : pairOp ε a σ (fun _ _ => c) z u = 0 := by
    unfold pairOp
    simp only [(hasGradientAt_const z c).gradient,(hasGradientAt_const u c).gradient,
      InnerProductSpace.laplacian_const,Pi.zero_apply,inner_zero_right,mul_zero,add_zero]
  rw [h,h0,(hasGradientAt_const u c).gradient,inner_zero_left,mul_zero,mul_zero,add_zero,add_zero]

/-- Pair generator value of the outer occupation profile. The second
radial term is restricted to the narrow longitudinal strip. -/
theorem occ_outer_pairOp_le {c σ r0 C1 β : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (hr0 : 0 < r0) (hC1 : 0 < C1) (hβ : 0 ≤ β) :
    ∃ C > 0, ∀ {a d h : ℝ}, 0 < a → d ≠ 0 → 0 < h → ∀ ε : ℝ, |ε| ≤ 1 →
      ∀ {z : Pos}, z ≠ 0 → ‖z‖ ≤ 1 → a ≤ 2*c*‖z‖^(3/2 : ℝ) → ∀ u : Pos,
        max (pairOp ε a σ (occV a d σ r0 C1 β h) z u) 0 ≤
        C*h*(1+|-inner ℝ z u/‖z‖|)*(jb u)^2*Real.exp (β*‖u‖^2) *
          angGbd d σ ‖z‖ (-inner ℝ z u/‖z‖) (‖z‖^2*‖u‖^2-(inner ℝ z u)^2) *
          occOuterWeight ‖z‖ (-inner ℝ z u/‖z‖) := by
  obtain ⟨Kf,hKf,hFop⟩ := occ_angular_generator_le hc hσ hr0
  obtain ⟨Kg,hKg,hFg⟩ := occ_grad_angPhi_le_envelope hσ
  let Ke := 4*β*c+12*σ*β+8*σ*β^2
  let Kq := 1+2*c+6*σ
  let C := C1*(Kf+Ke+Kq+4*σ*(2*β+2*β*Kg+4*Kg))
  have hKe : 0 ≤ Ke := by dsimp [Ke]; positivity
  have hKq : 0 ≤ Kq := by dsimp [Kq]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro a d h ha hd hh ε hε z hz hr1 ha' u
  let r := ‖z‖
  let s := -inner ℝ z u/r
  let Q := fun (y v : Pos) => qy ‖y‖ v
  let P := fun (_ : Pos) (v : Pos) => Real.exp (β*‖v‖^2)
  let F := angPhi a d σ r0
  let S := 1+|s|
  let J := (jb u)^2
  let E := P z u
  let G := angGbd d σ r s (‖z‖^2*‖u‖^2-(inner ℝ z u)^2)
  let W := occOuterWeight r s
  let R := r^(-(15/16 : ℝ))
  let T := occStrip r s
  let H := S*J*E*G*W
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hS : 1 ≤ S := le_add_of_nonneg_right (abs_nonneg _)
  have hJ : 1 ≤ J := by
    have he : J = 1+‖u‖^2 := by unfold J jb; exact Real.sq_sqrt (by positivity)
    rw [he]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hG : 0 ≤ G := angGbd_nonneg hr hσ.le hd
  have hR : 0 ≤ R := Real.rpow_nonneg hr.le _
  have hT : 0 ≤ T := sq_nonneg _
  have hW : 0 ≤ W := add_nonneg hR (mul_nonneg (inv_nonneg.mpr hr.le) hT)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hRW : R ≤ W := le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hr.le) hT)
  have hTW : r⁻¹*T ≤ W := le_add_of_nonneg_left hR
  have hQn : 0 ≤ Q z u := (occ_qy_nonneg_mul_le r hr.le u).1
  have hFn : 0 ≤ F z u := (angPhi_mem hσ.le hd z u hz).1
  have hFG : F z u ≤ G := occ_angPhi_le_envelope hd hσ.le z u hz
  have hqr : Q z u ≤ r^(-(1/16 : ℝ)) := occ_qy_le_scale hr u
  have hf := hFop ha hd ε hε hz hr1 ha' u
  have hg := hFg ha hd hr0 hz hr1 u
  have hq := occ_pairOp_qy_le (u := u) hε ha.le hσ.le hc.le hz hr1 ha'
  have hp := occ_pairOp_exp_sq_le (u := u) hε ha.le hσ.le hc.le hβ hz hr1 ha'
  have hs : |s| ≤ ‖u‖ := by
    rw [show s = -inner ℝ z u/r from rfl,abs_div,abs_neg,abs_of_pos hr]
    exact (div_le_iff₀ hr).mpr ((abs_real_inner_le_norm z u).trans_eq (mul_comm _ _))
  have hPg : ‖gradient (P z) u‖ = 2*β*E*‖u‖ := by
    change ‖gradient (fun v : Pos => Real.exp (β*‖v‖^2)) u‖ = _
    rw [occ_grad_exp_sq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hqPg : Q z u * ‖gradient (P z) u‖ ≤ 2*β*E := by
    rw [hPg,show Q z u * (2*β*E*‖u‖) = (2*β*E)*(‖u‖*Q z u) by ring]
    exact mul_le_of_le_one_right (by positivity) (occ_qy_nonneg_mul_le r hr.le u).2
  have hQg : ‖gradient (Q z) u‖ ≤ (Q z u)^2 := occ_grad_qy_le_q hr u
  have hQgT : ‖gradient (Q z) u‖ ≤ 4*r^(-(1/8 : ℝ))*T := occ_grad_qy_strip hr u hs
  have h1 : Q z u * E * pairOp ε a σ F z u ≤ Kf*H := by
    have hφ := (le_max_left (pairOp ε a σ F z u) 0).trans hf
    change pairOp ε a σ F z u ≤ Kf*S*(r^(7/8 : ℝ))⁻¹*G at hφ
    refine (mul_le_mul_of_nonneg_left hφ (mul_nonneg hQn hE)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqr hE)
      (show 0 ≤ Kf*S*(r^(7/8 : ℝ))⁻¹*G by positivity)).trans ?_
    · have he : r^(-(1/16 : ℝ))*(r^(7/8 : ℝ))⁻¹ = R := by
        rw [← Real.rpow_neg hr.le,← Real.rpow_add hr]
        norm_num [R]
      calc
        _ = Kf*S*E*G*R := by rw [← he]; ring
        _ ≤ Kf*S*J*E*G*W := by
          have hS' : Kf*S ≤ Kf*S*J := le_mul_of_one_le_right (by positivity) hJ
          gcongr
        _ = _ := by dsimp only [H]; ring
  have h2 : Q z u * F z u * pairOp ε a σ P z u ≤ Ke*H := by
    change |pairOp ε a σ P z u| ≤ Ke*J*E*r^(-(1/2 : ℝ)) at hp
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hQn hFn)).trans ?_
    refine (mul_le_mul (mul_le_mul hqr hFG hFn (Real.rpow_nonneg hr.le _)) hp
      (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg hr.le _) hG)).trans ?_
    · have he : r^(-(1/16 : ℝ))*r^(-(1/2 : ℝ)) = r^(-(9/16 : ℝ)) := by
        rw [← Real.rpow_add hr]; norm_num
      calc
        _ = Ke*J*E*G*(r^(-(1/16 : ℝ))*r^(-(1/2 : ℝ))) := by ring
        _ ≤ Ke*J*E*G*W := by
          rw [he]
          exact mul_le_mul_of_nonneg_left ((occ_radial_le hr hr1 (by norm_num)).trans hRW) (by positivity)
        _ ≤ _ := by
          dsimp only [H]
          have hh : Ke*J ≤ Ke*(S*J) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hS) hKe
          calc
            _ ≤ (Ke*(S*J))*E*G*W := by gcongr
            _ = _ := by ring
  have h3 : E * F z u * pairOp ε a σ Q z u ≤ Kq*H := by
    change |pairOp ε a σ Q z u| ≤ Kq*W at hq
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hE hFn)).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hFG hE) hq
      (abs_nonneg _) (by positivity)).trans ?_
    have hsJ : 1 ≤ S*J := one_le_mul_of_one_le_of_one_le hS hJ
    have he : E*G*(Kq*W) = Kq*(E*G*W) := by ring
    rw [he]
    dsimp only [H]
    exact mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left (show 0 ≤ E*G*W by positivity) hsJ).trans_eq (by ring)) hKq
  have hcross1 : F z u * inner ℝ (gradient (Q z) u) (gradient (P z) u) ≤ 2*β*H := by
    refine (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) hFn).trans ?_
    have hh' : ‖gradient (Q z) u‖*‖gradient (P z) u‖ ≤
        Q z u*(2*β*E) := by
      refine (mul_le_mul_of_nonneg_right hQg (norm_nonneg _)).trans ?_
      rw [pow_two,mul_assoc]
      exact mul_le_mul_of_nonneg_left hqPg hQn
    refine (mul_le_mul hFG hh' (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hG).trans ?_
    calc
      _ = 2*β*E*G*Q z u := by ring
      _ ≤ 2*β*E*G*W := mul_le_mul_of_nonneg_left
        (hqr.trans ((occ_radial_le hr hr1 (by norm_num)).trans hRW)) (by positivity)
      _ ≤ _ := by
        have hsJ : 1 ≤ S*J := one_le_mul_of_one_le_of_one_le hS hJ
        dsimp only [H]
        calc
          _ = (2*β)*(E*G*W) := by ring
          _ ≤ (2*β)*((S*J)*(E*G*W)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hsJ) (by positivity)
          _ = _ := by ring
  have hcross2 : Q z u * inner ℝ (gradient (P z) u) (gradient (F z) u) ≤ 2*β*Kg*H := by
    refine (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) hQn).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul hqPg hg (norm_nonneg _) (by positivity)).trans ?_
    change 2*β*E*(Kg*S*(r^(7/8 : ℝ))⁻¹*G) ≤ _
    rw [← Real.rpow_neg hr.le]
    have hRW' := (occ_radial_le hr hr1 (by norm_num : (7/8:ℝ) ≤ 15/16)).trans hRW
    calc
      _ = (2*β*Kg)*S*E*G*r^(-(7/8 : ℝ)) := by ring
      _ ≤ (2*β*Kg)*S*J*E*G*W := by
        have hj : (2*β*Kg)*S ≤ (2*β*Kg)*S*J := le_mul_of_one_le_right (by positivity) hJ
        gcongr
      _ = _ := by dsimp only [H]; ring
  have hcross3 : E * inner ℝ (gradient (Q z) u) (gradient (F z) u) ≤ 4*Kg*H := by
    refine (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) hE).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hQgT hg (norm_nonneg _) (by positivity)) hE).trans ?_
    change E * ((4*r^(-(1/8 : ℝ))*T)*(Kg*S*(r^(7/8 : ℝ))⁻¹*G)) ≤ _
    rw [← Real.rpow_neg hr.le]
    have he : r^(-(1/8 : ℝ))*r^(-(7/8 : ℝ)) = r⁻¹ := by
      rw [← Real.rpow_add hr]; norm_num; exact Real.rpow_neg_one _
    calc
      _ = 4*Kg*S*E*G*(r⁻¹*T) := by rw [← he]; ring
      _ ≤ 4*Kg*S*J*E*G*W := by
        have hj : 4*Kg*S ≤ 4*Kg*S*J := le_mul_of_one_le_right (by positivity) hJ
        gcongr
      _ = _ := by dsimp only [H]; ring
  have hfcd := angPhi_contDiffOn ha hσ hd hr0.ne'
  have hset : IsOpen {p : Phase | p.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have hfa := (hfcd (z,u) (show z ≠ 0 from hz)).contDiffAt (hset.mem_nhds hz)
  have hFz : DifferentiableAt ℝ (fun y => F y u) z := by
    have hi : DifferentiableAt ℝ (fun y : Pos => y) z := differentiableAt_id
    have hc0 : DifferentiableAt ℝ (fun _ : Pos => u) z := differentiableAt_const u
    exact (hfa.differentiableAt (by simp)).comp z (hi.prodMk hc0)
  have hFu : ContDiffAt ℝ 2 (F z) u := by
    have hc0 : ContDiffAt ℝ 2 (fun _ : Pos => z) u := contDiffAt_const
    have hi : ContDiffAt ℝ 2 (fun v : Pos => v) u := contDiffAt_id
    exact (hfa.of_le (by simp)).comp u (hc0.prodMk hi)
  have hQz : DifferentiableAt ℝ (fun y => Q y u) z := by
    have hnr : ContDiffAt ℝ 1 (fun y : Pos => ‖y‖) z := contDiffAt_id.norm ℝ hz
    have hc0 : ContDiffAt ℝ 1 (fun _ : Pos => ‖u‖^2) z := contDiffAt_const
    have he := hc0.add (hnr.rpow_const_of_ne (p := 2*(1/16:ℝ)) hr.ne')
    have hpos : 0 < ‖u‖^2+‖z‖^(2*(1/16:ℝ)) :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.rpow_pos_of_pos hr _)
    exact (he.rpow_const_of_ne hpos.ne').differentiableAt (by norm_num)
  have hQu : ContDiffAt ℝ 2 (Q z) u := occ_qy_contDiffAt hr u
  have hPz : DifferentiableAt ℝ (fun y => P y u) z := differentiableAt_const _
  have hPu : ContDiffAt ℝ 2 (P z) u := (contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt).exp
  let A := fun y v => Q y v * P y v
  have hAz : DifferentiableAt ℝ (fun y => A y u) z := hQz.mul hPz
  have hAu : ContDiffAt ℝ 2 (A z) u := hQu.mul hPu
  have he : occV a d σ r0 C1 β h = fun y v => (C1*h)*(A y v*F y v) := by
    funext y v
    dsimp only [occV,A,Q,P,F]
    ring
  rw [he,occ_pairOp_const_mul ε a σ (C1*h) (fun y v => A y v*F y v) z u
      (hAz.mul hFz) (hAu.mul hFu)]
  apply max_le
  · rw [occ_pairOp_mul ε a σ A F z u hAz hFz hAu hFu,occ_pairOp_mul ε a σ Q P z u hQz hPz hQu hPu]
    have hAg : gradient (A z) u = Q z u • gradient (P z) u + P z u • gradient (Q z) u :=
      occ_grad_mul (hQu.differentiableAt (by norm_num)) (hPu.differentiableAt (by norm_num))
    rw [hAg,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    change C1*h*(Q z u*E*pairOp ε a σ F z u +
        F z u*(Q z u*pairOp ε a σ P z u+E*pairOp ε a σ Q z u +
          4*σ*inner ℝ (gradient (Q z) u) (gradient (P z) u)) +
        4*σ*(Q z u*inner ℝ (gradient (P z) u) (gradient (F z) u) +
          E*inner ℝ (gradient (Q z) u) (gradient (F z) u))) ≤ _
    have hb : 0 ≤ C1*h := by positivity
    change _ ≤ C*h*S*J*E*G*W
    unfold C H at *
    nlinarith only [mul_le_mul_of_nonneg_left h1 hb,mul_le_mul_of_nonneg_left h2 hb,
      mul_le_mul_of_nonneg_left h3 hb,
      mul_le_mul_of_nonneg_left hcross1 (show 0 ≤ C1*h*(4*σ) by positivity),
      mul_le_mul_of_nonneg_left hcross2 (show 0 ≤ C1*h*(4*σ) by positivity),
      mul_le_mul_of_nonneg_left hcross3 (show 0 ≤ C1*h*(4*σ) by positivity)]
  · change 0 ≤ C*h*S*J*E*G*W
    positivity


/-- On the interpolation annulus the inner test is bounded by nine
times its spatial scale and its velocity prefactors. -/
private theorem occ_inner_upper {h : ℝ} (hh : 0 < h) (z u : Pos) (hr : ‖z‖ ≤ 4*h) :
    occU h z u ≤ 9*h*jb u*qy h u := by
  obtain ⟨hq,hqu⟩ := occ_qy_nonneg_mul_le h hh.le u
  have he : |inner ℝ z u * qy h u| ≤ 4*h := by
    rw [abs_mul,abs_of_nonneg hq]
    calc
      _ ≤ (‖z‖*‖u‖)*qy h u := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) hq
      _ ≤ ‖z‖ := by rw [mul_assoc]; exact mul_le_of_le_one_right (norm_nonneg _) hqu
      _ ≤ _ := hr
  have hv : 5*h-inner ℝ z u*qy h u ≤ 9*h := by
    linarith only [he,neg_le_abs (inner ℝ z u*qy h u)]
  unfold occU
  exact (mul_le_mul_of_nonneg_left hv (mul_nonneg (jb_pos _).le hq)).trans_eq (by ring)

/-- The soft reciprocal changes by at most a fixed factor on the
interpolation annulus. -/
private theorem occ_qy_annulus_lower {r h : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hle : r ≤ 4*h) (u : Pos) : (4 : ℝ)^(-(1/16 : ℝ))*qy h u ≤ qy r u := by
  let w := (4 : ℝ)^(1/8 : ℝ)
  have hw : 1 ≤ w := Real.one_le_rpow (by norm_num) (by norm_num)
  have hu : 0 ≤ ‖u‖^2 := sq_nonneg _
  have hwr : r^(1/8 : ℝ) ≤ w*h^(1/8 : ℝ) := by
    refine (Real.rpow_le_rpow hr.le hle (by norm_num : (0:ℝ) ≤ 1/8)).trans_eq ?_
    exact Real.mul_rpow (by norm_num) hh.le
  have hbase : ‖u‖^2+r^(1/8 : ℝ) ≤ w*(‖u‖^2+h^(1/8 : ℝ)) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left hu hw) hwr
  have hb0 : 0 < ‖u‖^2 + r^(1/8 : ℝ) := add_pos_of_nonneg_of_pos hu (Real.rpow_pos_of_pos hr _)
  have hq := Real.rpow_le_rpow_of_nonpos hb0 hbase (by norm_num : -(1/2 : ℝ) ≤ 0)
  rw [Real.mul_rpow (zero_le_one.trans hw)
    (add_nonneg hu (Real.rpow_nonneg hh.le _))] at hq
  have he : w^(-(1/2 : ℝ)) = (4 : ℝ)^(-(1/16 : ℝ)) := by
    unfold w
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  rw [he] at hq
  have hpow : (2*(1/16 : ℝ)) = 1/8 := by norm_num
  simpa only [qy, hpow] using hq

/-- Positive longitudinal velocities have the correct sign in the
cutoff transport: the outer test dominates the inner test there. -/
theorem occ_annulus_outer_dominates {σ r0 β : ℝ} (hσ : 0 < σ) (hr0 : 0 < r0)
    (hβ : 0 < β) :
    ∃ K0 C1 : ℝ, 1 ≤ K0 ∧ 0 < C1 ∧ ∀ {a h : ℝ}, 0 ≤ a →
      0 < h → h ≤ 1 → h ≤ r0/8 → ∀ z u : Pos, 2*h ≤ ‖z‖ → ‖z‖ ≤ 4*h →
      0 ≤ -inner ℝ z u / ‖z‖ → occU h z u ≤ occV a (K0*h) σ r0 C1 β h z u := by
  let K0 := 1+32/β
  let B := (8*σ/3)*(4:ℝ)^(3-(1/8 : ℝ))
  let L := K0^2/(K0^2+B)
  let b := min 1 β
  let M := ((4:ℝ)^(-(1/16 : ℝ)))*L*Real.sqrt b
  let C1 := 9/M
  have hK0 : 1 ≤ K0 := le_add_of_nonneg_right (by positivity)
  have hKp : 0 < K0 := zero_lt_one.trans_le hK0
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hb : 0 < b := lt_min one_pos hβ
  have hM : 0 < M := by dsimp [M]; positivity
  have hcoef : 16/K0^2 ≤ β/2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hKp)]
    have h0 : 32/β ≤ K0 := le_add_of_nonneg_left zero_le_one
    have h1 := mul_le_mul_of_nonneg_right h0 hβ.le
    rw [div_mul_cancel₀ _ hβ.ne'] at h1
    have h2 : K0 ≤ K0^2 := by nlinarith only [hK0,hKp]
    have h3 := mul_le_mul_of_nonneg_left h2 hβ.le
    linarith only [h1,h3]
  refine ⟨K0,C1,hK0,(by dsimp [C1]; positivity),?_⟩
  intro a h ha hh hh1 hhr z u hrlo hrhi hs
  let r := ‖z‖
  let d := K0*h
  let s := -inner ℝ z u / r
  let Q := r^2*‖u‖^2-(inner ℝ z u)^2
  let Θ := angTheta d σ r s
  have hr : 0 < r := (show 0 < 2*h by positivity).trans_le hrlo
  have hd : 0 < d := mul_pos hKp hh
  have hΘ : 0 < Θ := angTheta_pos hr hσ.le hd.ne'
  have hS : 0 < angS r s := angS_pos hr s
  have hA : angA σ r s ≤ B*h^2 := by
    have hSle : r^(1/8 : ℝ) ≤ angS r s := one_le_angS hr s
    have hq : r^3 / angS r s ≤ r^(3-(1/8 : ℝ)) := by
      refine (div_le_div_of_nonneg_left (pow_nonneg hr.le _) (Real.rpow_pos_of_pos hr _) hSle).trans_eq ?_
      rw [← Real.rpow_natCast r 3,Real.rpow_sub hr]
      norm_num
    have ha1 : angA σ r s ≤ 8*σ/3 * r^(3-(1/8 : ℝ)) := by
      unfold angA
      have he : 8*σ*r^3/(3*angS r s) = (8*σ/3)*(r^3/angS r s) := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_left hq (by positivity)
    refine ha1.trans ?_
    have ht := Real.rpow_le_rpow hr.le hrhi (by norm_num : (0:ℝ) ≤ 3-(1/8))
    rw [Real.mul_rpow (by norm_num : 0 ≤ (4:ℝ)) hh.le] at ht
    have hp0 := Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num : (2:ℝ) ≤ 3-(1/8))
    rw [Real.rpow_two] at hp0
    change _ ≤ (8*σ/3*(4:ℝ)^(3-(1/8:ℝ)))*h^2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hp0 (by positivity))) (by positivity)
  have hθhi : Θ ≤ (K0^2+B)*h^2 := by
    change d^2+angA σ r s ≤ _
    dsimp only [d]
    nlinarith only [hA]
  have hθlo : d^2 ≤ Θ := by
    change d^2 ≤ d^2+angA σ r s
    exact le_add_of_nonneg_right (by unfold angA; positivity)
  have hRatio : L ≤ d^2/Θ := by
    have hk : 0 < (K0^2+B)*h^2 := by positivity
    refine _root_.le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg _) hΘ hθhi)
    change K0^2/(K0^2+B) ≤ (K0*h)^2/((K0^2+B)*h^2)
    have he : (K0*h)^2/((K0^2+B)*h^2) = K0^2/(K0^2+B) := by
      field_simp
    exact he.symm.le
  have hQθ : Q/Θ ≤ (16/K0^2)*‖u‖^2 := by
    have hQ : Q ≤ r^2*‖u‖^2 := sub_le_self _ (sq_nonneg _)
    have hR : r^2 ≤ (4*h)^2 := pow_le_pow_left₀ hr.le hrhi 2
    calc
      _ ≤ (r^2*‖u‖^2)/Θ := div_le_div_of_nonneg_right hQ hΘ.le
      _ ≤ ((4*h)^2*‖u‖^2)/d^2 := by
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR (sq_nonneg _)) hΘ.le).trans
          (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hd) hθlo)
      _ = _ := by dsimp only [d]; field_simp; ring
  have hφ : L*Real.exp (-(16/K0^2)*‖u‖^2) ≤ angPhi a d σ r0 z u := by
    have hχ : angChi r0 r = 1 := angChi_eq_one hr0 (by linarith only [hhr,hrhi])
    have hη : angEta (s/angB a r) = 1 := angEta_eq_one
      ((show (-1:ℝ) ≤ 0 by norm_num).trans (div_nonneg hs (Real.sqrt_nonneg _)))
    change _ ≤ angChi r0 r * angEta (s/angB a r) * angF d σ r s Q
    rw [hχ,hη,one_mul,one_mul,angF]
    apply mul_le_mul hRatio _ (Real.exp_nonneg _) (by positivity)
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith only [hQθ]
  have hb1 : b ≤ 1 := min_le_left _ _
  have hbβ : b ≤ β := min_le_right _ _
  have hE : Real.sqrt b * jb u ≤ Real.exp ((β-16/K0^2)*‖u‖^2) := by
    have hleft : 0 ≤ Real.sqrt b*jb u := mul_nonneg (Real.sqrt_nonneg _) (jb_pos _).le
    apply (pow_le_pow_iff_left₀ hleft (Real.exp_nonneg _) (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow,Real.sq_sqrt hb.le,show jb u^2=1+‖u‖^2 by rw [jb,Real.sq_sqrt (by positivity)]]
    have h1 := Real.add_one_le_exp (2*((β-16/K0^2)*‖u‖^2))
    rw [pow_two (Real.exp ((β-16/K0^2)*‖u‖^2)),← Real.exp_add]
    rw [show (β-16/K0^2)*‖u‖^2+(β-16/K0^2)*‖u‖^2 = 2*((β-16/K0^2)*‖u‖^2) by ring]
    have h2 : b*‖u‖^2 ≤ 2*(β-16/K0^2)*‖u‖^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hbβ,hcoef]) (sq_nonneg _)
    nlinarith only [h1,h2,hb1]
  have hφE : L*(Real.sqrt b*jb u) ≤ Real.exp (β*‖u‖^2)*angPhi a d σ r0 z u := by
    refine (mul_le_mul_of_nonneg_left hE hL.le).trans ?_
    rw [show (β-16/K0^2)*‖u‖^2 = β*‖u‖^2 + (-(16/K0^2)*‖u‖^2) by ring,Real.exp_add]
    exact (show L*(Real.exp (β*‖u‖^2)*Real.exp (-(16/K0^2)*‖u‖^2)) =
      Real.exp (β*‖u‖^2)*(L*Real.exp (-(16/K0^2)*‖u‖^2)) by ring).le.trans
      (mul_le_mul_of_nonneg_left hφ (Real.exp_nonneg _))
  have hq := occ_qy_annulus_lower hr hh hrhi u
  refine (occ_inner_upper hh z u hrhi).trans ?_
  unfold occV
  change _ ≤ C1*h*qy r u*Real.exp (β*‖u‖^2)*angPhi a d σ r0 z u
  have hm : C1*M = 9 := div_mul_cancel₀ _ hM.ne'
  calc
    _ = (C1*h) * (((4:ℝ)^(-(1/16 : ℝ)))*qy h u * (L*(Real.sqrt b*jb u))) := by
      rw [← hm]
      unfold M
      ring
    _ ≤ (C1*h)*(qy r u*(Real.exp (β*‖u‖^2)*angPhi a d σ r0 z u)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hq hφE
        (mul_nonneg hL.le (mul_nonneg (Real.sqrt_nonneg _) (jb_pos _).le))
        (occ_qy_nonneg_mul_le r hr.le u).1) (by positivity)
    _ = _ := by ring


/-- Values of the spatial cutoff decrease as the radius grows. -/
private theorem occCut_antitone : Antitone occCut := by
  intro t₁ t₂ ht
  change Real.smoothTransition ((4-t₂)/2) ≤ Real.smoothTransition ((4-t₁)/2)
  exact Real.smoothTransition.monotone (by linarith only [ht])

private theorem occCut_deriv_nonpos (t : ℝ) : deriv occCut t ≤ 0 :=
  occCut_antitone.deriv_nonpos

/-- Uniform bound and support properties of the cutoff derivative. -/
theorem occCut_deriv_support_bound : ∃ C : ℝ, 0 ≤ C ∧
    (∀ t, |deriv occCut t| ≤ C) ∧ (∀ t, t < 2 ∨ 4 < t → deriv occCut t = 0) := by
  obtain ⟨⟨K,hK⟩,_⟩ := angEta_deriv_bdd
  have hKn : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  refine ⟨K/2,by positivity,?_,?_⟩
  · intro t
    have he : occCut = fun v => angEta (-v/2) := by
      funext v
      unfold occCut angEta
      congr 1
      ring
    have h : HasDerivAt (fun v : ℝ => -v/2) (-(1/2)) t := by
      have h0 : HasDerivAt (fun v : ℝ => -v/2) ((-1:ℝ)/2) t :=
        (hasDerivAt_id t).neg.div_const 2
      rwa [neg_div] at h0
    have hη : DifferentiableAt ℝ angEta (-t/2) := by
      unfold angEta
      have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
      have hd : DifferentiableAt ℝ Real.smoothTransition ((-t/2)+2) :=
        (hs.differentiable (by norm_num)).differentiableAt
      exact hd.comp (-t/2) ((hasDerivAt_id (-t/2)).add_const 2).differentiableAt
    have heval : deriv (fun v => angEta (-v/2)) t = deriv angEta (-t/2)*(-(1/2)) := by
      have ht : HasDerivAt (angEta ∘ fun v => -v/2)
          (deriv angEta (-t/2)*(-(1/2))) t := hη.hasDerivAt.comp t h
      exact ht.deriv
    rw [he,heval,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [hK (-t/2)]
  · intro t ht
    rcases ht with h|h
    · have he : occCut =ᶠ[𝓝 t] fun _ => (1:ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds h) (fun t ht => occCut_eq_one ht.le)
      rw [he.deriv_eq,deriv_const]
    · have he : occCut =ᶠ[𝓝 t] fun _ => (0:ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds h) (fun t ht => occCut_eq_zero ht.le)
      rw [he.deriv_eq,deriv_const]

/-- Away from zero, the spatial norm has the usual unit radial gradient. -/
private theorem occ_norm_hasGradient {z : Pos} (hz : z ≠ 0) :
    HasGradientAt (fun w : Pos => ‖w‖) ((‖z‖)⁻¹ • z) z := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have he : (fun w : Pos => ‖w‖) = fun w => (‖w‖^2)^(1/2 : ℝ) := by
    funext w
    rw [← Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _)]
  rw [he]
  have h0 : HasFDerivAt (fun w : Pos => ‖w‖^2) ((2 : ℝ) • innerSL ℝ z) z := by
    simpa only [two_smul] using (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h := h0.rpow_const (p := (1/2 : ℝ)) (Or.inl (sq_pos_of_pos hr).ne')
  apply hasGradientAt_iff_hasFDerivAt.mpr
  rw [map_smul]
  change HasFDerivAt _ ((‖z‖)⁻¹ • innerSL ℝ z) z
  have hp : ((‖z‖^2)^((1/2 : ℝ)-1)) = (‖z‖)⁻¹ := by
    rw [← Real.rpow_natCast ‖z‖ 2,← Real.rpow_mul hr.le]
    norm_num
    exact Real.rpow_neg_one _
  have hh : ((1/2 : ℝ) * (‖z‖^2)^((1/2 : ℝ)-1))*2 = ‖z‖⁻¹ := by rw [hp]; ring
  rw [smul_smul,hh] at h
  exact h

/-- Spatial transport of the cutoff, in the angular longitudinal
coordinate. -/
theorem occ_cut_transport (h : ℝ) {z : Pos} (hz : z ≠ 0) (u : Pos) :
    inner ℝ u (gradient (fun y => occCut (‖y‖/h)) z) =
      (inner ℝ z u / ‖z‖) / h * deriv occCut (‖z‖/h) := by
  let L := (toDual ℝ Pos) z
  have hD : HasFDerivAt (fun y : Pos => ‖y‖/h)
      (h⁻¹ • (‖z‖⁻¹ • L)) z := by
    have hd : HasFDerivAt (fun y : Pos => ‖y‖) (‖z‖⁻¹ • L) z := by
      simpa only [map_smul,L] using (occ_norm_hasGradient hz).hasFDerivAt
    simpa only [div_eq_mul_inv,mul_comm] using hd.const_mul h⁻¹
  have hd : DifferentiableAt ℝ occCut (‖z‖/h) := by
    unfold occCut
    have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
    have hst : DifferentiableAt ℝ Real.smoothTransition ((4-‖z‖/h)/2) :=
      (hs.differentiable (by norm_num)).differentiableAt
    exact hst.comp (‖z‖/h) (((hasDerivAt_id (‖z‖/h)).const_sub 4).div_const 2).differentiableAt
  have hc := hd.hasDerivAt.comp_hasFDerivAt z hD
  have hg : HasGradientAt (fun y : Pos => occCut (‖y‖/h))
      ((deriv occCut (‖z‖/h) * h⁻¹ * ‖z‖⁻¹) • z) z := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    rw [map_smul]
    change HasFDerivAt (occCut ∘ fun y : Pos => ‖y‖/h)
      ((deriv occCut (‖z‖/h) * h⁻¹ * ‖z‖⁻¹) • L) z
    simpa only [smul_smul,mul_assoc] using hc
  rw [hg.gradient,real_inner_smul_right,real_inner_comm u z]
  ring


/-- On the switching shell, the incoming cutoff scale is controlled
by the one-eighth power of the shell width. -/
private theorem occ_angB_annulus_le {a c h r : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hh : 0 < h) (hh1 : h ≤ 1) (hrlo : 2*h ≤ r) (hrhi : r ≤ 4*h)
    (ha' : a ≤ 2*c*h^(3/2 : ℝ)) :
    angB a r ≤ Real.sqrt (4*c+4) * h^(1/8 : ℝ) := by
  have hr : 0 < r := (show 0 < 2*h by positivity).trans_le hrlo
  have hb : 4*a/r ≤ 4*c*h^(1/4 : ℝ) := by
    calc
      _ ≤ (4*a)/(2*h) := div_le_div_of_nonneg_left (by positivity) (by positivity) hrlo
      _ ≤ (4*(2*c*h^(3/2 : ℝ)))/(2*h) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha' (by norm_num)) (by positivity)
      _ = 4*c*h^(1/2 : ℝ) := by
        have he : h^(3/2 : ℝ) = h^(1/2 : ℝ)*h := by
          rw [← Real.rpow_add_one hh.ne']; norm_num
        rw [he]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num))
        (by positivity)
  have hrp : r^(1/4 : ℝ) ≤ 4*h^(1/4 : ℝ) := by
    refine (Real.rpow_le_rpow hr.le hrhi (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hh.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (show (1:ℝ) ≤ 4 by norm_num)
      (show (1/4:ℝ) ≤ 1 by norm_num)) (Real.rpow_nonneg hh.le _)
  unfold angB angGamma
  have he : 2*(1/8 : ℝ) = 1/4 := by norm_num
  rw [he]
  refine (Real.sqrt_le_sqrt (show 4*a/r+r^(1/4 : ℝ) ≤ (4*c+4)*h^(1/4 : ℝ) by
    linarith only [hb,hrp])).trans_eq ?_
  rw [Real.sqrt_mul (by positivity),Real.sqrt_eq_rpow (x := h^(1/4 : ℝ)),
    ← Real.rpow_mul hh.le]
  norm_num

/-- The spatial cutoff error is favorable on the incoming side of the
switching annulus and is bounded by a gained power of the width on
the short outgoing strip. -/
theorem occ_transition_bound {c σ r0 K0 C1 β : ℝ}
    (hc : 0 ≤ c) (hσ : 0 < σ) (hC1 : 0 < C1) (hK0 : 0 < K0)
    (hdom : ∀ {a h : ℝ}, 0 ≤ a → 0 < h → h ≤ 1 → h ≤ r0/8 →
      ∀ z u : Pos, 2*h ≤ ‖z‖ → ‖z‖ ≤ 4*h →
      0 ≤ -inner ℝ z u / ‖z‖ → occU h z u ≤ occV a (K0*h) σ r0 C1 β h z u) :
    ∃ C > 0, ∀ {a h : ℝ}, 0 ≤ a → 0 < h → h ≤ 1 → h ≤ r0/8 →
      a ≤ 2*c*h^(3/2 : ℝ) → ∀ {z : Pos}, z ≠ 0 → ∀ u : Pos,
        max ((inner ℝ z u/‖z‖)/h*deriv occCut (‖z‖/h) *
          (occU h z u-occV a (K0*h) σ r0 C1 β h z u)) 0 ≤
          C*h^(1/16 : ℝ)*Real.exp (β*‖u‖^2) *
            (if ‖z‖ ≤ 4*h then 1 else 0) := by
  obtain ⟨D,hD,hDb,hDz⟩ := occCut_deriv_support_bound
  let L := Real.sqrt (4*c+4)
  let C := 2*L*D*C1+1
  have hL : 0 < L := by dsimp [L]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro a h ha hh hh1 hh0 ha' z hz u
  let r := ‖z‖
  let s := -inner ℝ z u/r
  let d := K0*h
  let U := occU h z u
  let V := occV a d σ r0 C1 β h z u
  let E := Real.exp (β*‖u‖^2)
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hd : d ≠ 0 := (mul_pos hK0 hh).ne'
  have ho : deriv occCut (r/h) ≤ 0 := occCut_deriv_nonpos _
  by_cases hrhi : r ≤ 4*h
  · rw [ite_eq_left hrhi,mul_one]
    have hCE : 0 ≤ C*h^(1/16 : ℝ)*E := by positivity
    by_cases hrlo : 2*h ≤ r
    · have hU : 0 ≤ U := by
        obtain ⟨hq,hqu⟩ := occ_qy_nonneg_mul_le h hh.le u
        have hi := (le_abs_self _).trans (abs_real_inner_le_norm z u)
        have hhj : (‖z‖*‖u‖)*qy h u ≤ r := by
          rw [mul_assoc]
          exact mul_le_of_le_one_right hr.le hqu
        have hij := (mul_le_mul_of_nonneg_right hi hq).trans hhj
        exact mul_nonneg (mul_nonneg (jb_pos _).le hq) (sub_nonneg.mpr
          (hij.trans (hrhi.trans (by linarith only [hh]))))
      have hφ := angPhi_mem (a := a) (r0 := r0) hσ.le hd z u hz
      have hV : 0 ≤ V := by
        unfold V occV
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC1.le hh.le)
          (occ_qy_nonneg_mul_le r hr.le u).1) (Real.exp_nonneg _)) hφ.1
      apply max_le _ hCE
      change ((inner ℝ z u/r)/h)*deriv occCut (r/h)*(U-V) ≤ C*h^(1/16:ℝ)*E
      rw [show inner ℝ z u/r = -s by unfold s; rw [neg_div,neg_neg]]
      by_cases hs : 0 ≤ s
      · have huv : U ≤ V := hdom ha hh hh1 hh0 z u hrlo hrhi hs
        have hδ : 0 ≤ (-s/h)*deriv occCut (r/h) :=
          mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hh.le) ho
        exact (mul_nonpos_of_nonneg_of_nonpos hδ (sub_nonpos.mpr huv)).trans hCE
      · have hs0 : s < 0 := lt_of_not_ge hs
        have hδ : (-s/h)*deriv occCut (r/h) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg (neg_nonneg.mpr hs0.le) hh.le) ho
        by_cases hη : s/angB a r ≤ -2
        · have he : angEta (s/angB a r) = 0 := by
            unfold angEta
            exact Real.smoothTransition.zero_of_nonpos (by linarith only [hη])
          have hv : V = 0 := by
            change C1*h*qy r u*E*(angChi r0 r * angEta (s/angB a r) *
              angF d σ r s (r^2*‖u‖^2-(inner ℝ z u)^2)) = 0
            simp [he]
          rw [hv,sub_zero]
          exact (mul_nonpos_of_nonpos_of_nonneg hδ hU).trans hCE
        · have hBa : 0 < angB a r := by
            unfold angB
            apply Real.sqrt_pos_of_pos
            exact add_pos_of_nonneg_of_pos (by positivity) (Real.rpow_pos_of_pos hr _)
          have hsa : -s ≤ 2*angB a r := by
            have h := (lt_div_iff₀ hBa).mp (lt_of_not_ge hη)
            linarith only [h]
          have hsal : -s ≤ 2*L*h^(1/8 : ℝ) := by
            refine hsa.trans ?_
            have h := occ_angB_annulus_le ha hc hh hh1 hrlo hrhi ha'
            linarith only [h]
          have habs : -(deriv occCut (r/h)) ≤ D := by
            simpa only [abs_of_nonpos ho] using hDb (r/h)
          have hVr : V ≤ C1*h*h^(-(1/16 : ℝ))*E := by
            have hqr := (occ_qy_le_scale hr u).trans
              (Real.rpow_le_rpow_of_nonpos hh (by linarith only [hrlo,hh]) (by norm_num))
            change C1*h*qy r u*E*angPhi a d σ r0 z u ≤ _
            refine (mul_le_of_le_one_right (show 0 ≤ C1*h*qy r u*E from
              mul_nonneg (mul_nonneg (mul_nonneg hC1.le hh.le)
                (occ_qy_nonneg_mul_le r hr.le u).1) (Real.exp_nonneg _)) hφ.2).trans ?_
            gcongr
          calc
            _ ≤ (-((-s/h)*deriv occCut (r/h)))*V := by
              have h := mul_nonpos_of_nonpos_of_nonneg hδ hU
              linarith only [h]
            _ = ((-s/h)*(-(deriv occCut (r/h))))*V := by ring
            _ ≤ ((2*L*h^(1/8 : ℝ)/h)*D)*(C1*h*h^(-(1/16 : ℝ))*E) := by
              have hx := div_le_div_of_nonneg_right hsal hh.le
              have h₀ : 0 ≤ -s/h := div_nonneg (neg_nonneg.mpr hs0.le) hh.le
              have hd₀ : 0 ≤ -(deriv occCut (r/h)) := neg_nonneg.mpr ho
              exact mul_le_mul (mul_le_mul hx habs hd₀ (by positivity)) hVr hV (by positivity)
            _ = 2*L*D*C1*h^(1/16 : ℝ)*E := by
              have he : h^(1/8 : ℝ)*h^(-(1/16 : ℝ)) = h^(1/16 : ℝ) := by
                rw [← Real.rpow_add hh]
                norm_num
              rw [← he]
              field_simp
            _ ≤ _ := by
              dsimp only [C]
              gcongr
              exact le_add_of_nonneg_right zero_le_one
    · have h0 : deriv occCut (r/h) = 0 := hDz _
        (Or.inl ((div_lt_iff₀ hh).2 (lt_of_not_ge hrlo)))
      change max ((inner ℝ z u/r)/h*deriv occCut (r/h)*(U-V)) 0 ≤ _
      rw [h0,mul_zero,zero_mul,max_self]
      exact hCE
  · rw [ite_eq_right hrhi,mul_zero]
    have he : deriv occCut (r/h) = 0 := hDz _
      (Or.inr ((lt_div_iff₀ hh).2 (lt_of_not_ge hrhi)))
    change max ((inner ℝ z u/r)/h*deriv occCut (r/h)*(U-V)) 0 ≤ _
    simp [he]


/-- A spatial factor contributes only its transport derivative to the
relative generator's product rule. -/
private theorem occ_pairOp_space_mul {ε a σ : ℝ} {χ : Pos → ℝ} {f : Pos → Pos → ℝ} {z u : Pos}
    (hχ : DifferentiableAt ℝ χ z) (hfz : DifferentiableAt ℝ (fun v => f v u) z)
    (hfu : ContDiffAt ℝ 2 (f z) u) :
    pairOp ε a σ (fun y v => χ y * f y v) z u =
      χ z * pairOp ε a σ f z u + inner ℝ u (gradient χ z) * f z u := by
  have h := occ_pairOp_mul ε a σ (fun y _ => χ y) f z u hχ hfz contDiffAt_const hfu
  rw [h]
  have he : pairOp ε a σ (fun y _ => χ y) z u = inner ℝ u (gradient χ z) := by
    unfold pairOp
    simp only [(hasGradientAt_const u (χ z)).gradient,InnerProductSpace.laplacian_const,
      Pi.zero_apply,inner_zero_right,mul_zero,add_zero]
  rw [he,(hasGradientAt_const u (χ z)).gradient,inner_zero_left,mul_zero,add_zero,mul_comm (f z u)]

/-- Local spatial and velocity smoothness of the inner profile. -/
private theorem occ_inner_local_smooth {h : ℝ} (hh : 0 < h) (z u : Pos) :
    DifferentiableAt ℝ (fun y => occU h y u) z ∧ ContDiffAt ℝ 2 (occU h z) u := by
  constructor
  · have hinner : DifferentiableAt ℝ (fun y => inner ℝ y u) z := by
      have he : (fun y => inner ℝ y u) = innerSL ℝ u := by
        funext v; exact real_inner_comm _ _
      rw [he]
      exact (innerSL ℝ u).differentiableAt
    have hm : DifferentiableAt ℝ (fun _ : Pos => jb u*qy h u) z := differentiableAt_const _
    have hn : DifferentiableAt ℝ (fun _ : Pos => 5*h) z := differentiableAt_const _
    exact hm.mul (hn.sub (hinner.mul (differentiableAt_const _)))
  · exact ((occ_jb_contDiffAt u).mul (occ_qy_contDiffAt hh u)).mul
      (contDiffAt_const.sub ((innerSL ℝ z).contDiff.contDiffAt.mul (occ_qy_contDiffAt hh u)))

/-- Local spatial and velocity smoothness of the outer profile. -/
private theorem occ_outer_local_smooth {a d σ r0 C1 β h : ℝ}
    (ha : 0 < a) (hd : d ≠ 0) (hσ : 0 < σ) (hr0 : 0 < r0) {z u : Pos} (hz : z ≠ 0) :
    DifferentiableAt ℝ (fun y => occV a d σ r0 C1 β h y u) z ∧
      ContDiffAt ℝ 2 (occV a d σ r0 C1 β h z) u := by
  have hF := angPhi_contDiffOn ha hσ hd hr0.ne'
  have hset : IsOpen {p : Phase | p.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have hΦ := (hF (z,u) (show z ≠ 0 from hz)).contDiffAt (hset.mem_nhds hz)
  have hr := norm_pos_iff.mpr hz
  constructor
  · have hq : DifferentiableAt ℝ (fun y => qy ‖y‖ u) z := by
      have hnr : ContDiffAt ℝ 1 (fun y : Pos => ‖y‖) z := contDiffAt_id.norm ℝ hz
      have hc0 : ContDiffAt ℝ 1 (fun _ : Pos => ‖u‖^2) z := contDiffAt_const
      have he := hc0.add (hnr.rpow_const_of_ne (p := 2*(1/16:ℝ)) hr.ne')
      have hpos : 0 < ‖u‖^2+‖z‖^(2*(1/16:ℝ)) :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.rpow_pos_of_pos hr _)
      exact (he.rpow_const_of_ne hpos.ne').differentiableAt (by norm_num)
    have hi : DifferentiableAt ℝ (fun y : Pos => y) z := differentiableAt_id
    have hc : DifferentiableAt ℝ (fun _ : Pos => u) z := differentiableAt_const u
    have hf := (hΦ.differentiableAt (by simp)).comp z (hi.prodMk hc)
    exact ((differentiableAt_const _).mul hq |>.mul (differentiableAt_const _)).mul hf
  · have hi : ContDiffAt ℝ 2 (fun v : Pos => v) u := contDiffAt_id
    have hc : ContDiffAt ℝ 2 (fun _ : Pos => z) u := contDiffAt_const
    have horder : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
    have hf := (hΦ.of_le horder).comp u (hc.prodMk hi)
    have he : ContDiffAt ℝ 2 (fun v : Pos => Real.exp (β*‖v‖^2)) u :=
      (contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt).exp
    exact ((contDiffAt_const.mul (occ_qy_contDiffAt hr u)).mul he).mul hf

/-- Generator decomposition for the glued occupation test. The sole
cutoff-derivative term is a spatial transport term. -/
theorem occ_pairOp_glue (ε : ℝ) {a d σ r0 C1 β h : ℝ}
    (ha : 0 < a) (hd : d ≠ 0) (hσ : 0 < σ) (hr0 : 0 < r0) (hh : 0 < h)
    {z u : Pos} (hz : z ≠ 0) :
    pairOp ε a σ (occPsi a d σ r0 C1 β h) z u =
      occCut (‖z‖/h) * pairOp ε a σ (occU h) z u +
      (1-occCut (‖z‖/h)) * pairOp ε a σ (occV a d σ r0 C1 β h) z u +
      ((inner ℝ z u/‖z‖)/h*deriv occCut (‖z‖/h)) *
        (occU h z u-occV a d σ r0 C1 β h z u) := by
  let χ := fun y : Pos => occCut (‖y‖/h)
  let χ' := fun y : Pos => 1-χ y
  let U := occU h
  let V := occV a d σ r0 C1 β h
  have hχc : ContDiffAt ℝ 1 χ z := by
    have hr : ContDiffAt ℝ 1 (fun y : Pos => ‖y‖) z := contDiffAt_id.norm ℝ hz
    have hB : ContDiffAt ℝ 1 (fun y : Pos => (4-‖y‖/h)/2) z :=
      (contDiffAt_const.sub (hr.div_const _)).div_const _
    unfold χ occCut
    exact (Real.smoothTransition.contDiff.contDiffAt : ContDiffAt ℝ 1 _ _).comp z hB
  have hχ := hχc.differentiableAt (by norm_num)
  have hχ' : DifferentiableAt ℝ χ' z := (differentiableAt_const _).sub hχ
  obtain ⟨huZ,huU⟩ := occ_inner_local_smooth hh z u
  have hvZ : DifferentiableAt ℝ (fun y => V y u) z :=
    (occ_outer_local_smooth (C1 := C1) (β := β) (h := h) ha hd hσ hr0 (u := u) hz).1
  have hvU : ContDiffAt ℝ 2 (V z) u :=
    (occ_outer_local_smooth (C1 := C1) (β := β) (h := h) ha hd hσ hr0 (u := u) hz).2
  let f := fun y v => χ y*U y v
  let g := fun y v => χ' y*V y v
  have hsum := occ_pairOp_add ε a σ f g z u (hχ.mul huZ) (hχ'.mul hvZ)
    (contDiffAt_const.mul huU) (contDiffAt_const.mul hvU)
  have hf := occ_pairOp_space_mul (ε := ε) (a := a) (σ := σ) hχ huZ huU
  have hg := occ_pairOp_space_mul (ε := ε) (a := a) (σ := σ) hχ' hvZ hvU
  change pairOp ε a σ (fun y v => f y v + g y v) z u = _
  rw [hsum]
  change pairOp ε a σ (fun y v => χ y* U y v) z u +
    pairOp ε a σ (fun y v => χ' y* V y v) z u = _
  rw [hf,hg]
  have hneg : gradient χ' z = -gradient χ z := by
    apply HasGradientAt.gradient
    apply hasGradientAt_iff_hasFDerivAt.mpr
    simpa only [map_neg] using hχ.hasGradientAt.hasFDerivAt.const_sub (1:ℝ)
  rw [hneg,inner_neg_right]
  have he := occ_cut_transport h hz u
  change inner ℝ u (gradient χ z) = _ at he
  rw [he]
  change χ z * pairOp ε a σ U z u + _ +
    (χ' z * pairOp ε a σ V z u + _) = χ z * pairOp ε a σ U z u +
      χ' z * pairOp ε a σ V z u + _ * (U z u - V z u)
  ring


/-- Exact mass scaling of the longitudinal strip profile. -/
private theorem occ_strip_mass :
    ∃ C ≥ 0, ∀ {r : ℝ}, 0 < r →
      (∫⁻ t : ℝ, ENNReal.ofReal (occStrip r t)) = ENNReal.ofReal (C*r^(1/16 : ℝ)) := by
  let f := fun t : ℝ => (1+|t|)^(-(2 : ℝ))
  have hfi : Integrable f := by
    simpa only [Real.norm_eq_abs,f] using (integrable_one_add_norm
      (E := ℝ) (r := 2) (by simp))
  have hf0 (t : ℝ) : 0 ≤ f t := Real.rpow_nonneg (by positivity) _
  refine ⟨∫ t, f t,integral_nonneg hf0,?_⟩
  intro r hr
  let w := r^(1/16 : ℝ)
  have hw : 0 < w := Real.rpow_pos_of_pos hr _
  have he (t : ℝ) : occStrip r t = f (w⁻¹*t) := by
    unfold occStrip f
    change (1+|t|/w)⁻¹^2 = (1+|w⁻¹*t|)^(-(2:ℝ))
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hw.le),
      show w⁻¹*|t|=|t|/w by rw [div_eq_mul_inv,mul_comm],
      Real.rpow_neg (by positivity),Real.rpow_two,inv_pow]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal (hfi.comp_mul_left' (inv_ne_zero hw.ne'))
    (Filter.Eventually.of_forall (fun t => hf0 (w⁻¹*t))),
    Measure.integral_comp_inv_mul_left,abs_of_pos hw,smul_eq_mul,mul_comm]

/-- Gaussian damping makes the polynomial longitudinal weight uniformly
bounded, so the narrow strip contributes its full width. -/
theorem occ_strip_gaussian {l0 : ℝ} (hl0 : 0 < l0) :
    ∃ C ≥ 0, ∀ {l r : ℝ}, l0 ≤ l → 0 < r →
      (∫⁻ t : ℝ, ENNReal.ofReal ((1+|t|)^(257/255 : ℝ) *
        Real.exp (-(l*t^2)/510) * (occStrip r t)^(256/255 : ℝ))) ≤
        ENNReal.ofReal (C*r^(1/16 : ℝ)) := by
  obtain ⟨M,hM,hMass⟩ := occ_strip_mass
  let α : ℝ := 257/255
  let κ := l0/510
  let K := Real.exp (α^2/(4*κ))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hK : 0 ≤ K := Real.exp_nonneg _
  refine ⟨K*M,mul_nonneg hK hM,?_⟩
  intro l r hl hr
  have hp (t : ℝ) : (1+|t|)^α * Real.exp (-(l*t^2)/510) ≤ K := by
    have h₁ : (1+|t|)^α ≤ Real.exp (α*|t|) := by
      have ht : 1+|t| ≤ Real.exp |t| := by linarith only [Real.add_one_le_exp |t|]
      refine (Real.rpow_le_rpow (by positivity) ht (by norm_num [α])).trans_eq ?_
      rw [← Real.exp_mul,mul_comm]
    have h₂ : α*|t| - κ*t^2 ≤ α^2/(4*κ) := by
      have he : α^2/(4*κ) - (α*|t|-κ*t^2) = (2*κ*|t|-α)^2/(4*κ) := by
        rw [← sq_abs t]
        field_simp
        ring
      have hpos : 0 ≤ (2*κ*|t|-α)^2/(4*κ) := by positivity
      linarith only [he,hpos]
    have h₃ : κ*t^2 ≤ l*t^2/510 := by
      dsimp [κ]
      have h := mul_le_mul_of_nonneg_right hl (sq_nonneg t)
      linarith only [h]
    refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [h₂,h₃])
  have hS (t : ℝ) : 0 ≤ occStrip r t ∧ occStrip r t ≤ 1 := by
    have hw : 0 < r^(1/16 : ℝ) := Real.rpow_pos_of_pos hr _
    have ht : 1 ≤ 1+|t|/r^(1/16 : ℝ) := le_add_of_nonneg_right
      (div_nonneg (abs_nonneg _) hw.le)
    have he : 0 < 1+|t|/r^(1/16 : ℝ) := one_pos.trans_le ht
    exact ⟨sq_nonneg _,pow_le_one₀ (inv_nonneg.mpr he.le)
      (inv_le_one_of_one_le₀ ht)⟩
  have hb (t : ℝ) : (1+|t|)^α * Real.exp (-(l*t^2)/510) *
      (occStrip r t)^(256/255 : ℝ) ≤ K*occStrip r t :=
    mul_le_mul (hp t) (Real.rpow_le_self_of_le_one (hS t).1 (hS t).2 (by norm_num))
      (Real.rpow_nonneg (hS t).1 _) hK
  refine (lintegral_mono (fun t => ENNReal.ofReal_le_ofReal (hb t))).trans_eq ?_
  simp_rw [ENNReal.ofReal_mul hK]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hMass hr,← ENNReal.ofReal_mul hK]
  congr 1
  ring


/-- The angular fiber integral with longitudinal localization gains
the width of the additional strip. -/
theorem occ_strip_fiber_bound {K l a d σ Cs : ℝ} (hK : 0 ≤ K) (hd : d ≠ 0) (hσ : 0 < σ)
    {z : Pos} (hz : z ≠ 0) (hr1 : ‖z‖ ≤ 1)
    (hE : Real.exp (l*a/(255*‖z‖)) ≤ Real.exp 1 * ‖z‖ ^ (-(1/255 : ℝ)))
    (hCs : (∫⁻ t : ℝ, ENNReal.ofReal ((1+|t|)^(257/255 : ℝ) *
      Real.exp (-(l*t^2)/510)*(occStrip ‖z‖ t)^(256/255 : ℝ))) ≤
      ENNReal.ofReal (Cs*‖z‖^(1/16 : ℝ))) :
    (∫⁻ u : Pos, ENNReal.ofReal (angWf K l a d σ ‖z‖ (-inner ℝ z u/‖z‖)
        (‖z‖^2*‖u‖^2-(inner ℝ z u)^2) *
        (occStrip ‖z‖ (-inner ℝ z u/‖z‖))^(256/255 : ℝ))) ≤
      ENNReal.ofReal (angKc K σ * (d^2)^(256/255 : ℝ) *
        ‖z‖ ^ (-(738/255 : ℝ)) * (Cs*‖z‖^(1/16 : ℝ))) := by
  let r := ‖z‖
  let p : ℝ := 256/255
  let F := fun u : Pos => ENNReal.ofReal (angWf K l a d σ r (-inner ℝ z u/r)
    (r^2*‖u‖^2-(inner ℝ z u)^2) * (occStrip r (-inner ℝ z u/r))^p)
  have hr : 0 < r := norm_pos_iff.mpr hz
  have he : ‖r⁻¹ • z‖ = 1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_cancel₀ hr.ne']
  obtain ⟨T,hT⟩ := exists_isometry_single (r⁻¹ • z) he
  have hs (t : ℝ) : occStrip r (-t) = occStrip r t := by simp [occStrip,abs_neg]
  have hm : Measurable F := by
    have hmW := measurable_angWf_u K l a d σ z
    have hmS : Measurable (fun u : Pos => (occStrip r (-inner ℝ z u/r))^p) := by
      unfold occStrip
      fun_prop
    exact (hmW.mul hmS).ennreal_ofReal
  have hFT : Measurable (fun v : Pos => F (T v)) := hm.comp T.continuous.measurable
  let κ := fun t : ℝ => r^2*p/(2*angTheta d σ r (-t))
  have hκ (t : ℝ) : 0 < κ t := by
    have hθ := angTheta_pos (s := -t) hr hσ.le hd
    change 0 < r^2*p/(2*angTheta d σ r (-t))
    dsimp only [p]
    positivity
  have hQ (t : ℝ) : 0 ≤ angQt K l a d σ r t :=
    angQt_nonneg hK hr hσ.le hd
  have hS (t : ℝ) : 0 ≤ (occStrip r t)^p := Real.rpow_nonneg (sq_nonneg _) _
  let A := angKc K σ * (d^2)^p * r^(-(738/255 : ℝ))
  have hA : 0 ≤ A := mul_nonneg
    (mul_nonneg (angKc_nonneg hK hσ) (Real.rpow_nonneg (sq_nonneg _) _))
    (Real.rpow_nonneg hr.le _)
  have hsT (t a₀ b₀ : ℝ) :
      -inner ℝ z (T (WithLp.toLp 2 ![t,a₀,b₀])) / r = -t := by
    rw [inner_T_coords hz T hT t a₀ b₀]
    field_simp; ring
  have hpoint (t : ℝ) (v : ℝ × ℝ) :
      F (T (WithLp.toLp 2 ![t,v.1,v.2])) = ENNReal.ofReal
        ((angQt K l a d σ r t * (occStrip r t)^p) *
          Real.exp (-κ t*(v.1^2+v.2^2))) := by
    dsimp only [F]
    rw [hsT,hs]
    have h := angWf_T_fiber hz T hT K l a d σ t v.1 v.2
    rw [hsT] at h
    rw [h]
    dsimp only [κ,p,r]
    ring_nf
  change (∫⁻ u, F u) ≤ _
  calc
    _ = ∫⁻ v : Pos, F (T v) := ((T.measurePreserving).lintegral_comp hm).symm
    _ = ∫⁻ t : ℝ, ENNReal.ofReal
        ((angQt K l a d σ r t * (occStrip r t)^p) * (Real.pi/κ t)) := by
      rw [lintegral_coords _ hFT]
      simp_rw [hpoint]
      apply lintegral_congr
      intro t
      have h0 := mul_nonneg (hQ t) (hS t)
      rw [lintegral_fiber_gauss h0 (hκ t),ENNReal.ofReal_mul h0]
    _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal
        (A * ((1+|t|)^(257/255 : ℝ) * Real.exp (-(l*t^2)/510) * (occStrip r t)^p)) := by
      apply lintegral_mono
      intro t
      apply ENNReal.ofReal_le_ofReal
      have he := angQt_mul_gauss hK hd hσ hr hr1 hE (t := t)
      convert mul_le_mul_of_nonneg_right he (hS t) using 1 <;>
        simp only [A,angKc,κ,p] <;> ring
    _ ≤ _ := by
      rw [lintegral_ofReal_const_mul hA]
      exact (mul_le_mul_right hCs _).trans_eq (ENNReal.ofReal_mul hA).symm


/-- Spatial support of the outer generator, outside the angular cutoff. -/
private theorem occ_outer_pairOp_zero (ε a d σ r0 C1 β h : ℝ) (hr0 : 0 < r0)
    (z u : Pos) (hz : r0 < ‖z‖) : pairOp ε a σ (occV a d σ r0 C1 β h) z u = 0 := by
  have h₁ : (fun y => occV a d σ r0 C1 β h y u) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
    exact by simp [occV,angPhi_eq_zero hr0 y u (le_of_lt hy)]
  have h₂ : (fun v => occV a d σ r0 C1 β h z v) = fun _ => (0 : ℝ) := by
    funext v
    simp [occV,angPhi_eq_zero hr0 z v hz.le]
  unfold pairOp
  rw [h₁.gradient_eq,h₂]
  simp only [(hasGradientAt_const z (0 : ℝ)).gradient,(hasGradientAt_const u (0 : ℝ)).gradient,
    InnerProductSpace.laplacian_const,Pi.zero_apply,inner_zero_right,mul_zero,add_zero]

/-- Scalar weight of the unlocalized inner diffusion and drift cost. -/
noncomputable def occGenInner (a σ h : ℝ) (z u : Pos) : ℝ :=
  if ‖z‖ ≤ 4*h then ((26+288*σ)*jb u*h^(1-(3/16 : ℝ)))*(1+a/‖z‖^2) else 0

/-- The inner source not absorbed by the transport term is restricted to
the low-velocity ball. -/
noncomputable def occGenLow (h : ℝ) (z u : Pos) : ℝ :=
  if ‖z‖ ≤ 4*h ∧ ‖u‖ ≤ h^(1/16 : ℝ) then (1/2 : ℝ)*jb u else 0

/-- Generator majorant for the cutoff transition. -/
noncomputable def occGenTransition (C β h : ℝ) (z u : Pos) : ℝ :=
  if ‖z‖ ≤ 4*h then C*h^(1/16 : ℝ)*Real.exp (β*‖u‖^2) else 0

/-- The angular generator majorant on the outer shell. -/
noncomputable def occGenOuter (C d σ r0 β h : ℝ) (z u : Pos) : ℝ :=
  if 2*h ≤ ‖z‖ ∧ ‖z‖ ≤ r0 then
    C*h*(1+|-inner ℝ z u/‖z‖|)*(jb u)^2*Real.exp (β*‖u‖^2) *
      angGbd d σ ‖z‖ (-inner ℝ z u/‖z‖) (‖z‖^2*‖u‖^2-(inner ℝ z u)^2) *
      occOuterWeight ‖z‖ (-inner ℝ z u/‖z‖)
  else 0

/-- Pointwise bound of the full generator residual by the four positive
envelopes to be integrated in the weighted norm. -/
theorem occ_generator_majorants {c σ r0 β : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (hr0 : 0 < r0) (hr01 : r0 ≤ 1) (hβ : 0 < β) :
    ∃ K0 C1 Ct Co : ℝ, 1 ≤ K0 ∧ 0 < C1 ∧ 0 < Ct ∧ 0 < Co ∧
      ∀ {a h : ℝ}, 0 < a → 0 < h → h ≤ 1 → h ≤ r0/8 → a ≤ 2*c*h^(3/2 : ℝ) →
      ∀ ε : ℝ, |ε| ≤ 1 → ∀ {z : Pos}, z ≠ 0 → ∀ u,
      max (pairOp ε a σ (occPsi a (K0*h) σ r0 C1 β h) z u +
        (1/2 : ℝ)*jb u*(if ‖z‖ ≤ 2*h then 1 else 0)) 0 ≤
        occGenInner a σ h z u + occGenLow h z u +
          occGenTransition Ct β h z u + occGenOuter Co (K0*h) σ r0 β h z u := by
  obtain ⟨K0,C1,hK0,hC1,hdom⟩ := occ_annulus_outer_dominates hσ hr0 hβ
  have hKp : 0 < K0 := zero_lt_one.trans_le hK0
  obtain ⟨Ct,hCt,hTrans⟩ := occ_transition_bound hc.le hσ hC1 hKp hdom
  obtain ⟨Co,hCo,hOuter⟩ := occ_outer_pairOp_le hc hσ hr0 hC1 hβ.le
  refine ⟨K0,C1,Ct,Co,hK0,hC1,hCt,hCo,?_⟩
  intro a h ha hh hh1 hh0 ha' ε hε z hz u
  let r := ‖z‖
  let d := K0*h
  let χ := occCut (r/h)
  let I := χ * pairOp ε a σ (occU h) z u + (1/2 : ℝ)*jb u*(if r ≤ 2*h then 1 else 0)
  let T := ((inner ℝ z u/r)/h*deriv occCut (r/h)) *
    (occU h z u - occV a d σ r0 C1 β h z u)
  let O := (1-χ)*pairOp ε a σ (occV a d σ r0 C1 β h) z u
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hd : d ≠ 0 := (mul_pos hKp hh).ne'
  have hχ : 0 ≤ χ := Real.smoothTransition.nonneg _
  have hχ1 : χ ≤ 1 := Real.smoothTransition.le_one _
  have hi : max I 0 ≤ occGenInner a σ h z u + occGenLow h z u := by
    by_cases hR : ‖z‖ ≤ 4*h
    · have he := occ_inner_generator_residual_le hε ha.le hσ.le hh hh1 z u hz hR
      by_cases huv : ‖u‖ ≤ h^(1/16 : ℝ)
      · simpa only [I,χ,r,occGenInner,occGenLow,ite_eq_left hR,ite_eq_left (And.intro hR huv),ite_eq_left huv,mul_one] using he
      · simpa only [I,χ,r,occGenInner,occGenLow,ite_eq_left hR,ite_eq_right (show ¬ (‖z‖ ≤ 4*h ∧ ‖u‖ ≤ h^(1/16 : ℝ)) from fun h => huv h.2),ite_eq_right huv,mul_zero] using he
    · have hc0 : χ = 0 := occCut_eq_zero ((le_div_iff₀ hh).2 (le_of_not_ge hR))
      have hR' : ¬ r ≤ 2*h := fun hr => hR (by linarith only [hr,hh])
      have hlo : ¬ (‖z‖ ≤ 4*h ∧ ‖u‖ ≤ h^(1/16 : ℝ)) := fun h => hR h.1
      simp only [I,hc0,ite_eq_right hR',zero_mul,mul_zero,add_zero,max_self,occGenInner,
        occGenLow,ite_eq_right hR,ite_eq_right hlo]
      exact le_rfl
  have ht : max T 0 ≤ occGenTransition Ct β h z u := by
    have he := hTrans ha.le hh hh1 hh0 ha' hz u
    by_cases hr' : r ≤ 4*h
    · simpa only [T,r,d,occGenTransition,ite_eq_left hr',mul_one] using he
    · simpa only [T,r,d,occGenTransition,ite_eq_right hr',mul_zero] using he
  have ho : max O 0 ≤ occGenOuter Co d σ r0 β h z u := by
    by_cases hlo : 2*h ≤ r
    · by_cases hhi : r ≤ r0
      · have hA : a ≤ 2*c*r^(3/2 : ℝ) :=
          ha'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh.le
            (by linarith only [hlo,hh]) (by norm_num)) (by positivity))
        have he := hOuter ha hd hh ε hε hz (hhi.trans hr01) hA u
        have hc' : 0 ≤ 1-χ := sub_nonneg.mpr hχ1
        have hc'' : 1-χ ≤ 1 := sub_le_self _ hχ
        have hmax : max O 0 ≤ max (pairOp ε a σ (occV a d σ r0 C1 β h) z u) 0 := by
          apply max_le _ (le_max_right _ _)
          exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hc').trans
            (mul_le_of_le_one_left (le_max_right _ _) hc'')
        exact hmax.trans (by simpa only [occGenOuter,ite_eq_left (show 2*h ≤ ‖z‖ ∧ ‖z‖ ≤ r0 from ⟨hlo,hhi⟩)] using he)
      · have he := occ_outer_pairOp_zero ε a d σ r0 C1 β h hr0 z u (lt_of_not_ge hhi)
        have hn : ¬ (2*h ≤ ‖z‖ ∧ ‖z‖ ≤ r0) := fun hh => hhi hh.2
        simp [O,he,occGenOuter,hn]
    · have hc : χ = 1 := occCut_eq_one ((div_le_iff₀ hh).2 (le_of_not_ge hlo))
      have hn : ¬ (2*h ≤ ‖z‖ ∧ ‖z‖ ≤ r0) := fun hh => hlo hh.1
      simp [O,hc,occGenOuter,hn]
  have hglue := occ_pairOp_glue ε (C1 := C1) (β := β) ha hd hσ hr0 hh (u := u) hz
  rw [hglue]
  have he : (χ*pairOp ε a σ (occU h) z u + O + T +
      (1/2 : ℝ)*jb u*(if r ≤ 2*h then 1 else 0)) = I + T + O := by unfold I; ring
  change max (χ*pairOp ε a σ (occU h) z u + O + T +
    (1/2 : ℝ)*jb u*(if r ≤ 2*h then 1 else 0)) 0 ≤ _
  rw [he]
  have hhmax : max (I+T+O) 0 ≤ max I 0 + max T 0 + max O 0 := by
    apply max_le _ (by positivity)
    exact add_le_add (add_le_add (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  exact hhmax.trans (add_le_add (add_le_add hi ht) ho)


/-- Weighted estimate for a separable inner-shell envelope. Spatial
powers and shrinking velocity supports enter as explicit exponents. -/
private theorem occ_weighted_separable {ε c lam0 A Cg α μ γ : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hc : 0 < c) (hl0 : 0 < lam0) (hcl : 2*c*lam0 ≤ 1)
    (hA : 0 ≤ A) (hCg : 0 ≤ Cg)
    (hμ : μ*(256/255 : ℝ) + 1/255 < 3)
    (hγ : 3*(256/255 : ℝ) ≤ α*(256/255 : ℝ) +
      (3-(μ*(256/255 : ℝ)+1/255)) + γ) :
    ∃ C > 0, ∀ (N : ℕ), 3 ≤ N → ∀ {h lam : ℝ}, 0 < h → h ≤ 1/4 →
      lam ∈ Icc (lam0/2) lam0 →
      ∀ (G : Pos → ℝ), Measurable G → (∀ u, 0 ≤ G u) →
      (∫⁻ u : Pos, ENNReal.ofReal ((G u)^(256/255 : ℝ)*Real.exp (-(lam0/2040)*‖u‖^2))) ≤
        ENNReal.ofReal (Cg*h^γ) →
      ∀ obs : Pos → Pos → ℝ,
        (∀ z u, ‖z‖ ≤ 4*h → |obs z u| ≤
          A*h^α*‖z‖^(-μ)*G u*Real.exp ((lam0/(8*256))*‖u‖^2)) →
        (∀ z u, 4*h < ‖z‖ → obs z u = 0) →
        starIntE ε (rStarE N ε) (2*c/N) lam obs ≤
          ENNReal.ofReal ((C*h^3)^(256/255 : ℝ)) := by
  let q : ℝ := 256/255
  let b := 3-(μ*q+1/255)
  let β := lam0/(8*256)
  let κ := lam0/2040
  let K := Real.exp 1 * A^q * (4*Real.pi*(5:ℝ)^b/b) * Cg
  have hq : 0 < q := by norm_num [q]
  have hb : 0 < b := sub_pos.mpr hμ
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨max 1 K,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro N hN h lam hh h4 hlam G hG hG0 hMass obs hobs hzero
  let S := {p : Phase | rStarE N ε ≤ ‖p.1‖}
  let Ball := Metric.ball (0:Pos) (5*h)
  let R := fun z : Pos => ENNReal.ofReal (‖z‖^(-(μ*q+1/255)))
  let V := fun u : Pos => ENNReal.ofReal ((G u)^q*Real.exp (-κ*‖u‖^2))
  let B := Real.exp 1*(A*h^α)^q
  let F := fun p : Phase => ENNReal.ofReal (|obs p.1 p.2|^q *
    Real.exp ((-ε * lam * (2*c/N) / ‖p.1‖ - lam*‖p.2‖^2/2)/255))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hl : 0 ≤ lam := by linarith [hlam.1]
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmin : 0 < rStarE N ε := by
    have hlN := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
    unfold rStarE VPFPChaos.Hierarchy.rStar
    split <;> positivity
  have hpt (p : Phase) (hp : p ∈ S) :
      F p ≤ ENNReal.ofReal B * (Ball.indicator R p.1 * V p.2) := by
    by_cases hz : ‖p.1‖ ≤ 4*h
    · have hr : 0 < ‖p.1‖ := hmin.trans_le hp
      have hb' : p.1 ∈ Ball := by
        change dist p.1 0 < 5*h
        rw [dist_zero_right]
        linarith only [hz,hh]
      rw [indicator_of_mem hb']
      let r := ‖p.1‖
      let x := ‖p.2‖^2
      have hObs := Real.rpow_le_rpow (abs_nonneg _) (hobs p.1 p.2 hz) hq.le
      have hm : 0 ≤ A*h^α := by positivity
      have hrpow : 0 ≤ r^(-μ) := Real.rpow_nonneg hr.le _
      have hgu := hG0 p.2
      change |obs p.1 p.2|^q ≤ (A*h^α*r^(-μ)*G p.2*Real.exp (β*x))^q at hObs
      rw [Real.mul_rpow (mul_nonneg (mul_nonneg hm hrpow) hgu) (Real.exp_nonneg _),
        Real.mul_rpow (mul_nonneg hm hrpow) hgu,Real.mul_rpow hm hrpow,
        ← Real.rpow_mul hr.le,← Real.exp_mul] at hObs
      have hRad := occ_signed_radial_weight hε hc hl hlam.2 hcl hN hp hr (by linarith only [hz,h4])
      have hVel : Real.exp (β*x*q + (-(lam*x)/510)) ≤ Real.exp (-κ*x) := by
        apply Real.exp_le_exp.mpr
        have h1 : lam0*x/2 ≤ lam*x := by
          have h := mul_le_mul_of_nonneg_right hlam.1 (sq_nonneg ‖p.2‖)
          simpa [x,div_mul_eq_mul_div] using h
        dsimp only [β,q,κ]
        linarith only [h1]
      have hest : |obs p.1 p.2|^q * Real.exp ((-ε*lam*(2*c/N)/r -lam*x/2)/255) ≤
          B * (r^(-(μ*q+1/255)) * ((G p.2)^q*Real.exp (-κ*x))) := by
        have he : (-ε*lam*(2*c/N)/r - lam*x/2)/255 =
            -ε*lam*(2*c/N)/(255*r) + (-(lam*x)/510) := by ring
        rw [he,Real.exp_add]
        refine (mul_le_mul_of_nonneg_right hObs (by positivity)).trans ?_
        calc
          _ = ((A*h^α)^q * r^(-μ*q)) * (G p.2)^q *
              (Real.exp (-ε*lam*(2*c/N)/(255*r)) * Real.exp (β*x*q + (-(lam*x)/510))) := by
            rw [Real.exp_add]
            ring
          _ ≤ ((A*h^α)^q * r^(-μ*q)) * (G p.2)^q *
              ((Real.exp 1 * r^(-(1/255 : ℝ)))*Real.exp (-κ*x)) := by gcongr
          _ = _ := by
            unfold B
            rw [show -(μ*q+1/255) = -μ*q+ -(1/255) by ring,Real.rpow_add hr]
            ring
      dsimp only [F,R,V]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),← ENNReal.ofReal_mul hB]
      exact ENNReal.ofReal_le_ofReal hest
    · have hz' : obs p.1 p.2 = 0 := hzero _ _ (lt_of_not_ge hz)
      dsimp only [F]
      rw [hz',abs_zero,Real.zero_rpow hq.ne',zero_mul,ENNReal.ofReal_zero]
      exact bot_le
  have hS : MeasurableSet S := measurableSet_le measurable_const (measurable_norm.comp measurable_fst)
  have hR : Measurable R := (measurable_norm.pow_const _).ennreal_ofReal
  have hV : Measurable V := ((hG.pow_const q).mul
    (Real.measurable_exp.comp (measurable_const.mul (measurable_norm.pow_const 2)))).ennreal_ofReal
  have hRv : Measurable (fun p : Phase => Ball.indicator R p.1*V p.2) :=
    ((hR.indicator measurableSet_ball).comp measurable_fst).mul (hV.comp measurable_snd)
  change (∫⁻ p in S, F p) ≤ _
  refine (setLIntegral_mono' hS hpt).trans ((setLIntegral_le_lintegral S _).trans ?_)
  rw [lintegral_const_mul _ hRv,Measure.volume_eq_prod,
    lintegral_prod_mul (hR.indicator measurableSet_ball).aemeasurable hV.aemeasurable,
    lintegral_indicator measurableSet_ball]
  have hRad : (∫⁻ z in Ball, R z) = ENNReal.ofReal (4*Real.pi*(5*h)^b/b) :=
    occ_lintegral_radial hμ (by positivity)
  rw [hRad]
  have hpt := mul_le_mul_right (mul_le_mul_right hMass
    (ENNReal.ofReal (4*Real.pi*(5*h)^b/b))) (ENNReal.ofReal B)
  refine hpt.trans ?_
  rw [← ENNReal.ofReal_mul (show 0 ≤ 4*Real.pi*(5*h)^b/b by positivity),← ENNReal.ofReal_mul hB]
  have hscale : B*((4*Real.pi*(5*h)^b/b)*(Cg*h^γ)) ≤ K*(h^3)^q := by
    have he : B*((4*Real.pi*(5*h)^b/b)*(Cg*h^γ)) = K*h^(α*q+b+γ) := by
      unfold B K
      rw [Real.mul_rpow hA (Real.rpow_nonneg hh.le _),← Real.rpow_mul hh.le,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) hh.le,Real.rpow_add hh,Real.rpow_add hh]
      ring
    rw [he,← Real.rpow_natCast_mul hh.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh
      (h4.trans (by norm_num)) hγ) hK
  exact (ENNReal.ofReal_le_ofReal hscale).trans (final_const_le (pow_nonneg hh.le _))


private theorem occ_generator_inner_star {ε c σ lam0 : ℝ}
    (he : ε = 1 ∨ ε = -1) (hc : 0 < c) (hσ : 0 ≤ σ)
    (hl0 : 0 < lam0) (hcl : 2*c*lam0 ≤ 1) :
    ∃ C > 0, ∀ (N : ℕ), 3 ≤ N → ∀ {h lam : ℝ}, 0 < h → h ≤ 1/4 →
      bR N ≤ h → lam ∈ Icc (lam0/2) lam0 →
      starIntE ε (rStarE N ε) (2*c/N) lam (occGenInner (2*c/N) σ h) ≤
        ENNReal.ofReal ((C*h^3)^(256/255 : ℝ)) := by
  let β := lam0/(8*256)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  let B := 26+288*σ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨Cg,hCg,hG⟩ := occ_lintegral_jb_gauss
    (show 0 < lam0/2040 by positivity)
  obtain ⟨C₁,hC₁,H₁⟩ := occ_weighted_separable (α := 13/16) (μ := 0) (γ := 0)
    he hc hl0 hcl hB hCg.le (by norm_num) (by norm_num)
  obtain ⟨C₂,hC₂,H₂⟩ := occ_weighted_separable (α := 37/16) (μ := 2) (γ := 0)
    he hc hl0 hcl (show 0 ≤ B*(2*c) by positivity) hCg.le (by norm_num) (by norm_num)
  let K := (2:ℝ)^(256/255 : ℝ)*(C₁^(256/255 : ℝ)+C₂^(256/255 : ℝ))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨max 1 K,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro N hN h lam hh h4 hR hlam
  let a := 2*c/(N : ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' := occ_force_strength_le hc.le (show 0 < N by omega) hR
  let F := fun z u : Pos => if ‖z‖ ≤ 4*h then B*jb u*h^(13/16 : ℝ) else 0
  let H := fun z u : Pos => F z u*(a/‖z‖^2)
  have hj (u : Pos) : 0 ≤ jb u := Real.sqrt_nonneg _
  have hjm : Measurable jb := by
    change Measurable (fun u : Pos => Real.sqrt (1+‖u‖^2))
    fun_prop
  have hMass : (∫⁻ u : Pos, ENNReal.ofReal ((jb u)^(256/255 : ℝ)*
      Real.exp (-(lam0/2040)*‖u‖^2))) ≤ ENNReal.ofReal (Cg*h^(0:ℝ)) := by
    simpa only [Real.rpow_zero,mul_one] using hG
  have hE (u : Pos) : 1 ≤ Real.exp (β*‖u‖^2) := Real.one_le_exp (by positivity)
  have hF := H₁ N hN hh h4 hlam jb hjm hj hMass F (by
    intro z u hz
    have := hj u
    dsimp only [F]
    rw [ite_eq_left hz,abs_of_nonneg (by positivity),neg_zero,Real.rpow_zero,mul_one]
    calc
      B*jb u*h^(13/16 : ℝ) = B*h^(13/16 : ℝ)*jb u := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (hE u))
    (fun z u hz => by simp [F,not_le.mpr hz])
  have hH := H₂ N hN hh h4 hlam jb hjm hj hMass H (by
    intro z u hz
    have := hj u
    dsimp only [H,F]
    rw [ite_eq_left hz,abs_of_nonneg (by positivity)]
    have hr : ‖z‖^(-(2:ℝ)) = (‖z‖^2)⁻¹ := by
      rw [Real.rpow_neg (norm_nonneg _)]
      norm_num
    rw [hr]
    calc
      B*jb u*h^(13/16 : ℝ)*(a/‖z‖^2)
        ≤ B*jb u*h^(13/16 : ℝ)*(2*c*h^(3/2 : ℝ)/‖z‖^2) := by
            gcongr
      _ = B*(2*c)*h^(37/16 : ℝ)*(‖z‖^2)⁻¹*jb u := by
        rw [show (37/16 : ℝ) = 13/16+3/2 by norm_num, Real.rpow_add hh]
        simp only [div_eq_mul_inv]
        ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (hE u))
    (fun z u hz => by simp [H,F,not_le.mpr hz])
  have hFm : Measurable (fun p : Phase => F p.1 p.2) := by
    exact Measurable.ite (measurableSet_le (measurable_norm.comp measurable_fst) measurable_const)
      ((measurable_const.mul (hjm.comp measurable_snd)).mul measurable_const) measurable_const
  have hEq (z u : Pos) : occGenInner a σ h z u = F z u + H z u := by
    by_cases hz : ‖z‖ ≤ 4*h
    · simp only [occGenInner,F,H,ite_eq_left hz,show (1-(3/16:ℝ)) = 13/16 by norm_num,B]
      ring
    · simp [occGenInner,F,H,hz]
  change starIntE ε (rStarE N ε) a lam (occGenInner a σ h) ≤ _
  have hfun : occGenInner a σ h = fun z u => F z u + H z u := funext fun z => funext (hEq z)
  rw [hfun]
  refine (occ_starIntE_add _ _ _ _ F H hFm).trans ?_
  refine (mul_le_mul_right (add_le_add hF hH) _).trans ?_
  have eq : ENNReal.ofReal ((2:ℝ)^(256/255 : ℝ)) *
      (ENNReal.ofReal ((C₁*h^3)^(256/255 : ℝ))+
       ENNReal.ofReal ((C₂*h^3)^(256/255 : ℝ))) =
      ENNReal.ofReal (K*(h^3)^(256/255 : ℝ)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow hC₁.le (by positivity),Real.mul_rpow hC₂.le (by positivity)]
    dsimp [K]
    ring
  rw [eq, Real.mul_rpow (le_trans zero_le_one (le_max_left _ _)) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (le_max_right 1 K).trans (by
    conv_lhs => rw [← Real.rpow_one (max 1 K)]
    exact Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by norm_num))


private theorem occ_generator_transition_star {ε c lam0 Ct : ℝ}
    (he : ε = 1 ∨ ε = -1) (hc : 0 < c) (hl0 : 0 < lam0)
    (hcl : 2*c*lam0 ≤ 1) (hCt : 0 ≤ Ct) :
    ∃ C > 0, ∀ (N : ℕ), 3 ≤ N → ∀ {h lam : ℝ}, 0 < h → h ≤ 1/4 →
      lam ∈ Icc (lam0/2) lam0 →
      starIntE ε (rStarE N ε) (2*c/N) lam
        (occGenTransition Ct (lam0/(8*256)) h) ≤
        ENNReal.ofReal ((C*h^3)^(256/255 : ℝ)) := by
  let κ := lam0/2040
  have hk : 0 < κ := by dsimp [κ]; positivity
  let Cg := Real.sqrt (Real.pi/κ)*(Real.pi/κ)
  have hCg : 0 ≤ Cg := by dsimp [Cg]; positivity
  obtain ⟨C,hC,H⟩ := occ_weighted_separable (α := 1/16) (μ := 0) (γ := 0)
    he hc hl0 hcl hCt hCg (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro N hN h lam hh h4 hlam
  apply H N hN hh h4 hlam (fun _ => 1) measurable_const (fun _ => zero_le_one)
  · simpa only [one_rpow,one_mul,Real.rpow_zero,mul_one] using
      (le_of_eq (occ_lintegral_gauss3 hk))
  · intro z u hz
    rw [occGenTransition,ite_eq_left hz,abs_of_nonneg (by positivity),neg_zero,
      Real.rpow_zero,mul_one,mul_one]
  · intro z u hz
    simp [occGenTransition,not_le.mpr hz]

private theorem occ_generator_low_star {ε c lam0 : ℝ}
    (he : ε = 1 ∨ ε = -1) (hc : 0 < c) (hl0 : 0 < lam0)
    (hcl : 2*c*lam0 ≤ 1) :
    ∃ C > 0, ∀ (N : ℕ), 3 ≤ N → ∀ {h lam : ℝ}, 0 < h → h ≤ 1/4 →
      lam ∈ Icc (lam0/2) lam0 →
      starIntE ε (rStarE N ε) (2*c/N) lam (occGenLow h) ≤
        ENNReal.ofReal ((C*h^3)^(256/255 : ℝ)) := by
  let β := lam0/(8*256)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  let κ := lam0/2040
  have hk : 0 < κ := by dsimp [κ]; positivity
  let v := volume (Metric.ball (0:Pos) 1)
  have hv : v ≠ ⊤ := measure_ball_lt_top.ne
  let Cg := 32*v.toReal
  have hCg : 0 ≤ Cg := by dsimp [Cg]; positivity
  obtain ⟨C,hC,H⟩ := occ_weighted_separable (α := 0) (μ := 0) (γ := 3/16)
    he hc hl0 hcl (show 0 ≤ (1/2:ℝ) by norm_num) hCg (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro N hN h lam hh h4 hlam
  let R := h^(1/16 : ℝ)
  have hRp : 0 < R := Real.rpow_pos_of_pos hh _
  have hR1 : R ≤ 1 := Real.rpow_le_one hh.le (h4.trans (by norm_num)) (by norm_num)
  let G := fun u : Pos => if ‖u‖ ≤ R then jb u else 0
  have hm : Measurable G := Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (show Measurable jb by unfold jb; fun_prop) measurable_const
  have hG (u : Pos) : 0 ≤ G u := by
    unfold G
    split
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  apply H N hN hh h4 hlam G hm hG
  · let Ball := Metric.ball (0:Pos) (2*R)
    have hb (u : Pos) :
        ENNReal.ofReal ((G u)^(256/255 : ℝ)*Real.exp (-κ*‖u‖^2)) ≤
          Ball.indicator (fun _ => (4 : ℝ≥0∞)) u := by
      by_cases hu : ‖u‖ ≤ R
      · rw [indicator_of_mem (show u ∈ Ball by
          change dist u 0 < 2*R
          rw [dist_zero_right]
          linarith only [hu,hRp])]
        have hj : jb u ≤ 2 := by
          unfold jb
          apply (Real.sqrt_le_iff).2
          constructor
          · norm_num
          · nlinarith [norm_nonneg u,hu.trans hR1]
        have hq := (Real.rpow_le_rpow (Real.sqrt_nonneg _) hj
          (by norm_num : (0:ℝ) ≤ 256/255)).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
            (by norm_num : (256/255:ℝ) ≤ (2:ℕ)))
        dsimp only [G]
        rw [ite_eq_left hu]
        have hp : jb u ^ (256/255 : ℝ) ≤ 4 := by
          simpa only [jb,Real.rpow_natCast,show (2:ℝ)^2 = 4 by norm_num] using hq
        have hp0 : 0 ≤ jb u ^ (256/255 : ℝ) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
        have hn : -κ*‖u‖^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (sq_nonneg _)
        exact (ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right hp0
          (Real.exp_le_one_iff.mpr hn)).trans hp)).trans
          (by norm_num)
      · simp [G,hu,Real.zero_rpow (by norm_num : (256/255:ℝ) ≠ 0)]
    refine (lintegral_mono hb).trans_eq ?_
    rw [lintegral_indicator measurableSet_ball,lintegral_const,Measure.restrict_apply_univ]
    rw [Measure.addHaar_ball volume (0:Pos) (show 0 ≤ 2*R by positivity), finrank_euclideanSpace_fin]
    have hVr : ENNReal.ofReal (v.toReal) = v := ENNReal.ofReal_toReal hv
    change (4:ℝ≥0∞)*(ENNReal.ofReal ((2*R)^3)*v) = _
    rw [← hVr, ← ENNReal.ofReal_mul (by positivity)]
    have h4e : (4:ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    rw [h4e,← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    dsimp only [Cg,R]
    rw [mul_pow,show (h^(1/16 : ℝ))^3 = h^(3/16 : ℝ) by
      rw [← Real.rpow_natCast,← Real.rpow_mul hh.le]
      norm_num]
    ring
  · intro z u hz
    rw [Real.rpow_zero,neg_zero,Real.rpow_zero,mul_one,mul_one]
    by_cases hu : ‖u‖ ≤ R
    · dsimp only [G]
      have hj : 0 ≤ jb u := Real.sqrt_nonneg _
      rw [ite_eq_left hu,occGenLow,ite_eq_left (show ‖z‖ ≤ 4*h ∧ ‖u‖ ≤ h^(1/16:ℝ) from ⟨hz,hu⟩),
        abs_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by change 0 ≤ β*‖u‖^2; positivity))
    · dsimp only [G]
      rw [ite_eq_right hu,occGenLow,ite_eq_right (show ¬ (‖z‖ ≤ 4*h ∧ ‖u‖ ≤ h^(1/16:ℝ)) from fun hx => hu hx.2)]
      simp
  · intro z u hz
    exact ite_eq_right (fun hx => (not_le.mpr hz) hx.1)

/-- Extra radial weight for the broad generator term: its power is still integrable. -/
private theorem occ_gen_bulk_integral {σ lam0 r0 : ℝ} (hσ : 0 < σ) (hl0 : 0 < lam0)
    (hr0 : 0 < r0) (hr01 : r0 ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K l a d rlow : ℝ}, 0 ≤ K → d ≠ 0 → 0 < rlow →
      lam0/2 ≤ l →
      (∀ r ∈ Icc rlow r0, Real.exp (l*a/(255*r)) ≤ Real.exp 1 * r ^ (-(1/255 : ℝ))) →
      (∫⁻ p : Phase, ENNReal.ofReal (‖p.1‖^(-(16/255 : ℝ))) * angBq K l a d σ rlow r0 p.1 p.2) ≤
        ENNReal.ofReal (C * (K*d^2) ^ (256/255 : ℝ)) := by
  obtain ⟨Cs,hCs,hCsb⟩ := lintegral_s_finite hl0
  let R := 4 * Real.pi * (2*r0) ^ (3 - (754/255 : ℝ)) / (3 - (754/255 : ℝ))
  let C := angKc 1 σ * Cs * R
  have hR : 0 ≤ R := by
    dsimp only [R]
    exact div_nonneg (by positivity) (by norm_num)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (angKc_nonneg zero_le_one hσ) hCs) hR
  refine ⟨C,hC,?_⟩
  intro K l a d rlow hK hd hrl hl hw
  let f := fun p : Phase => angBq K l a d σ rlow r0 p.1 p.2
  let A := angKc K σ * (d^2)^(256/255 : ℝ) * Cs
  let B := Metric.ball (0 : Pos) (2*r0)
  have hA : 0 ≤ A := mul_nonneg
    (mul_nonneg (angKc_nonneg hK hσ) (Real.rpow_nonneg (sq_nonneg _) _)) hCs
  have hn (z : Pos) : (∫⁻ u, ENNReal.ofReal (‖z‖^(-(16/255 : ℝ))) * f (z,u)) ≤ B.indicator
      (fun w => ENNReal.ofReal (A * ‖w‖^(-(754/255 : ℝ)))) z := by
    by_cases hz : rlow ≤ ‖z‖ ∧ ‖z‖ ≤ r0
    · have hzn : z ≠ 0 := norm_pos_iff.mp (hrl.trans_le hz.1)
      have hzb : z ∈ B := by
        change dist z 0 < 2*r0
        rw [dist_zero_right]; linarith only [hz.2,hr0]
      rw [indicator_of_mem hzb]
      have hfe (u : Pos) : f (z,u) = ENNReal.ofReal
          (angWf K l a d σ ‖z‖ (-inner ℝ z u / ‖z‖)
            (‖z‖^2 * ‖u‖^2 - (inner ℝ z u)^2)) := by
        exact ite_eq_left hz
      simp_rw [hfe]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (inner_u_bound hK hd hσ (hCsb l hl) hzn (hz.2.trans hr01)
        (hw _ hz)) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
      congr 1
      have he : ‖z‖ ^ (-(16/255 : ℝ)) * ‖z‖ ^ (-(738/255 : ℝ)) =
          ‖z‖ ^ (-(754/255 : ℝ)) := by rw [← Real.rpow_add (norm_pos_iff.mpr hzn)]; norm_num
      rw [← he]
      unfold A angKc
      ring
    · have hzero (u : Pos) : f (z,u) = 0 := ite_eq_right hz
      simp_rw [hzero,mul_zero,lintegral_zero]
      exact bot_le
  let F := fun p : Phase => ENNReal.ofReal (‖p.1‖^(-(16/255 : ℝ))) * f p
  have hfm : Measurable F := ((measurable_norm.comp measurable_fst).pow_const
    (-(16/255 : ℝ))).ennreal_ofReal.mul (measurable_angBq K l a d σ rlow r0)
  change (∫⁻ p, F p) ≤ _
  rw [Measure.volume_eq_prod,lintegral_prod _ hfm.aemeasurable]
  refine (lintegral_mono hn).trans_eq ?_
  rw [lintegral_indicator measurableSet_ball]
  simp_rw [ENNReal.ofReal_mul hA]
  have hm : Measurable (fun z : Pos => ENNReal.ofReal (‖z‖ ^ (-(754/255 : ℝ)))) :=
    (measurable_norm.pow_const _).ennreal_ofReal
  rw [lintegral_const_mul _ hm,occ_lintegral_radial (by norm_num) (by positivity : 0 < 2*r0)]
  change ENNReal.ofReal A * ENNReal.ofReal R = _
  rw [← ENNReal.ofReal_mul hA,Real.mul_rpow hK (sq_nonneg _)]
  congr 1
  unfold A C angKc
  rw [Real.one_rpow,one_mul]
  ring

/-- Extra radial weight for the narrow generator term: its power is still integrable. -/
private theorem occ_gen_strip_integral {σ lam0 r0 : ℝ} (hσ : 0 < σ) (hl0 : 0 < lam0)
    (hr0 : 0 < r0) (hr01 : r0 ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K l a d rlow : ℝ}, 0 ≤ K → d ≠ 0 → 0 < rlow →
      lam0/2 ≤ l →
      (∀ r ∈ Icc rlow r0, Real.exp (l*a/(255*r)) ≤ Real.exp 1 * r ^ (-(1/255 : ℝ))) →
      (∫⁻ p : Phase, ENNReal.ofReal (‖p.1‖^(-(32/255 : ℝ))) * angBq K l a d σ rlow r0 p.1 p.2 * ENNReal.ofReal ((occStrip ‖p.1‖ (-inner ℝ p.1 p.2/‖p.1‖))^(256/255 : ℝ))) ≤
        ENNReal.ofReal (C * (K*d^2) ^ (256/255 : ℝ)) := by
  obtain ⟨Cs,hCs,hCsb⟩ := occ_strip_gaussian (half_pos hl0)
  let R := 4 * Real.pi * (2*r0) ^ (3 - (770/255-1/16 : ℝ)) / (3 - (770/255-1/16 : ℝ))
  let C := angKc 1 σ * Cs * R
  have hR : 0 ≤ R := by
    dsimp only [R]
    exact div_nonneg (by positivity) (by norm_num)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (angKc_nonneg zero_le_one hσ) hCs) hR
  refine ⟨C,hC,?_⟩
  intro K l a d rlow hK hd hrl hl hw
  let f := fun p : Phase => angBq K l a d σ rlow r0 p.1 p.2 *
    ENNReal.ofReal ((occStrip ‖p.1‖ (-inner ℝ p.1 p.2/‖p.1‖))^(256/255 : ℝ))
  let A := angKc K σ * (d^2)^(256/255 : ℝ) * Cs
  let B := Metric.ball (0 : Pos) (2*r0)
  have hA : 0 ≤ A := mul_nonneg
    (mul_nonneg (angKc_nonneg hK hσ) (Real.rpow_nonneg (sq_nonneg _) _)) hCs
  have hn (z : Pos) : (∫⁻ u, ENNReal.ofReal (‖z‖^(-(32/255 : ℝ))) * f (z,u)) ≤ B.indicator
      (fun w => ENNReal.ofReal (A * ‖w‖^(-(770/255-1/16 : ℝ)))) z := by
    by_cases hz : rlow ≤ ‖z‖ ∧ ‖z‖ ≤ r0
    · have hzn : z ≠ 0 := norm_pos_iff.mp (hrl.trans_le hz.1)
      have hzb : z ∈ B := by
        change dist z 0 < 2*r0
        rw [dist_zero_right]; linarith only [hz.2,hr0]
      rw [indicator_of_mem hzb]
      have hfe (u : Pos) : f (z,u) = ENNReal.ofReal
          (angWf K l a d σ ‖z‖ (-inner ℝ z u / ‖z‖)
            (‖z‖^2 * ‖u‖^2 - (inner ℝ z u)^2) *
            (occStrip ‖z‖ (-inner ℝ z u/‖z‖))^(256/255 : ℝ)) := by
        dsimp only [f]
        rw [angBq,ite_eq_left hz,← ENNReal.ofReal_mul]
        have hΘ := angTheta_pos (s := -inner ℝ z u / ‖z‖) (norm_pos_iff.mpr hzn) hσ.le hd
        unfold angWf
        positivity
      simp_rw [hfe]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (occ_strip_fiber_bound hK hd hσ hzn (hz.2.trans hr01)
        (hw _ hz) (hCsb hl (norm_pos_iff.mpr hzn))) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
      congr 1
      have he : ‖z‖ ^ (-(32/255 : ℝ)) * ‖z‖ ^ (-(738/255 : ℝ)) * ‖z‖^(1/16 : ℝ) =
          ‖z‖ ^ (-(770/255-1/16 : ℝ)) := by rw [← Real.rpow_add (norm_pos_iff.mpr hzn),← Real.rpow_add (norm_pos_iff.mpr hzn)]; norm_num
      rw [← he]
      unfold A angKc
      ring
    · have hzero (u : Pos) : f (z,u) = 0 := by
        dsimp only [f]
        rw [angBq,ite_eq_right hz,zero_mul]
      simp_rw [hzero,mul_zero,lintegral_zero]
      exact bot_le
  let F := fun p : Phase => ENNReal.ofReal (‖p.1‖^(-(32/255 : ℝ))) * f p
  have hmS : Measurable (fun p : Phase => (occStrip ‖p.1‖ (-inner ℝ p.1 p.2/‖p.1‖))^(256/255 : ℝ)) := by
    unfold occStrip
    fun_prop
  have hfm : Measurable F := ((measurable_norm.comp measurable_fst).pow_const
    (-(32/255 : ℝ))).ennreal_ofReal.mul
    ((measurable_angBq K l a d σ rlow r0).mul hmS.ennreal_ofReal)
  simp_rw [mul_assoc]
  change (∫⁻ p, F p) ≤ _
  rw [Measure.volume_eq_prod,lintegral_prod _ hfm.aemeasurable]
  refine (lintegral_mono hn).trans_eq ?_
  rw [lintegral_indicator measurableSet_ball]
  simp_rw [ENNReal.ofReal_mul hA]
  have hm : Measurable (fun z : Pos => ENNReal.ofReal (‖z‖ ^ (-(770/255-1/16 : ℝ)))) :=
    (measurable_norm.pow_const _).ennreal_ofReal
  rw [lintegral_const_mul _ hm,occ_lintegral_radial (by norm_num) (by positivity : 0 < 2*r0)]
  change ENNReal.ofReal A * ENNReal.ofReal R = _
  rw [← ENNReal.ofReal_mul hA,Real.mul_rpow hK (sq_nonneg _)]
  congr 1
  unfold A C angKc
  rw [Real.one_rpow,one_mul]
  ring


private noncomputable def occWing (strip : Bool) (C d σ r0 β h : ℝ) (z u : Pos) : ℝ :=
  if 2*h ≤ ‖z‖ ∧ ‖z‖ ≤ r0 then
    C*h*(1+|-inner ℝ z u/‖z‖|)*(jb u)^2*Real.exp (β*‖u‖^2) *
      angGbd d σ ‖z‖ (-inner ℝ z u/‖z‖) (‖z‖^2*‖u‖^2-(inner ℝ z u)^2) *
      (if strip then ‖z‖⁻¹*occStrip ‖z‖ (-inner ℝ z u/‖z‖) else ‖z‖^(-(15/16 : ℝ)))
  else 0

private theorem occ_gen_wing_integral (strip : Bool) {ε c σ lam0 r0 K0 Co : ℝ}
    (he : ε = 1 ∨ ε = -1) (hc : 0 < c) (hσ : 0 < σ) (hl0 : 0 < lam0)
    (hcl : 2*c*lam0 ≤ 1) (hr0 : 0 < r0) (hr01 : r0 ≤ 1)
    (hK0 : 0 < K0) (hCo : 0 < Co) :
    ∃ C > 0, ∀ (N : ℕ), 3 ≤ N → ∀ {h lam : ℝ}, 0 < h →
      lam ∈ Icc (lam0/2) lam0 →
      starIntE ε (rStarE N ε) (2*c/N) lam
        (occWing strip Co (K0*h) σ r0 (lam0/(8*256)) h) ≤
        ENNReal.ofReal ((C*h^3)^(256/255 : ℝ)) := by
  obtain ⟨Cb,hCb,hBulk⟩ := occ_gen_bulk_integral hσ
    (show 0 < lam0/4 by positivity) hr0 hr01
  obtain ⟨Cs,hCs,hStrip⟩ := occ_gen_strip_integral hσ
    (show 0 < lam0/4 by positivity) hr0 hr01
  let β := lam0/(8*256)
  let η := lam0/(16*256)
  have hη : 0 < η := by dsimp [η]; positivity
  let M := 1+η⁻¹
  have hM : 0 < M := by dsimp [M]; positivity
  let A := if strip then Cs else Cb
  have hA : 0 ≤ A := by unfold A; split <;> assumption
  let C := max 1 A * ((Co*M)*K0^2)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro N hN h lam hh hlam
  let a := 2*c/(N : ℝ)
  let d := K0*h
  let K := Co*M*h
  let l := lam-3*lam0/8
  let a' := -ε*lam*a/l
  let low := rStarE N ε
  let μ : ℝ := if strip then 1/8 else 1/16
  let S := {p : Phase | low ≤ ‖p.1‖}
  let T := fun z u : Pos => if strip then occStrip ‖z‖ (-inner ℝ z u/‖z‖) else 1
  have hT (z u : Pos) : 0 ≤ T z u := by unfold T occStrip; split <;> positivity
  have hd : d ≠ 0 := (mul_pos hK0 hh).ne'
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hl : lam0/4/2 ≤ l := by dsimp [l]; linarith [hlam.1]
  have hlp : 0 < l := (by positivity : 0 < lam0/4/2).trans_le hl
  have hlam0 : 0 ≤ lam := by linarith [hlam.1]
  have hlow : 0 < low := by
    have hlN := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
    unfold low rStarE VPFPChaos.Hierarchy.rStar
    split <;> positivity
  have hla : l*a' = -ε*lam*a := by dsimp only [a']; field_simp
  have hw (r : ℝ) (hr : r ∈ Icc low r0) :
      Real.exp (l*a'/(255*r)) ≤ Real.exp 1 * r^(-(1/255 : ℝ)) := by
    rw [hla]
    exact occ_signed_radial_weight he hc hlam0 hlam.2 hcl hN hr.1
      (hlow.trans_le hr.1) (hr.2.trans hr01)
  have hPoly (u : Pos) : (jb u)^2 ≤ M*Real.exp (η*‖u‖^2) := by
    have hJ : (jb u)^2 = 1+‖u‖^2 := Real.sq_sqrt (by positivity)
    rw [hJ]
    have hE := Real.add_one_le_exp (η*‖u‖^2)
    have h1 := Real.one_le_exp (show 0 ≤ η*‖u‖^2 by positivity)
    have h2 : ‖u‖^2 ≤ η⁻¹ * Real.exp (η*‖u‖^2) := by
      rw [← div_eq_inv_mul,le_div_iff₀ hη]
      linarith only [hE]
    unfold M
    linarith only [h1,h2]
  let obs := occWing strip Co d σ r0 β h
  let W := fun p : Phase => ENNReal.ofReal (|obs p.1 p.2|^(256/255 : ℝ) *
      Real.exp ((-ε*lam*a/‖p.1‖ - lam*‖p.2‖^2/2)/255))
  let V := fun p : Phase => ENNReal.ofReal (‖p.1‖^(-(μ*(256/255 : ℝ)))) *
      angBq K l a' d σ low r0 p.1 p.2 *
        ENNReal.ofReal ((T p.1 p.2)^(256/255 : ℝ))
  have hp (p : Phase) (hp : p ∈ S) : W p ≤ V p := by
    by_cases hb : 2*h ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ r0
    · let r := ‖p.1‖
      let s := -inner ℝ p.1 p.2/r
      let q := ‖p.1‖^2*‖p.2‖^2-(inner ℝ p.1 p.2)^2
      let G := angGbd d σ r s q
      let X := K*(1+|s|)*(r^(7/8 : ℝ))⁻¹*G
      let R := r^(-μ)
      have hr : 0 < r := hlow.trans_le hp
      have hG : 0 ≤ G := angGbd_nonneg hr hσ.le hd
      have hR : 0 ≤ R := Real.rpow_nonneg hr.le _
      have hX : 0 ≤ X := by dsimp only [X]; positivity
      have hT' := hT p.1 p.2
      have hx := pw_bound (lam := l) (a := a') (r := r) (s := s) (q := q)
        (nu := ‖p.2‖^2) hX hK hd hσ.le hr hlp.le
        (s_sq_le_nu (u := p.2) (norm_pos_iff.mp hr)) (le_refl X)
      have hWgt : (if strip then r⁻¹*occStrip r s else r^(-(15/16 : ℝ))) =
          R * (r^(7/8 : ℝ))⁻¹ * T p.1 p.2 := by
        cases strip <;>
          simp only [Bool.false_eq_true, ↓reduceIte, R, μ, T, mul_one, r, s] <;>
          rw [← Real.rpow_neg hr.le,← Real.rpow_add hr] <;>
          norm_num [r];
          simp only [Real.rpow_neg_one, true_or]
      have hobs : |obs p.1 p.2| ≤ R * (X*Real.exp ((β+η)*‖p.2‖^2))*T p.1 p.2 := by
        dsimp only [obs,occWing]
        rw [ite_eq_left hb]
        change |Co*h*(1+|s|)*(jb p.2)^2*Real.exp (β*‖p.2‖^2)*G *
          (if strip then r⁻¹*occStrip r s else r^(-(15/16 : ℝ)))| ≤ _
        rw [hWgt,abs_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPoly p.2)
            (by positivity : 0 ≤ Co*h*(1+|s|))) (Real.exp_nonneg _)) hG)
          (by positivity : 0 ≤ R*(r^(7/8 : ℝ))⁻¹*T p.1 p.2)).trans_eq ?_
        rw [show (β+η)*‖p.2‖^2 = β*‖p.2‖^2+η*‖p.2‖^2 by ring,Real.exp_add]
        dsimp only [X,K,M]
        ring
      have hpow := Real.rpow_le_rpow (abs_nonneg _) hobs (by norm_num : 0 ≤ (256/255 : ℝ))
      rw [Real.mul_rpow (by positivity) hT',Real.mul_rpow hR (by positivity),
        Real.mul_rpow hX (Real.exp_nonneg _)] at hpow
      have hRp : R^(256/255 : ℝ) = r^(-μ*(256/255 : ℝ)) := by
        dsimp only [R]
        rw [Real.rpow_mul hr.le]
      rw [hRp] at hpow
      have hE : (Real.exp ((β+η)*‖p.2‖^2))^(256/255 : ℝ) *
          Real.exp ((-ε*lam*a/r - lam*‖p.2‖^2/2)/255) =
          Real.exp ((l*a'/r-l*‖p.2‖^2/2)/255) := by
        rw [← Real.exp_mul,← Real.exp_add,hla]
        congr 1
        dsimp only [l,β,η]
        ring
      have hcomp := mul_le_mul_of_nonneg_right hpow
        (Real.exp_nonneg ((-ε*lam*a/r - lam*‖p.2‖^2/2)/255))
      have hf : |obs p.1 p.2|^(256/255 : ℝ) *
          Real.exp ((-ε*lam*a/r-lam*‖p.2‖^2/2)/255) ≤
          r^(-(μ*(256/255 : ℝ)))*angWf K l a' d σ r s q *
            (T p.1 p.2)^(256/255 : ℝ) := by
        refine hcomp.trans ?_
        change r^(-μ*(256/255 : ℝ))*(X^(256/255 : ℝ)*(Real.exp ((β+η)*‖p.2‖^2))^(256/255 : ℝ)) *
          (T p.1 p.2)^(256/255 : ℝ) *
          Real.exp ((-ε*lam*a/r-lam*‖p.2‖^2/2)/255) ≤ _
        rw [show -μ*(256/255 : ℝ) = -(μ*(256/255 : ℝ)) by ring]
        calc
          _ = r^(-(μ*(256/255 : ℝ))) *
            (X^(256/255 : ℝ)*Real.exp ((l*a'/r-l*‖p.2‖^2/2)/255)) *
            (T p.1 p.2)^(256/255 : ℝ) := by rw [← hE]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg hT' _)
      dsimp only [W,V]
      rw [angBq,ite_eq_left (show low ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ r0 from ⟨hp,hb.2⟩),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),← ENNReal.ofReal_mul]
      · exact ENNReal.ofReal_le_ofReal hf
      · have hΘ := angTheta_pos (s := s) hr hσ.le hd
        change 0 ≤ r^(-(μ*(256/255 : ℝ)))*angWf K l a' d σ r s q
        unfold angWf
        positivity
    · simp [W,obs,occWing,hb,Real.zero_rpow (by norm_num : (256/255 : ℝ) ≠ 0)]
  have hSm : MeasurableSet S := measurableSet_le measurable_const (measurable_norm.comp measurable_fst)
  change (∫⁻ p in S, W p) ≤ _
  refine (setLIntegral_mono' hSm hp).trans ((setLIntegral_le_lintegral S _).trans ?_)
  have hInt : (∫⁻ p, V p) ≤ ENNReal.ofReal (A*(K*d^2)^(256/255 : ℝ)) := by
    cases strip
    · simpa only [V,T,μ,A, Bool.false_eq_true, ↓reduceIte,one_rpow,ENNReal.ofReal_one,mul_one,show (1/16:ℝ)*(256/255)=16/255 by norm_num] using
        (hBulk hK hd hlow hl hw)
    · simpa only [V,T,μ,A, ↓reduceIte,show (1/8:ℝ)*(256/255)=32/255 by norm_num] using
        (hStrip hK hd hlow hl hw)
  have hKd : K*d^2 = ((Co*M)*K0^2)*h^3 := by dsimp only [K,d]; ring
  refine hInt.trans ?_
  rw [hKd]
  refine (final_const_le (by positivity : 0 ≤ ((Co*M)*K0^2)*h^3)).trans_eq ?_
  congr 2
  dsimp only [C]
  ring


private theorem occ_gen_norm_mono {C₀ C h : ℝ} (hC₀ : 0 ≤ C₀) (hC : C₀ ≤ C) (hh : 0 ≤ h) :
    ENNReal.ofReal ((C₀*h^3)^(256/255 : ℝ)) ≤ ENNReal.ofReal ((C*h^3)^(256/255 : ℝ)) :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_right hC (pow_nonneg hh _)) (by norm_num))

private theorem occ_gen_add_bound {ε low a lam C h : ℝ} (hC : 0 ≤ C) (hh : 0 ≤ h)
    (f g : Pos → Pos → ℝ) (hf : Measurable (fun p : Phase => f p.1 p.2))
    (hF : starIntE ε low a lam f ≤ ENNReal.ofReal ((C*h^3)^(256/255 : ℝ)))
    (hG : starIntE ε low a lam g ≤ ENNReal.ofReal ((C*h^3)^(256/255 : ℝ))) :
    starIntE ε low a lam (fun z u => f z u + g z u) ≤
      ENNReal.ofReal (((4*C)*h^3)^(256/255 : ℝ)) := by
  let q : ℝ := 256/255
  refine (occ_starIntE_add _ _ _ _ f g hf).trans ?_
  refine (mul_le_mul_right (add_le_add hF hG) _).trans ?_
  have hch : 0 ≤ C*h^3 := by positivity
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg hch _) (Real.rpow_nonneg hch _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  apply ENNReal.ofReal_le_ofReal
  have h2 : (2 : ℝ) ≤ (2 : ℝ)^q := Real.self_le_rpow_of_one_le (by norm_num) (by norm_num [q])
  calc
    _ = (2:ℝ) * ((2:ℝ)^q * (C*h^3)^q) := by ring
    _ ≤ (2:ℝ)^q * ((2:ℝ)^q * (C*h^3)^q) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by
      rw [show 4*C*h^3 = (2:ℝ)*(2*(C*h^3)) by ring,
        Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (by positivity),
        Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hch]

private theorem occ_gen_jb_measurable : Measurable jb := by unfold jb; fun_prop

private theorem occ_gen_wing_measurable (C d σ r0 β h : ℝ) :
    Measurable (fun p : Phase => occWing false C d σ r0 β h p.1 p.2) := by
  let r := fun p : Phase => ‖p.1‖
  let s := fun p : Phase => -inner ℝ p.1 p.2/r p
  let q := fun p : Phase => (r p)^2*‖p.2‖^2-(inner ℝ p.1 p.2)^2
  have hr : Measurable r := measurable_norm.comp measurable_fst
  have hs : Measurable s := by unfold s; fun_prop
  have hq : Measurable q := by unfold q; fun_prop
  have hk : Measurable (fun p => angGbd d σ (r p) (s p) (q p)) := by
    have hsmooth (f : Phase → ℝ) (hf : Measurable f) :
        Measurable (fun p => Real.smoothTransition (f p)) :=
      Real.smoothTransition.continuous.measurable.comp hf
    unfold angGbd angTheta angS angH0
    fun_prop
  have hj : Measurable (fun p : Phase => jb p.2) := occ_gen_jb_measurable.comp measurable_snd
  unfold occWing
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply Measurable.ite ((measurableSet_le measurable_const hr).inter
    (measurableSet_le hr measurable_const)) _ measurable_const
  change Measurable (fun p : Phase => C*h*(1+|s p|)*(jb p.2)^2*Real.exp (β*‖p.2‖^2) *
    angGbd d σ (r p) (s p) (q p) * (r p)^(-(15/16 : ℝ)))
  fun_prop

/-- The weighted generator residual, including the interior occupation
source, has the same cubic scale as the test and its velocity gradient. -/
theorem occ_generator_star_bound {ε c σ lam0 r0 : ℝ} (he : ε = 1 ∨ ε = -1)
    (hc : 0 < c) (hσ : 0 < σ) (hl0 : 0 < lam0) (hcl : 2*c*lam0 ≤ 1)
    (hr0 : 0 < r0) (hr01 : r0 ≤ 1) :
    ∃ K0 C1 C : ℝ, 1 ≤ K0 ∧ 0 < C1 ∧ 0 < C ∧
      ∀ (N : ℕ), 3 ≤ N → ∀ {h lam : ℝ}, 0 < h → h ≤ 1/4 → h ≤ r0/8 →
        bR N ≤ h → lam ∈ Icc (lam0/2) lam0 →
        starIntE ε (rStarE N ε) (2*c/N) lam
          (fun z u => max (pairOp ε (2*c/N) σ
            (occPsi (2*c/N) (K0*h) σ r0 C1 (lam0/(8*256)) h) z u +
              (1/2 : ℝ)*jb u*(if ‖z‖ ≤ 2*h then 1 else 0)) 0) ≤
          ENNReal.ofReal ((C*h^3)^(256/255 : ℝ)) := by
  let β := lam0/(8*256)
  have hβ : 0 < β := by dsimp [β]; positivity
  have he1 : |ε| ≤ 1 := by rcases he with e|e <;> rw [e] <;> norm_num
  obtain ⟨K0,C1,Ct,Co,hK0,hC1,hCt,hCo,H⟩ := occ_generator_majorants hc hσ hr0 hr01 hβ
  have hKp : 0 < K0 := zero_lt_one.trans_le hK0
  obtain ⟨Ci,hCi,HI⟩ := occ_generator_inner_star he hc hσ.le hl0 hcl
  obtain ⟨Cl,hCl,HL⟩ := occ_generator_low_star he hc hl0 hcl
  obtain ⟨Cj,hCj,HJ⟩ := occ_generator_transition_star he hc hl0 hcl hCt.le
  obtain ⟨Cb,hCb,HB⟩ := occ_gen_wing_integral false he hc hσ hl0 hcl hr0 hr01 hKp hCo
  obtain ⟨Cs,hCs,HS⟩ := occ_gen_wing_integral true he hc hσ hl0 hcl hr0 hr01 hKp hCo
  let C := max Ci (max Cl (max Cj (max Cb Cs)))
  have hC : 0 < C := hCi.trans_le (le_max_left _ _)
  refine ⟨K0,C1,256*C,hK0,hC1,by positivity,?_⟩
  intro N hN h lam hh h4 h8 hR hlam
  let a := 2*c/(N : ℝ)
  let low := rStarE N ε
  let I := occGenInner a σ h
  let L := occGenLow h
  let J := occGenTransition Ct β h
  let B := occWing false Co (K0*h) σ r0 β h
  let T := occWing true Co (K0*h) σ r0 β h
  let F := fun z u => I z u + (L z u + (J z u + (B z u + T z u)))
  have ha : 0 < a := by dsimp [a]; positivity
  have hmin : 0 < low := by
    have hlN := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
    unfold low rStarE VPFPChaos.Hierarchy.rStar
    split <;> positivity
  have hSum (z u : Pos) :
      occGenOuter Co (K0*h) σ r0 β h z u = B z u + T z u := by
    by_cases hz : 2*h ≤ ‖z‖ ∧ ‖z‖ ≤ r0
    · simp only [occGenOuter,occOuterWeight,B,T,occWing,ite_eq_left hz,Bool.false_eq_true,
        ↓reduceIte]
      ring
    · simp [occGenOuter,B,T,occWing,hz]
  have hPt (p : Phase) (hp : low ≤ ‖p.1‖) :
      max (pairOp ε a σ (occPsi a (K0*h) σ r0 C1 β h) p.1 p.2 +
        (1/2:ℝ)*jb p.2*(if ‖p.1‖ ≤ 2*h then 1 else 0)) 0 ≤ F p.1 p.2 := by
    have hz := norm_pos_iff.mp (hmin.trans_le hp)
    have hb := H ha hh (h4.trans (by norm_num)) h8
      (occ_force_strength_le hc.le (show 0 < N by omega) hR) ε he1 hz p.2
    rw [hSum] at hb
    simpa only [F,I,L,J,add_assoc] using hb
  have hb4 : MeasurableSet {p : Phase | ‖p.1‖ ≤ 4*h} :=
    measurableSet_le (measurable_norm.comp measurable_fst) measurable_const
  have hj : Measurable (fun p : Phase => jb p.2) := occ_gen_jb_measurable.comp measurable_snd
  have hiM : Measurable (fun p : Phase => I p.1 p.2) := by
    unfold I occGenInner
    apply Measurable.ite hb4 _ measurable_const
    fun_prop
  have hlM : Measurable (fun p : Phase => L p.1 p.2) := by
    unfold L occGenLow
    apply Measurable.ite (hb4.inter (measurableSet_le (measurable_norm.comp measurable_snd)
      measurable_const)) _ measurable_const
    fun_prop
  have hjM : Measurable (fun p : Phase => J p.1 p.2) := by
    unfold J occGenTransition
    apply Measurable.ite hb4 _ measurable_const
    fun_prop
  have hbM : Measurable (fun p : Phase => B p.1 p.2) := occ_gen_wing_measurable ..
  have hi := (HI N hN hh h4 hR hlam).trans (occ_gen_norm_mono (C := C) hCi.le (le_max_left _ _) hh.le)
  have hl := (HL N hN hh h4 hlam).trans (occ_gen_norm_mono (C := C) hCl.le
    ((le_max_left _ _).trans (le_max_right _ _)) hh.le)
  have hj' := (HJ N hN hh h4 hlam).trans (occ_gen_norm_mono (C := C) hCj.le
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hh.le)
  have hb := (HB N hN hh hlam).trans (occ_gen_norm_mono (C := C) hCb.le
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))) hh.le)
  have ht := (HS N hN hh hlam).trans (occ_gen_norm_mono (C := C) hCs.le
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))) hh.le)
  change starIntE ε low a lam I ≤ _ at hi
  change starIntE ε low a lam L ≤ _ at hl
  change starIntE ε low a lam J ≤ _ at hj'
  change starIntE ε low a lam B ≤ _ at hb
  change starIntE ε low a lam T ≤ _ at ht
  have hBT := occ_gen_add_bound hC.le hh.le B T hbM hb ht
  have hJBT := occ_gen_add_bound (C := 4*C) (by positivity) hh.le J _ hjM
    (hj'.trans (occ_gen_norm_mono hC.le (by linarith [hC]) hh.le)) hBT
  have hLJBT := occ_gen_add_bound (C := 4*(4*C)) (by positivity) hh.le L _ hlM
    (hl.trans (occ_gen_norm_mono hC.le (by linarith [hC]) hh.le)) hJBT
  have hAll := occ_gen_add_bound (C := 4*(4*(4*C))) (by positivity) hh.le I _ hiM
    (hi.trans (occ_gen_norm_mono hC.le (by linarith [hC]) hh.le)) hLJBT
  have hF : starIntE ε low a lam F ≤ ENNReal.ofReal (((256*C)*h^3)^(256/255 : ℝ)) := by
    convert hAll using 3; ring
  apply LE.le.trans _ hF
  unfold starIntE
  refine setLIntegral_mono' (measurableSet_le measurable_const (measurable_norm.comp measurable_fst)) ?_
  intro p hp
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  apply Real.rpow_le_rpow (abs_nonneg _) _ (by norm_num)
  rw [abs_of_nonneg (le_max_right _ _)]
  exact (hPt p hp).trans (le_abs_self _)

/-- The occupation test function satisfies the frozen statement. -/
theorem occStar_holds : OccStar := by
  intro ε he c σ lam0 r0 hc hσ hlam0 hcl hr0 hr4
  have hr1 : r0 ≤ 1 := hr4.le.trans (by norm_num)
  obtain ⟨K0,C1,Cg,hK0,hC1,hCg,HG⟩ := occ_generator_star_bound he hc hσ hlam0 hcl hr0 hr1
  have hKp : 0 < K0 := zero_lt_one.trans_le hK0
  obtain ⟨Cv,hCv,HV⟩ := occ_value_star_bound he hc hσ hlam0 hcl hr0 hr1 hKp hC1
  obtain ⟨Cd,hCd,HD⟩ := occ_gradient_star_bound he hc hσ hlam0 hcl hr0 hr1 hKp hC1
  let C := max Cv (max Cd Cg)
  have hC : 0 < C := hCv.trans_le (le_max_left _ _)
  have ht : Filter.Tendsto Dd Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/8)).comp
      tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n in Filter.atTop, Dd n < min (1/4) (r0/8) :=
    ht.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N',hN'⟩ := Filter.eventually_atTop.1 hev
  refine ⟨K0,C1,C,hK0,hC1,hC,max 3 N',le_max_left _ _,?_⟩
  intro N hN h hb hh
  have h3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hh0 : 0 < h := (Real.rpow_pos_of_pos hNpos _).trans_le hb
  have hs := hh.trans (hN' N ((le_max_right _ _).trans hN)).le
  have hh4 := hs.trans (min_le_left _ _)
  have hh8 := hs.trans (min_le_right _ _)
  have hd : K0*h ≠ 0 := (mul_pos hKp hh0).ne'
  refine ⟨occPsi_nonneg hσ.le hd hC1.le hh0,
    occPsi_contDiffOn (by positivity) hσ hd hr0.ne' hh0,?_⟩
  intro lam hlam
  exact ⟨(HV N h3 hh0 hh4 hlam).trans (occ_gen_norm_mono hCv.le (le_max_left _ _) hh0.le),
    (HD N h3 hh0 hh4 hlam).trans (occ_gen_norm_mono hCd.le
      ((le_max_left _ _).trans (le_max_right _ _)) hh0.le),
    (HG N h3 hh0 hh4 hh8 hb hlam).trans (occ_gen_norm_mono hCg.le
      ((le_max_right _ _).trans (le_max_right _ _)) hh0.le)⟩

end VPFPChaos
