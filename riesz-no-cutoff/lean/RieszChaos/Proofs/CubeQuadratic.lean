module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic

@[expose] public section

namespace RieszChaos.Proofs
open Set
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-- A coercive quadratic based at a good point has a constrained maximizer
within twice the linear-to-quadratic scale. No unconstrained extension of the
cube or interior critical point is needed. -/
theorem quadratic_maximum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Set E) (hs : IsCompact s) (g o : E) (hg : g ∈ s)
    (a c N : ℝ) (hc : 0 < c) (hN : 0 < N)
    (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E)
    (hB : ∀ u : E, c * ‖u‖ ^ 2 ≤ ⟪u, B u⟫_ℝ) :
    ∃ Q : E → ℝ, ∃ x : E,
      (∃ a₀ : ℝ, ∃ L₀ : E →L[ℝ] ℝ,
        Q = fun y => a₀ + L₀ (y-o) - (N/2)*⟪y-o,B (y-o)⟫_ℝ) ∧
      Q = (fun y => a + L (y-g) - (N/2)*⟪y-g,B (y-g)⟫_ℝ) ∧
      x ∈ s ∧ (∀ y ∈ s, Q y ≤ Q x) ∧ ‖x-g‖ ≤ 2*‖L‖/(N*c) := by
  let Q := fun y : E => a + L (y-g) - (N/2)*⟪y-g,B (y-g)⟫_ℝ
  have hQ : Continuous Q := by dsimp [Q]; fun_prop
  obtain ⟨x,hx,hmax⟩ := hs.exists_isMaxOn ⟨g,hg⟩ hQ.continuousOn
  refine ⟨Q,x,?_,rfl,hx,hmax,?_⟩
  · let h := o-g
    refine ⟨a + L h - (N/2)*⟪h,B h⟫_ℝ,
      L - (N/2) • ((innerSL ℝ h).comp B + innerSL ℝ (B h)),?_⟩
    funext y
    have he : y-g = (y-o)+h := by dsimp [h]; abel
    dsimp [Q]
    rw [he, map_add, map_add, inner_add_left, inner_add_right, inner_add_right]
    change a + (L (y - o) + L h) - _ = a + L h - _ + (L (y-o) - (N/2)*(⟪h,B (y-o)⟫_ℝ + ⟪B h,y-o⟫_ℝ)) - _
    rw [real_inner_comm (B h) (y-o)]
    ring
  · have hcomp := hmax hg
    change Q g ≤ Q x at hcomp
    dsimp [Q] at hcomp
    simp only [sub_self,map_zero,inner_zero_left,mul_zero,sub_zero,add_zero] at hcomp
    have hquad := hB (x-g)
    have hl : L (x-g) ≤ ‖L‖*‖x-g‖ :=
      (le_abs_self _).trans (L.le_opNorm (x-g))
    have h := mul_le_mul_of_nonneg_left hquad (by positivity : 0≤N/2)
    by_cases hz : ‖x-g‖ = 0
    · rw [hz]; positivity
    · have hp : 0 < ‖x-g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      apply (le_div_iff₀ (mul_pos hN hc)).2
      apply le_of_not_gt
      intro hn
      have hh := mul_lt_mul_of_pos_right hn hp
      nlinarith [hcomp,hl,h]


/-- Taylor estimate along a closed convex parameter region, using only
derivatives within that region. -/
theorem segment_taylor_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s) (l : E → ℝ)
    (hl : ContDiffOn ℝ 3 l s) (g y : E) (hg : g ∈ s) (hy : y ∈ s)
    (K : ℝ) (hK : ∀ z ∈ s, |iteratedFDerivWithin ℝ 3 l s z (fun _ => y-g)| ≤ K) :
    |l y - (l g + fderivWithin ℝ l s g (y-g) +
      (1/2)*iteratedFDerivWithin ℝ 2 l s g (fun _ => y-g))| ≤ K/2 := by
  let A : ℝ →ᴬ[ℝ] E := ContinuousAffineMap.lineMap g y
  let f : ℝ → ℝ := l ∘ A
  have hA : MapsTo A (Icc (0:ℝ) 1) s := by
    intro r hr
    apply hs.segment_subset hg hy
    rw [segment_eq_image_lineMap]
    exact ⟨r,hr,rfl⟩
  have ht := ((hl.ftaylorSeriesWithin hu).comp_continuousAffineMap A).mono hA
  have hui : UniqueDiffOn ℝ (Icc (0:ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hA1 : A.contLinear 1 = y-g := by
    change (AffineMap.lineMap g y).linear 1 = _
    rw [AffineMap.lineMap_linear]; simp
  have hd (n : ℕ) (hn : n ≤ 3) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      iteratedDerivWithin n f (Icc (0:ℝ) 1) r =
        iteratedFDerivWithin ℝ n l s (A r) (fun _ => y-g) := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      ←ht.eq_iteratedFDerivWithin_of_uniqueDiffOn (mod_cast hn) hui hr]
    change iteratedFDerivWithin ℝ n l s (A r) (fun _ => A.contLinear 1) = _
    rw [hA1]
  have h0 : A 0 = g := by change AffineMap.lineMap g y 0 = g; simp
  have h1 : A 1 = y := by change AffineMap.lineMap g y 1 = y; simp
  have hf : ContDiffOn ℝ 3 f (Icc (0:ℝ) 1) := ht.contDiffOn
  have H := taylor_mean_remainder_bound (n:=2) (a:=0) (b:=1) (x:=1) (C:=K)
    hf (by norm_num) (fun r hr => by rw [hd 3 le_rfl r hr,Real.norm_eq_abs]; exact hK _ (hA hr))
  rw [taylor_within_apply] at H
  norm_num [Finset.sum_range_succ, iteratedDerivWithin_zero, f, h0, h1] at H
  rw [←iteratedDerivWithin_one] at H
  rw [hd 1 (by norm_num) 0 (by norm_num),hd 2 (by norm_num) 0 (by norm_num),h0,
    iteratedFDerivWithin_one_apply (hu g hg)] at H
  simpa [Real.norm_eq_abs, mul_comm, add_comm, add_left_comm, add_assoc] using H


abbrev Euc (ell : ℕ) := EuclideanSpace ℝ (Fin ell)

theorem multilinear_coordinates {ell n : ℕ}
    (T : (Euc ell) [×n]→L[ℝ] ℝ) (u : Euc ell) :
    T (fun _ => u) = ∑ r : Fin n → Fin ell,
      ((∏ i, u (r i)) * T (fun i => EuclideanSpace.single (r i) 1)) := by
  classical
  have hu : (∑ i : Fin ell, u i • (EuclideanSpace.single i 1 : Euc ell)) = u := by
    simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin ell) ℝ).sum_repr u
  conv_lhs => rw [←hu]
  rw [show T (fun _ => ∑ i : Fin ell, u i • (EuclideanSpace.single i 1 : Euc ell)) =
      ∑ r : Fin n → Fin ell, T (fun i => u (r i) • EuclideanSpace.single (r i) 1) from
      T.toMultilinearMap.map_sum (fun _ i => u i • EuclideanSpace.single i 1)]
  apply Finset.sum_congr rfl
  intro r _
  rw [T.map_smul_univ,smul_eq_mul]

theorem multilinear_three_bound {ell : ℕ}
    (T : (Euc ell) [×3]→L[ℝ] ℝ) (u : Euc ell) (d K : ℝ)
    (hd : 0 ≤ d) (hK : 0 ≤ K)
    (hu : ∀ i : Fin ell, |u i| ≤ 2*d)
    (hT : ∀ i j k : Fin ell, |T (fun r => EuclideanSpace.single
      (if r=0 then i else if r=1 then j else k) 1)| ≤ K) :
    |T (fun _ => u)| ≤ (ell:ℝ)^3*(2*d)^3*K := by
  classical
  rw [multilinear_coordinates]
  calc
    _ ≤ ∑ r : Fin 3 → Fin ell, |(∏ i, u (r i))*T (fun i => EuclideanSpace.single (r i) 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin 3 → Fin ell, (2*d)^3*K := by
      apply Finset.sum_le_sum
      intro r _
      rw [abs_mul,Finset.abs_prod,Fin.prod_univ_three]
      have hr : (fun i => EuclideanSpace.single (r i) (1:ℝ)) =
          fun i => EuclideanSpace.single (if i=0 then r 0 else if i=1 then r 1 else r 2) 1 := by
        funext i; fin_cases i <;> rfl
      rw [hr]
      rw [pow_succ,pow_succ,pow_one]
      gcongr
      all_goals first | apply hu | exact hT (r 0) (r 1) (r 2)
    _ = _ := by simp [Fintype.card_fun]; ring

theorem multilinear_two_matrix {ell : ℕ}
    (T : (Euc ell) [×2]→L[ℝ] ℝ) (u : Euc ell) :
    T (fun _ => u) = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell)
      (Matrix.of (fun i j : Fin ell => T (fun r => EuclideanSpace.single (if r=0 then i else j) 1))) u⟫_ℝ := by
  classical
  rw [multilinear_coordinates,Matrix.inner_toEuclideanCLM]
  rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin ell)) _
    (fun p => u p.1 * u p.2 * T (fun i => EuclideanSpace.single (if i=0 then p.1 else p.2) 1))]
  · rw [Fintype.sum_prod_type]
    simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.of_apply]; ring
  · intro r
    rw [Fin.prod_univ_two]
    congr 2
    funext i
    fin_cases i <;> rfl


def cube {ell : ℕ} (o : Euc ell) (d : ℝ) : Set (Euc ell) :=
  {y | ∀ i : Fin ell, |y i-o i| ≤ d}

theorem cube_convex {ell : ℕ} (o : Euc ell) (d : ℝ) : Convex ℝ (cube o d) := by
  intro x hx y hy a b ha hb hab i
  change |a*x i+b*y i-o i| ≤ d
  have he : a*x i+b*y i-o i = a*(x i-o i)+b*(y i-o i) := by calc
    _ = a*(x i-o i)+b*(y i-o i)+(a+b-1)*o i := by ring
    _ = _ := by rw [hab]; ring
  rw [he]
  calc
    _ ≤ |a*(x i-o i)|+|b*(y i-o i)| := abs_add_le _ _
    _ ≤ a*d+b*d := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]; gcongr; exact hx i; exact hy i
    _ = d := by rw [←add_mul,hab,one_mul]

theorem cube_closed {ell : ℕ} (o : Euc ell) (d : ℝ) : IsClosed (cube o d) := by
  have he : cube o d = ⋂ i : Fin ell, {x : Euc ell | |x i-o i| ≤ d} := by ext x; simp [cube]
  rw [he]
  exact isClosed_iInter fun i => isClosed_le (((PiLp.continuous_apply 2 (fun _ : Fin ell => ℝ) i).sub continuous_const).abs) continuous_const

theorem coord_norm_sq {ell : ℕ} (u : Euc ell) (d : ℝ) (hd : 0 ≤ d)
    (hu : ∀ i : Fin ell, |u i| ≤ d) : ‖u‖^2 ≤ (ell:ℝ)*d^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin ell, d^2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := hu i
      rw [←sq_abs (u i)]
      gcongr
    _ = _ := by simp

theorem cube_compact {ell : ℕ} (o : Euc ell) (d : ℝ) (hd : 0 ≤ d) : IsCompact (cube o d) := by
  apply (isCompact_closedBall o (Real.sqrt ((ell:ℝ)*d^2))).of_isClosed_subset (cube_closed o d)
  intro y hy
  rw [Metric.mem_closedBall,dist_eq_norm,←sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]
  exact coord_norm_sq (y-o) d hd hy

theorem cube_uniqueDiff {ell : ℕ} (o : Euc ell) (d : ℝ) (hd : 0 < d) : UniqueDiffOn ℝ (cube o d) := by
  apply uniqueDiffOn_convex (cube_convex o d)
  refine ⟨o, mem_interior_iff_mem_nhds.mpr ?_⟩
  apply Metric.mem_nhds_iff.mpr
  refine ⟨d,hd,?_⟩
  intro x hx i
  rw [Metric.mem_ball,dist_eq_norm] at hx
  exact (PiLp.norm_apply_le (x-o) i).trans hx.le

theorem cube_approximation {ell : ℕ} (o g : Euc ell) (d : ℝ) (hd : 0 < d)
    (hg : g ∈ cube o d)
    (l : Euc ell → ℝ) (hl : ContDiffOn ℝ 3 l (cube o d))
    (B : Matrix (Fin ell) (Fin ell) ℝ) (c N G K : ℝ) (hc : 0<c) (hN : 0<N)
    (hG : 0≤G) (hK : 0≤K)
    (hB : ∀ u : Euc ell, c*‖u‖^2 ≤ ⟪u,Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) B u⟫_ℝ)
    (hgrad : ‖fderivWithin ℝ l (cube o d) g‖ ≤ G)
    (hhess : ‖Matrix.of (fun i j : Fin ell => iteratedFDerivWithin ℝ 2 l (cube o d) g
      (fun r => EuclideanSpace.single (if r=0 then i else j) 1)) + N • B‖ ≤
          G + K*(ell:ℝ)^2*d)
    (hthird : ∀ z ∈ cube o d, ∀ i j k : Fin ell,
      |iteratedFDerivWithin ℝ 3 l (cube o d) z
        (fun r => EuclideanSpace.single (if r=0 then i else if r=1 then j else k) 1)| ≤ K) :
    ∃ Q : Euc ell → ℝ, ∃ x : Euc ell,
      (∃ a₀ : ℝ, ∃ L₀ : Euc ell →L[ℝ] ℝ,
        Q = fun y => a₀ + L₀ (y-o) - (N/2)*⟪y-o,Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) B (y-o)⟫_ℝ) ∧
      x ∈ cube o d ∧ (∀ y ∈ cube o d, Q y ≤ Q x) ∧
      (∀ y ∈ cube o d, |l y-Q y| ≤ 6*(G+K*(ell:ℝ)^2*d)*(ell:ℝ)*d^2) ∧
      ‖x-g‖ ≤ 2*G/(N*c) := by
  let L := fderivWithin ℝ l (cube o d) g
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) B
  obtain ⟨Q,x,hform,hQ,hx,hmax,hdist⟩ :=
    quadratic_maximum (cube o d) (cube_compact o d hd.le) g o hg (l g) c N hc hN L A hB
  refine ⟨Q,x,hform,hx,hmax,?_,?_⟩
  · intro y hy
    let u := y-g
    have hu (i : Fin ell) : |u i| ≤ 2*d := by
      change |y i-g i| ≤ _
      rw [show y i-g i = (y i-o i)-(g i-o i) by ring]
      exact (abs_sub _ _).trans (by linarith [hy i,hg i])
    have hnorm := coord_norm_sq u (2*d) (by positivity) hu
    have hT := segment_taylor_two (cube o d) (cube_convex o d) (cube_uniqueDiff o d hd)
      l hl g y hg hy ((ell:ℝ)^3*(2*d)^3*K)
      (fun z hz => multilinear_three_bound _ u d K hd.le hK hu (hthird z hz))
    let H := Matrix.of (fun i j : Fin ell => iteratedFDerivWithin ℝ 2 l (cube o d) g
      (fun r => EuclideanSpace.single (if r=0 then i else j) 1))
    have hH : iteratedFDerivWithin ℝ 2 l (cube o d) g (fun _ => u) =
        ⟪u,Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) H u⟫_ℝ := multilinear_two_matrix _ _
    have hE : |⟪u,Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) H u⟫_ℝ + N*⟪u,A u⟫_ℝ| ≤
        (G+K*(ell:ℝ)^2*d)*‖u‖^2 := by
      have he : ⟪u,Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) H u⟫_ℝ + N*⟪u,A u⟫_ℝ =
          ⟪u,Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) (H+N • B) u⟫_ℝ := by
        rw [map_add,map_smul]; change _ = ⟪u,Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) H u+N • A u⟫_ℝ
        rw [inner_add_right,inner_smul_right]
      rw [he]
      calc
        _ ≤ ‖u‖*‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) (H+N • B) u‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u‖*(‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) (H+N • B)‖*‖u‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖H+N • B‖*‖u‖^2 := by rw [Matrix.cstar_norm_def]; ring
        _ ≤ _ := by gcongr
    change |l y-(l g+L u+1/2*iteratedFDerivWithin ℝ 2 l (cube o d) g (fun _ => u))| ≤ _ at hT
    rw [hH] at hT
    rw [hQ]
    change |l y-(l g+L u-N/2*⟪u,A u⟫_ℝ)| ≤ _
    rw [show l y-(l g+L u-N/2*⟪u,A u⟫_ℝ) =
      (l y-(l g+L u+1/2*⟪u,Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) H u⟫_ℝ))+
      1/2*(⟪u,Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) H u⟫_ℝ+N*⟪u,A u⟫_ℝ) by ring]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ (ell:ℝ)^3*(2*d)^3*K/2 + 1/2*((G+K*(ell:ℝ)^2*d)*‖u‖^2) := by
        rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(1:ℝ)/2)]; gcongr
      _ ≤ (ell:ℝ)^3*(2*d)^3*K/2 + 1/2*((G+K*(ell:ℝ)^2*d)*((ell:ℝ)*(2*d)^2)) := by gcongr
      _ ≤ _ := by nlinarith [show 0≤G*(ell:ℝ)*d^2 by positivity]
  · apply hdist.trans
    gcongr

/-- Frozen local approximation, written with the underlying coordinate definitions. -/
theorem local_quadratic_cube_approximation_proof (c Cstar : ℝ)
    (hc : 0<c) (hC : 0<Cstar) :
    ∃ Cq : ℝ, 0<Cq ∧ ∀ (N m ell : ℕ) (l : Euc ell → ℝ)
      (B B' : Matrix (Fin ell) (Fin ell) ℝ) (o g : Euc ell),
      (∀ u : Euc ell, c*‖u‖^2 ≤ ⟪u,Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin ell) B u⟫_ℝ) →
      2 ≤ m → (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) →
      let d := (N:ℝ)^(-(9:ℝ)/20)
      let S := cube o d
      ContDiffOn ℝ 3 l S →
      g ∈ cube o (d-(N:ℝ)^(-(12:ℝ)/25)) →
      ‖fderivWithin ℝ l S g‖ +
        ‖Matrix.of (fun i j : Fin ell => iteratedFDerivWithin ℝ 2 l S g
          (fun r => EuclideanSpace.single (if r=0 then i else j) 1)) + (N:ℝ) • B'‖ ≤
          (N:ℝ)^((51:ℝ)/100) →
      ‖B'-B‖ ≤ Cstar*(m:ℝ)^27*(ell:ℝ)^2*d →
      (∀ z ∈ S, ∀ i j k : Fin ell, |iteratedFDerivWithin ℝ 3 l S z
        (fun r => EuclideanSpace.single (if r=0 then i else if r=1 then j else k) 1)| ≤
        Cstar*(N:ℝ)*(m:ℝ)^27) →
      ∃ Q : Euc ell → ℝ, ∃ x : Euc ell,
        (∃ a₀ : ℝ, ∃ L₀ : Euc ell →L[ℝ] ℝ,
          Q = fun y => a₀ + L₀ (y-o) - ((N:ℝ)/2)*
            ⟪y-o,Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin ell) B (y-o)⟫_ℝ) ∧
        x ∈ S ∧ (∀ y ∈ S, Q y ≤ Q x) ∧
        (∀ y ∈ S, |l y-Q y| ≤ Cq*((N:ℝ)^((51:ℝ)/100)+(N:ℝ)*(m:ℝ)^27*(ell:ℝ)^2*d)*(ell:ℝ)*d^2) ∧
        ‖x-g‖ ≤ Cq*((N:ℝ)^(-(49:ℝ)/100)+
          (((N:ℝ)^((51:ℝ)/100)+(N:ℝ)*(m:ℝ)^27*(ell:ℝ)^2*d)*Real.sqrt (ell:ℝ)*d/(N:ℝ))) := by
  refine ⟨6*(1+Cstar)+2/c,by positivity,?_⟩
  intro N m ell l B B' o g hB hm hmN d S hl hg hgood hclose hthird
  have hN : 0 < (N:ℝ) := by
    by_contra! hn
    have hzero : N=0 := by exact_mod_cast le_antisymm hn (Nat.cast_nonneg N)
    subst N
    norm_num at hmN
    omega
  have hd : 0<d := Real.rpow_pos_of_pos hN _
  have hg' : g ∈ S := fun i => (hg i).trans (sub_le_self _ (Real.rpow_nonneg hN.le _))
  let G := (N:ℝ)^((51:ℝ)/100)
  let K := Cstar*(N:ℝ)*(m:ℝ)^27
  let H := Matrix.of (fun i j : Fin ell => iteratedFDerivWithin ℝ 2 l S g
    (fun r => EuclideanSpace.single (if r=0 then i else j) 1))
  have hgrad : ‖fderivWithin ℝ l S g‖ ≤ G := by dsimp [G]; linarith [norm_nonneg (H+(N:ℝ) • B')]
  have hhess : ‖H + (N:ℝ) • B‖ ≤ G+K*(ell:ℝ)^2*d := by
    have h : H+(N:ℝ) • B = (H+(N:ℝ) • B') - (N:ℝ) • (B'-B) := by rw [smul_sub]; abel
    rw [h]
    calc
      _ ≤ ‖H+(N:ℝ) • B'‖ + ‖(N:ℝ) • (B'-B)‖ := norm_sub_le _ _
      _ ≤ G+ (N:ℝ)*(Cstar*(m:ℝ)^27*(ell:ℝ)^2*d) := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hN.le]
        gcongr
        dsimp [G]; linarith [norm_nonneg (fderivWithin ℝ l S g)]
      _ = _ := by dsimp [K]; ring
  obtain ⟨Q,x,hform,hx,hmax,herr,hdist⟩ :=
    cube_approximation o g d hd hg' l hl B c (N:ℝ) G K hc hN (by positivity) (by positivity)
      hB hgrad hhess hthird
  refine ⟨Q,x,hform,hx,hmax,?_,?_⟩
  · intro y hy
    apply (herr y hy).trans
    dsimp [K,G]
    have hc' : 0≤2/c := by positivity
    have hG : 0≤(N:ℝ)^((51:ℝ)/100) := by positivity
    have hM : 0≤(N:ℝ)*(m:ℝ)^27*(ell:ℝ)^2*d := by positivity
    have he : 6*((N:ℝ)^((51:ℝ)/100)+Cstar*(N:ℝ)*(m:ℝ)^27*(ell:ℝ)^2*d) ≤
        (6*(1+Cstar)+2/c)*((N:ℝ)^((51:ℝ)/100)+(N:ℝ)*(m:ℝ)^27*(ell:ℝ)^2*d) := by
      have h1 := mul_nonneg (show 0≤6*Cstar by positivity) hG
      have h2 := mul_nonneg (show 0≤(6:ℝ) by norm_num) hM
      have h3 := mul_nonneg hc' (add_nonneg hG hM)
      nlinarith only [h1,h2,h3]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity)
  · apply hdist.trans
    have he : 2*G/((N:ℝ)*c) = (2/c)*(N:ℝ)^(-(49:ℝ)/100) := by
      dsimp [G]
      rw [show -(49:ℝ)/100 = (51:ℝ)/100-1 by norm_num,Real.rpow_sub hN,Real.rpow_one]
      field_simp
    rw [he]
    have hbase : 0≤(N:ℝ)^(-(49:ℝ)/100) := by positivity
    calc
      _ ≤ (6*(1+Cstar)+2/c)*(N:ℝ)^(-(49:ℝ)/100) := by gcongr; linarith
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

end RieszChaos.Proofs
