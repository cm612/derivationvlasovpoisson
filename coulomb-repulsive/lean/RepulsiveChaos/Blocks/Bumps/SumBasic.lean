module
public import RepulsiveChaos.Blocks.Bumps.Family

/-! # Part BE, basic calculus of the encounter bumps (BS0, BS1). -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal

variable {N : ℕ}

/-- Gradient of a finite sum of differentiable functions, with a scalar factor. -/
theorem gradient_const_mul_fin_sum {ι : Type*} [Fintype ι] (c : ℝ) (G : ι → Pos → ℝ)
    (hG : ∀ i, Differentiable ℝ (G i)) (x : Pos) :
    gradient (fun v => c * ∑ i, G i v) x = c • ∑ i, gradient (G i) x := by
  unfold gradient
  have hf : fderiv ℝ (fun v => c * ∑ i, G i v) x = c • ∑ i, fderiv ℝ (G i) x := by
    have h := (HasFDerivAt.sum (u := Finset.univ) (fun i _ => (hG i x).hasFDerivAt)).const_mul c
    have e : (fun v => c * ∑ i, G i v) = (fun y => c * (∑ i ∈ Finset.univ, G i) y) := by
      funext v; simp [Finset.sum_apply]
    rw [e]
    exact h.fderiv
  rw [hf, map_smul, map_sum]

/-- The removable factor `ψ ⊗ ψ` restricted to the trace: smoothness of `bumpAt` in the phase variable. -/
theorem bumpAt_contDiff (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (j : Fin N) (u : ℝ) :
    ContDiff ℝ 1 (fun p : Phase => bumpAt ψ b j u p) := by
  obtain ⟨hsm, -, -, -⟩ := hψ
  have h1 : ContDiff ℝ 1 (fun p : Phase => ((blockH N * bumpW b.δ N)⁻¹) • (p.1 - u • p.2 - (blockInitial b j).1)) := by
    fun_prop
  have h2 : ContDiff ℝ 1 (fun p : Phase => ((bumpW b.δ N)⁻¹) • (p.2 - (blockInitial b j).2)) := by
    fun_prop
  exact ((hsm.of_le (by simp)).comp h1).mul ((hsm.of_le (by simp)).comp h2)

theorem list_map_sum_fin {α M : Type*} [AddCommMonoid M] (l : List α) (g : α → M) :
    (l.map g).sum = ∑ a : Fin l.length, g l[a] := by
  conv_lhs => rw [← List.ofFn_getElem (xs := l)]
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

/-- (BS0) Basic properties of the ungated bump. -/
theorem bumpAt_basic (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (j : Fin N) :
    (∀ u z, 0 ≤ bumpAt ψ b j u z ∧ bumpAt ψ b j u z ≤ 1) ∧
    (∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase => bumpAt ψ b j u p)) ∧
    ∀ (es : List (GroupEntry N)) (u : ℝ) (z : Phase),
      gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2 =
        (bumpW b.δ N)^2 • ((encList es).map (fun p => if u < p.1.time then
          gradient (fun v => bumpAt ψ b p.2 u (z.1,v)) z.2 else 0)).sum := by
  have hbd := hψ.2.1
  refine ⟨fun u z => ⟨?_, ?_⟩, fun u => bumpAt_contDiff ψ hψ b j u, ?_⟩
  · unfold bumpAt
    exact mul_nonneg (hbd _).1 (hbd _).1
  · unfold bumpAt
    exact mul_le_one₀ (hbd _).2 (hbd _).1 (hbd _).2
  · intro es u z
    have hDiff : ∀ (j : Fin N) (u : ℝ), Differentiable ℝ (fun v : Pos => bumpAt ψ b j u (z.1, v)) :=
      fun j u => ((bumpAt_contDiff ψ hψ b j u).differentiable (by norm_num)).comp
        ((differentiable_const z.1).prodMk differentiable_id)
    have key := gradient_const_mul_fin_sum ((bumpW b.δ N)^2)
      (fun a : Fin (encList es).length => fun v : Pos =>
        if u < ((encList es)[a]).1.time then bumpAt ψ b ((encList es)[a]).2 u (z.1, v) else 0)
      (fun a => by
        by_cases h : u < ((encList es)[a]).1.time
        · simp only [h, ite_true]; exact hDiff _ _
        · simp only [h, ite_false]; exact differentiable_const _) z.2
    simp only [encounterBump_eq_sum, list_map_sum_fin]
    rw [key]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : u < ((encList es)[a]).1.time
    · simp only [h, ite_true]
    · simp only [h, ite_false]
      have hc : gradient (fun _ : Pos => (0:ℝ)) z.2 = 0 := by
        have := gradient_const (F := Pos) (c := (0:ℝ)) (x := z.2)
        exact this
      exact hc

/-- (BS1) Free transport along a path: the derivative of `bumpAt` along the trajectory is the pairing with the acceleration. -/
theorem bumpAt_hasDerivAt (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (j : Fin N)
    (x v a : ℝ → Pos) (u : ℝ) (hx : HasDerivAt x (v u) u) (hv : HasDerivAt v (a u) u) :
    HasDerivAt (fun r => bumpAt ψ b j r (x r, v r))
      (inner ℝ (a u) (gradient (fun w => bumpAt ψ b j u (x u, w)) (v u))) u := by
  have hsm := hψ.1
  have hψd : ∀ p : Pos, DifferentiableAt ℝ ψ p := fun p =>
    (hsm.of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).differentiable (by simp) p
  set c : ℝ := (blockH N * bumpW b.δ N)⁻¹ with hc
  set d : ℝ := (bumpW b.δ N)⁻¹ with hd
  set x0 : Pos := (blockInitial b j).1 with hx0
  set v0 : Pos := (blockInitial b j).2 with hv0
  -- trajectory factors
  have hαR : HasDerivAt (fun r => c • (x r - r • v r - x0)) (c • (v u - (u • a u + (1:ℝ) • v u))) u := by
    have h1 : HasDerivAt (fun r : ℝ => r • v r) (u • a u + (1:ℝ) • v u) u :=
      (hasDerivAt_id' u).smul hv
    exact ((hx.sub h1).sub_const x0).const_smul c
  have hβR : HasDerivAt (fun r => d • (v r - v0)) (d • a u) u :=
    (hv.sub_const v0).const_smul d
  -- the line through `v u` in direction `a u`
  have hline : HasDerivAt (fun s : ℝ => v u + s • a u) (a u) 0 := by
    have := ((hasDerivAt_id' (0:ℝ)).smul_const (a u)).const_add (v u)
    simpa using this
  set G : Pos → ℝ := fun w => bumpAt ψ b j u (x u, w) with hG
  have hGdiff : Differentiable ℝ G := by
    have h := (bumpAt_contDiff ψ hψ b j u).differentiable (by norm_num)
    exact h.comp ((differentiable_const (x u)).prodMk differentiable_id)
  have hGd : DifferentiableAt ℝ G (v u) := hGdiff (v u)
  have hlineG : HasDerivAt (G ∘ fun s : ℝ => v u + s • a u) (fderiv ℝ G (v u) (a u)) 0 := by
    have h' : HasFDerivAt G (fderiv ℝ G (v u)) ((fun s : ℝ => v u + s • a u) 0) := by
      simpa using hGd.hasFDerivAt
    exact h'.comp_hasDerivAt 0 hline
  -- product rule along the line
  have hαL : HasDerivAt (fun s : ℝ => c • (x u - u • (v u + s • a u) - x0)) (c • (-(u • a u))) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => u • (v u + s • a u)) (u • a u) 0 := hline.const_smul u |>.congr_deriv (by simp)
    exact ((h1.const_sub (x u)).sub_const x0).const_smul c |>.congr_deriv (by simp)
  have hβL : HasDerivAt (fun s : ℝ => d • (v u + s • a u - v0)) (d • a u) 0 :=
    ((hline.sub_const v0)).const_smul d |>.congr_deriv (by simp)
  have hR := ((hψd (c • (x u - u • v u - x0))).hasFDerivAt.comp_hasDerivAt u hαR).mul
    ((hψd (d • (v u - v0))).hasFDerivAt.comp_hasDerivAt u hβR)
  have hQ := ((hψd _).hasFDerivAt.comp_hasDerivAt 0 hαL).mul ((hψd _).hasFDerivAt.comp_hasDerivAt 0 hβL)
  have hQeq : fderiv ℝ G (v u) (a u) = _ := hlineG.unique hQ
  have hin : inner ℝ (a u) (gradient G (v u)) = fderiv ℝ G (v u) (a u) := by
    rw [inner_gradient_right]; simp
  rw [hin, hQeq]
  have hA : c • (v u - (u • a u + (1:ℝ) • v u)) = c • (-(u • a u)) := by
    congr 1; module
  rw [hA] at hR
  convert hR using 1
  all_goals (try simp only [Function.comp_apply, zero_smul, add_zero])
  all_goals (try rfl)

end RepulsiveChaos.BlockTestSplit
