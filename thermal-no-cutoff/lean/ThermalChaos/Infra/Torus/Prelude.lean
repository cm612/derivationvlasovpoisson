module

public import ThermalChaos.Setting.Geometry
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Torus prelude: lattice, fundamental box, cell facts, Laplacian of norm-powers

Copied for Part E (`ThermalChaos`) from Part C (`VPFPChaos`), read-only source, with the
namespace changed and `cell`, `lattice`, `singularSet .torus`
replaced by the Part E definitions `cell`, `lattice`, `singularSet .torus` (definitionally equal).
Provenance (source file, theorem names):

* `VPFPChaos/Limit/Kernel.lean`: `periods_countable` (torus case, reproved for `singularSet`),
  `latticeSub`, `latticeSub_countable`, `exists_unique_shift_Ico`, `exists_unique_shift_Ioc`,
  `box_isAddFundamentalDomain`, `measurableSet_box`;
* `VPFPChaos/Hierarchy/FluxKernel.lean`: `cell_torus_eq`, `tile_lintegral`, `cell_norm_le`;
* `VPFPChaos/Hierarchy/Weight.lean`: `lattice_norm_ge`, `exists_lattice_near`;
* `VPFPChaos/Occupation/GeneratorBound.lean`: `occ_eval_fderiv`, `occ_second_comp_diag`,
  `occ_laplacian_comp`, `occ_laplacian_norm_sq` (needed by `Infra/Torus/Cutoff.lean`).
-/

@[expose] public section

namespace ThermalChaos

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal

/-- The periods of the geometry are countable (the lattice `ℤ³` for the torus). -/
theorem periods_countable (g : Geometry) : (singularSet g).Countable := by
  cases g with
  | torus =>
    let φ : (Fin 3 → ℤ) → Pos := fun n => WithLp.toLp 2 (fun i => (n i : ℝ))
    refine Set.Countable.mono ?_ (Set.countable_range φ)
    intro y hy
    have hy' : ∀ i, ∃ n : ℤ, y i = n := hy
    choose n hn using hy'
    refine ⟨n, ?_⟩
    ext i
    simp [φ, hn i]
  | trap _ => exact Set.countable_singleton _

/-- The lattice `ℤ³` of the torus periods, as an additive subgroup of `Pos`. -/
def latticeSub : AddSubgroup Pos where
  carrier := lattice
  add_mem' := by
    intro a b ha hb
    have ha' : ∀ i, ∃ n : ℤ, a i = n := ha
    have hb' : ∀ i, ∃ n : ℤ, b i = n := hb
    show ∀ i, ∃ n : ℤ, (a + b) i = n
    intro i
    obtain ⟨n, hn⟩ := ha' i
    obtain ⟨m, hm⟩ := hb' i
    exact ⟨n + m, by rw [PiLp.add_apply, hn, hm]; push_cast; ring⟩
  zero_mem' := by
    show ∀ i, ∃ n : ℤ, (0 : Pos) i = n
    intro i
    exact ⟨0, by simp⟩
  neg_mem' := by
    intro a ha
    have ha' : ∀ i, ∃ n : ℤ, a i = n := ha
    show ∀ i, ∃ n : ℤ, (-a) i = n
    intro i
    obtain ⟨n, hn⟩ := ha' i
    exact ⟨-n, by rw [PiLp.neg_apply, hn]; push_cast; ring⟩

instance latticeSub_countable : Countable latticeSub :=
  (periods_countable .torus).to_subtype

/-- The shifted-interval fact for `Ico`: each real has a unique integer shift into `[a, b)`. -/
theorem exists_unique_shift_Ico (a b t : ℝ) (hb : b = a + 1) :
    ∃! n : ℤ, t + n ∈ Set.Ico a b := by
  subst hb
  refine ⟨⌈a - t⌉, ⟨?_, ?_⟩, ?_⟩
  · have := Int.le_ceil (a - t)
    linarith
  · have := Int.ceil_lt_add_one (a - t)
    linarith
  · rintro m ⟨h1, h2⟩
    have hc1 := Int.le_ceil (a - t)
    have hc2 := Int.ceil_lt_add_one (a - t)
    have u1 : (m : ℝ) < ⌈a - t⌉ + 1 := by linarith
    have u2 : ((⌈a - t⌉ : ℤ) : ℝ) < m + 1 := by linarith
    have v1 : m < ⌈a - t⌉ + 1 := by exact_mod_cast u1
    have v2 : ⌈a - t⌉ < m + 1 := by exact_mod_cast u2
    omega

/-- The shifted-interval fact for `Ioc`: each real has a unique integer shift into `(a, b]`. -/
theorem exists_unique_shift_Ioc (a b t : ℝ) (hb : b = a + 1) :
    ∃! n : ℤ, t + n ∈ Set.Ioc a b := by
  subst hb
  refine ⟨⌊a - t⌋ + 1, ⟨?_, ?_⟩, ?_⟩
  · have := Int.lt_floor_add_one (a - t)
    push_cast
    linarith
  · have := Int.floor_le (a - t)
    push_cast
    linarith
  · rintro m ⟨h1, h2⟩
    have hf1 := Int.floor_le (a - t)
    have hf2 := Int.lt_floor_add_one (a - t)
    have u1 : (m : ℝ) < ⌊a - t⌋ + 2 := by linarith
    have u2 : (⌊a - t⌋ : ℝ) < m := by linarith
    have v1 : m < ⌊a - t⌋ + 2 := by exact_mod_cast u1
    have v2 : ⌊a - t⌋ < m := by exact_mod_cast u2
    omega

/-- A box `{z | ∀ i, z i ∈ J i}` is a fundamental domain for the lattice `ℤ³` when each `J i`
is a fundamental domain for `ℤ` acting on `ℝ` by translation. -/
theorem box_isAddFundamentalDomain (J : Fin 3 → Set ℝ) (hJm : ∀ i, MeasurableSet (J i))
    (hJ : ∀ i (t : ℝ), ∃! n : ℤ, t + n ∈ J i) :
    IsAddFundamentalDomain latticeSub {z : Pos | ∀ i, z i ∈ J i} volume := by
  have hmeas : MeasurableSet {z : Pos | ∀ i, z i ∈ J i} := by
    have e : {z : Pos | ∀ i, z i ∈ J i} = ⋂ i, (fun z : Pos => z i) ⁻¹' J i := by
      ext z
      simp
    rw [e]
    exact MeasurableSet.iInter fun i => (by fun_prop : Measurable fun z : Pos => z i) (hJm i)
  refine IsAddFundamentalDomain.mk' hmeas.nullMeasurableSet ?_
  intro z
  choose n hn using fun i => (hJ i (z i)).exists
  let g : Pos := WithLp.toLp 2 (fun i => (n i : ℝ))
  have hgi : ∀ i, g i = (n i : ℝ) := fun i => rfl
  have hg : g ∈ latticeSub := by
    show ∀ i, ∃ k : ℤ, g i = k
    exact fun i => ⟨n i, hgi i⟩
  refine ⟨⟨g, hg⟩, fun i => ?_, fun m hmz => ?_⟩
  · show (g + z) i ∈ J i
    rw [PiLp.add_apply, hgi, add_comm]
    exact hn i
  · obtain ⟨m', hm'⟩ := m
    have hm'' : ∀ i, ∃ k : ℤ, m' i = k := hm'
    choose k hk using hm''
    have hmz' : ∀ i, (m' + z) i ∈ J i := hmz
    have hkn : ∀ i, k i = n i := by
      intro i
      have h1 : z i + (k i : ℝ) ∈ J i := by
        have := hmz' i
        rw [PiLp.add_apply, hk i, add_comm] at this
        exact this
      exact (hJ i (z i)).unique h1 (hn i)
    apply Subtype.ext
    ext i
    rw [hk i, hkn i, hgi i]

/-- Measurability of the box `{z | ∀ i, z i ∈ J i}`. -/
theorem measurableSet_box (J : Fin 3 → Set ℝ) (hJm : ∀ i, MeasurableSet (J i)) :
    MeasurableSet {z : Pos | ∀ i, z i ∈ J i} := by
  have e : {z : Pos | ∀ i, z i ∈ J i} = ⋂ i, (fun z : Pos => z i) ⁻¹' J i := by
    ext z
    simp
  rw [e]
  exact MeasurableSet.iInter fun i => (by fun_prop : Measurable fun z : Pos => z i) (hJm i)

theorem cell_torus_eq : cell = {z : Pos | ∀ i, z i ∈ Set.Ico (0:ℝ) 1} := by
  ext z; simp [cell]
theorem tile_lintegral (F : Pos → ℝ≥0∞) :
    ∫⁻ y, F y = ∑' n : latticeSub, ∫⁻ y in cell, F (y + n) := by
  have hD := box_isAddFundamentalDomain (fun _ => Set.Ico (0:ℝ) 1) (fun _ => measurableSet_Ico)
    (fun _ t => exists_unique_shift_Ico 0 1 t (by ring))
  rw [← cell_torus_eq] at hD
  rw [hD.lintegral_eq_tsum'']
  congr 1
  ext n
  congr 1
  funext y
  show F ((n : Pos) + y) = F (y + (n : Pos))
  rw [add_comm]


theorem cell_norm_le (y : Pos) (hy : y ∈ cell) : ‖y‖ ≤ 2 := by
  rw [cell_torus_eq] at hy
  have h3 : ∀ i, y i ^ 2 ≤ 1 := fun i => by
    have := hy i
    nlinarith [this.1, this.2]
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.2
  refine ⟨by norm_num, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  have : ∑ i : Fin 3, y i ^ 2 ≤ ∑ _i : Fin 3, (1:ℝ) := Finset.sum_le_sum (fun i _ => h3 i)
  simp at this
  nlinarith

/-- A nonzero lattice point has norm at least one. -/
theorem lattice_norm_ge (n : Pos) (hn : n ∈ lattice) (h0 : n ≠ 0) : 1 ≤ ‖n‖ := by
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (by ext i; simpa using h i)
  obtain ⟨m, hm⟩ := hn i
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hi (by simp [hm])
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ m ^ 2 := by
      have := Int.one_le_abs hm0
      nlinarith [sq_abs m]
    exact_mod_cast this
  have h2 : (n i) ^ 2 ≤ ‖n‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have := Finset.single_le_sum (f := fun j => ‖n j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [Real.norm_eq_abs, sq_abs] using this
  have h3 : (1 : ℝ) ≤ ‖n‖ ^ 2 := by
    rw [hm] at h2
    exact le_trans h1 (by simpa [hm] using h2)
  nlinarith [norm_nonneg n]

/-- Every point is within `9/10` of a lattice point. -/
theorem exists_lattice_near (x : Pos) : ∃ n ∈ lattice, ‖x - n‖ ≤ 9 / 10 := by
  let n : Pos := WithLp.toLp 2 (fun i : Fin 3 => (round (x i) : ℝ))
  have hn : n ∈ lattice := fun i => ⟨round (x i), rfl⟩
  refine ⟨n, hn, ?_⟩
  rw [EuclideanSpace.norm_eq]
  have hc : ∀ i, (x - n) i = x i - round (x i) := fun i => by simp [n]
  have hsum : ∑ i, ‖(x - n) i‖ ^ 2 ≤ 81 / 100 := by
    have hb : ∀ i, ‖(x - n) i‖ ^ 2 ≤ 1 / 4 := by
      intro i
      rw [hc, Real.norm_eq_abs, sq_abs]
      have h1 := abs_sub_round (x i)
      calc (x i - round (x i)) ^ 2 = |x i - round (x i)| ^ 2 := (sq_abs _).symm
        _ ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 1 / 4 := by norm_num
    calc ∑ i, ‖(x - n) i‖ ^ 2 ≤ ∑ _i : Fin 3, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => hb i
      _ = 3 / 4 := by simp; norm_num
      _ ≤ 81 / 100 := by norm_num
  rw [Real.sqrt_le_left (by norm_num)]
  linarith [hsum]

/-- Evaluation at a fixed direction commutes with differentiating a
continuous-linear-map-valued function. -/
private theorem occ_eval_fderiv {F : Pos → Pos →L[ℝ] ℝ} {x : Pos}
    (hF : DifferentiableAt ℝ F x) (e : Pos) :
    fderiv ℝ (fun y => F y e) x = (ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ F x) :=
  ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x hF.hasFDerivAt).fderiv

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

end ThermalChaos
