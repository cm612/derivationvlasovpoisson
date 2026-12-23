module
public import VPFPChaos.Infra.Girsanov.Gauss
public import VPFPChaos.Infra.Dynkin.Mesh
public import VPFPChaos.Infra.Entropy.Density
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
/-!
# The discrete Girsanov theorem on a mesh (blueprint G6)
Blueprint `harness/blueprint/GIRSANOV.md` (decision P2), statements in `scratch/blueprint/Girsanov.lean`
(section `mesh`). With `h = T/n` and mesh times `t_m = mesh 0 T n m`, the density
`e^{-Λ}` of the frozen drift `δ_m` tilts the Wiener increments, and under the tilted law the shifted
steps `Δw_m + h δ_m` are i.i.d. Gaussians. The proof is an induction on the number of steps, in
lintegral form: the step conditions on the past `filt t_M` (independent of the next increment) and
applies `gauss_shift` to the increment.
Main declarations: `Lam`, `meshVec`, `measurable_Lam`, `measurable_meshVec`, `law_meshVec_density`,
`integral_Lam`, `klDiv_meshVec_le`.
-/
@[expose] public section
namespace VPFPChaos.Girsanov
open CoulombCutoff MeasureTheory ProbabilityTheory VPFPChaos.Dynkin InformationTheory
open scoped NNReal ENNReal

section pi_snoc

variable {β : Type*} [MeasurableSpace β]

/-- The map `(y, x) ↦ Fin.snoc y x` is measurable. -/
theorem measurable_snoc_pair (M : ℕ) :
    Measurable (fun q : (Fin M → β) × β =>
      (Fin.snoc (α := fun _ => β) q.1 q.2 : Fin (M + 1) → β)) := by
  refine measurable_pi_iff.2 fun i => ?_
  induction i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact measurable_snd
  | cast j => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

/-- Splitting the last coordinate off a product of identical probability measures. -/
theorem measure_pi_succ_eq_map (G : Measure β) [IsProbabilityMeasure G] (M : ℕ) :
    Measure.pi (fun _ : Fin (M + 1) => G)
      = ((Measure.pi fun _ : Fin M => G).prod G).map
          (fun q : (Fin M → β) × β => (Fin.snoc (α := fun _ => β) q.1 q.2 : Fin (M + 1) → β)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_snoc_pair M) (MeasurableSet.univ_pi hs)]
  have hpre : (fun q : (Fin M → β) × β =>
      (Fin.snoc (α := fun _ => β) q.1 q.2 : Fin (M + 1) → β)) ⁻¹' Set.univ.pi s
      = (Set.univ.pi fun j : Fin M => s (Fin.castSucc j)) ×ˢ s (Fin.last M) := by
    ext ⟨y, x⟩
    simp [Set.mem_univ_pi, Fin.forall_fin_succ']
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]

/-- The lintegral over `Fin (M+1)`-indexed products splits as an integral over the first `M`
coordinates and an integral over the last one. -/
theorem lintegral_pi_succ (G : Measure β) [IsProbabilityMeasure G] (M : ℕ)
    {f : (Fin (M + 1) → β) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(Measure.pi fun _ : Fin (M + 1) => G)
      = ∫⁻ y, ∫⁻ x, f (Fin.snoc (α := fun _ => β) y x) ∂G ∂(Measure.pi fun _ : Fin M => G) := by
  rw [measure_pi_succ_eq_map G M, lintegral_map hf (measurable_snoc_pair M)]
  exact lintegral_prod _ ((hf.comp (measurable_snoc_pair M)).aemeasurable)

end pi_snoc

section gauss_lintegral

/-- The Gaussian shift in lintegral form, for a bounded nonnegative measurable `F`. -/
theorem lintegral_gauss_shift {N : ℕ} (h : ℝ≥0) (hh : h ≠ 0) (δ : Fin N → Pos)
    {F : (Fin N → Pos) → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) {B : ℝ}
    (hB : ∀ x, |F x| ≤ B) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(∑ i, inner ℝ (δ i) (x i)) - (h : ℝ) / 2 * ∑ i, ‖δ i‖ ^ 2)
        * F (fun i => x i + (h : ℝ) • δ i)) ∂(Measure.pi fun _ : Fin N => gaussPos h)
      = ∫⁻ x, ENNReal.ofReal (F x) ∂(Measure.pi fun _ : Fin N => gaussPos h) := by
  have hexp : Integrable (fun x : Fin N → Pos =>
      Real.exp (-(∑ i, inner ℝ (δ i) (x i)) - (h : ℝ) / 2 * ∑ i, ‖δ i‖ ^ 2))
      (Measure.pi fun _ : Fin N => gaussPos h) := by
    apply Integrable.of_integral_ne_zero
    have hone := gauss_shift h hh δ (H := fun _ => (1 : ℝ)) measurable_const (B := 1)
      (fun _ => by simp)
    simp only [mul_one] at hone
    rw [hone]
    simp
  have hFint : Integrable F (Measure.pi fun _ : Fin N => gaussPos h) :=
    Integrable.mono' (integrable_const B) hF.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hB x)
  have hshift : Measurable (fun x : Fin N → Pos => F (fun i => x i + (h : ℝ) • δ i)) :=
    hF.comp (measurable_pi_iff.2 fun i => (measurable_pi_apply i).add_const _)
  have hint : Integrable (fun x : Fin N → Pos =>
      Real.exp (-(∑ i, inner ℝ (δ i) (x i)) - (h : ℝ) / 2 * ∑ i, ‖δ i‖ ^ 2)
        * F (fun i => x i + (h : ℝ) • δ i)) (Measure.pi fun _ : Fin N => gaussPos h) :=
    (hexp.bdd_mul hshift.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hB _)).congr
      (ae_of_all _ fun x => mul_comm _ _)
  have hnn1 : 0 ≤ᵐ[Measure.pi fun _ : Fin N => gaussPos h] fun x : Fin N → Pos =>
      Real.exp (-(∑ i, inner ℝ (δ i) (x i)) - (h : ℝ) / 2 * ∑ i, ‖δ i‖ ^ 2)
        * F (fun i => x i + (h : ℝ) • δ i) :=
    ae_of_all _ fun x => mul_nonneg (Real.exp_pos _).le (hF0 _)
  have hnn2 : 0 ≤ᵐ[Measure.pi fun _ : Fin N => gaussPos h] F := ae_of_all _ hF0
  calc _ = ENNReal.ofReal (∫ x, Real.exp (-(∑ i, inner ℝ (δ i) (x i))
              - (h : ℝ) / 2 * ∑ i, ‖δ i‖ ^ 2) * F (fun i => x i + (h : ℝ) • δ i)
              ∂(Measure.pi fun _ : Fin N => gaussPos h)) :=
          (ofReal_integral_eq_lintegral_ofReal hint hnn1).symm
    _ = ENNReal.ofReal (∫ x, F x ∂(Measure.pi fun _ : Fin N => gaussPos h)) := by
          rw [gauss_shift h hh δ hF hB]
    _ = _ := ofReal_integral_eq_lintegral_ofReal hFint hnn2

end gauss_lintegral

section mesh

variable {U : Type*} [MeasurableSpace U] {N : ℕ} {ν : Measure U} [IsProbabilityMeasure ν]
  {W : Measure C(ℝ≥0, Pos)}

/-- Log-likelihood over the first `M` mesh steps of the frozen drift. -/
noncomputable def LamM (T : ℝ≥0) (n : ℕ) (δf : ℕ → Samp U N → Fin N → Pos) (M : ℕ)
    (p : Samp U N) : ℝ :=
  ∑ m ∈ Finset.range M, ∑ i, (inner ℝ (δf m p i) (incr (mesh 0 T n m) (T / n) p i)
    + ((T / n : ℝ≥0) : ℝ) / 2 * ‖δf m p i‖ ^ 2)

/-- Log-likelihood of a drift frozen on the mesh: `Λ = ∑_m ∑_i (δ_m^i · Δw_m^i + h |δ_m^i|²/2)`. -/
noncomputable def Lam (T : ℝ≥0) (n : ℕ) (δf : ℕ → Samp U N → Fin N → Pos) (p : Samp U N) : ℝ :=
  ∑ m ∈ Finset.range n, ∑ i, (inner ℝ (δf m p i) (incr (mesh 0 T n m) (T / n) p i)
    + ((T / n : ℝ≥0) : ℝ) / 2 * ‖δf m p i‖ ^ 2)

/-- Data of the first `M` shifted Gaussian steps: the initial data and `Δw_m + h δ_m`. -/
noncomputable def meshVecM (T : ℝ≥0) (n : ℕ) (δf : ℕ → Samp U N → Fin N → Pos) (M : ℕ)
    (p : Samp U N) : U × (Fin M → Fin N → Pos) :=
  (p.1, fun m i => incr (mesh 0 T n m) (T / n) p i + ((T / n : ℝ≥0) : ℝ) • δf m p i)

/-- Data of the shifted Gaussian steps: the initial data and `Δw_m + h δ_m`. -/
noncomputable def meshVec (T : ℝ≥0) (n : ℕ) (δf : ℕ → Samp U N → Fin N → Pos) (p : Samp U N) :
    U × (Fin n → Fin N → Pos) :=
  (p.1, fun m i => incr (mesh 0 T n m) (T / n) p i + ((T / n : ℝ≥0) : ℝ) • δf m p i)

theorem Lam_eq_LamM (T : ℝ≥0) (n : ℕ) (δf : ℕ → Samp U N → Fin N → Pos) :
    Lam T n δf = LamM T n δf n := rfl

theorem meshVec_eq_meshVecM (T : ℝ≥0) (n : ℕ) (δf : ℕ → Samp U N → Fin N → Pos) :
    meshVec T n δf = meshVecM T n δf n := rfl

/-- The increment over a window ending before `t` is `ℱ_t`-measurable. -/
theorem measurable_incr_filt (t t' h : ℝ≥0) (hle : t' + h ≤ t) (i : Fin N) :
    Measurable[filt (U := U) (N := N) t] (fun p : Samp U N => incr t' h p i) := by
  have ht' : t' ≤ t := le_trans (le_self_add) hle
  unfold incr
  exact (measurable_filt_noise t (t' + h) hle i).sub (measurable_filt_noise t t' ht' i)

/-- A `ℱ_s`-measurable drift is `ℱ_t`-measurable for `s ≤ t`. -/
theorem measurable_filt_mono {s t : ℝ≥0} (hst : s ≤ t) {f : Samp U N → Fin N → Pos}
    (hf : Measurable[filt (U := U) (N := N) s] f) :
    Measurable[filt (U := U) (N := N) t] f :=
  hf.mono (filt_mono hst) le_rfl

/-- Measurability of the log-likelihood over the first `M` steps. -/
theorem measurable_LamM (T : ℝ≥0) (n : ℕ) (δf : ℕ → Samp U N → Fin N → Pos)
    (hm : ∀ m, Measurable (δf m)) (M : ℕ) : Measurable (LamM T n δf M) := by
  unfold LamM
  refine Finset.measurable_sum _ fun m _ => Finset.measurable_sum _ fun i _ => ?_
  have hd : Measurable (fun p : Samp U N => δf m p i) :=
    (measurable_pi_apply i).comp (hm m)
  have hI : Measurable (fun p : Samp U N => incr (mesh 0 T n m) (T / n) p i) :=
    (measurable_pi_apply i).comp (measurable_incr _ _)
  exact (Continuous.measurable2 continuous_inner hd hI).add ((hd.norm.pow_const 2).const_mul _)

/-- Measurability of the log-likelihood `Λ`. -/
theorem measurable_Lam (T : ℝ≥0) (n : ℕ) (δf : ℕ → Samp U N → Fin N → Pos)
    (hm : ∀ m, Measurable (δf m)) : Measurable (Lam T n δf) :=
  measurable_LamM T n δf hm n

/-- The coordinates of the inner product with a unit basis vector. -/
theorem inner_single_eq (k : Fin 3) (x : Pos) :
    inner ℝ (EuclideanSpace.single k (1 : ℝ)) x = x k := by
  simp [EuclideanSpace.inner_single_left]

/-- The increment of the noise is centred against a bounded `ℱ_t`-measurable vector. -/
theorem integral_inner_incr_zero (hW : IsWienerMeasure W) (t h : ℝ≥0) (i : Fin N)
    {δ : Samp U N → Pos} (hδ : Measurable[filt (U := U) (N := N) t] δ) {Cδ : ℝ}
    (hb : ∀ p, ‖δ p‖ ≤ Cδ) :
    ∫ p, inner ℝ (δ p) (incr t h p i) ∂(Pr ν W) = 0 := by
  haveI := hW.isProbabilityMeasure
  have hx : Measurable (fun p : Samp U N => incr t h p i) :=
    (measurable_pi_apply i).comp (measurable_incr t h)
  have hnorm : Integrable (fun p : Samp U N => ‖incr t h p i‖) (Pr ν W) := by
    simpa using integrable_norm_incr_rpow hW t h i (q := 1) zero_le_one
  have hdec : ∀ p, inner ℝ (δ p) (incr t h p i)
      = ∑ k : Fin 3, δ p k * inner ℝ (EuclideanSpace.single k (1 : ℝ)) (incr t h p i) := by
    intro p
    simp [PiLp.inner_apply, EuclideanSpace.inner_single_left, mul_comm]
  have hcoordδ : ∀ k : Fin 3, Measurable[filt (U := U) (N := N) t] (fun p => δ p k) :=
    fun k => (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.measurable.comp hδ
  have hBk : ∀ k : Fin 3, ∀ p, |δ p k| ≤ Cδ := fun k p => by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ k).trans (hb p)
  have hterm : ∀ k : Fin 3, Integrable (fun p : Samp U N =>
      δ p k * inner ℝ (EuclideanSpace.single k (1 : ℝ)) (incr t h p i)) (Pr ν W) := by
    intro k
    have hg : Integrable (fun p : Samp U N =>
        inner ℝ (EuclideanSpace.single k (1 : ℝ)) (incr t h p i)) (Pr ν W) := by
      refine Integrable.mono' hnorm
        ((((continuous_const.inner continuous_id)).measurable.comp hx)).aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      rw [inner_single_eq]
      exact PiLp.norm_apply_le _ k
    refine Integrable.bdd_mul (c := Cδ) hg
      ((hcoordδ k).mono (filt_le t) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun p => hBk k p)
  calc ∫ p, inner ℝ (δ p) (incr t h p i) ∂(Pr ν W)
      = ∫ p, ∑ k : Fin 3, δ p k * inner ℝ (EuclideanSpace.single k (1 : ℝ)) (incr t h p i)
          ∂(Pr ν W) := integral_congr_ae (ae_of_all _ hdec)
    _ = ∑ k : Fin 3, ∫ p, δ p k * inner ℝ (EuclideanSpace.single k (1 : ℝ)) (incr t h p i)
          ∂(Pr ν W) := integral_finsetSum _ fun k _ => hterm k
    _ = 0 := Finset.sum_eq_zero fun k _ =>
          integral_mul_incr_inner hW t h i (EuclideanSpace.single k (1 : ℝ)) (hcoordδ k) (hBk k)

/-- The exponent `-⟨δ,x⟩ - h|δ|²/2` of one Gaussian step with `h = T/n`. -/
noncomputable def stepExp (T : ℝ≥0) (n : ℕ) (δ x : Fin N → Pos) : ℝ :=
  -(∑ i, inner ℝ (δ i) (x i)) - ((T / n : ℝ≥0) : ℝ) / 2 * ∑ i, ‖δ i‖ ^ 2

theorem neg_LamM_succ (T : ℝ≥0) (n : ℕ) (δf : ℕ → Samp U N → Fin N → Pos) (M : ℕ)
    (p : Samp U N) :
    -LamM T n δf (M + 1) p
      = -LamM T n δf M p + stepExp T n (δf M p) (incr (mesh 0 T n M) (T / n) p) := by
  simp only [LamM, stepExp, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.mul_sum]
  ring

theorem meshVecM_succ (T : ℝ≥0) (n : ℕ) (δf : ℕ → Samp U N → Fin N → Pos) (M : ℕ)
    (p : Samp U N) :
    meshVecM T n δf (M + 1) p = ((meshVecM T n δf M p).1,
      Fin.snoc (α := fun _ => Fin N → Pos) (meshVecM T n δf M p).2
        (fun i => incr (mesh 0 T n M) (T / n) p i + ((T / n : ℝ≥0) : ℝ) • δf M p i)) := by
  refine Prod.ext rfl (funext fun m => ?_)
  induction m using Fin.lastCases with
  | last => simp [meshVecM]
  | cast j => simp [meshVecM]

theorem mesh_le (T : ℝ≥0) (n : ℕ) {m k : ℕ} (hmk : m ≤ k) :
    mesh 0 T n m ≤ mesh 0 T n k := by
  unfold mesh
  gcongr

theorem mesh_succ_eq (T : ℝ≥0) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    mesh 0 T n (m + 1) = mesh 0 T n m + T / n := by
  rw [mesh_step 0 T hn (by positivity) m, tsub_zero]

/-- Pairing of measurable maps for an explicitly given domain σ-algebra. -/
theorem measurable_prodMk' {X Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (m : MeasurableSpace X) {f : X → Y} {g : X → Z} (hf : Measurable[m] f)
    (hg : Measurable[m] g) : Measurable[m] (fun x => (f x, g x)) := by
  letI := m
  exact Measurable.prodMk hf hg

/-- Measurability of a Pi-valued map for an explicitly given domain σ-algebra. -/
theorem measurable_pi_filt' {X : Type*} {ι : Type*} {Z : ι → Type*} [∀ i, MeasurableSpace (Z i)]
    (m : MeasurableSpace X) {f : X → ∀ i, Z i} (hf : ∀ i, Measurable[m] (fun x => f x i)) :
    Measurable[m] f := by
  letI := m
  exact measurable_pi_iff.2 hf

theorem measurable_LamM_filt (T : ℝ≥0) (n : ℕ) (hn : 0 < n) (δf : ℕ → Samp U N → Fin N → Pos)
    (hm : ∀ m, Measurable[filt (U := U) (N := N) (mesh 0 T n m)] (δf m)) (M : ℕ) :
    Measurable[filt (U := U) (N := N) (mesh 0 T n M)] (LamM T n δf M) := by
  unfold LamM
  refine Finset.measurable_sum _ fun m hmM => Finset.measurable_sum _ fun i _ => ?_
  have hmM' : (m : ℕ) < M := Finset.mem_range.1 hmM
  have hle : mesh 0 T n m ≤ mesh 0 T n M := mesh_le T n hmM'.le
  have hadd : mesh 0 T n m + T / n ≤ mesh 0 T n M := by
    rw [← mesh_succ_eq T hn m]; exact mesh_le T n (Nat.succ_le_of_lt hmM')
  have hd : Measurable[filt (U := U) (N := N) (mesh 0 T n M)] (fun p : Samp U N => δf m p i) :=
    (measurable_pi_apply i).comp (measurable_filt_mono hle (hm m))
  have hI : Measurable[filt (U := U) (N := N) (mesh 0 T n M)]
      (fun p : Samp U N => incr (mesh 0 T n m) (T / n) p i) :=
    measurable_incr_filt _ _ _ hadd i
  exact (Measurable.inner hd hI).add (((continuous_norm.pow 2).measurable.comp hd).const_mul _)

theorem measurable_meshVecM_filt (T : ℝ≥0) (n : ℕ) (hn : 0 < n) (δf : ℕ → Samp U N → Fin N → Pos)
    (hm : ∀ m, Measurable[filt (U := U) (N := N) (mesh 0 T n m)] (δf m)) (M : ℕ) :
    Measurable[filt (U := U) (N := N) (mesh 0 T n M)] (meshVecM T n δf M) := by
  unfold meshVecM
  refine measurable_prodMk' _ (measurable_filt_fst _)
    (measurable_pi_filt' _ fun m => measurable_pi_filt' _ fun i => ?_)
  have hmM : (m : ℕ) < M := m.2
  have hle : mesh 0 T n m ≤ mesh 0 T n M := mesh_le T n hmM.le
  have hadd : mesh 0 T n m + T / n ≤ mesh 0 T n M := by
    rw [← mesh_succ_eq T hn m]; exact mesh_le T n (Nat.succ_le_of_lt hmM)
  have hd : Measurable[filt (U := U) (N := N) (mesh 0 T n M)] (fun p : Samp U N => δf m p i) :=
    (measurable_pi_apply i).comp (measurable_filt_mono hle (hm m))
  exact (measurable_incr_filt _ _ _ hadd i).add
    ((continuous_const_smul ((T / n : ℝ≥0) : ℝ)).measurable.comp hd)

/-- The past-measurability of the triple `(meshVecM M, LamM M, δf M)` at mesh time `t_M`. -/
theorem measurable_Z_filt (T : ℝ≥0) (n : ℕ) (hn : 0 < n) (δf : ℕ → Samp U N → Fin N → Pos)
    (hm : ∀ m, Measurable[filt (U := U) (N := N) (mesh 0 T n m)] (δf m)) (M : ℕ) :
    Measurable[filt (U := U) (N := N) (mesh 0 T n M)]
      (fun p : Samp U N => (meshVecM T n δf M p, LamM T n δf M p, δf M p)) :=
  measurable_prodMk' _ (measurable_meshVecM_filt T n hn δf hm M)
    (measurable_prodMk' _ (measurable_LamM_filt T n hn δf hm M) (hm M))

/-- The integrand of one induction step, as a function of the past `z` and the increment `x`. -/
noncomputable def stepIntegrand (T : ℝ≥0) (n M : ℕ) (H : U × (Fin (M + 1) → Fin N → Pos) → ℝ)
    (z : (U × (Fin M → Fin N → Pos)) × ℝ × (Fin N → Pos)) (x : Fin N → Pos) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-z.2.1)) * ENNReal.ofReal (Real.exp (stepExp T n z.2.2 x))
    * ENNReal.ofReal (H (z.1.1, Fin.snoc (α := fun _ => Fin N → Pos) z.1.2
        (fun i => x i + ((T / n : ℝ≥0) : ℝ) • z.2.2 i)))

theorem measurable_stepIntegrand (T : ℝ≥0) (n M : ℕ) {H : U × (Fin (M + 1) → Fin N → Pos) → ℝ}
    (hH : Measurable H) :
    Measurable (fun q : ((U × (Fin M → Fin N → Pos)) × ℝ × (Fin N → Pos)) × (Fin N → Pos) =>
      stepIntegrand T n M H q.1 q.2) := by
  have hL : Measurable (fun q : ((U × (Fin M → Fin N → Pos)) × ℝ × (Fin N → Pos)) × (Fin N → Pos)
      => q.1.2.1) := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hδ : Measurable (fun q : ((U × (Fin M → Fin N → Pos)) × ℝ × (Fin N → Pos)) × (Fin N → Pos)
      => q.1.2.2) := measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hδi : ∀ i, Measurable (fun q : ((U × (Fin M → Fin N → Pos)) × ℝ × (Fin N → Pos)) × (Fin N → Pos)
      => q.1.2.2 i) := fun i => (measurable_pi_apply i).comp hδ
  have hxi : ∀ i, Measurable (fun q : ((U × (Fin M → Fin N → Pos)) × ℝ × (Fin N → Pos)) × (Fin N → Pos)
      => q.2 i) := fun i => (measurable_pi_apply i).comp measurable_snd
  have hS1 : Measurable (fun q : ((U × (Fin M → Fin N → Pos)) × ℝ × (Fin N → Pos)) × (Fin N → Pos)
      => ∑ i, inner ℝ (q.1.2.2 i) (q.2 i)) :=
    Finset.measurable_sum _ fun i _ => Continuous.measurable2 continuous_inner (hδi i) (hxi i)
  have hS2 : Measurable (fun q : ((U × (Fin M → Fin N → Pos)) × ℝ × (Fin N → Pos)) × (Fin N → Pos)
      => ∑ i, ‖q.1.2.2 i‖ ^ 2) :=
    Finset.measurable_sum _ fun i _ => ((hδi i).norm).pow_const 2
  have hexp : Measurable (fun q : ((U × (Fin M → Fin N → Pos)) × ℝ × (Fin N → Pos)) × (Fin N → Pos)
      => Real.exp (stepExp T n q.1.2.2 q.2)) := by
    refine Real.measurable_exp.comp ?_
    unfold stepExp
    exact hS1.neg.sub (hS2.const_mul _)
  have hsh : Measurable (fun q : ((U × (Fin M → Fin N → Pos)) × ℝ × (Fin N → Pos)) × (Fin N → Pos)
      => (fun i => q.2 i + ((T / n : ℝ≥0) : ℝ) • q.1.2.2 i : Fin N → Pos)) :=
    measurable_pi_iff.2 fun i =>
      (hxi i).add ((continuous_const_smul ((T / n : ℝ≥0) : ℝ)).measurable.comp (hδi i))
  have hA : Measurable (fun q : ((U × (Fin M → Fin N → Pos)) × ℝ × (Fin N → Pos)) × (Fin N → Pos)
      => q.1.1) := measurable_fst.comp measurable_fst
  have hHq : Measurable (fun q : ((U × (Fin M → Fin N → Pos)) × ℝ × (Fin N → Pos)) × (Fin N → Pos)
      => H (q.1.1.1, Fin.snoc (α := fun _ => Fin N → Pos) q.1.1.2
          (fun i => q.2 i + ((T / n : ℝ≥0) : ℝ) • q.1.2.2 i))) :=
    hH.comp ((measurable_fst.comp hA).prodMk
      ((measurable_snoc_pair M).comp ((measurable_snd.comp hA).prodMk hsh)))
  have h1 : Measurable (fun q : ((U × (Fin M → Fin N → Pos)) × ℝ × (Fin N → Pos)) × (Fin N → Pos)
      => ENNReal.ofReal (Real.exp (-q.1.2.1))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hL.neg)
  have h2 : Measurable (fun q : ((U × (Fin M → Fin N → Pos)) × ℝ × (Fin N → Pos)) × (Fin N → Pos)
      => ENNReal.ofReal (Real.exp (stepExp T n q.1.2.2 q.2))) :=
    ENNReal.measurable_ofReal.comp hexp
  have h3 : Measurable (fun q : ((U × (Fin M → Fin N → Pos)) × ℝ × (Fin N → Pos)) × (Fin N → Pos)
      => ENNReal.ofReal (H (q.1.1.1, Fin.snoc (α := fun _ => Fin N → Pos) q.1.1.2
          (fun i => q.2 i + ((T / n : ℝ≥0) : ℝ) • q.1.2.2 i)))) :=
    ENNReal.measurable_ofReal.comp hHq
  exact (h1.mul h2).mul h3

/-- Measurability of `x ↦ (y, x) ↦ Fin.snoc y x` for a fixed `y`. -/
theorem measurable_snoc_slice (M : ℕ) (y : Fin M → Fin N → Pos) :
    Measurable (fun x : Fin N → Pos => (Fin.snoc (α := fun _ => Fin N → Pos) y x : Fin (M + 1) → Fin N → Pos)) :=
  (measurable_snoc_pair M).comp (measurable_const.prodMk measurable_id)

/-- The integral of `H` over the last Gaussian coordinate, as a function of the first `M` steps. -/
noncomputable def snocInt (T : ℝ≥0) (n M : ℕ) (H : U × (Fin (M + 1) → Fin N → Pos) → ℝ)
    (y : U × (Fin M → Fin N → Pos)) : ℝ :=
  ∫ x, H (y.1, Fin.snoc (α := fun _ => Fin N → Pos) y.2 x)
    ∂(Measure.pi fun _ : Fin N => gaussPos ((T / n : ℝ≥0)))

theorem measurable_snocInt (T : ℝ≥0) (n M : ℕ) {H : U × (Fin (M + 1) → Fin N → Pos) → ℝ}
    (hH : Measurable H) : Measurable (snocInt T n M H) := by
  have hF : Measurable (fun q : (U × (Fin M → Fin N → Pos)) × (Fin N → Pos) =>
      H (q.1.1, Fin.snoc (α := fun _ => Fin N → Pos) q.1.2 q.2)) :=
    hH.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snoc_pair M).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  exact (hF.stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi fun _ : Fin N => gaussPos ((T / n : ℝ≥0)))).measurable

theorem integrable_slice (T : ℝ≥0) (n M : ℕ) {H : U × (Fin (M + 1) → Fin N → Pos) → ℝ}
    (hH : Measurable H) {B : ℝ} (hHB : ∀ y, |H y| ≤ B) (y : U × (Fin M → Fin N → Pos)) :
    Integrable (fun x : Fin N → Pos => H (y.1, Fin.snoc (α := fun _ => Fin N → Pos) y.2 x))
      (Measure.pi fun _ : Fin N => gaussPos ((T / n : ℝ≥0))) :=
  Integrable.mono' (integrable_const B)
    (hH.comp (measurable_const.prodMk (measurable_snoc_slice M y.2))).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hHB _)

theorem lintegral_slice (T : ℝ≥0) (n M : ℕ) {H : U × (Fin (M + 1) → Fin N → Pos) → ℝ}
    (hH0 : ∀ y, 0 ≤ H y) (hH : Measurable H) {B : ℝ} (hHB : ∀ y, |H y| ≤ B)
    (y : U × (Fin M → Fin N → Pos)) :
    ∫⁻ x, ENNReal.ofReal (H (y.1, Fin.snoc (α := fun _ => Fin N → Pos) y.2 x))
        ∂(Measure.pi fun _ : Fin N => gaussPos ((T / n : ℝ≥0)))
      = ENNReal.ofReal (snocInt T n M H y) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_slice T n M hH hHB y)
    (ae_of_all _ fun x => hH0 _)).symm

theorem abs_snocInt_le (T : ℝ≥0) (n M : ℕ) {H : U × (Fin (M + 1) → Fin N → Pos) → ℝ}
    {B : ℝ} (hHB : ∀ y, |H y| ≤ B) (y : U × (Fin M → Fin N → Pos)) :
    |snocInt T n M H y| ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin N => gaussPos ((T / n : ℝ≥0)))
    (f := fun x : Fin N → Pos => H (y.1, Fin.snoc (α := fun _ => Fin N → Pos) y.2 x))
    (C := B) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hHB _)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

/-- **Induction claim** (lintegral form). For bounded nonnegative measurable `H` on the first
`M` shifted steps, the tilt `e^{-Λ_M}` gives `∫ H(Y_M) e^{-Λ_M} dP = ∫ H d(ν ⊗ γ^{⊗M})`. -/
theorem claim_lintegral (hW : IsWienerMeasure W) {T : ℝ≥0} (hT : T ≠ 0) {n : ℕ} (hn : 0 < n)
    (δf : ℕ → Samp U N → Fin N → Pos)
    (hm : ∀ m, Measurable[filt (U := U) (N := N) (mesh 0 T n m)] (δf m)) (M : ℕ) :
    ∀ (H : U × (Fin M → Fin N → Pos) → ℝ), Measurable H → (∀ y, 0 ≤ H y) →
      ∀ {B : ℝ}, (∀ y, |H y| ≤ B) →
      ∫⁻ p, ENNReal.ofReal (H (meshVecM T n δf M p))
          * ENNReal.ofReal (Real.exp (-LamM T n δf M p)) ∂(Pr ν W)
        = ∫⁻ y, ENNReal.ofReal (H y)
          ∂(ν.prod (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussPos ((T / n : ℝ≥0)))) := by
  haveI := hW.isProbabilityMeasure
  have hh : (T / n : ℝ≥0) ≠ 0 := div_ne_zero hT (Nat.cast_ne_zero.2 hn.ne')
  have hfst : ∀ g : U → ℝ≥0∞, Measurable g → ∫⁻ p, g p.1 ∂(Pr (N := N) ν W) = ∫⁻ u, g u ∂ν := by
    intro g hg
    rw [← lintegral_map hg measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  induction M with
  | zero =>
    intro H hH hH0 B hHB
    have hpt : ∀ p : Samp U N, ENNReal.ofReal (H (meshVecM T n δf 0 p))
        * ENNReal.ofReal (Real.exp (-LamM T n δf 0 p))
        = ENNReal.ofReal (H (p.1, fun m => Fin.elim0 m)) := by
      intro p
      have e1 : meshVecM T n δf 0 p = (p.1, fun m => Fin.elim0 m) :=
        Prod.ext rfl (funext fun m => Fin.elim0 m)
      have e2 : LamM T n δf 0 p = 0 := by simp [LamM]
      rw [e1, e2, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
    simp_rw [hpt]
    have hg : Measurable (fun u : U => ENNReal.ofReal (H (u, fun m => Fin.elim0 m))) :=
      ENNReal.measurable_ofReal.comp (hH.comp (measurable_id.prodMk measurable_const))
    refine (hfst (fun u => ENNReal.ofReal (H (u, fun m => Fin.elim0 m))) hg).trans ?_
    have hmH : Measurable (fun y : U × (Fin 0 → Fin N → Pos) => ENNReal.ofReal (H y)) :=
      ENNReal.measurable_ofReal.comp hH
    rw [lintegral_prod _ hmH.aemeasurable]
    refine lintegral_congr fun u => ?_
    rw [Measure.pi_of_empty, lintegral_dirac]
    exact congrArg (fun z => ENNReal.ofReal (H (u, z))) (Subsingleton.elim _ _)
  | succ M ih =>
    intro H hH hH0 B hHB
    have hG : Measurable (snocInt T n M H) := measurable_snocInt T n M hH
    have hG0 : ∀ y, 0 ≤ snocInt T n M H y := fun y => integral_nonneg fun x => hH0 _
    have hGB : ∀ y, |snocInt T n M H y| ≤ B := fun y => abs_snocInt_le T n M hHB y
    have hpt : ∀ p : Samp U N, ENNReal.ofReal (H (meshVecM T n δf (M + 1) p))
        * ENNReal.ofReal (Real.exp (-LamM T n δf (M + 1) p))
        = stepIntegrand T n M H (meshVecM T n δf M p, LamM T n δf M p, δf M p)
            (incr (mesh 0 T n M) (T / n) p) := by
      intro p
      rw [meshVecM_succ, neg_LamM_succ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      simp only [stepIntegrand]
      ring
    have hZm := measurable_Z_filt T n hn δf hm M
    have hZa : Measurable (fun p : Samp U N => (meshVecM T n δf M p, LamM T n δf M p, δf M p)) :=
      hZm.mono (filt_le _) le_rfl
    have hXm : Measurable (incr (U := U) (N := N) (mesh 0 T n M) (T / n)) := measurable_incr _ _
    have hIF : IndepFun (fun p : Samp U N => (meshVecM T n δf M p, LamM T n δf M p, δf M p))
        (incr (U := U) (N := N) (mesh 0 T n M) (T / n)) (Pr ν W) :=
      (IndepFun_iff_Indep _ _ _).2
        (indep_of_indep_of_le_left (indep_incr hW (mesh 0 T n M) (T / n)) hZm.comap_le)
    have hpair := (indepFun_iff_map_prod_eq_prod_map_map hZa.aemeasurable hXm.aemeasurable).1 hIF
    have hFm := measurable_stepIntegrand T n M hH
    have hsplit : ∫⁻ p, stepIntegrand T n M H (meshVecM T n δf M p, LamM T n δf M p, δf M p)
          (incr (mesh 0 T n M) (T / n) p) ∂(Pr ν W)
        = ∫⁻ z, ∫⁻ x, stepIntegrand T n M H z x ∂((Pr ν W).map (incr (mesh 0 T n M) (T / n)))
            ∂((Pr ν W).map (fun p : Samp U N => (meshVecM T n δf M p, LamM T n δf M p, δf M p))) := by
      calc ∫⁻ p, stepIntegrand T n M H (meshVecM T n δf M p, LamM T n δf M p, δf M p)
            (incr (mesh 0 T n M) (T / n) p) ∂(Pr ν W)
          = ∫⁻ q, (fun q : ((U × (Fin M → Fin N → Pos)) × ℝ × (Fin N → Pos)) × (Fin N → Pos) =>
              stepIntegrand T n M H q.1 q.2) q
              ∂((Pr ν W).map (fun p : Samp U N =>
                ((meshVecM T n δf M p, LamM T n δf M p, δf M p),
                  incr (mesh 0 T n M) (T / n) p))) :=
            (lintegral_map hFm (hZa.prodMk hXm)).symm
        _ = ∫⁻ q, (fun q : ((U × (Fin M → Fin N → Pos)) × ℝ × (Fin N → Pos)) × (Fin N → Pos) =>
              stepIntegrand T n M H q.1 q.2) q
              ∂(((Pr ν W).map (fun p : Samp U N => (meshVecM T n δf M p, LamM T n δf M p, δf M p))).prod
                ((Pr ν W).map (incr (mesh 0 T n M) (T / n)))) := by
            rw [hpair]
        _ = _ := lintegral_prod _ hFm.aemeasurable
    have hinner : ∀ z : (U × (Fin M → Fin N → Pos)) × ℝ × (Fin N → Pos),
        ∫⁻ x, stepIntegrand T n M H z x ∂((Pr ν W).map (incr (mesh 0 T n M) (T / n)))
          = ENNReal.ofReal (Real.exp (-z.2.1)) * ENNReal.ofReal (snocInt T n M H z.1) := by
      intro z
      rw [law_incr hW (mesh 0 T n M) (T / n)]
      have hF : Measurable (fun x' : Fin N → Pos =>
          H (z.1.1, Fin.snoc (α := fun _ => Fin N → Pos) z.1.2 x')) :=
        hH.comp (measurable_const.prodMk (measurable_snoc_slice M z.1.2))
      have key := lintegral_gauss_shift (T / n) hh z.2.2 hF (fun x' => hH0 _) (fun x' => hHB _)
      unfold stepIntegrand
      simp_rw [mul_assoc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      have hmul : ∀ (a b : ℝ), ENNReal.ofReal (Real.exp a) * ENNReal.ofReal b
          = ENNReal.ofReal (Real.exp a * b) :=
        fun a b => (ENNReal.ofReal_mul (Real.exp_pos a).le).symm
      simp_rw [hmul]
      exact key.trans (lintegral_slice T n M hH0 hH hHB z.1)
    have hfz : Measurable (fun z : (U × (Fin M → Fin N → Pos)) × ℝ × (Fin N → Pos) =>
        ENNReal.ofReal (Real.exp (-z.2.1)) * ENNReal.ofReal (snocInt T n M H z.1)) :=
      (ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_fst.comp measurable_snd).neg)).mul
        (ENNReal.measurable_ofReal.comp ((measurable_snocInt T n M hH).comp measurable_fst))
    have hmG : Measurable (fun y : U × (Fin M → Fin N → Pos) => ENNReal.ofReal (snocInt T n M H y)) :=
      ENNReal.measurable_ofReal.comp hG
    have hmH : Measurable (fun y : U × (Fin (M + 1) → Fin N → Pos) => ENNReal.ofReal (H y)) :=
      ENNReal.measurable_ofReal.comp hH
    have hR : ∫⁻ y, ENNReal.ofReal (snocInt T n M H y)
          ∂(ν.prod (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussPos ((T / n : ℝ≥0))))
        = ∫⁻ y, ENNReal.ofReal (H y)
          ∂(ν.prod (Measure.pi fun _ : Fin (M + 1) =>
            Measure.pi fun _ : Fin N => gaussPos ((T / n : ℝ≥0)))) := by
      rw [lintegral_prod _ hmG.aemeasurable, lintegral_prod _ hmH.aemeasurable]
      refine lintegral_congr fun u => ?_
      have hfu : Measurable (fun z : Fin (M + 1) → Fin N → Pos => ENNReal.ofReal (H (u, z))) :=
        ENNReal.measurable_ofReal.comp (hH.comp (measurable_const.prodMk measurable_id))
      rw [lintegral_pi_succ (Measure.pi fun _ : Fin N => gaussPos ((T / n : ℝ≥0))) M hfu]
      refine lintegral_congr fun y' => ?_
      exact (lintegral_slice T n M hH0 hH hHB (u, y')).symm
    calc ∫⁻ p, ENNReal.ofReal (H (meshVecM T n δf (M + 1) p))
            * ENNReal.ofReal (Real.exp (-LamM T n δf (M + 1) p)) ∂(Pr ν W)
        = ∫⁻ p, stepIntegrand T n M H (meshVecM T n δf M p, LamM T n δf M p, δf M p)
            (incr (mesh 0 T n M) (T / n) p) ∂(Pr ν W) := lintegral_congr fun p => hpt p
      _ = ∫⁻ z, ∫⁻ x, stepIntegrand T n M H z x ∂((Pr ν W).map (incr (mesh 0 T n M) (T / n)))
            ∂((Pr ν W).map (fun p : Samp U N => (meshVecM T n δf M p, LamM T n δf M p, δf M p))) :=
          hsplit
      _ = ∫⁻ z, ENNReal.ofReal (Real.exp (-z.2.1)) * ENNReal.ofReal (snocInt T n M H z.1)
            ∂((Pr ν W).map (fun p : Samp U N => (meshVecM T n δf M p, LamM T n δf M p, δf M p))) :=
          lintegral_congr fun z => by rw [hinner z]
      _ = ∫⁻ p, ENNReal.ofReal (Real.exp (-LamM T n δf M p))
            * ENNReal.ofReal (snocInt T n M H (meshVecM T n δf M p)) ∂(Pr ν W) :=
          lintegral_map hfz hZa
      _ = ∫⁻ p, ENNReal.ofReal (snocInt T n M H (meshVecM T n δf M p))
            * ENNReal.ofReal (Real.exp (-LamM T n δf M p)) ∂(Pr ν W) :=
          lintegral_congr fun p => mul_comm _ _
      _ = ∫⁻ y, ENNReal.ofReal (snocInt T n M H y)
            ∂(ν.prod (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussPos ((T / n : ℝ≥0)))) :=
          ih (snocInt T n M H) hG hG0 hGB
      _ = ∫⁻ y, ENNReal.ofReal (H y)
            ∂(ν.prod (Measure.pi fun _ : Fin (M + 1) =>
              Measure.pi fun _ : Fin N => gaussPos ((T / n : ℝ≥0)))) := hR

/-- Integrability of one inner-product term of the log-likelihood. -/
theorem integrable_inner_term (hW : IsWienerMeasure W) (T : ℝ≥0) (n : ℕ)
    (δf : ℕ → Samp U N → Fin N → Pos)
    (hm : ∀ m, Measurable[filt (U := U) (N := N) (mesh 0 T n m)] (δf m)) {Cδ : ℝ}
    (hb : ∀ m p i, ‖δf m p i‖ ≤ Cδ) (m : ℕ) (i : Fin N) :
    Integrable (fun p : Samp U N => inner ℝ (δf m p i) (incr (mesh 0 T n m) (T / n) p i))
      (Pr ν W) := by
  haveI := hW.isProbabilityMeasure
  have hδa : Measurable (fun p : Samp U N => δf m p i) :=
    (measurable_pi_apply i).comp ((hm m).mono (filt_le _) le_rfl)
  have hxa : Measurable (fun p : Samp U N => incr (mesh 0 T n m) (T / n) p i) :=
    (measurable_pi_apply i).comp (measurable_incr _ _)
  have hnorm : Integrable (fun p : Samp U N => ‖incr (mesh 0 T n m) (T / n) p i‖) (Pr ν W) := by
    simpa using integrable_norm_incr_rpow hW (mesh 0 T n m) (T / n) i (q := 1) zero_le_one
  refine Integrable.mono' (hnorm.const_mul Cδ)
    (Continuous.measurable2 continuous_inner hδa hxa).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb m p i) (norm_nonneg _))

/-- Integrability of one squared-norm term of the log-likelihood. -/
theorem integrable_sq_term (hW : IsWienerMeasure W) (T : ℝ≥0) (n : ℕ)
    (δf : ℕ → Samp U N → Fin N → Pos)
    (hm : ∀ m, Measurable[filt (U := U) (N := N) (mesh 0 T n m)] (δf m)) {Cδ : ℝ}
    (hb : ∀ m p i, ‖δf m p i‖ ≤ Cδ) (m : ℕ) (i : Fin N) :
    Integrable (fun p : Samp U N => ‖δf m p i‖ ^ 2) (Pr ν W) := by
  haveI := hW.isProbabilityMeasure
  have hδa : Measurable (fun p : Samp U N => δf m p i) :=
    (measurable_pi_apply i).comp ((hm m).mono (filt_le _) le_rfl)
  refine Integrable.mono' (integrable_const (Cδ ^ 2))
    ((continuous_norm.pow 2).measurable.comp hδa).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  show ‖‖δf m p i‖ ^ 2‖ ≤ Cδ ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb m p i) 2

/-- **Mean of the log-likelihood** (blueprint G6). The martingale parts have mean zero. -/
theorem integral_Lam (hW : IsWienerMeasure W) {T : ℝ≥0} {n : ℕ}
    (δf : ℕ → Samp U N → Fin N → Pos)
    (hm : ∀ m, Measurable[filt (U := U) (N := N) (mesh 0 T n m)] (δf m)) {Cδ : ℝ}
    (hb : ∀ m p i, ‖δf m p i‖ ≤ Cδ) :
    ∫ p, Lam T n δf p ∂(Pr ν W)
      = ((T / n : ℝ≥0) : ℝ) / 2 * ∑ m ∈ Finset.range n, ∫ p, ∑ i, ‖δf m p i‖ ^ 2 ∂(Pr ν W) := by
  haveI := hW.isProbabilityMeasure
  have hterm : ∀ m i, Integrable (fun p : Samp U N => inner ℝ (δf m p i)
      (incr (mesh 0 T n m) (T / n) p i) + ((T / n : ℝ≥0) : ℝ) / 2 * ‖δf m p i‖ ^ 2) (Pr ν W) :=
    fun m i => (integrable_inner_term hW T n δf hm hb m i).add
      ((integrable_sq_term hW T n δf hm hb m i).const_mul _)
  have hIm : ∀ m ∈ Finset.range n, Integrable (fun p : Samp U N => ∑ i, (inner ℝ (δf m p i)
      (incr (mesh 0 T n m) (T / n) p i) + ((T / n : ℝ≥0) : ℝ) / 2 * ‖δf m p i‖ ^ 2)) (Pr ν W) :=
    fun m _ => integrable_finsetSum _ fun i _ => hterm m i
  unfold Lam
  rw [integral_finsetSum _ hIm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ fun i _ => hterm m i,
    integral_finsetSum _ fun i _ => integrable_sq_term hW T n δf hm hb m i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcoord : Measurable[filt (U := U) (N := N) (mesh 0 T n m)] (fun p : Samp U N => δf m p i) :=
    (measurable_pi_apply i).comp (hm m)
  rw [integral_add (integrable_inner_term hW T n δf hm hb m i)
      ((integrable_sq_term hW T n δf hm hb m i).const_mul _),
    integral_inner_incr_zero hW (mesh 0 T n m) (T / n) i hcoord (fun p => hb m p i), zero_add,
    integral_const_mul]

/-- Measurability of the shifted steps. -/
theorem measurable_meshVec (T : ℝ≥0) (n : ℕ) (δf : ℕ → Samp U N → Fin N → Pos)
    (hm : ∀ m, Measurable (δf m)) : Measurable (meshVec T n δf) := by
  unfold meshVec
  refine Measurable.prodMk measurable_fst
    (measurable_pi_iff.2 fun m => measurable_pi_iff.2 fun i => ?_)
  exact ((measurable_pi_apply i).comp (measurable_incr _ _)).add
    ((continuous_const_smul ((T / n : ℝ≥0) : ℝ)).measurable.comp ((measurable_pi_apply i).comp (hm m)))

/-- **Law of the shifted steps under the tilt** (blueprint G6). -/
theorem law_meshVec_density (hW : IsWienerMeasure W) {T : ℝ≥0} (hT : T ≠ 0) {n : ℕ} (hn : 0 < n)
    (δf : ℕ → Samp U N → Fin N → Pos) (hm : ∀ m, Measurable[filt (mesh 0 T n m)] (δf m))
    {Cδ : ℝ} (hb : ∀ m p i, ‖δf m p i‖ ≤ Cδ) :
    IsProbabilityMeasure ((Pr ν W).withDensity fun p => ENNReal.ofReal (Real.exp (-Lam T n δf p)))
      ∧ ((Pr ν W).withDensity fun p => ENNReal.ofReal (Real.exp (-Lam T n δf p))).map
          (meshVec T n δf)
        = ν.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin N => gaussPos (T / n)) := by
  haveI := hW.isProbabilityMeasure
  have hmA : ∀ m, Measurable (δf m) := fun m => (hm m).mono (filt_le _) le_rfl
  have key := claim_lintegral (ν := ν) hW hT hn δf hm n
  have hone := key (fun _ => (1 : ℝ)) measurable_const (fun _ => zero_le_one) (B := 1)
    (fun _ => by simp)
  simp only [ENNReal.ofReal_one, one_mul, lintegral_const, measure_univ, mul_one] at hone
  have hprob : IsProbabilityMeasure ((Pr ν W).withDensity fun p =>
      ENNReal.ofReal (Real.exp (-Lam T n δf p))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hone
  refine ⟨hprob, ?_⟩
  refine Measure.ext fun s hs => ?_
  have hmv : Measurable (meshVec T n δf) := measurable_meshVec T n δf hmA
  have hHs : Measurable (s.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hs
  have hHs0 : ∀ y, 0 ≤ s.indicator (fun _ => (1 : ℝ)) y := fun y => by
    by_cases hy : y ∈ s <;> simp [hy]
  have hHsB : ∀ y, |s.indicator (fun _ => (1 : ℝ)) y| ≤ 1 := fun y => by
    by_cases hy : y ∈ s <;> simp [hy]
  have hind : ∀ y, ENNReal.ofReal (s.indicator (fun _ => (1 : ℝ)) y)
      = s.indicator (fun _ => (1 : ℝ≥0∞)) y := fun y => by
    by_cases hy : y ∈ s <;> simp [hy]
  have hpt : ∀ p : Samp U N, (meshVec T n δf ⁻¹' s).indicator
      (fun p => ENNReal.ofReal (Real.exp (-Lam T n δf p))) p
      = ENNReal.ofReal (s.indicator (fun _ => (1 : ℝ)) (meshVec T n δf p))
        * ENNReal.ofReal (Real.exp (-Lam T n δf p)) := by
    intro p
    by_cases hp : meshVec T n δf p ∈ s <;> simp [Set.indicator_apply, hp]
  rw [Measure.map_apply hmv hs, withDensity_apply _ (hmv hs), ← lintegral_indicator (hmv hs)]
  calc ∫⁻ p, (meshVec T n δf ⁻¹' s).indicator
        (fun p => ENNReal.ofReal (Real.exp (-Lam T n δf p))) p ∂(Pr ν W)
      = ∫⁻ p, ENNReal.ofReal (s.indicator (fun _ => (1 : ℝ)) (meshVec T n δf p))
          * ENNReal.ofReal (Real.exp (-Lam T n δf p)) ∂(Pr ν W) := lintegral_congr hpt
    _ = ∫⁻ y, ENNReal.ofReal (s.indicator (fun _ => (1 : ℝ)) y)
          ∂(ν.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin N => gaussPos (T / n))) :=
        key _ hHs hHs0 hHsB
    _ = (ν.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin N => gaussPos (T / n))) s := by
        simp_rw [hind]
        rw [lintegral_indicator_const hs, one_mul]

/-- **Entropy of the shifted steps** (blueprint G6). -/
theorem klDiv_meshVec_le (hW : IsWienerMeasure W) {T : ℝ≥0} (hT : T ≠ 0) {n : ℕ} (hn : 0 < n)
    (δf : ℕ → Samp U N → Fin N → Pos) (hm : ∀ m, Measurable[filt (mesh 0 T n m)] (δf m))
    {Cδ : ℝ} (hb : ∀ m p i, ‖δf m p i‖ ≤ Cδ) :
    klDiv ((Pr ν W).map (meshVec T n δf))
        (ν.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin N => gaussPos (T / n)))
      ≤ ENNReal.ofReal (((T / n : ℝ≥0) : ℝ) / 2 *
          ∑ m ∈ Finset.range n, ∫ p, ∑ i, ‖δf m p i‖ ^ 2 ∂(Pr ν W)) := by
  haveI := hW.isProbabilityMeasure
  obtain ⟨hprob, hmap⟩ := law_meshVec_density (ν := ν) hW hT hn δf hm hb
  haveI := hprob
  have hmA : ∀ m, Measurable (δf m) := fun m => (hm m).mono (filt_le _) le_rfl
  have hΛ : Measurable (Lam T n δf) := measurable_Lam T n δf hmA
  have hint : Integrable (Lam T n δf) (Pr ν W) := by
    unfold Lam
    exact integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun i _ =>
      (integrable_inner_term hW T n δf hm hb m i).add
        ((integrable_sq_term hW T n δf hm hb m i).const_mul _)
  have hk := klDiv_map_withDensity_exp_neg_le (P := Pr ν W)
    (Q := (Pr ν W).withDensity fun p => ENNReal.ofReal (Real.exp (-Lam T n δf p)))
    hΛ hint rfl (measurable_meshVec T n δf hmA)
  rw [hmap, integral_Lam hW δf hm hb] at hk
  exact hk

end mesh

end VPFPChaos.Girsanov
