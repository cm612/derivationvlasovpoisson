module

public import RieszChaos.Infra.SecondChaos
public import RieszChaos.Proofs.HSell
public import RieszChaos.ProofsB.SchattenReduction
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.I1

attribute [local instance] Classical.propDecidable

open RieszChaos
open RieszChaos.ProofsB

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {W : H → Ω → ℝ}
/-- The second moment of the unit second chaos `Z = W(e)^2 - 1`. -/
noncomputable def unitSecondChaosSecondMoment : ℝ := unitSecondChaosNormSq

/-- The fourth moment of the unit second chaos `Z = W(e)^2 - 1`. -/
noncomputable def unitSecondChaosFourthMoment : ℝ :=
  ∫ x : ℝ, (x ^ 2 - 1) ^ 4 ∂(gaussianReal 0 1)

/-- Constant in the fourth-moment bound for a second Gaussian chaos. -/
noncomputable def secondChaosFourthConst : ℝ :=
  max unitSecondChaosFourthMoment (3 * unitSecondChaosSecondMoment ^ 2)

lemma secondChaosFourthConst_nonneg : 0 ≤ secondChaosFourthConst := by
  unfold secondChaosFourthConst
  refine le_trans ?_ (le_max_right _ _)
  exact mul_nonneg (by norm_num) (sq_nonneg _)

/-! ### The joint law of a finite orthonormal family -/

omit [CompleteSpace H] in
/-- For an orthonormal family `a : Fin m → H`, the coordinates `W (a i)` have
the product law `Measure.pi (fun _ => gaussianReal 0 1)`. -/
lemma orthonormal_coord_law_pi (hW : IsonormalProcess μ W) {m : ℕ} {a : Fin m → H}
    (ha : Orthonormal ℝ a) :
    Measure.map (fun ω (i : Fin m) => W (a i) ω) μ =
      Measure.pi (fun _ : Fin m => gaussianReal 0 1) := by
  have hlaw := hW.joint_law_pi a
  have hgram : (Matrix.of fun i j : Fin m => ⟪a i, a j⟫_ℝ) = 1 := by
    ext i j
    rw [Matrix.of_apply, orthonormal_iff_ite.mp ha i j, Matrix.one_apply]
  rw [hgram] at hlaw
  rw [ProbabilityTheory.multivariateGaussian_zero_one] at hlaw
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian] at hlaw
  rw [Measure.map_map (WithLp.measurable_ofLp 2 (Fin m → ℝ))
    (WithLp.measurable_toLp 2 (Fin m → ℝ))] at hlaw
  have hid : ((fun x : EuclideanSpace ℝ (Fin m) => x.ofLp) ∘
      (fun x : Fin m → ℝ => WithLp.toLp 2 x)) = id := by
    funext x; rfl
  rw [hid, Measure.map_id] at hlaw
  exact hlaw

/-- Product formula for integrals of coordinate functions of a finite
orthonormal family. -/
lemma integral_finset_prod_orthonormal (hW : IsonormalProcess μ W) {m : ℕ} {a : Fin m → H}
    (ha : Orthonormal ℝ a) (f : Fin m → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i) (gaussianReal 0 1)) :
    ∫ ω, ∏ i : Fin m, f i (W (a i) ω) ∂μ =
      ∏ i : Fin m, ∫ x, f i x ∂(gaussianReal 0 1) := by
  have hlaw := orthonormal_coord_law_pi hW ha
  have hm : Measurable (fun ω (i : Fin m) => W (a i) ω) :=
    measurable_pi_iff.mpr fun i => hW.measurable_coord (a i)
  let F : Ω → (Fin m → ℝ) := fun ω i => W (a i) ω
  let G : (Fin m → ℝ) → ℝ := fun x => ∏ i, f i (x i)
  have hmeas_f : AEStronglyMeasurable G (Measure.pi fun _ : Fin m => gaussianReal 0 1) := by
    have hcomp : ∀ i : Fin m, AEStronglyMeasurable
        (fun x : Fin m → ℝ => f i (x i))
        (Measure.pi fun _ : Fin m => gaussianReal 0 1) := by
      intro i
      have heval_map : Measure.map (Function.eval i)
          (Measure.pi fun _ : Fin m => gaussianReal 0 1) = gaussianReal 0 1 := by
        have h := Measure.pi_map_eval (fun _ : Fin m => gaussianReal 0 1) i
        simpa using h
      have h2 : AEStronglyMeasurable (f i)
          (Measure.map (Function.eval i)
            (Measure.pi fun _ : Fin m => gaussianReal 0 1)) := by
        rw [heval_map]
        exact (hf i).aestronglyMeasurable
      exact h2.comp_measurable (measurable_pi_apply i)
    have h := Finset.aestronglyMeasurable_fun_prod
      (μ := Measure.pi fun _ : Fin m => gaussianReal 0 1)
      (s := (Finset.univ : Finset (Fin m)))
      (f := fun (i : Fin m) (x : Fin m → ℝ) => f i (x i))
      (fun i _ => hcomp i)
    simpa using h
  have hGmap : AEStronglyMeasurable G (Measure.map F μ) := by
    rw [hlaw]
    exact hmeas_f
  have hmap : ∫ x : Fin m → ℝ, G x ∂(μ.map F) = ∫ ω : Ω, G (F ω) ∂μ :=
    integral_map hm.aemeasurable hGmap
  rw [hlaw] at hmap
  have hFG : (fun ω : Ω => ∏ i : Fin m, f i (W (a i) ω)) = fun ω => G (F ω) := rfl
  rw [hFG, ← hmap]
  exact integral_fintype_prod_eq_prod (fun i => f i)


/-! ### Unit Gaussian coordinates and the diagonal second chaos -/

/-- Product of standard real Gaussian laws on `Fin m → ℝ`. -/
noncomputable def unitGaussPi (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ : Fin m => gaussianReal 0 1)

instance unitGaussPi_isProbabilityMeasure (m : ℕ) :
    IsProbabilityMeasure (unitGaussPi m) := by
  constructor
  simp [unitGaussPi, Measure.pi_univ]

/-- The scalar second-chaos profile `Z(x) = x² - 1`. -/
noncomputable def Zfun (x : ℝ) : ℝ := x ^ 2 - 1

/-- A diagonal finite second chaos on the product Gaussian space. -/
noncomputable def Sfun {m : ℕ} (ν : Fin m → ℝ) (x : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ν i * Zfun (x i)

lemma integrable_abs_pow_gaussianReal (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n) (gaussianReal 0 1) := by
  have hmem : MemLp id (n : ℝ≥0∞) (gaussianReal 0 1) :=
    ProbabilityTheory.memLp_id_gaussianReal'
      (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (p := (n : ℝ≥0∞)) (by simp)
  have h := hmem.integrable_norm_pow' (p := n)
  simpa [Real.norm_eq_abs] using h

lemma add_one_pow_le_two_pow (a : ℝ) (ha : 0 ≤ a) (k : ℕ) :
    (a + 1) ^ k ≤ 2 ^ k * (a ^ k + 1) := by
  have hmax : a + 1 ≤ 2 * max a 1 := by
    rcases le_total a 1 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hmaxk : (max a 1) ^ k ≤ a ^ k + 1 := by
    rcases le_total a 1 with h | h
    · have hm : max a 1 = 1 := max_eq_right h
      rw [hm, one_pow]
      have : 0 ≤ a ^ k := pow_nonneg ha k
      linarith
    · have hm : max a 1 = a := max_eq_left h
      rw [hm]
      have : 0 ≤ a ^ k := pow_nonneg ha k
      linarith
  calc (a + 1) ^ k ≤ (2 * max a 1) ^ k :=
        pow_le_pow_left₀ (by linarith) hmax k
    _ = 2 ^ k * (max a 1) ^ k := by rw [mul_pow]
    _ ≤ 2 ^ k * (a ^ k + 1) :=
        mul_le_mul_of_nonneg_left hmaxk (by positivity)

lemma integrable_Zfun_pow (k : ℕ) :
    Integrable (fun x : ℝ => Zfun x ^ k) (gaussianReal 0 1) := by
  have hdom : Integrable (fun x : ℝ => 2 ^ k * (|x| ^ (2 * k) + 1))
      (gaussianReal 0 1) :=
    ((integrable_abs_pow_gaussianReal (2 * k)).add (integrable_const 1)).const_mul (2 ^ k)
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Zfun x ^ k) (gaussianReal 0 1) := by
    have hcont : Continuous fun x : ℝ => Zfun x ^ k := by
      unfold Zfun
      fun_prop
    exact hcont.aestronglyMeasurable
  refine Integrable.mono' hdom hmeas ?_
  filter_upwards with x
  rw [Zfun, Real.norm_eq_abs, abs_pow]
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hab : |x ^ 2 - 1| ≤ x ^ 2 + 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg x]
  calc |x ^ 2 - 1| ^ k ≤ (x ^ 2 + 1) ^ k :=
        pow_le_pow_left₀ (abs_nonneg _) hab k
    _ ≤ 2 ^ k * ((x ^ 2) ^ k + 1) := add_one_pow_le_two_pow (x ^ 2) hx2 k
    _ = 2 ^ k * (|x| ^ (2 * k) + 1) := by
        congr 2
        rw [← sq_abs x, ← pow_mul]

lemma integral_Zfun : ∫ x : ℝ, Zfun x ∂(gaussianReal 0 1) = 0 := by
  have hx2 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hvar := ProbabilityTheory.variance_eq_integral
      (μ := gaussianReal 0 1) (X := id) measurable_id'.aemeasurable
    simp only [id_eq] at hvar
    have hmean := ProbabilityTheory.integral_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    have hvar1 := ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    simp only [hmean, sub_zero] at hvar
    have hv : ProbabilityTheory.variance id (gaussianReal 0 1) = 1 := by simpa using hvar1
    rw [hv] at hvar
    simpa using hvar.symm
  have hint2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    have hmem : MemLp id (2 : ℝ≥0∞) (gaussianReal 0 1) := by
      simpa using ProbabilityTheory.memLp_id_gaussianReal'
        (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (p := (2 : ℝ≥0∞)) (by norm_num)
    simpa using hmem.integrable_sq
  simp only [Zfun]
  rw [integral_sub hint2 (integrable_const 1), hx2]
  simp

lemma integral_Zfun_sq :
    ∫ x : ℝ, Zfun x ^ 2 ∂(gaussianReal 0 1) = unitSecondChaosSecondMoment := rfl

lemma integral_Zfun_pow_four :
    ∫ x : ℝ, Zfun x ^ 4 ∂(gaussianReal 0 1) = unitSecondChaosFourthMoment := rfl

/-! ### Splitting the product Gaussian law on `Fin (m+1)` -/

noncomputable def piSplit (m : ℕ) :
    (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0

lemma piSplit_symm_zero (m : ℕ) (z : ℝ × (Fin m → ℝ)) :
    (piSplit m).symm z 0 = z.1 := by simp [piSplit]

lemma piSplit_symm_succ (m : ℕ) (z : ℝ × (Fin m → ℝ)) (j : Fin m) :
    (piSplit m).symm z j.succ = z.2 j := by simp [piSplit]

lemma measurePreserving_piSplit (m : ℕ) :
    MeasurePreserving (piSplit m) (unitGaussPi (m + 1))
      ((gaussianReal 0 1).prod (unitGaussPi m)) := by
  simpa [piSplit, unitGaussPi] using
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) => gaussianReal 0 1) (0 : Fin (m + 1)))

lemma integral_piSplit (m : ℕ) (F : (Fin (m + 1) → ℝ) → ℝ) :
    ∫ x : Fin (m + 1) → ℝ, F x ∂(unitGaussPi (m + 1))
      = ∫ z : ℝ × (Fin m → ℝ), F ((piSplit m).symm z)
          ∂((gaussianReal 0 1).prod (unitGaussPi m)) := by
  have h := (measurePreserving_piSplit m).integral_comp'
    (fun z : ℝ × (Fin m → ℝ) => F ((piSplit m).symm z))
  simpa using h

lemma integrable_piSplit_iff (m : ℕ) (g : ℝ × (Fin m → ℝ) → ℝ) :
    Integrable (fun x : Fin (m + 1) → ℝ => g (piSplit m x)) (unitGaussPi (m + 1))
      ↔ Integrable g ((gaussianReal 0 1).prod (unitGaussPi m)) := by
  have hmp := measurePreserving_piSplit m
  have h := (integrable_map_equiv (μ := unitGaussPi (m + 1)) (piSplit m) g).symm
  simpa [hmp.map_eq, Function.comp_def] using h

lemma Sfun_piSplit_symm {m : ℕ} (ν : Fin (m + 1) → ℝ) (z : ℝ × (Fin m → ℝ)) :
    Sfun ν ((piSplit m).symm z) =
      ν 0 * Zfun z.1 + Sfun (fun j : Fin m => ν j.succ) z.2 := by
  simp [Sfun, Fin.sum_univ_succ, piSplit_symm_zero, piSplit_symm_succ]


lemma integral_prod_fst {m : ℕ} (f : ℝ → ℝ) :
    ∫ z : ℝ × (Fin m → ℝ), f z.1
        ∂((gaussianReal 0 1).prod (unitGaussPi m))
      = ∫ x : ℝ, f x ∂(gaussianReal 0 1) := by
  have h := integral_prod_mul (μ := gaussianReal 0 1) (ν := unitGaussPi m)
    f (fun _ : Fin m → ℝ => (1 : ℝ))
  simpa using h

lemma integral_prod_snd {m : ℕ} (g : (Fin m → ℝ) → ℝ) :
    ∫ z : ℝ × (Fin m → ℝ), g z.2
        ∂((gaussianReal 0 1).prod (unitGaussPi m))
      = ∫ y : Fin m → ℝ, g y ∂(unitGaussPi m) := by
  have h := integral_prod_mul (μ := gaussianReal 0 1) (ν := unitGaussPi m)
    (fun _ : ℝ => (1 : ℝ)) g
  simpa using h

lemma integrable_prod_fst {m : ℕ} {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun z : ℝ × (Fin m → ℝ) => f z.1)
      ((gaussianReal 0 1).prod (unitGaussPi m)) := by
  have h := Integrable.mul_prod (μ := gaussianReal 0 1) (ν := unitGaussPi m)
    (f := f) (g := fun _ : Fin m → ℝ => (1 : ℝ)) hf (integrable_const 1)
  simpa using h

lemma integrable_prod_snd {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : Integrable g (unitGaussPi m)) :
    Integrable (fun z : ℝ × (Fin m → ℝ) => g z.2)
      ((gaussianReal 0 1).prod (unitGaussPi m)) := by
  have h := Integrable.mul_prod (μ := gaussianReal 0 1) (ν := unitGaussPi m)
    (f := fun _ : ℝ => (1 : ℝ)) (g := g) (integrable_const 1) hg
  simpa using h

/-- Integrability, mean, second moment and fourth-moment bound for a diagonal
finite second chaos on the product Gaussian space. -/lemma integral_add3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, f x + g x + h x ∂μ = ∫ x, f x ∂μ + ∫ x, g x ∂μ + ∫ x, h x ∂μ := by
  have h1 : ∫ x, f x + g x + h x ∂μ
      = ∫ x, (f x + g x) ∂μ + ∫ x, h x ∂μ := by
    simpa only using integral_add (f := fun x => f x + g x) (g := h) (hf.add hg) hh
  have h2 : ∫ x, (f x + g x) ∂μ = ∫ x, f x ∂μ + ∫ x, g x ∂μ :=
    integral_add hf hg
  rw [h1, h2]

lemma integral_add5 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h k l : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hk : Integrable k μ) (hl : Integrable l μ) :
    ∫ x, f x + g x + h x + k x + l x ∂μ =
      ∫ x, f x ∂μ + ∫ x, g x ∂μ + ∫ x, h x ∂μ + ∫ x, k x ∂μ + ∫ x, l x ∂μ := by
  have h1 : ∫ x, f x + g x + h x + k x + l x ∂μ
      = ∫ x, (f x + g x + h x + k x) ∂μ + ∫ x, l x ∂μ := by
    simpa only using integral_add (f := fun x => f x + g x + h x + k x) (g := l)
      (((hf.add hg).add hh).add hk) hl
  have h2 : ∫ x, f x + g x + h x + k x ∂μ
      = ∫ x, (f x + g x + h x) ∂μ + ∫ x, k x ∂μ := by
    simpa only using integral_add (f := fun x => f x + g x + h x) (g := k)
      ((hf.add hg).add hh) hk
  rw [h1, h2, integral_add3 hf hg hh]


end RieszChaos.I1
