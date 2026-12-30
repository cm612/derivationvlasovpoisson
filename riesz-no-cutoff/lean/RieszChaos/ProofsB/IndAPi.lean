module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import RieszChaos.ProofsB.PairSum

@[expose] public section

/-!
# Product-measure tools for the independence estimate (`IndA`)

Abstract facts on `Measure.pi` over a finite index type, used by the abstract lemmas IND-A2 and
IND-A3:

* `inda_pi_map_comp_injective`: the marginal of a product measure on an injective family of
  coordinates is the product measure on the smaller index type (adapted from
  `CoulombCutoff.pi_map_comp_injective`);
* `inda_integral_marginal`: the corresponding change of variables for integrals;
* `inda_indep_integral_zero`: two-factor Fubini for independent variables whose slices are centred;
* `inda_pi_integral_zero`: a function centred in one coordinate has zero integral under `Measure.pi`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X]

/-- The marginal of a product measure on the coordinates `g j` (`g` injective) is the product
measure on the smaller index type. -/
theorem inda_pi_map_comp_injective (μ : Measure X) [IsProbabilityMeasure μ]
    {M N : Type*} [Fintype M] [Fintype N] (g : M → N) (hg : Function.Injective g) :
    (Measure.pi (fun _ : N => μ)).map (fun (x : N → X) (j : M) => x (g j)) =
      Measure.pi (fun _ : M => μ) := by
  symm
  apply Measure.pi_eq
  intro s hs
  have hmeas : Measurable (fun (x : N → X) (j : M) => x (g j)) :=
    Measurable.of_eval (fun j => measurable_pi_apply (g j))
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have : (fun (x : N → X) (j : M) => x (g j)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (Function.extend g s (fun _ => Set.univ)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h i
      by_cases hi : ∃ j, g j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [hg.extend_apply]; exact h j
      · rw [Function.extend_apply' _ _ _ hi]; trivial
    · intro h j
      have := h (g j)
      rwa [hg.extend_apply] at this
  rw [this, Measure.pi_pi]
  have h1 : ∀ i, μ (Function.extend g s (fun _ => Set.univ) i) =
      Function.extend g (fun j => μ (s j)) 1 i := by
    intro i
    by_cases hi : ∃ j, g j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [hg.extend_apply, hg.extend_apply]
    · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]
      simp
  simp_rw [h1]
  exact Finset.prod_extend_one_of_injective (fun j => μ (s j)) hg (fun _ => Finset.mem_univ _)

/-- Change of variables to the marginal on an injective family of coordinates. -/
theorem inda_integral_marginal (μ : Measure X) [IsProbabilityMeasure μ]
    {M N : Type*} [Fintype M] [Fintype N] (g : M → N) (hg : Function.Injective g)
    (F : (M → X) → ℝ) (hF : Measurable F) :
    ∫ W : N → X, F (fun j => W (g j)) ∂(Measure.pi fun _ : N => μ) =
      ∫ x : M → X, F x ∂(Measure.pi fun _ : M => μ) := by
  have hmeas : Measurable (fun (x : N → X) (j : M) => x (g j)) :=
    Measurable.of_eval (fun j => measurable_pi_apply (g j))
  conv_rhs => rw [← inda_pi_map_comp_injective μ g hg]
  rw [integral_map hmeas.aemeasurable hF.aestronglyMeasurable]

/-- Two-factor Fubini: for independent `U, V` and a jointly measurable `G` whose integral in the
first slot vanishes for every value of the second slot, `E[G(U,V)] = 0`. -/
theorem inda_indep_integral_zero {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → A} {V : Ω → B} (hU : Measurable U) (hV : Measurable V)
    (hind : IndepFun U V P) {G : A → B → ℝ} (hG : Measurable (Function.uncurry G))
    (hint : Integrable (fun ω => G (U ω) (V ω)) P)
    (hcent : ∀ b : B, ∫ a, G a b ∂(P.map U) = 0) :
    ∫ ω, G (U ω) (V ω) ∂P = 0 := by
  have hpair : Measurable (fun ω => (U ω, V ω)) := hU.prodMk hV
  have hmap : P.map (fun ω => (U ω, V ω)) = (P.map U).prod (P.map V) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).1 hind
  have hI : Integrable (Function.uncurry G) (P.map (fun ω => (U ω, V ω))) :=
    (integrable_map_measure hG.aestronglyMeasurable hpair.aemeasurable).2 hint
  have h1 : ∫ ω, G (U ω) (V ω) ∂P =
      ∫ p, Function.uncurry G p ∂(P.map (fun ω => (U ω, V ω))) := by
    rw [integral_map hpair.aemeasurable hG.aestronglyMeasurable]
    rfl
  have hI2 : Integrable (Function.uncurry G) ((P.map U).prod (P.map V)) := by
    rw [← hmap]; exact hI
  rw [h1, hmap, integral_prod_symm _ hI2]
  simp only [Function.uncurry_apply_pair, hcent, integral_zero]

/-- The index set `{i ≠ c}` as a finset. -/
abbrev indaRest {N : ℕ} (c : Fin N) : Finset (Fin N) := Finset.univ.erase c

/-- A function of the coordinates whose integral in one coordinate vanishes (for all values of the
other coordinates) has zero integral under the product measure. -/
theorem inda_pi_integral_zero {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (c : Fin N) {F : (Fin N → X) → ℝ} (hF : Measurable F)
    (hint : Integrable F (Measure.pi fun _ : Fin N => μ))
    (hcent : ∀ W : Fin N → X, ∫ y, F (Function.update W c y) ∂μ = 0) :
    ∫ W, F W ∂(Measure.pi fun _ : Fin N => μ) = 0 := by
  classical
  obtain ⟨x0⟩ := nonempty_of_isProbabilityMeasure μ
  have hind0 := (iIndepFun_pi (μ := fun _ : Fin N => μ) (X := fun _ : Fin N => (id : X → X))
    (fun _ => aemeasurable_id)).indepFun_finset ({c} : Finset (Fin N))
    (indaRest c) (by simp) (fun i => measurable_pi_apply i)
  have hind : IndepFun (fun W : Fin N → X => W c)
      (fun (W : Fin N → X) (i : ↥(indaRest c)) => W i)
      (Measure.pi fun _ : Fin N => μ) :=
    hind0.comp (measurable_pi_apply (⟨c, Finset.mem_singleton_self c⟩ :
      ({c} : Finset (Fin N)))) measurable_id
  let recon : X → (↥(indaRest c) → X) → (Fin N → X) :=
    fun x v i => if h : i = c then x else v ⟨i, Finset.mem_erase.2 ⟨h, Finset.mem_univ i⟩⟩
  have hrec : Measurable (fun p : X × (↥(indaRest c) → X) =>
      recon p.1 p.2) := by
    refine Measurable.of_eval (fun i => ?_)
    by_cases h : i = c
    · simp only [recon, dif_pos h]; exact measurable_fst
    · simp only [recon, dif_neg h]; exact (measurable_pi_apply _).comp measurable_snd
  have hR1 : ∀ W : Fin N → X, recon (W c) (fun i => W i) = W := by
    intro W; funext i
    by_cases h : i = c
    · subst h; simp [recon]
    · simp [recon, h]
  have hR2 : ∀ (x y : X) (v : (indaRest c) → X),
      recon y v = Function.update (recon x v) c y := by
    intro x y v; funext i
    by_cases h : i = c
    · subst h; simp [recon]
    · simp [recon, h, Function.update_of_ne h]
  have hmapU : (Measure.pi fun _ : Fin N => μ).map (fun W : Fin N → X => W c) = μ :=
    (measurePreserving_eval (fun _ : Fin N => μ) c).map_eq
  have hfun : ∀ W : Fin N → X, F (recon (W c) (fun i => W i)) = F W := fun W => by
    rw [hR1 W]
  have hcentG : ∀ v : (indaRest c) → X,
      ∫ x, F (recon x v) ∂μ = 0 := by
    intro v
    have : ∀ y, F (recon y v) = F (Function.update (recon x0 v) c y) :=
      fun y => by rw [hR2 x0 y v]
    exact (congrArg (fun g : X → ℝ => ∫ y, g y ∂μ) (funext this)).trans (hcent _)
  have key := inda_indep_integral_zero (P := Measure.pi fun _ : Fin N => μ)
    (U := fun W : Fin N → X => W c)
    (V := fun (W : Fin N → X) (i : ↥(indaRest c)) => W i)
    (measurable_pi_apply c)
    (Measurable.of_eval (fun i => measurable_pi_apply _)) hind
    (G := fun (x : X) (v : (indaRest c) → X) => F (recon x v))
    (hF.comp hrec) (by simpa only [hfun] using hint) (fun v => by
      rw [hmapU]; exact hcentG v)
  simpa only [hfun] using key

end RieszChaos.ProofsB
