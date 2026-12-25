module

public import RieszChaos.ProofsB.ReplacementEngine
public import RieszChaos.ProofsB.ReplacementStepV3

/-!
# Product-measure replacement for empirical sums

Telescopes the one-coordinate replacement estimate along the coordinates of a
finite product measure, giving an explicit bound comparing the law of the
normalised sum under `μZ^{⊗ N}` and `μG^{⊗ N}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal

namespace RieszChaos.PathLossMixture

noncomputable section

variable {l : ℕ}

/-- Normalised sum of `n+1` vectors in `Euc l` with scale `s`. -/
def sumNorm_v3 (n : ℕ) (s : ℝ) (x : Fin (n + 1) → Euc l) : Euc l :=
  s • ∑ i, x i

lemma sumNorm_piFinSuccAbove_symm_v3 (n : ℕ) (s : ℝ) (j : Fin (n + 1))
    (p : Euc l × (Fin n → Euc l)) :
    sumNorm_v3 n s ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n + 1) => Euc l) j).symm p) =
      s • p.1 + s • ∑ t : Fin n, p.2 t := by
  classical
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Euc l) j
  have he : e.symm p = j.insertNth p.1 p.2 := by
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact Fin.insertNthEquiv_apply (fun _ : Fin (n + 1) => Euc l) j p
  have hsum : ∑ i : Fin (n + 1), (e.symm p) i = p.1 + ∑ t : Fin n, p.2 t := by
    rw [he]
    rw [Fin.sum_univ_succAbove (fun i => j.insertNth p.1 p.2 i) j]
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  simp [sumNorm_v3, hsum, smul_add]

/-- Splitting an integral over a product measure at one coordinate. -/
lemma integral_pi_eq_iterated_v3 (n : ℕ) (s : ℝ) (j : Fin (n + 1))
    (lam : Fin (n + 1) → Measure (Euc l)) [∀ i, IsProbabilityMeasure (lam i)]
    {f : Euc l → ℝ} (hf : Continuous f) (hfb : ∀ x, |f x| ≤ 1) :
    ∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x) ∂(Measure.pi lam) =
      ∫ A : Euc l, ∫ z : Euc l, f (A + s • z) ∂(lam j)
        ∂(Measure.map (fun r : Fin n → Euc l => s • ∑ t, r t)
            (Measure.pi (fun t : Fin n => lam (j.succAbove t)))) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Euc l) j
  let ρr : Measure (Fin n → Euc l) :=
    Measure.pi (fun t : Fin n => lam (j.succAbove t))
  let Acoord : (Fin n → Euc l) → Euc l := fun r => s • ∑ t, r t
  let G : Euc l × (Fin n → Euc l) → ℝ := fun p => f (Acoord p.2 + s • p.1)
  have hcontG : Continuous G := by
    have hAc : Continuous Acoord := by unfold Acoord; fun_prop
    unfold G
    fun_prop
  have hGint : Integrable G ((lam j).prod ρr) := by
    refine integrable_of_abs_le_v3 hcontG.aestronglyMeasurable 1 ?_
    intro p
    exact hfb _
  have hmp := measurePreserving_piFinSuccAbove lam j
  have hsplit : (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x) ∂(Measure.pi lam)) =
      ∫ p : Euc l × (Fin n → Euc l), G p ∂((lam j).prod ρr) := by
    rw [← hmp.symm.integral_comp' (g := fun x : Fin (n + 1) → Euc l => f (sumNorm_v3 n s x))]
    apply integral_congr_ae
    filter_upwards with p
    rw [sumNorm_piFinSuccAbove_symm_v3]
    simp [G, Acoord, add_comm]
  rw [hsplit, integral_prod G hGint]
  have hswap : (∫ z : Euc l, ∫ r : Fin n → Euc l, G (z, r) ∂ρr ∂(lam j)) =
      ∫ r : Fin n → Euc l, ∫ z : Euc l, G (z, r) ∂(lam j) ∂ρr := by
    exact integral_integral_swap hGint
  rw [hswap]
  -- push the outer integral along Acoord
  let F : Euc l → ℝ := fun A => ∫ z : Euc l, f (A + s • z) ∂(lam j)
  have hFsm : StronglyMeasurable F := stronglyMeasurable_integral_shift_v3 (μ := lam j) hf s
  have houter : (∫ r : Fin n → Euc l, ∫ z : Euc l, G (z, r) ∂(lam j) ∂ρr) =
      ∫ A : Euc l, F A ∂(Measure.map Acoord ρr) := by
    rw [← integral_map (μ := ρr) (φ := Acoord) (f := F)
      (by fun_prop : AEMeasurable Acoord ρr) hFsm.aestronglyMeasurable]
  exact houter

/-- Moment bounds for the scaled sum of `n` independent centred vectors. -/
lemma moment_map_sum_of_bounds_v3 (n : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (restμ : Fin n → Measure (Euc l)) [∀ t, IsProbabilityMeasure (restμ t)]
    (hcenter : ∀ t, (∫ z : Euc l, z ∂(restμ t)) = 0)
    (hint2 : ∀ t, Integrable (fun z : Euc l => ‖z‖ ^ 2) (restμ t))
    (hint4 : ∀ t, Integrable (fun z : Euc l => ‖z‖ ^ 4) (restμ t))
    {M2 M4 : ℝ} (hM2nn : 0 ≤ M2) (hM4nn : 0 ≤ M4)
    (hM2 : ∀ t, (∫ z : Euc l, ‖z‖ ^ 2 ∂(restμ t)) ≤ M2)
    (hM4 : ∀ t, (∫ z : Euc l, ‖z‖ ^ 4 ∂(restμ t)) ≤ M4)
    (hs2 : s ^ 2 = ((n + 1 : ℕ) : ℝ)⁻¹) :
    let ρA : Measure (Euc l) :=
      Measure.map (fun r : Fin n → Euc l => s • ∑ t, r t) (Measure.pi restμ)
    Integrable (fun A : Euc l => ‖A‖ ^ 4) ρA ∧
      (∫ A : Euc l, ‖A‖ ^ 4 ∂ρA) ≤ M4 + 3 * M2 ^ 2 := by
  classical
  intro ρA
  let X : Fin n → (Fin n → Euc l) → Euc l := fun t r => r t
  have hX : iIndepFun X (Measure.pi restμ) := by
    simpa [X] using (indepFun_pi_coord restμ)
  have hmeas : ∀ t : Fin n, Measurable (X t) := fun t => measurable_pi_apply t
  have hXcenter : ∀ t : Fin n, (∫ r : Fin n → Euc l, X t r ∂(Measure.pi restμ)) = 0 := by
    intro t
    have := integral_comp_eval (μ := restμ) (i := t) (f := fun z : Euc l => z)
      (aestronglyMeasurable_id)
    rw [show (∫ r : Fin n → Euc l, X t r ∂(Measure.pi restμ)) =
        ∫ z : Euc l, z ∂(restμ t) from this]
    exact hcenter t
  have hX2 : ∀ t : Fin n, Integrable (fun r : Fin n → Euc l => ‖X t r‖ ^ 2) (Measure.pi restμ) := by
    intro t
    exact integrable_comp_eval (μ := restμ) (i := t) (f := fun z : Euc l => ‖z‖ ^ 2) (hint2 t)
  have hX4 : ∀ t : Fin n, Integrable (fun r : Fin n → Euc l => ‖X t r‖ ^ 4) (Measure.pi restμ) := by
    intro t
    exact integrable_comp_eval (μ := restμ) (i := t) (f := fun z : Euc l => ‖z‖ ^ 4) (hint4 t)
  -- unnormalised fourth moment bound
  have hfourth := fourth_moment_sum X hX hmeas hXcenter hX2 hX4 Finset.univ
  have hsum4_le : (∫ r : Fin n → Euc l, ‖∑ t : Fin n, X t r‖ ^ 4 ∂(Measure.pi restμ)) ≤
      (n : ℝ) * M4 + 3 * ((n : ℝ) * M2) ^ 2 := by
    have h1 : ∑ t : Fin n, (∫ r : Fin n → Euc l, ‖X t r‖ ^ 4 ∂(Measure.pi restμ)) ≤
        (n : ℝ) * M4 := by
      have hlt : ∀ t : Fin n, (∫ r : Fin n → Euc l, ‖X t r‖ ^ 4 ∂(Measure.pi restμ)) =
          ∫ z : Euc l, ‖z‖ ^ 4 ∂(restμ t) := by
        intro t
        exact integral_comp_eval (μ := restμ) (i := t) (f := fun z : Euc l => ‖z‖ ^ 4) (hint4 t).1
      rw [Finset.sum_congr rfl (fun t _ => hlt t)]
      calc (∑ t : Fin n, ∫ z : Euc l, ‖z‖ ^ 4 ∂(restμ t))
          ≤ ∑ _t : Fin n, M4 := Finset.sum_le_sum (fun t _ => hM4 t)
        _ = (n : ℝ) * M4 := by simp
    have h2 : ∑ t : Fin n, (∫ r : Fin n → Euc l, ‖X t r‖ ^ 2 ∂(Measure.pi restμ)) ≤
        (n : ℝ) * M2 := by
      have hlt : ∀ t : Fin n, (∫ r : Fin n → Euc l, ‖X t r‖ ^ 2 ∂(Measure.pi restμ)) =
          ∫ z : Euc l, ‖z‖ ^ 2 ∂(restμ t) := by
        intro t
        exact integral_comp_eval (μ := restμ) (i := t) (f := fun z : Euc l => ‖z‖ ^ 2) (hint2 t).1
      rw [Finset.sum_congr rfl (fun t _ => hlt t)]
      calc (∑ t : Fin n, ∫ z : Euc l, ‖z‖ ^ 2 ∂(restμ t))
          ≤ ∑ _t : Fin n, M2 := Finset.sum_le_sum (fun t _ => hM2 t)
        _ = (n : ℝ) * M2 := by simp
    have hnonneg : 0 ≤ ∑ t : Fin n, (∫ r : Fin n → Euc l, ‖X t r‖ ^ 2 ∂(Measure.pi restμ)) :=
      Finset.sum_nonneg (fun t _ => integral_nonneg (fun _ => sq_nonneg _))
    have hsquare : (∑ t : Fin n, (∫ r : Fin n → Euc l, ‖X t r‖ ^ 2 ∂(Measure.pi restμ))) ^ 2 ≤
        ((n : ℝ) * M2) ^ 2 := by
      exact pow_le_pow_left₀ hnonneg h2 2
    have hsumming : (∑ t : Fin n, (∫ r : Fin n → Euc l, ‖X t r‖ ^ 4 ∂(Measure.pi restμ))) +
        3 * (∑ t : Fin n, (∫ r : Fin n → Euc l, ‖X t r‖ ^ 2 ∂(Measure.pi restμ))) ^ 2 ≤
        (n : ℝ) * M4 + 3 * ((n : ℝ) * M2) ^ 2 := by
      nlinarith
    exact hfourth.trans hsumming
  -- integrability and value transfer through Acoord
  have hsum_int : Integrable (fun r : Fin n → Euc l => ‖∑ t : Fin n, X t r‖ ^ 4)
      (Measure.pi restμ) :=
    integrable_norm4_sum X hmeas hX4 Finset.univ
  have heq : (fun r : Fin n → Euc l => ‖s • ∑ t : Fin n, r t‖ ^ 4) =
      fun r => s ^ 4 * ‖∑ t : Fin n, r t‖ ^ 4 := by
    funext r
    rw [norm_smul, Real.norm_of_nonneg hs, mul_pow]
  have hAcoord_int : Integrable (fun r : Fin n → Euc l => ‖s • ∑ t, r t‖ ^ 4)
      (Measure.pi restμ) := by
    rw [heq]
    exact hsum_int.const_mul (s ^ 4)
  have hρ_int : Integrable (fun A : Euc l => ‖A‖ ^ 4) ρA := by
    have hgcont : AEStronglyMeasurable (fun A : Euc l => ‖A‖ ^ 4) ρA := by
      have : Continuous (fun A : Euc l => ‖A‖ ^ 4) := by fun_prop
      exact this.aestronglyMeasurable
    refine (integrable_map_measure
      (μ := Measure.pi restμ)
      (f := fun r : Fin n → Euc l => s • ∑ t, r t)
      (g := fun A : Euc l => ‖A‖ ^ 4) hgcont (by fun_prop)).mpr ?_
    simpa only [Function.comp_def] using hAcoord_int
  refine ⟨hρ_int, ?_⟩
  -- value of the fourth moment
  have hval : (∫ A : Euc l, ‖A‖ ^ 4 ∂ρA) =
      s ^ 4 * (∫ r : Fin n → Euc l, ‖∑ t : Fin n, r t‖ ^ 4 ∂(Measure.pi restμ)) := by
    rw [show ρA = Measure.map (fun r : Fin n → Euc l => s • ∑ t, r t) (Measure.pi restμ) from rfl]
    rw [integral_map (μ := Measure.pi restμ)
      (φ := fun r : Fin n → Euc l => s • ∑ t, r t)
      (f := fun A : Euc l => ‖A‖ ^ 4) (by fun_prop)
      (by fun_prop : AEStronglyMeasurable (fun A : Euc l => ‖A‖ ^ 4)
        (Measure.map (fun r : Fin n → Euc l => s • ∑ t, r t) (Measure.pi restμ)))]
    simp_rw [heq]
    rw [integral_const_mul]
  rw [hval]
  -- compare the unnormalised fourth moment with M4 + 3 M2^2
  have hsumX_eq : (∫ r : Fin n → Euc l, ‖∑ t : Fin n, X t r‖ ^ 4
      ∂(Measure.pi restμ)) =
      ∫ r : Fin n → Euc l, ‖∑ t : Fin n, r t‖ ^ 4 ∂(Measure.pi restμ) := by
    rfl
  have hfourth' : (∫ r : Fin n → Euc l, ‖∑ t : Fin n, r t‖ ^ 4
      ∂(Measure.pi restμ)) ≤ (n : ℝ) * M4 + 3 * ((n : ℝ) * M2) ^ 2 := by
    simpa [hsumX_eq] using hsum4_le
  calc s ^ 4 * (∫ r : Fin n → Euc l, ‖∑ t : Fin n, r t‖ ^ 4 ∂(Measure.pi restμ))
      ≤ s ^ 4 * ((n : ℝ) * M4 + 3 * ((n : ℝ) * M2) ^ 2) :=
        mul_le_mul_of_nonneg_left hfourth' (pow_nonneg hs 4)
    _ ≤ M4 + 3 * M2 ^ 2 := by
        have hm : (0 : ℝ) < ((n : ℝ) + 1) := by positivity
        have hs4 : s ^ 4 = (((n : ℝ) + 1) ^ 2)⁻¹ := by
          have h1 : s ^ 4 = (s ^ 2) ^ 2 := by ring
          rw [h1, hs2]
          have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp
        rw [hs4]
        have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hle1 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        have hle2 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        have hM4part : (n : ℝ) * M4 * (((n : ℝ) + 1) ^ 2)⁻¹ ≤ M4 := by
          rw [mul_inv_le_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2)]
          nlinarith [mul_le_mul_of_nonneg_left hle1 hM4nn]
        have hM2part : 3 * ((n : ℝ) * M2) ^ 2 * (((n : ℝ) + 1) ^ 2)⁻¹ ≤ 3 * M2 ^ 2 := by
          rw [mul_inv_le_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2)]
          have hsq : ((n : ℝ) * M2) ^ 2 = (n : ℝ) ^ 2 * M2 ^ 2 := by ring
          rw [hsq]
          nlinarith [mul_le_mul_of_nonneg_left hle2 (sq_nonneg M2)]
        calc (((n : ℝ) + 1) ^ 2)⁻¹ * ((n : ℝ) * M4 + 3 * ((n : ℝ) * M2) ^ 2)
            = (n : ℝ) * M4 * (((n : ℝ) + 1) ^ 2)⁻¹ +
                3 * ((n : ℝ) * M2) ^ 2 * (((n : ℝ) + 1) ^ 2)⁻¹ := by ring
          _ ≤ M4 + 3 * M2 ^ 2 := by linarith [hM4part, hM2part]

/-- Product-measure replacement estimate: compares the law of the normalised
sum `s • ∑ x_i` under the `N = n+1` fold product of `μZ` and of `μG`. -/
lemma product_replacement_v3 (n : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hs2 : s ^ 2 = ((n + 1 : ℕ) : ℝ)⁻¹)
    {μZ μG : Measure (Euc l)} [IsProbabilityMeasure μZ] [IsProbabilityMeasure μG]
    (hcenterZ : (∫ z : Euc l, z ∂μZ) = 0)
    (hcenterG : (∫ z : Euc l, z ∂μG) = 0)
    (hint2Z : Integrable (fun z : Euc l => ‖z‖ ^ 2) μZ)
    (hint4Z : Integrable (fun z : Euc l => ‖z‖ ^ 4) μZ)
    (hint6Z : Integrable (fun z : Euc l => ‖z‖ ^ 6) μZ)
    (hint2G : Integrable (fun z : Euc l => ‖z‖ ^ 2) μG)
    (hint4G : Integrable (fun z : Euc l => ‖z‖ ^ 4) μG)
    (hint6G : Integrable (fun z : Euc l => ‖z‖ ^ 6) μG)
    {M2 M4 M6 : ℝ} (hM2nn : 0 ≤ M2) (hM4nn : 0 ≤ M4) (hM6nn : 0 ≤ M6)
    (hM2Z : (∫ z : Euc l, ‖z‖ ^ 2 ∂μZ) ≤ M2)
    (hM4Z : (∫ z : Euc l, ‖z‖ ^ 4 ∂μZ) ≤ M4)
    (hM6Z : (∫ z : Euc l, ‖z‖ ^ 6 ∂μZ) ≤ M6)
    (hM2G : (∫ z : Euc l, ‖z‖ ^ 2 ∂μG) ≤ M2)
    (hM4G : (∫ z : Euc l, ‖z‖ ^ 4 ∂μG) ≤ M4)
    (hM6G : (∫ z : Euc l, ‖z‖ ^ 6 ∂μG) ≤ M6)
    {f : Euc l → ℝ} (hf : Continuous f) (hfb : ∀ x, |f x| ≤ 1)
    {ℓ q : Euc l → Euc l → ℝ}
    (hℓ : ∀ A, (∫ z, ℓ A z ∂μZ) = ∫ z, ℓ A z ∂μG)
    (hq : ∀ A, (∫ z, q A z ∂μZ) = ∫ z, q A z ∂μG)
    (hintℓZ : ∀ A, Integrable (fun z => ℓ A z) μZ)
    (hintℓG : ∀ A, Integrable (fun z => ℓ A z) μG)
    (hintqZ : ∀ A, Integrable (fun z => q A z) μZ)
    (hintqG : ∀ A, Integrable (fun z => q A z) μG)
    {C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hTaylor : ∀ A z : Euc l,
      |f (A + s • z) - f A - s * ℓ A z - s ^ 2 * q A z| ≤
        C1 * (‖A‖ + ‖s • z‖) ^ 3 * ‖s • z‖ ^ 3 +
          C2 * (‖A‖ + ‖s • z‖) * ‖s • z‖ ^ 3) :
    |(∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
          ∂(Measure.pi (fun _ : Fin (n + 1) => μZ))) -
      (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
          ∂(Measure.pi (fun _ : Fin (n + 1) => μG)))| ≤
      ((n : ℝ) + 1) *
        (2 * (C1 * (4 * (((M4 + 3 * M2 ^ 2) ^ (3 / 4 : ℝ)) *
                (M4 ^ (3 / 4 : ℝ) * s ^ 3)) + 4 * (M6 * s ^ 6)) +
          C2 * (((M4 + 3 * M2 ^ 2) ^ (1 / 4 : ℝ)) *
              (M4 ^ (3 / 4 : ℝ) * s ^ 3) + M4 * s ^ 4))) := by
  classical
  let ν : ℕ → Fin (n + 1) → Measure (Euc l) :=
    fun k i => if (i : ℕ) < k then μZ else μG
  haveI hνprob : ∀ (k : ℕ) (i : Fin (n + 1)), IsProbabilityMeasure (ν k i) := by
    intro k i
    unfold ν
    split_ifs <;> infer_instance
  let I : ℕ → ℝ := fun k => ∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x) ∂(Measure.pi (ν k))
  let M4A : ℝ := M4 + 3 * M2 ^ 2
  have hM4Ann : 0 ≤ M4A := by positivity
  let part : ℝ := C1 * (4 * ((M4A ^ (3 / 4 : ℝ)) * (M4 ^ (3 / 4 : ℝ) * s ^ 3)) +
      4 * (M6 * s ^ 6)) +
    C2 * ((M4A ^ (1 / 4 : ℝ)) * (M4 ^ (3 / 4 : ℝ) * s ^ 3) + (M4 * s ^ 4))
  -- uniform step bound
  have hstep : ∀ k : ℕ, k < n + 1 → |I (k + 1) - I k| ≤ 2 * part := by
    intro k hk
    let j : Fin (n + 1) := ⟨k, hk⟩
    let restμ : Fin n → Measure (Euc l) := fun t => ν k (j.succAbove t)
    have hrest_eq : ∀ t : Fin n, ν (k + 1) (j.succAbove t) = ν k (j.succAbove t) := by
      intro t
      have hne : (j.succAbove t : Fin (n + 1)) ≠ j := Fin.succAbove_ne j t
      have hvalne : ((j.succAbove t : Fin (n + 1)) : ℕ) ≠ k := by
        intro hv
        apply hne
        exact Fin.ext hv
      unfold ν
      by_cases hlt : ((j.succAbove t : Fin (n + 1)) : ℕ) < k
      · have hlt' : ((j.succAbove t : Fin (n + 1)) : ℕ) < k + 1 := by omega
        simp [hlt, hlt']
      · have hge : ¬ ((j.succAbove t : Fin (n + 1)) : ℕ) < k + 1 := by omega
        simp [hlt, hge]
    have hrest_prob : ∀ t : Fin n, IsProbabilityMeasure (restμ t) := by
      intro t
      unfold restμ
      haveI := hνprob k (j.succAbove t)
      exact inferInstance
    have hrest_cases : ∀ t : Fin n, restμ t = μZ ∨ restμ t = μG := by
      intro t
      unfold restμ ν
      split_ifs with h
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hrest_center : ∀ t : Fin n, (∫ z : Euc l, z ∂(restμ t)) = 0 := by
      intro t
      rcases hrest_cases t with h | h <;> rw [h]
      · exact hcenterZ
      · exact hcenterG
    have hrest_2 : ∀ t : Fin n, Integrable (fun z : Euc l => ‖z‖ ^ 2) (restμ t) := by
      intro t
      rcases hrest_cases t with h | h <;> rw [h]
      · exact hint2Z
      · exact hint2G
    have hrest_4 : ∀ t : Fin n, Integrable (fun z : Euc l => ‖z‖ ^ 4) (restμ t) := by
      intro t
      rcases hrest_cases t with h | h <;> rw [h]
      · exact hint4Z
      · exact hint4G
    have hrest_M2 : ∀ t : Fin n, (∫ z : Euc l, ‖z‖ ^ 2 ∂(restμ t)) ≤ M2 := by
      intro t
      rcases hrest_cases t with h | h <;> rw [h]
      · exact hM2Z
      · exact hM2G
    have hrest_M4 : ∀ t : Fin n, (∫ z : Euc l, ‖z‖ ^ 4 ∂(restμ t)) ≤ M4 := by
      intro t
      rcases hrest_cases t with h | h <;> rw [h]
      · exact hM4Z
      · exact hM4G
    let ρA : Measure (Euc l) :=
      Measure.map (fun r : Fin n → Euc l => s • ∑ t, r t) (Measure.pi restμ)
    have hMM := moment_map_sum_of_bounds_v3 n s hs restμ hrest_center hrest_2 hrest_4
      hM2nn hM4nn hrest_M2 hrest_M4 hs2
    have hρ4int : Integrable (fun A : Euc l => ‖A‖ ^ 4) ρA := hMM.1
    have hρ4 : (∫ A : Euc l, ‖A‖ ^ 4 ∂ρA) ≤ M4A := hMM.2
    -- rewrite the two integrals at step k using the coordinate split
    have hπ_rest_eq : Measure.pi (fun t : Fin n => ν (k + 1) (j.succAbove t)) =
        Measure.pi restμ := by
      congr 1
      funext t
      exact hrest_eq t
    have hνk1_j : ν (k + 1) j = μZ := by
      simp [ν, j]
    have hνk_j : ν k j = μG := by
      simp [ν, j]
    have hI1 : I (k + 1) =
        ∫ A : Euc l, ∫ z : Euc l, f (A + s • z) ∂μZ ∂ρA := by
      unfold I
      rw [integral_pi_eq_iterated_v3 n s j (ν (k + 1)) hf hfb]
      rw [hνk1_j, hπ_rest_eq]
    have hI0 : I k =
        ∫ A : Euc l, ∫ z : Euc l, f (A + s • z) ∂μG ∂ρA := by
      unfold I
      rw [integral_pi_eq_iterated_v3 n s j (ν k) hf hfb]
      rw [hνk_j]
    have hOS := one_step_replacement_v3 (μ := μZ) (ν := μG) (ρ := ρA)
      hf hfb hℓ hq hintℓZ hintℓG hintqZ hintqG hs hC1 hC2 hTaylor
      hint4Z hint6Z hint4G hint6G hρ4int
    rw [← hI1, ← hI0] at hOS
    -- bound the one-step right-hand side by 2 * part
    have hA3 : (∫ A : Euc l, ‖A‖ ^ 3 ∂ρA) ≤ M4A ^ (3 / 4 : ℝ) := by
      have h := moment_norm_cube_le_fourth ρA hρ4int
      have hbase : 0 ≤ ∫ A : Euc l, ‖A‖ ^ 4 ∂ρA :=
        integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 4)
      have hle := Real.rpow_le_rpow hbase hρ4 (by norm_num : (0 : ℝ) ≤ (3 / 4 : ℝ))
      exact h.trans hle
    have hA1 : (∫ A : Euc l, ‖A‖ ∂ρA) ≤ M4A ^ (1 / 4 : ℝ) := by
      have h := moment_norm_le_fourth ρA hρ4int
      have hbase : 0 ≤ ∫ A : Euc l, ‖A‖ ^ 4 ∂ρA :=
        integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 4)
      have hle := Real.rpow_le_rpow hbase hρ4 (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ))
      exact h.trans hle
    have hZ3 : (∫ z : Euc l, ‖z‖ ^ 3 ∂μZ) ≤ M4 ^ (3 / 4 : ℝ) := by
      have h := moment_norm_cube_le_fourth μZ hint4Z
      have hbase : 0 ≤ ∫ z : Euc l, ‖z‖ ^ 4 ∂μZ :=
        integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 4)
      have hle := Real.rpow_le_rpow hbase hM4Z (by norm_num : (0 : ℝ) ≤ (3 / 4 : ℝ))
      exact h.trans hle
    have hG3 : (∫ z : Euc l, ‖z‖ ^ 3 ∂μG) ≤ M4 ^ (3 / 4 : ℝ) := by
      have h := moment_norm_cube_le_fourth μG hint4G
      have hbase : 0 ≤ ∫ z : Euc l, ‖z‖ ^ 4 ∂μG :=
        integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 4)
      have hle := Real.rpow_le_rpow hbase hM4G (by norm_num : (0 : ℝ) ≤ (3 / 4 : ℝ))
      exact h.trans hle
    have hZ5 : (∫ z : Euc l, ‖z‖ ^ 5 ∂μZ) ≤ 1 + M6 := by
      have h := integral_norm_pow_five_le_v3 μZ hint6Z
      linarith [hM6Z]
    have hG5 : (∫ z : Euc l, ‖z‖ ^ 5 ∂μG) ≤ 1 + M6 := by
      have h := integral_norm_pow_five_le_v3 μG hint6G
      linarith [hM6G]
    have hZ3nn : 0 ≤ ∫ z : Euc l, ‖z‖ ^ 3 ∂μZ :=
      integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 3)
    have hG3nn : 0 ≤ ∫ z : Euc l, ‖z‖ ^ 3 ∂μG :=
      integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 3)
    have hZ4nn : 0 ≤ ∫ z : Euc l, ‖z‖ ^ 4 ∂μZ :=
      integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 4)
    have hG4nn : 0 ≤ ∫ z : Euc l, ‖z‖ ^ 4 ∂μG :=
      integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 4)
    have hZ5nn : 0 ≤ ∫ z : Euc l, ‖z‖ ^ 5 ∂μZ :=
      integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 5)
    have hG5nn : 0 ≤ ∫ z : Euc l, ‖z‖ ^ 5 ∂μG :=
      integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 5)
    have hZ6nn : 0 ≤ ∫ z : Euc l, ‖z‖ ^ 6 ∂μZ :=
      integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 6)
    have hG6nn : 0 ≤ ∫ z : Euc l, ‖z‖ ^ 6 ∂μG :=
      integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 6)
    have hA3nn : 0 ≤ ∫ A : Euc l, ‖A‖ ^ 3 ∂ρA :=
      integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 3)
    have hA1nn : 0 ≤ ∫ A : Euc l, ‖A‖ ∂ρA :=
      integral_nonneg (fun _ => norm_nonneg _)
    have hs3nn : 0 ≤ s ^ 3 := pow_nonneg hs 3
    have hs4nn : 0 ≤ s ^ 4 := pow_nonneg hs 4
    have hs5nn : 0 ≤ s ^ 5 := pow_nonneg hs 5
    have hs6nn : 0 ≤ s ^ 6 := pow_nonneg hs 6
    have hRpow3nn : 0 ≤ M4 ^ (3 / 4 : ℝ) := Real.rpow_nonneg hM4nn _
    have hRpow1nn : 0 ≤ M4A ^ (1 / 4 : ℝ) := Real.rpow_nonneg hM4Ann _
    have hRpow3Ann : 0 ≤ M4A ^ (3 / 4 : ℝ) := Real.rpow_nonneg hM4Ann _
    -- term-by-term comparison
    have hterm :
        C1 * (4 * ((∫ A : Euc l, ‖A‖ ^ 3 ∂ρA) *
              ((∫ z : Euc l, ‖z‖ ^ 3 ∂μZ) * s ^ 3)) +
            4 * ((∫ z : Euc l, ‖z‖ ^ 6 ∂μZ) * s ^ 6)) +
          C2 * ((∫ A : Euc l, ‖A‖ ∂ρA) *
              ((∫ z : Euc l, ‖z‖ ^ 3 ∂μZ) * s ^ 3) +
            (∫ z : Euc l, ‖z‖ ^ 4 ∂μZ) * s ^ 4) +
        (C1 * (4 * ((∫ A : Euc l, ‖A‖ ^ 3 ∂ρA) *
              ((∫ z : Euc l, ‖z‖ ^ 3 ∂μG) * s ^ 3)) +
            4 * ((∫ z : Euc l, ‖z‖ ^ 6 ∂μG) * s ^ 6)) +
          C2 * ((∫ A : Euc l, ‖A‖ ∂ρA) *
              ((∫ z : Euc l, ‖z‖ ^ 3 ∂μG) * s ^ 3) +
            (∫ z : Euc l, ‖z‖ ^ 4 ∂μG) * s ^ 4)) ≤ 2 * part := by
      let tA := (∫ A : Euc l, ‖A‖ ^ 3 ∂ρA)
      let aA := (∫ A : Euc l, ‖A‖ ∂ρA)
      let z3 := ∫ z : Euc l, ‖z‖ ^ 3 ∂μZ
      let g3 := ∫ z : Euc l, ‖z‖ ^ 3 ∂μG
      let z4 := ∫ z : Euc l, ‖z‖ ^ 4 ∂μZ
      let g4 := ∫ z : Euc l, ‖z‖ ^ 4 ∂μG
      let z5 := ∫ z : Euc l, ‖z‖ ^ 5 ∂μZ
      let g5 := ∫ z : Euc l, ‖z‖ ^ 5 ∂μG
      let z6 := ∫ z : Euc l, ‖z‖ ^ 6 ∂μZ
      let g6 := ∫ z : Euc l, ‖z‖ ^ 6 ∂μG
      have hpartZ : C1 * (4 * (tA * (z3 * s ^ 3)) + 4 * (z6 * s ^ 6)) +
          C2 * (aA * (z3 * s ^ 3) + z4 * s ^ 4) ≤ part := by
        dsimp [part]
        have h1 : tA * (z3 * s ^ 3) ≤ M4A ^ (3 / 4 : ℝ) * (M4 ^ (3 / 4 : ℝ) * s ^ 3) := by
          refine mul_le_mul hA3 ?_ ?_ hRpow3Ann
          · exact mul_le_mul hZ3 le_rfl hs3nn hRpow3nn
          · exact mul_nonneg hZ3nn hs3nn
        have h2 : z6 * s ^ 6 ≤ M6 * s ^ 6 :=
          mul_le_mul_of_nonneg_right hM6Z hs6nn
        have h3 : aA * (z3 * s ^ 3) ≤ M4A ^ (1 / 4 : ℝ) * (M4 ^ (3 / 4 : ℝ) * s ^ 3) := by
          refine mul_le_mul hA1 ?_ ?_ hRpow1nn
          · exact mul_le_mul hZ3 le_rfl hs3nn hRpow3nn
          · exact mul_nonneg hZ3nn hs3nn
        have h4 : z4 * s ^ 4 ≤ M4 * s ^ 4 :=
          mul_le_mul_of_nonneg_right hM4Z hs4nn
        have hsum1 : 4 * (tA * (z3 * s ^ 3)) + 4 * (z6 * s ^ 6) ≤
            4 * (M4A ^ (3 / 4 : ℝ) * (M4 ^ (3 / 4 : ℝ) * s ^ 3)) + 4 * (M6 * s ^ 6) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
            (mul_le_mul_of_nonneg_left h2 (by norm_num))
        have hsum2 : aA * (z3 * s ^ 3) + z4 * s ^ 4 ≤
            M4A ^ (1 / 4 : ℝ) * (M4 ^ (3 / 4 : ℝ) * s ^ 3) + M4 * s ^ 4 :=
          add_le_add h3 h4
        exact add_le_add (mul_le_mul_of_nonneg_left hsum1 hC1)
          (mul_le_mul_of_nonneg_left hsum2 hC2)
      have hpartG : C1 * (4 * (tA * (g3 * s ^ 3)) + 4 * (g6 * s ^ 6)) +
          C2 * (aA * (g3 * s ^ 3) + g4 * s ^ 4) ≤ part := by
        dsimp [part]
        have h1 : tA * (g3 * s ^ 3) ≤ M4A ^ (3 / 4 : ℝ) * (M4 ^ (3 / 4 : ℝ) * s ^ 3) := by
          refine mul_le_mul hA3 ?_ ?_ hRpow3Ann
          · exact mul_le_mul hG3 le_rfl hs3nn hRpow3nn
          · exact mul_nonneg hG3nn hs3nn
        have h2 : g6 * s ^ 6 ≤ M6 * s ^ 6 :=
          mul_le_mul_of_nonneg_right hM6G hs6nn
        have h3 : aA * (g3 * s ^ 3) ≤ M4A ^ (1 / 4 : ℝ) * (M4 ^ (3 / 4 : ℝ) * s ^ 3) := by
          refine mul_le_mul hA1 ?_ ?_ hRpow1nn
          · exact mul_le_mul hG3 le_rfl hs3nn hRpow3nn
          · exact mul_nonneg hG3nn hs3nn
        have h4 : g4 * s ^ 4 ≤ M4 * s ^ 4 :=
          mul_le_mul_of_nonneg_right hM4G hs4nn
        have hsum1 : 4 * (tA * (g3 * s ^ 3)) + 4 * (g6 * s ^ 6) ≤
            4 * (M4A ^ (3 / 4 : ℝ) * (M4 ^ (3 / 4 : ℝ) * s ^ 3)) + 4 * (M6 * s ^ 6) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
            (mul_le_mul_of_nonneg_left h2 (by norm_num))
        have hsum2 : aA * (g3 * s ^ 3) + g4 * s ^ 4 ≤
            M4A ^ (1 / 4 : ℝ) * (M4 ^ (3 / 4 : ℝ) * s ^ 3) + M4 * s ^ 4 :=
          add_le_add h3 h4
        exact add_le_add (mul_le_mul_of_nonneg_left hsum1 hC1)
          (mul_le_mul_of_nonneg_left hsum2 hC2)
      linarith [hpartZ, hpartG]
    exact hOS.trans hterm
  -- telescope
  have hνtopfun : ν (n + 1) = fun _ : Fin (n + 1) => μZ := by
    funext i
    unfold ν
    exact if_pos i.isLt
  have hνzerofun : ν 0 = fun _ : Fin (n + 1) => μG := by
    funext i
    unfold ν
    exact if_neg (Nat.not_lt_zero _)
  have hν_top : (Measure.pi (ν (n + 1))) = Measure.pi (fun _ : Fin (n + 1) => μZ) := by
    rw [hνtopfun]
  have hν_zero : (Measure.pi (ν 0)) = Measure.pi (fun _ : Fin (n + 1) => μG) := by
    rw [hνzerofun]
  have htele : I (n + 1) - I 0 = ∑ k ∈ Finset.range (n + 1), (I (k + 1) - I k) :=
    (Finset.sum_range_sub I (n + 1)).symm
  have hsum : |∑ k ∈ Finset.range (n + 1), (I (k + 1) - I k)| ≤
      ∑ k ∈ Finset.range (n + 1), (2 * part) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun k hk => ?_
    exact hstep k (Finset.mem_range.mp hk)
  have hfinal : |I (n + 1) - I 0| ≤ ((n : ℝ) + 1) * (2 * part) := by
    rw [htele]
    refine hsum.trans ?_
    simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hZeq : I (n + 1) = ∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
      ∂(Measure.pi (fun _ : Fin (n + 1) => μZ)) := by
    unfold I
    rw [hν_top]
  have hGeq : I 0 = ∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
      ∂(Measure.pi (fun _ : Fin (n + 1) => μG)) := by
    unfold I
    rw [hν_zero]
  rw [hZeq, hGeq] at hfinal
  exact hfinal

end

end RieszChaos.PathLossMixture
