module

public import VPFPChaos.Infra.Matching.SignComparison
public import VPFPChaos.Infra.Matching.PartitionMean
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Exponential moment bound for the centred force

For i.i.d. pairs `z_v = (x_v, x'_v)` with law `ρ ⊗ ρ` on `V`, the signed differences
`Dz i j z = D(x_i, x_j, x'_j)` (antisymmetric in `(x_j, x'_j)`) satisfy, on the good event
`𝒢` (row and column sums of `‖D_ij‖` at most `A`), the exponential moment bound
`E exp(q 1_𝒢 ∑_{i∈S1} ‖∑_{j∈S2} D_ij‖²) ≤ exp(∑_{i∈S1, j∈S2} E ‖D_ij‖²)`.

The proof swaps `x_j` and `x'_j` for `j ∈ S2` (a measure-preserving sign flip that preserves
`𝒢`), applies `sign_comparison` with Schur's test to average over the signs, bounds the
averaged integrand by `Z(1)` of the weights `1_𝒢 ‖D_ij‖²` and then applies the matching
expectation bound `integral_Zfun_le_exp`.

The statement is over a general finite index type `V` (the paper uses `Fin N`), with the
pair `(x, x')` encoded as one mark `z_v` per index, which is equivalent to the iterated
integral over two independent samples.
-/

@[expose] public section

namespace VPFPChaos

open MeasureTheory ProbabilityTheory Finset


variable {X : Type*} [MeasurableSpace X] {V : Type*} [Fintype V] [DecidableEq V]

/-- Sign of coordinate `v` for a sign vector `e` on `S`; equal to `1` off `S`. -/
noncomputable def signAt (S : Finset V) (e : S → ℝ) (v : V) : ℝ :=
  if h : v ∈ S then e ⟨v, h⟩ else 1

/-- Swap the two components of a pair when the sign at `v` is `-1`. -/
noncomputable def flipAt (S : Finset V) (e : S → ℝ) (v : V) : X × X → X × X :=
  if signAt S e v = -1 then Prod.swap else id

/-- Apply the sign flips `e` on `S` to a configuration of pairs. -/
noncomputable def flipConf (S : Finset V) (e : S → ℝ) (z : V → X × X) : V → X × X :=
  fun v => flipAt S e v (z v)

/-- The signed difference `D(x_i, x_j, x'_j)` for `z v = (x_v, x'_v)`. -/
noncomputable def Dz (D : X → X → X → EuclideanSpace ℝ (Fin 3)) (i j : V) (z : V → X × X) :
    EuclideanSpace ℝ (Fin 3) :=
  D (z i).1 (z j).1 (z j).2

/-- The good event: row and column sums of the norms `‖D_ij‖` are at most `A`. -/
def goodSet (D : X → X → X → EuclideanSpace ℝ (Fin 3)) (S1 S2 : Finset V) (A : ℝ) :
    Set (V → X × X) :=
  {z | (∀ i ∈ S1, ∑ j ∈ S2, ‖Dz D i j z‖ ≤ A) ∧ (∀ j ∈ S2, ∑ i ∈ S1, ‖Dz D i j z‖ ≤ A)}

/-- The sign at a point of `S` is the coordinate of the sign vector. -/
lemma signAt_coe (S : Finset V) (e : S → ℝ) (j : S) : signAt S e j = e j := by
  unfold signAt; rw [dif_pos j.2]

/-- Flipping the pair twice at the same coordinate is the identity. -/
lemma flipAt_involutive (S : Finset V) (e : S → ℝ) (v : V) (x : X × X) :
    flipAt S e v (flipAt S e v x) = x := by
  unfold flipAt; split_ifs <;> simp

/-- The coordinate sign flip is measurable. -/
lemma measurable_flipAt (S : Finset V) (e : S → ℝ) (v : V) :
    Measurable (flipAt (X := X) S e v) := by
  unfold flipAt; split_ifs
  · exact measurable_swap
  · exact measurable_id

/-- The coordinate sign flip preserves the product law of pairs. -/
lemma measurePreserving_flipAt (ρ : Measure X) [IsProbabilityMeasure ρ] (S : Finset V)
    (e : S → ℝ) (v : V) : MeasurePreserving (flipAt S e v) (ρ.prod ρ) (ρ.prod ρ) := by
  unfold flipAt; split_ifs
  · exact Measure.measurePreserving_swap
  · exact MeasurePreserving.id _

/-- The sign flip of configurations as a measurable self-equivalence. -/
noncomputable def flipEquiv (S : Finset V) (e : S → ℝ) : (V → X × X) ≃ᵐ (V → X × X) where
  toFun := flipConf S e
  invFun := flipConf S e
  left_inv z := funext fun v => flipAt_involutive S e v (z v)
  right_inv z := funext fun v => flipAt_involutive S e v (z v)
  measurable_toFun := measurable_pi_iff.2 fun v =>
    (measurable_flipAt S e v).comp (measurable_pi_apply v)
  measurable_invFun := measurable_pi_iff.2 fun v =>
    (measurable_flipAt S e v).comp (measurable_pi_apply v)

/-- The configuration sign flip is measurable. -/
lemma measurable_flipConf (S : Finset V) (e : S → ℝ) :
    Measurable (flipConf S e : (V → X × X) → (V → X × X)) :=
  measurable_pi_iff.2 fun v => (measurable_flipAt S e v).comp (measurable_pi_apply v)

/-- The configuration sign flip preserves the product law. -/
lemma measurePreserving_flipConf (ρ : Measure X) [IsProbabilityMeasure ρ] (S : Finset V)
    (e : S → ℝ) :
    MeasurePreserving (flipConf S e) (Measure.pi fun _ : V => ρ.prod ρ)
      (Measure.pi fun _ : V => ρ.prod ρ) :=
  measurePreserving_pi _ _ (fun v => measurePreserving_flipAt ρ S e v)

/-- Integrals are invariant under the configuration sign flip. -/
lemma integral_flip (ρ : Measure X) [IsProbabilityMeasure ρ] (S : Finset V) (e : S → ℝ)
    (g : (V → X × X) → ℝ) :
    ∫ z, g (flipConf S e z) ∂(Measure.pi fun _ : V => ρ.prod ρ)
      = ∫ z, g z ∂(Measure.pi fun _ : V => ρ.prod ρ) :=
  (measurePreserving_flipConf ρ S e).integral_comp (flipEquiv S e).measurableEmbedding g

/-- The signed difference `Dz i j` is measurable in the configuration. -/
lemma measurable_Dz (D : X → X → X → EuclideanSpace ℝ (Fin 3))
    (hDm : Measurable (fun a : X × X × X => D a.1 a.2.1 a.2.2)) (i j : V) :
    Measurable (fun z : V → X × X => Dz D i j z) :=
  hDm.comp ((measurable_fst.comp (measurable_pi_apply i)).prodMk
    ((measurable_fst.comp (measurable_pi_apply j)).prodMk
      (measurable_snd.comp (measurable_pi_apply j))))

/-- The good event is measurable. -/
lemma measurableSet_goodSet (D : X → X → X → EuclideanSpace ℝ (Fin 3))
    (hDm : Measurable (fun a : X × X × X => D a.1 a.2.1 a.2.2)) (S1 S2 : Finset V) (A : ℝ) :
    MeasurableSet (goodSet D S1 S2 A) := by
  have h1 : ∀ i : V, MeasurableSet {z : V → X × X | ∑ j ∈ S2, ‖Dz D i j z‖ ≤ A} := fun i =>
    measurableSet_le (Finset.measurable_sum _ fun j _ => (measurable_Dz D hDm i j).norm)
      measurable_const
  have h2 : ∀ j : V, MeasurableSet {z : V → X × X | ∑ i ∈ S1, ‖Dz D i j z‖ ≤ A} := fun j =>
    measurableSet_le (Finset.measurable_sum _ fun i _ => (measurable_Dz D hDm i j).norm)
      measurable_const
  have hset : goodSet D S1 S2 A = (⋂ i ∈ S1, {z : V → X × X | ∑ j ∈ S2, ‖Dz D i j z‖ ≤ A})
      ∩ (⋂ j ∈ S2, {z : V → X × X | ∑ i ∈ S1, ‖Dz D i j z‖ ≤ A}) := by
    ext z; simp [goodSet]
  rw [hset]
  exact (Finset.measurableSet_biInter S1 fun i _ => h1 i).inter
    (Finset.measurableSet_biInter S2 fun j _ => h2 j)

/-- The integrand of the exponential moment bound. -/
noncomputable def expIntegrand (D : X → X → X → EuclideanSpace ℝ (Fin 3)) (S1 S2 : Finset V)
    (A q : ℝ) (z : V → X × X) : ℝ :=
  Real.exp (q * (goodSet D S1 S2 A).indicator (fun _ => (1 : ℝ)) z
    * ∑ i ∈ S1, ‖∑ j ∈ S2, Dz D i j z‖ ^ 2)

/-- The set of sign vectors on `S` has `2 ^ |S|` elements. -/
lemma card_signs (S : Finset V) :
    (Fintype.piFinset (fun _ : S => ({-1, 1} : Finset ℝ))).card = 2 ^ Fintype.card S := by
  simp [Fintype.card_piFinset, Finset.card_pair (show (-1 : ℝ) ≠ 1 by norm_num)]

/-- Entries of a sign vector in `{-1, 1}^S` are `1` or `-1`. -/
lemma sign_mem (S : Finset V) (e : S → ℝ)
    (he : e ∈ Fintype.piFinset (fun _ : S => ({-1, 1} : Finset ℝ))) (j : S) :
    e j = 1 ∨ e j = -1 := by
  have h := Fintype.mem_piFinset.1 he j
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  exact Or.comm.1 h

/-- A flip with sign different from `-1` is the identity. -/
lemma flipAt_of_ne (S : Finset V) (e : S → ℝ) (v : V) (h : signAt S e v ≠ -1) (x : X × X) :
    flipAt S e v x = x := by
  unfold flipAt; rw [if_neg h]; rfl

/-- A flip with sign `-1` swaps the pair. -/
lemma flipAt_of_eq (S : Finset V) (e : S → ℝ) (v : V) (h : signAt S e v = -1) (x : X × X) :
    flipAt S e v x = Prod.swap x := by
  unfold flipAt; rw [if_pos h]

/-- Signs at points of `S` are `1` or `-1` for sign vectors in `{-1, 1}^S`. -/
lemma signAt_pm (S : Finset V) (e : S → ℝ)
    (he : e ∈ Fintype.piFinset (fun _ : S => ({-1, 1} : Finset ℝ))) {j : V} (hj : j ∈ S) :
    signAt S e j = 1 ∨ signAt S e j = -1 := by
  unfold signAt; rw [dif_pos hj]; exact sign_mem S e he ⟨j, hj⟩

/-- The signed difference transforms by the sign of its column under a flip. -/
lemma Dz_flip (D : X → X → X → EuclideanSpace ℝ (Fin 3))
    (hDanti : ∀ a b b', D a b' b = -D a b b') (S1 S2 : Finset V) (hdisj : Disjoint S1 S2)
    (e : S2 → ℝ) (he : e ∈ Fintype.piFinset (fun _ : S2 => ({-1, 1} : Finset ℝ)))
    {i j : V} (hi : i ∈ S1) (hj : j ∈ S2) (z : V → X × X) :
    Dz D i j (flipConf S2 e z) = signAt S2 e j • Dz D i j z := by
  have hiS2 : i ∉ S2 := Finset.disjoint_left.1 hdisj hi
  have hsi : signAt S2 e i = 1 := by unfold signAt; rw [dif_neg hiS2]
  have hfi : flipConf S2 e z i = z i := by
    show flipAt S2 e i (z i) = z i
    exact flipAt_of_ne S2 e i (by rw [hsi]; norm_num) (z i)
  rcases signAt_pm S2 e he hj with h | h
  · have hfj : flipConf S2 e z j = z j := by
      show flipAt S2 e j (z j) = z j
      exact flipAt_of_ne S2 e j (by rw [h]; norm_num) (z j)
    unfold Dz; rw [hfi, hfj, h, one_smul]
  · have hfj : flipConf S2 e z j = ((z j).2, (z j).1) := by
      show flipAt S2 e j (z j) = _
      rw [flipAt_of_eq S2 e j h]; rfl
    unfold Dz
    rw [hfi, hfj, h]
    show D (z i).1 (z j).2 (z j).1 = (-1 : ℝ) • D (z i).1 (z j).1 (z j).2
    rw [hDanti, neg_one_smul]

/-- Norms of the signed differences are invariant under the sign flip. -/
lemma norm_Dz_flip (D : X → X → X → EuclideanSpace ℝ (Fin 3))
    (hDanti : ∀ a b b', D a b' b = -D a b b') (S1 S2 : Finset V) (hdisj : Disjoint S1 S2)
    (e : S2 → ℝ) (he : e ∈ Fintype.piFinset (fun _ : S2 => ({-1, 1} : Finset ℝ)))
    {i j : V} (hi : i ∈ S1) (hj : j ∈ S2) (z : V → X × X) :
    ‖Dz D i j (flipConf S2 e z)‖ = ‖Dz D i j z‖ := by
  rw [Dz_flip D hDanti S1 S2 hdisj e he hi hj z, norm_smul]
  rcases signAt_pm S2 e he hj with h | h <;> rw [h] <;> norm_num

/-- The good event is invariant under the sign flip. -/
lemma flip_mem_goodSet_iff (D : X → X → X → EuclideanSpace ℝ (Fin 3))
    (hDanti : ∀ a b b', D a b' b = -D a b b') (S1 S2 : Finset V) (hdisj : Disjoint S1 S2)
    (A : ℝ) (e : S2 → ℝ) (he : e ∈ Fintype.piFinset (fun _ : S2 => ({-1, 1} : Finset ℝ)))
    (z : V → X × X) :
    flipConf S2 e z ∈ goodSet D S1 S2 A ↔ z ∈ goodSet D S1 S2 A := by
  unfold goodSet
  simp only [Set.mem_setOf_eq]
  have h1 : ∀ i ∈ S1, ∑ j ∈ S2, ‖Dz D i j (flipConf S2 e z)‖ = ∑ j ∈ S2, ‖Dz D i j z‖ :=
    fun i hi => Finset.sum_congr rfl fun j hj => norm_Dz_flip D hDanti S1 S2 hdisj e he hi hj z
  have h2 : ∀ j ∈ S2, ∑ i ∈ S1, ‖Dz D i j (flipConf S2 e z)‖ = ∑ i ∈ S1, ‖Dz D i j z‖ :=
    fun j hj => Finset.sum_congr rfl fun i hi => norm_Dz_flip D hDanti S1 S2 hdisj e he hi hj z
  constructor
  · rintro ⟨a, b⟩
    exact ⟨fun i hi => by rw [← h1 i hi]; exact a i hi, fun j hj => by rw [← h2 j hj]; exact b j hj⟩
  · rintro ⟨a, b⟩
    exact ⟨fun i hi => by rw [h1 i hi]; exact a i hi, fun j hj => by rw [h2 j hj]; exact b j hj⟩

/-- The indicator of the good event is invariant under the sign flip. -/
lemma indicator_flip (D : X → X → X → EuclideanSpace ℝ (Fin 3))
    (hDanti : ∀ a b b', D a b' b = -D a b b') (S1 S2 : Finset V) (hdisj : Disjoint S1 S2)
    (A : ℝ) (e : S2 → ℝ) (he : e ∈ Fintype.piFinset (fun _ : S2 => ({-1, 1} : Finset ℝ)))
    (z : V → X × X) :
    (goodSet D S1 S2 A).indicator (fun _ => (1 : ℝ)) (flipConf S2 e z)
      = (goodSet D S1 S2 A).indicator (fun _ => (1 : ℝ)) z := by
  by_cases h : z ∈ goodSet D S1 S2 A
  · rw [Set.indicator_of_mem h,
      Set.indicator_of_mem ((flip_mem_goodSet_iff D hDanti S1 S2 hdisj A e he z).2 h)]
  · rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem (fun h'' => h ((flip_mem_goodSet_iff D hDanti S1 S2 hdisj A e he z).1 h''))]

/-- The integrand at a flipped configuration is the integrand with signed columns. -/
lemma expIntegrand_flip (D : X → X → X → EuclideanSpace ℝ (Fin 3))
    (hDanti : ∀ a b b', D a b' b = -D a b b') (S1 S2 : Finset V) (hdisj : Disjoint S1 S2)
    (A q : ℝ) (e : S2 → ℝ) (he : e ∈ Fintype.piFinset (fun _ : S2 => ({-1, 1} : Finset ℝ)))
    (z : V → X × X) :
    expIntegrand D S1 S2 A q (flipConf S2 e z)
      = Real.exp (q * (goodSet D S1 S2 A).indicator (fun _ => (1 : ℝ)) z
          * ∑ i ∈ S1, ‖∑ j ∈ S2, signAt S2 e j • Dz D i j z‖ ^ 2) := by
  have hsum : ∑ i ∈ S1, ‖∑ j ∈ S2, Dz D i j (flipConf S2 e z)‖ ^ 2
      = ∑ i ∈ S1, ‖∑ j ∈ S2, signAt S2 e j • Dz D i j z‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi => by
      congr 2
      exact Finset.sum_congr rfl fun j hj => Dz_flip D hDanti S1 S2 hdisj e he hi hj z
  unfold expIntegrand
  rw [indicator_flip D hDanti S1 S2 hdisj A e he z, hsum]

/-- The indicator of the good event takes values in `[0, 1]`. -/
lemma ind_bounds (D : X → X → X → EuclideanSpace ℝ (Fin 3)) (S1 S2 : Finset V) (A : ℝ)
    (z : V → X × X) :
    0 ≤ (goodSet D S1 S2 A).indicator (fun _ => (1 : ℝ)) z ∧
      (goodSet D S1 S2 A).indicator (fun _ => (1 : ℝ)) z ≤ 1 := by
  by_cases h : z ∈ goodSet D S1 S2 A
  · rw [Set.indicator_of_mem h]; norm_num
  · rw [Set.indicator_of_notMem h]; norm_num

/-- The integrand is bounded by an explicit constant. -/
lemma expIntegrand_le (D : X → X → X → EuclideanSpace ℝ (Fin 3)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a b b', ‖D a b b'‖ ≤ B) (S1 S2 : Finset V) (A q : ℝ) (hq0 : 0 ≤ q)
    (z : V → X × X) :
    expIntegrand D S1 S2 A q z ≤ Real.exp (q * ((S1.card : ℝ) * ((S2.card : ℝ) * B) ^ 2)) := by
  unfold expIntegrand
  apply Real.exp_le_exp.2
  have hT0 : 0 ≤ ∑ i ∈ S1, ‖∑ j ∈ S2, Dz D i j z‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hTb : ∑ i ∈ S1, ‖∑ j ∈ S2, Dz D i j z‖ ^ 2 ≤ (S1.card : ℝ) * ((S2.card : ℝ) * B) ^ 2 := by
    calc ∑ i ∈ S1, ‖∑ j ∈ S2, Dz D i j z‖ ^ 2 ≤ ∑ i ∈ S1, ((S2.card : ℝ) * B) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            have h1 : ‖∑ j ∈ S2, Dz D i j z‖ ≤ (S2.card : ℝ) * B := by
              calc ‖∑ j ∈ S2, Dz D i j z‖ ≤ ∑ j ∈ S2, ‖Dz D i j z‖ := norm_sum_le _ _
                _ ≤ ∑ j ∈ S2, B := Finset.sum_le_sum fun j _ => hB _ _ _
                _ = (S2.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
            exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (S1.card : ℝ) * ((S2.card : ℝ) * B) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hind := ind_bounds D S1 S2 A z
  calc q * (goodSet D S1 S2 A).indicator (fun _ => (1 : ℝ)) z
          * ∑ i ∈ S1, ‖∑ j ∈ S2, Dz D i j z‖ ^ 2
      = q * ((goodSet D S1 S2 A).indicator (fun _ => (1 : ℝ)) z
          * ∑ i ∈ S1, ‖∑ j ∈ S2, Dz D i j z‖ ^ 2) := by ring
    _ ≤ q * ∑ i ∈ S1, ‖∑ j ∈ S2, Dz D i j z‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hT0 hind.2) hq0
    _ ≤ q * ((S1.card : ℝ) * ((S2.card : ℝ) * B) ^ 2) := mul_le_mul_of_nonneg_left hTb hq0

/-- The integrand is measurable. -/
lemma measurable_expIntegrand (D : X → X → X → EuclideanSpace ℝ (Fin 3))
    (hDm : Measurable (fun a : X × X × X => D a.1 a.2.1 a.2.2)) (S1 S2 : Finset V) (A q : ℝ) :
    Measurable (expIntegrand D S1 S2 A q) := by
  unfold expIntegrand
  apply Real.continuous_exp.measurable.comp
  apply Measurable.mul
  · exact measurable_const.mul
      (measurable_const.indicator (measurableSet_goodSet D hDm S1 S2 A))
  · exact Finset.measurable_sum _ fun i _ =>
      ((Finset.measurable_sum _ fun j _ => measurable_Dz D hDm i j).norm).pow_const 2

/-- A measurable bounded function is integrable on a finite measure. -/
lemma integrable_bdd {μ : Measure (V → X × X)} [IsFiniteMeasure μ]
    {f : (V → X × X) → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ z, ‖f z‖ ≤ K) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable K (Filter.Eventually.of_forall hK)

/-- The norm of the integrand is bounded by an explicit constant. -/
lemma norm_expIntegrand_le (D : X → X → X → EuclideanSpace ℝ (Fin 3)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a b b', ‖D a b b'‖ ≤ B) (S1 S2 : Finset V) (A q : ℝ) (hq0 : 0 ≤ q)
    (z : V → X × X) :
    ‖expIntegrand D S1 S2 A q z‖ ≤ Real.exp (q * ((S1.card : ℝ) * ((S2.card : ℝ) * B) ^ 2)) := by
  unfold expIntegrand
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact expIntegrand_le D hB0 hB S1 S2 A q hq0 z

/-- Subtype double sums equal the corresponding `Finset` double sums. -/
lemma sum_coe_sum_eq (S1 S2 : Finset V) (f : V → V → ℝ) :
    ∑ i : S1, ∑ j : S2, f (i : V) (j : V) = ∑ i ∈ S1, ∑ j ∈ S2, f i j := by
  rw [← Finset.sum_coe_sort S1 (fun i => ∑ j ∈ S2, f i j)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort S2 (fun j => f (i : V) j)

/-- Sign averaging on the good event, via `sign_comparison` and Schur's test. -/
lemma sign_avg_le (D : X → X → X → EuclideanSpace ℝ (Fin 3)) (S1 S2 : Finset V)
    (hdisj : Disjoint S1 S2) {A : ℝ} (hA : 0 < A) {q : ℝ} (hq0 : 0 ≤ q)
    (hqA : q ≤ 1 / (4 * A ^ 2)) (z : V → X × X) (hz : z ∈ goodSet D S1 S2 A) :
    (1 / 2 ^ Fintype.card S2) * ∑ e ∈ Fintype.piFinset (fun _ : S2 => ({-1, 1} : Finset ℝ)),
        Real.exp (q * ∑ i ∈ S1, ‖∑ j ∈ S2, signAt S2 e j • Dz D i j z‖ ^ 2)
      ≤ Real.exp (2 * q * ∑ i ∈ S1, ∑ j ∈ S2, ‖Dz D i j z‖ ^ 2) := by
  obtain ⟨hrow, hcol⟩ := hz
  let M : Matrix (↥S1 × Fin 3) ↥S2 ℝ := fun p j => Dz D (p.1 : V) (j : V) z p.2
  have hkey : ∀ y : S2 → ℝ, ∑ p, (∑ j, M p j * y j) ^ 2
      = ∑ i : S1, ‖∑ j : S2, y j • Dz D (i : V) (j : V) z‖ ^ 2 := by
    intro y
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [M, mul_comm]
  have hM : ∀ y : S2 → ℝ, ∑ p, (∑ j, M p j * y j) ^ 2 ≤ A ^ 2 * ∑ j, y j ^ 2 := by
    intro y
    rw [hkey y]
    let N : Matrix S1 S2 ℝ := fun i j => ‖Dz D (i : V) (j : V) z‖
    have hrowN : ∀ i, ∑ j, |N i j| ≤ A := fun i => by
      simp only [N, abs_norm]
      exact (le_of_eq (Finset.sum_coe_sort S2 (fun j => ‖Dz D (i : V) j z‖))).trans (hrow i i.2)
    have hcolN : ∀ j, ∑ i, |N i j| ≤ A := fun j => by
      simp only [N, abs_norm]
      exact (le_of_eq (Finset.sum_coe_sort S1 (fun i => ‖Dz D i (j : V) z‖))).trans (hcol j j.2)
    have hsch := schur_test N hrowN hcolN hA.le (fun j => |y j|)
    calc ∑ i : S1, ‖∑ j : S2, y j • Dz D (i : V) (j : V) z‖ ^ 2
        ≤ ∑ i : S1, (∑ j : S2, N i j * |y j|) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
          rw [norm_smul, Real.norm_eq_abs]
          simp only [N, mul_comm]
      _ ≤ A ^ 2 * ∑ j : S2, |y j| ^ 2 := hsch
      _ = A ^ 2 * ∑ j : S2, y j ^ 2 := by simp only [sq_abs]
  have hS := sign_comparison M hA hM hq0 hqA
  have hR : ∑ p, ∑ j, (M p j) ^ 2 = ∑ i : S1, ∑ j : S2, ‖Dz D (i : V) (j : V) z‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.real_norm_sq_eq]
  have hL : ∀ e ∈ Fintype.piFinset (fun _ : S2 => ({-1, 1} : Finset ℝ)),
      ∑ i ∈ S1, ‖∑ j ∈ S2, signAt S2 e j • Dz D i j z‖ ^ 2 = ∑ p, (∑ j, M p j * e j) ^ 2 := by
    intro e _
    rw [hkey e, ← Finset.sum_coe_sort S1 (fun i => ‖∑ j ∈ S2, signAt S2 e j • Dz D i j z‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    congr 2
    rw [← Finset.sum_coe_sort S2 (fun j => signAt S2 e j • Dz D (i : V) j z)]
    exact Finset.sum_congr rfl fun j _ => by simp only [signAt_coe]
  have hsub : ∑ i : S1, ∑ j : S2, ‖Dz D (i : V) (j : V) z‖ ^ 2
      = ∑ i ∈ S1, ∑ j ∈ S2, ‖Dz D i j z‖ ^ 2 :=
    sum_coe_sum_eq S1 S2 (fun i j => ‖Dz D i j z‖ ^ 2)
  calc (1 / 2 ^ Fintype.card S2) * ∑ e ∈ Fintype.piFinset (fun _ : S2 => ({-1, 1} : Finset ℝ)),
        Real.exp (q * ∑ i ∈ S1, ‖∑ j ∈ S2, signAt S2 e j • Dz D i j z‖ ^ 2)
      = (1 / 2 ^ Fintype.card S2) * ∑ e ∈ Fintype.piFinset (fun _ : S2 => ({-1, 1} : Finset ℝ)),
          Real.exp (q * ∑ p, (∑ j, M p j * e j) ^ 2) :=
        congrArg _ (Finset.sum_congr rfl fun e he => by rw [hL e he])
    _ ≤ Real.exp (2 * q * ∑ p, ∑ j, (M p j) ^ 2) := hS
    _ = Real.exp (2 * q * ∑ i : S1, ∑ j : S2, ‖Dz D (i : V) (j : V) z‖ ^ 2) := by rw [hR]
    _ = Real.exp (2 * q * ∑ i ∈ S1, ∑ j ∈ S2, ‖Dz D i j z‖ ^ 2) := by rw [hsub]

/-- Pointwise bound: the sign average of the integrand is at most `Z(1)` of the weights
`1_G ‖D_ij‖²`. -/
lemma pointwise_le (D : X → X → X → EuclideanSpace ℝ (Fin 3))
    (hDanti : ∀ a b b', D a b' b = -D a b b') {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a b b', ‖D a b b'‖ ≤ B) (S1 S2 : Finset V) (hdisj : Disjoint S1 S2)
    {A : ℝ} (hA : 0 < A) (hBA : B * A ≤ 1 / 2) {q : ℝ} (hq0 : 0 ≤ q) (hq4 : q ≤ 1 / 4)
    (hqA : q ≤ 1 / (4 * A ^ 2)) (z : V → X × X) :
    (1 / 2 ^ Fintype.card S2) * ∑ e ∈ Fintype.piFinset (fun _ : S2 => ({-1, 1} : Finset ℝ)),
        expIntegrand D S1 S2 A q (flipConf S2 e z)
      ≤ Zfun (fun (i : S1) (j : S2) =>
          (goodSet D S1 S2 A).indicator (fun _ => (1 : ℝ)) z * ‖Dz D (i : V) (j : V) z‖ ^ 2) 1 := by
  rw [Finset.sum_congr rfl (fun e he => expIntegrand_flip D hDanti S1 S2 hdisj A q e he z)]
  by_cases hz : z ∈ goodSet D S1 S2 A
  · have hind : (goodSet D S1 S2 A).indicator (fun _ => (1 : ℝ)) z = 1 :=
      Set.indicator_of_mem hz _
    obtain ⟨hrow, hcol⟩ := hz
    simp only [hind, one_mul, mul_one]
    have hS0 : 0 ≤ ∑ i ∈ S1, ∑ j ∈ S2, ‖Dz D i j z‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hsign := sign_avg_le D S1 S2 hdisj hA hq0 hqA z ⟨hrow, hcol⟩
    have hsub : ∑ i : S1, ∑ j : S2, ‖Dz D (i : V) (j : V) z‖ ^ 2
        = ∑ i ∈ S1, ∑ j ∈ S2, ‖Dz D i j z‖ ^ 2 :=
      sum_coe_sum_eq S1 S2 (fun i j => ‖Dz D i j z‖ ^ 2)
    have hexp : Real.exp (2 * q * ∑ i ∈ S1, ∑ j ∈ S2, ‖Dz D i j z‖ ^ 2)
        ≤ Real.exp ((1 / 2) * ∑ i : S1, ∑ j : S2, ‖Dz D (i : V) (j : V) z‖ ^ 2) := by
      apply Real.exp_le_exp.2
      rw [hsub]
      exact mul_le_mul_of_nonneg_right (by linarith) hS0
    have hZ : Real.exp ((1 / 2) * ∑ i : S1, ∑ j : S2, ‖Dz D (i : V) (j : V) z‖ ^ 2)
        ≤ Zfun (fun (i : S1) (j : S2) => ‖Dz D (i : V) (j : V) z‖ ^ 2) 1 := by
      refine exp_le_Zfun_one (fun i j => sq_nonneg _) (J := 1 / 2) le_rfl ?_ ?_
      · intro i
        have hrowi : ∑ j : S2, ‖Dz D (i : V) (j : V) z‖ ^ 2 ≤ B * A := by
          calc ∑ j : S2, ‖Dz D (i : V) (j : V) z‖ ^ 2
              ≤ ∑ j : S2, B * ‖Dz D (i : V) (j : V) z‖ :=
                Finset.sum_le_sum fun j _ => by
                  rw [sq]; exact mul_le_mul_of_nonneg_right (hB _ _ _) (norm_nonneg _)
            _ = B * ∑ j ∈ S2, ‖Dz D (i : V) j z‖ := by
                rw [← Finset.mul_sum]
                exact congrArg (B * ·) (Finset.sum_coe_sort S2 (fun j => ‖Dz D (i : V) j z‖))
            _ ≤ B * A := mul_le_mul_of_nonneg_left (hrow i i.2) hB0
        exact hrowi.trans hBA
      · intro j
        have hcolj : ∑ i : S1, ‖Dz D (i : V) (j : V) z‖ ^ 2 ≤ B * A := by
          calc ∑ i : S1, ‖Dz D (i : V) (j : V) z‖ ^ 2
              ≤ ∑ i : S1, B * ‖Dz D (i : V) (j : V) z‖ :=
                Finset.sum_le_sum fun i _ => by
                  rw [sq]; exact mul_le_mul_of_nonneg_right (hB _ _ _) (norm_nonneg _)
            _ = B * ∑ i ∈ S1, ‖Dz D i (j : V) z‖ := by
                rw [← Finset.mul_sum]
                exact congrArg (B * ·) (Finset.sum_coe_sort S1 (fun i => ‖Dz D i (j : V) z‖))
            _ ≤ B * A := mul_le_mul_of_nonneg_left (hcol j j.2) hB0
        exact hcolj.trans hBA
    exact hsign.trans (hexp.trans hZ)
  · have hind : (goodSet D S1 S2 A).indicator (fun _ => (1 : ℝ)) z = 0 :=
      Set.indicator_of_notMem hz _
    have hone : (1 / 2 ^ Fintype.card S2 : ℝ) * ∑ e ∈ Fintype.piFinset (fun _ : S2 => ({-1, 1} : Finset ℝ)),
        Real.exp (q * (goodSet D S1 S2 A).indicator (fun _ => (1 : ℝ)) z
          * ∑ i ∈ S1, ‖∑ j ∈ S2, signAt S2 e j • Dz D i j z‖ ^ 2) = 1 := by
      simp only [hind, mul_zero, zero_mul, Real.exp_zero, Finset.sum_const, nsmul_eq_mul,
        card_signs]
      have h2 : (2 : ℝ) ^ Fintype.card S2 ≠ 0 := pow_ne_zero _ (by norm_num)
      push_cast
      field_simp
    rw [hone]
    exact one_le_Zfun (by norm_num) fun i j => by simp [hind]

/-- The mark weight `‖D(a.1, b.1, b.2)‖²` used in the matching bound. -/
noncomputable def Wm (D : X → X → X → EuclideanSpace ℝ (Fin 3)) (a b : X × X) : ℝ :=
  ‖D a.1 b.1 b.2‖ ^ 2

/-- Exponential moment bound for the centred force: with the sign-flip symmetry on the good
event, Schur's test, the sign comparison and the matching partition function bound. -/
theorem exp_moment_bound (ρ : Measure X) [IsProbabilityMeasure ρ] (S1 S2 : Finset V)
    (hdisj : Disjoint S1 S2) (D : X → X → X → EuclideanSpace ℝ (Fin 3))
    (hDm : Measurable (fun a : X × X × X => D a.1 a.2.1 a.2.2))
    (hDanti : ∀ a b b', D a b' b = -D a b b') {B A : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a b b', ‖D a b b'‖ ≤ B) (hA : 0 < A) (hBA : B * A ≤ 1 / 2)
    {q : ℝ} (hq0 : 0 ≤ q) (hq4 : q ≤ 1 / 4) (hqA : q ≤ 1 / (4 * A ^ 2)) :
    ∫ z, Real.exp (q * (goodSet D S1 S2 A).indicator (fun _ => (1 : ℝ)) z
          * ∑ i ∈ S1, ‖∑ j ∈ S2, Dz D i j z‖ ^ 2) ∂(Measure.pi fun _ : V => ρ.prod ρ)
      ≤ Real.exp (∑ i ∈ S1, ∑ j ∈ S2,
          ∫ z, ‖Dz D i j z‖ ^ 2 ∂(Measure.pi fun _ : V => ρ.prod ρ)) := by
  obtain ⟨x0⟩ := nonempty_of_isProbabilityMeasure ρ
  show ∫ z, expIntegrand D S1 S2 A q z ∂(Measure.pi fun _ : V => ρ.prod ρ) ≤ _
  have hint : ∀ e : S2 → ℝ, Integrable (fun z => expIntegrand D S1 S2 A q (flipConf S2 e z))
      (Measure.pi fun _ : V => ρ.prod ρ) := fun e =>
    integrable_bdd ((measurable_expIntegrand D hDm S1 S2 A q).comp (measurable_flipConf S2 e))
      (fun z => norm_expIntegrand_le D hB0 hB S1 S2 A q hq0 (flipConf S2 e z))
  have hsplit : ∫ z, expIntegrand D S1 S2 A q z ∂(Measure.pi fun _ : V => ρ.prod ρ)
      = ∫ z, (1 / 2 ^ Fintype.card S2 : ℝ) * ∑ e ∈ Fintype.piFinset (fun _ : S2 => ({-1, 1} : Finset ℝ)),
          expIntegrand D S1 S2 A q (flipConf S2 e z) ∂(Measure.pi fun _ : V => ρ.prod ρ) := by
    rw [integral_const_mul, integral_finsetSum _ (fun e _ => hint e)]
    rw [Finset.sum_congr rfl (fun e _ => integral_flip ρ S2 e (expIntegrand D S1 S2 A q))]
    rw [Finset.sum_const, nsmul_eq_mul, card_signs]
    push_cast
    field_simp
  have hd : Measurable (fun z : (X × X) × (X × X) => D z.1.1 z.2.1 z.2.2) :=
    hDm.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))
  have hWm : Measurable (fun z : (X × X) × (X × X) => Wm D z.1 z.2) := hd.norm.pow_const 2
  have hW0 : ∀ a b : X × X, 0 ≤ Wm D a b := fun a b => sq_nonneg _
  have hWC : ∀ a b : X × X, Wm D a b ≤ B ^ 2 := fun a b =>
    pow_le_pow_left₀ (norm_nonneg _) (hB _ _ _) 2
  have hpq : ∀ (i : S1) (j : S2), (i : V) ≠ (j : V) := fun i j h =>
    Finset.disjoint_left.1 hdisj i.2 (by rw [h]; exact j.2)
  have hle : ∫ z, (1 / 2 ^ Fintype.card S2 : ℝ) * ∑ e ∈ Fintype.piFinset (fun _ : S2 => ({-1, 1} : Finset ℝ)),
        expIntegrand D S1 S2 A q (flipConf S2 e z) ∂(Measure.pi fun _ : V => ρ.prod ρ)
      ≤ ∫ z, Zfun (fun (i : S1) (j : S2) => Wm D (z (i : V)) (z (j : V))) 1
          ∂(Measure.pi fun _ : V => ρ.prod ρ) := by
    refine integral_mono ?_ ?_ (fun z => ?_)
    · exact (integrable_finsetSum _ (fun e _ => hint e)).const_mul _
    · exact integrable_Zfun_mark (fun _ : V => ρ.prod ρ) (Wm D) hWm hW0 hWC
    · exact (pointwise_le D hDanti hB0 hB S1 S2 hdisj hA hBA hq0 hq4 hqA z).trans
        (Zfun_one_mono (fun i j => mul_nonneg (ind_bounds D S1 S2 A z).1 (sq_nonneg _))
          (fun i j => mul_le_of_le_one_left (sq_nonneg _) (ind_bounds D S1 S2 A z).2))
  have h2b := integral_Zfun_le_exp (fun _ : V => ρ.prod ρ) (x0, x0) (Wm D) hWm
    (p := (Subtype.val : S1 → V)) (q := (Subtype.val : S2 → V))
    Subtype.val_injective Subtype.val_injective hpq hW0 hWC
  calc ∫ z, expIntegrand D S1 S2 A q z ∂(Measure.pi fun _ : V => ρ.prod ρ)
      = ∫ z, (1 / 2 ^ Fintype.card S2 : ℝ) * ∑ e ∈ Fintype.piFinset (fun _ : S2 => ({-1, 1} : Finset ℝ)),
          expIntegrand D S1 S2 A q (flipConf S2 e z) ∂(Measure.pi fun _ : V => ρ.prod ρ) := hsplit
    _ ≤ ∫ z, Zfun (fun (i : S1) (j : S2) => Wm D (z (i : V)) (z (j : V))) 1
          ∂(Measure.pi fun _ : V => ρ.prod ρ) := hle
    _ ≤ Real.exp (∑ i : S1, ∑ j : S2,
          ∫ z, Wm D (z (i : V)) (z (j : V)) ∂(Measure.pi fun _ : V => ρ.prod ρ)) := h2b
    _ = Real.exp (∑ i ∈ S1, ∑ j ∈ S2,
          ∫ z, ‖Dz D i j z‖ ^ 2 ∂(Measure.pi fun _ : V => ρ.prod ρ)) :=
        congrArg Real.exp (sum_coe_sum_eq S1 S2
          (fun i j => ∫ z, ‖Dz D i j z‖ ^ 2 ∂(Measure.pi fun _ : V => ρ.prod ρ)))

end VPFPChaos
