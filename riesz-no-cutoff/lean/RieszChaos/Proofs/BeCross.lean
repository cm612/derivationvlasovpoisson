module

public import RieszChaos.Proofs.BeMomentsPair

/-!
# Cross-term bound for a centred kernel summed over the other particles

For fixed distinct `i`, `k`, a weight `a ≥ 0` of `(z_i, z_k)` and a kernel `g` centred in its
second variable with `|g| ≤ C`:
`E[a(z_i,z_k) |∑_{j ∉ {i,k}} g(z_i,z_j)|] ≤ C √N ∫∫ a` (`be_cross_bound`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X]

/-- A nonnegative integrable function times two bounded factors is integrable. -/
theorem be_integrable_mul3 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {A h1 h2 : Ω → ℝ}
    (hA : Integrable A ν) (hA0 : ∀ ω, 0 ≤ A ω) (hAm : Measurable A)
    (hh1 : Measurable h1) (hh2 : Measurable h2) {D : ℝ} (h1b : ∀ ω, |h1 ω| ≤ D)
    (h2b : ∀ ω, |h2 ω| ≤ D) :
    Integrable (fun ω => A ω * h1 ω * h2 ω) ν := by
  refine Integrable.mono' ((hA.const_mul (D * D))) ((hAm.mul hh1).mul hh2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have hD : 0 ≤ D := le_trans (abs_nonneg _) (h1b ω)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hA0 ω)]
  have e1 := h1b ω
  have e2 := h2b ω
  have : |h1 ω| * |h2 ω| ≤ D * D := mul_le_mul e1 e2 (abs_nonneg _) hD
  nlinarith [hA0 ω, abs_nonneg (h1 ω), abs_nonneg (h2 ω)]

/-- AM-GM step: `u |G| ≤ (λ u + u G²/λ)/2` for `u ≥ 0`, `λ > 0`. -/
theorem be_amgm_step {u G l : ℝ} (hu : 0 ≤ u) (hl : 0 < l) :
    u * |G| ≤ (l * u + u * G ^ 2 / l) / 2 := by
  have h1 : 0 ≤ u * (l ^ 2 + G ^ 2 - 2 * l * |G|) / (2 * l) := by
    apply div_nonneg
    · apply mul_nonneg hu
      nlinarith [sq_abs G, sq_nonneg (l - |G|)]
    · positivity
  have h2 : (l * u + u * G ^ 2 / l) / 2 - u * |G| = u * (l ^ 2 + G ^ 2 - 2 * l * |G|) / (2 * l) := by
    field_simp
  linarith

/-- **Cross term (d).** For distinct `i ≠ k`, a nonnegative weight `a` of `(z_i, z_k)` and a
kernel `g` centred in its second variable with `|g| ≤ C`:
`E[a(z_i,z_k) |∑_{j ∉ {i,k}} g(z_i,z_j)|] ≤ C √N ∫∫ a`. -/
theorem be_cross_bound {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ} {i k : Fin N}
    (hik : i ≠ k)
    {g : X → X → ℝ} {C : ℝ} (hg : Measurable (fun p : X × X => g p.1 p.2))
    (hgb : ∀ x y, |g x y| ≤ C) (hgc : ∀ x, ∫ y, g x y ∂μ = 0)
    {a : X → X → ℝ} (ha0 : ∀ x y, 0 ≤ a x y) (ha : Measurable (fun p : X × X => a p.1 p.2))
    (haI : Integrable (fun p : X × X => a p.1 p.2) (μ.prod μ)) :
    ∫ ω, a (ω i) (ω k) * |∑ j : Fin N, if j ≠ i ∧ j ≠ k then g (ω i) (ω j) else 0|
      ∂(Measure.pi fun _ : Fin N => μ)
      ≤ C * Real.sqrt N * ∫ x, ∫ y, a x y ∂μ ∂μ := by
  have hI : ∫ x, ∫ y, a x y ∂μ ∂μ = ∫ q, a q.1 q.2 ∂(μ.prod μ) :=
    (integral_prod (fun q : X × X => a q.1 q.2) haI).symm
  rw [hI]
  haveI : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hgb (Classical.arbitrary X) (Classical.arbitrary X))
  rcases hC0.eq_or_lt with hC00 | hCpos
  · have hz : ∀ x y, g x y = 0 := fun x y => abs_nonpos_iff.mp (hC00 ▸ hgb x y)
    simp [hz, ← hC00]
  set I : ℝ := ∫ q, a q.1 q.2 ∂(μ.prod μ) with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun q => ha0 q.1 q.2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast i.pos
  set A : (Fin N → X) → ℝ := fun ω => a (ω i) (ω k) with hAdef
  have hAm : Measurable A := by
    have hpair : Measurable (fun ω : Fin N → X => (ω i, ω k)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply k)
    have := ha.comp hpair
    exact this
  have hA0 : ∀ ω, 0 ≤ A ω := fun ω => ha0 _ _
  have hAI : Integrable A (Measure.pi fun _ : Fin N => μ) := be_integrable_pair hik ha haI
  have hAint : ∫ ω, A ω ∂(Measure.pi fun _ : Fin N => μ) = I :=
    be_integral_pair hik ha
  have hgij : ∀ j : Fin N, Measurable (fun ω : Fin N → X => g (ω i) (ω j)) := fun j => by
    have hpair : Measurable (fun ω : Fin N → X => (ω i, ω j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have := hg.comp hpair
    exact this
  set J : Finset (Fin N) := Finset.univ.filter (fun j => j ≠ i ∧ j ≠ k) with hJ
  have hsumJ : ∀ ω : Fin N → X, (∑ j : Fin N, if j ≠ i ∧ j ≠ k then g (ω i) (ω j) else 0)
      = ∑ j ∈ J, g (ω i) (ω j) := fun ω => (Finset.sum_filter _ _).symm
  simp_rw [hsumJ]
  set K : (Fin N → X) → ℝ := fun ω => ∑ j ∈ J, g (ω i) (ω j) with hK
  have hKm : Measurable K := Finset.measurable_sum _ fun j _ => hgij j
  set l : ℝ := C * Real.sqrt N with hl
  have hlpos : 0 < l := mul_pos hCpos (Real.sqrt_pos.mpr hNpos)
  have hll : l ^ 2 = C ^ 2 * N := by rw [hl, mul_pow, Real.sq_sqrt hNpos.le]
  -- expansion of A K²
  have hKsq : ∀ ω, A ω * K ω ^ 2 = ∑ j ∈ J, ∑ m ∈ J, A ω * g (ω i) (ω j) * g (ω i) (ω m) := by
    intro ω
    simp only [hK]
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hterm_int : ∀ j m : Fin N, Integrable (fun ω => A ω * g (ω i) (ω j) * g (ω i) (ω m))
      (Measure.pi fun _ : Fin N => μ) := fun j m =>
    be_integrable_mul3 hAI hA0 hAm (hgij j) (hgij m) (fun ω => hgb _ _) (fun ω => hgb _ _)
  -- off-diagonal terms vanish: integrate out the coordinate `j`
  have hoff : ∀ j ∈ J, ∀ m ∈ J, j ≠ m →
      ∫ ω, A ω * g (ω i) (ω j) * g (ω i) (ω m) ∂(Measure.pi fun _ : Fin N => μ) = 0 := by
    intro j hj m hm hjm
    have hjJ := (Finset.mem_filter.mp hj).2
    have hmJ := (Finset.mem_filter.mp hm).2
    have hij : i ≠ j := fun h => hjJ.1 h.symm
    have hkj : k ≠ j := fun h => hjJ.2 h.symm
    have hmj : m ≠ j := fun h => hjm h.symm
    have hiyz : ∀ (ω : Fin N → X) (x : X), Function.update ω j x i = ω i :=
      fun ω x => Function.update_of_ne hij x ω
    have hkyz : ∀ (ω : Fin N → X) (x : X), Function.update ω j x k = ω k :=
      fun ω x => Function.update_of_ne hkj x ω
    have hmyz : ∀ (ω : Fin N → X) (x : X), Function.update ω j x m = ω m :=
      fun ω x => Function.update_of_ne hmj x ω
    have key := be_integral_zero_of_update (μ := μ) j
      (A := fun ω => A ω * g (ω i) (ω m)) (B := fun ω => g (ω i) (ω j))
      (hAm.mul (hgij m)) (hgij j)
      (by
        intro ω x
        simp only [hAdef, hiyz, hkyz, hmyz])
      (by
        intro ω
        simp only [Function.update_of_ne hij, Function.update_self]
        exact hgc _)
      (be_integrable_mul3 hAI hA0 hAm (hgij m) (hgij j) (fun ω => hgb _ _) (fun ω => hgb _ _))
    have hfun : (fun ω => A ω * g (ω i) (ω j) * g (ω i) (ω m))
        = fun ω => (A ω * g (ω i) (ω m)) * g (ω i) (ω j) := funext fun ω => by ring
    rw [hfun]
    exact key
  -- diagonal terms
  have hdiag : ∀ j ∈ J, ∫ ω, A ω * g (ω i) (ω j) * g (ω i) (ω j)
      ∂(Measure.pi fun _ : Fin N => μ) ≤ C ^ 2 * I := by
    intro j _
    have hpt : ∀ ω, A ω * g (ω i) (ω j) * g (ω i) (ω j) ≤ C ^ 2 * A ω := by
      intro ω
      have h1 := hgb (ω i) (ω j)
      have h2 : g (ω i) (ω j) * g (ω i) (ω j) ≤ C ^ 2 := by
        nlinarith [abs_mul_abs_self (g (ω i) (ω j)), abs_nonneg (g (ω i) (ω j))]
      have := hA0 ω
      nlinarith
    calc ∫ ω, A ω * g (ω i) (ω j) * g (ω i) (ω j) ∂(Measure.pi fun _ : Fin N => μ)
        ≤ ∫ ω, C ^ 2 * A ω ∂(Measure.pi fun _ : Fin N => μ) :=
          integral_mono (hterm_int j j) (hAI.const_mul _) hpt
      _ = C ^ 2 * I := by rw [integral_const_mul, hAint]
  -- the second moment of the weighted sum
  have hsecond : ∫ ω, A ω * K ω ^ 2 ∂(Measure.pi fun _ : Fin N => μ) ≤ (N : ℝ) * (C ^ 2 * I) := by
    simp_rw [hKsq]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun m _ => hterm_int j m))]
    calc ∑ j ∈ J, ∫ ω, ∑ m ∈ J, A ω * g (ω i) (ω j) * g (ω i) (ω m)
          ∂(Measure.pi fun _ : Fin N => μ)
        = ∑ j ∈ J, ∫ ω, A ω * g (ω i) (ω j) * g (ω i) (ω j) ∂(Measure.pi fun _ : Fin N => μ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [integral_finsetSum _ (fun m _ => hterm_int j m)]
          refine Finset.sum_eq_single j (fun m hm hne => hoff j hj m hm (Ne.symm hne)) ?_
          intro h; exact absurd hj h
      _ ≤ ∑ _j ∈ J, C ^ 2 * I := Finset.sum_le_sum fun j hj => hdiag j hj
      _ = (J.card : ℝ) * (C ^ 2 * I) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (C ^ 2 * I) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  -- pointwise AM-GM and integration
  have hSint : Integrable (fun ω => A ω * K ω ^ 2) (Measure.pi fun _ : Fin N => μ) := by
    simp_rw [hKsq]
    exact integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun m _ => hterm_int j m))
  have hleft : Integrable (fun ω => (l * A ω + A ω * K ω ^ 2 / l) / 2)
      (Measure.pi fun _ : Fin N => μ) :=
    (((hAI.const_mul l).add (hSint.div_const l))).div_const 2
  have hAK : Integrable (fun ω => A ω * |K ω|) (Measure.pi fun _ : Fin N => μ) :=
    hleft.mono' ((hAm.mul (continuous_abs.measurable.comp hKm)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hA0 ω) (abs_nonneg _))]
        exact be_amgm_step (hA0 ω) hlpos)
  have hstep := integral_mono hAK hleft (fun ω => be_amgm_step (hA0 ω) hlpos)
  rw [integral_div, integral_add (hAI.const_mul l) (hSint.div_const l), integral_const_mul,
    integral_div, hAint] at hstep
  have hS : (∫ ω, A ω * K ω ^ 2 ∂(Measure.pi fun _ : Fin N => μ)) / l ≤ l * I := by
    rw [div_le_iff₀ hlpos]
    have : (N : ℝ) * (C ^ 2 * I) = l * (l * I) := by
      rw [show l * (l * I) = l ^ 2 * I by ring, hll]; ring
    linarith
  have hfinal : ∫ ω, A ω * |K ω| ∂(Measure.pi fun _ : Fin N => μ) ≤ l * I := by
    linarith
  simpa [hK, hl] using hfinal

end RieszChaos.Proofs
