module

public import RieszChaos.Proofs.BeStaticBounds
public import RieszChaos.Proofs.BeStaticTriple

/-!
# Component bound for the short-range triple sum `Tc` (FILE 3)

Splits `⟪g(a,b), Ls(a,c)⟫` into its three coordinates and applies the scalar cancellation bound
`bs_comp_triple_L1` to each, giving `E|Tc| ≤ 3 N² Cg √N · 2 A δ`.
-/

@[expose] public section

open MeasureTheory Finset

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {δ : ℝ}

/-- Splitting the distinct triple sum of an inner product into three coordinate sums. -/
theorem bs_triple_inner_split {N : ℕ} (G L : Fin N → Fin N → Fin N → EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then inner ℝ (G i j k) (L i j k) else 0)
      = ∑ c : Fin 3, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          if i ≠ j ∧ i ≠ k ∧ j ≠ k then G i j k c * L i j k c else 0 := by
  have h1 : ∀ i j k : Fin N, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then inner ℝ (G i j k) (L i j k) else 0)
      = ∑ c : Fin 3, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then G i j k c * L i j k c else 0) := by
    intro i j k
    split_ifs
    · exact bs_inner_eq_sum _ _
    · simp
  simp_rw [h1]
  calc (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ c : Fin 3,
        (if i ≠ j ∧ i ≠ k ∧ j ≠ k then G i j k c * L i j k c else 0))
      = ∑ i : Fin N, ∑ j : Fin N, ∑ c : Fin 3, ∑ k : Fin N,
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then G i j k c * L i j k c else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i : Fin N, ∑ c : Fin 3, ∑ j : Fin N, ∑ k : Fin N,
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then G i j k c * L i j k c else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ c : Fin 3, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then G i j k c * L i j k c else 0) := Finset.sum_comm


theorem bs_coord_meas (c : Fin 3) : Measurable (fun v : EuclideanSpace ℝ (Fin 3) => v c) :=
  (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.measurable

theorem bs_g_coord_cent (S : BsData μ δ) (c : Fin 3) (x : X) : ∫ y, S.g x y c ∂μ = 0 := by
  have h := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (bs_g_row_int S x)
  rw [S.hg_cent x] at h
  simpa using h

theorem bs_Lc_pair_int (S : BsData μ δ) (c : Fin 3) :
    Integrable (fun p : X × X => bsLs S p.1 p.2 c) (μ.prod μ) :=
  Integrable.mono' (bsLs_prod_int S) ((bs_coord_meas c).comp (bsLs_meas_pair S)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by
      have h := PiLp.norm_apply_le (bsLs S p.1 p.2) c
      rw [Real.norm_eq_abs] at h
      rw [Real.norm_eq_abs]
      exact h)

theorem bs_comp_triple_int (S : BsData μ δ) (c : Fin 3) :
    Integrable (fun q : X × (X × X) => S.g q.1 q.2.1 c * bsLs S q.1 q.2.2 c) (μ.prod (μ.prod μ)) := by
  have hLc : Measurable (fun p : X × X => bsLs S p.1 p.2 c) :=
    (bs_coord_meas c).comp (bsLs_meas_pair S)
  have hpair : Integrable (fun p : X × X => S.Cg * |bsLs S p.1 p.2 c|) (μ.prod μ) :=
    (bs_Lc_pair_int S c).abs.const_mul S.Cg
  have hmeasG : Measurable (fun q : X × (X × X) => S.g q.1 q.2.1 c * bsLs S q.1 q.2.2 c) :=
    ((bs_coord_meas c).comp (S.hmeas_g.comp (measurable_fst.prodMk measurable_snd.fst))).mul
      ((bs_coord_meas c).comp ((bsLs_meas_pair S).comp (measurable_fst.prodMk measurable_snd.snd)))
  refine Integrable.mono' (bs_integrable_triple_of_pair (G := fun x z => S.Cg * |bsLs S x z c|)
    ((continuous_abs.measurable.comp hLc).const_mul S.Cg) hpair) hmeasG.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => ?_)
  show ‖S.g q.1 q.2.1 c * bsLs S q.1 q.2.2 c‖ ≤ S.Cg * |bsLs S q.1 q.2.2 c|
  have h1 : ‖S.g q.1 q.2.1 c‖ ≤ S.Cg := (PiLp.norm_apply_le (S.g q.1 q.2.1) c).trans (S.hgB _ _)
  rw [norm_mul, Real.norm_eq_abs (bsLs S q.1 q.2.2 c)]
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)


/-- Short-range triple sum of `⟪g, Ls⟫` at `ω`. -/
noncomputable def bsTcF (S : BsData μ δ) (N : ℕ) (ω : Fin N → X) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
    if i ≠ j ∧ i ≠ k ∧ j ≠ k then inner ℝ (S.g (ω i) (ω j)) (bsLs S (ω i) (ω k)) else 0

/-- Coordinate `c` of the short-range triple sum at `ω`. -/
noncomputable def bsTcC (S : BsData μ δ) (N : ℕ) (c : Fin 3) (ω : Fin N → X) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
    if i ≠ j ∧ i ≠ k ∧ j ≠ k then S.g (ω i) (ω j) c * bsLs S (ω i) (ω k) c else 0

theorem bs_Tc_split (S : BsData μ δ) (N : ℕ) (ω : Fin N → X) :
    bsTcF S N ω = ∑ c : Fin 3, bsTcC S N c ω :=
  bs_triple_inner_split (fun i j k => S.g (ω i) (ω j)) (fun i j k => bsLs S (ω i) (ω k))

theorem bs_Tc_hG (S : BsData μ δ) (c : Fin 3) :
    Measurable (fun q : X × (X × X) => S.g q.1 q.2.1 c * bsLs S q.1 q.2.2 c) :=
  ((bs_coord_meas c).comp (S.hmeas_g.comp (measurable_fst.prodMk measurable_snd.fst))).mul
    ((bs_coord_meas c).comp ((bsLs_meas_pair S).comp (measurable_fst.prodMk measurable_snd.snd)))

theorem bs_Tc_int (S : BsData μ δ) (N : ℕ) (c : Fin 3) :
    Integrable (bsTcC S N c) (Measure.pi fun _ : Fin N => μ) := by
  unfold bsTcC
  exact bs_integrable_triple_sum (μ := μ) (N := N)
    (G := fun q : X × (X × X) => S.g q.1 q.2.1 c * bsLs S q.1 q.2.2 c)
    (bs_Tc_hG S c) (bs_comp_triple_int S c)

theorem bs_Tc_ccoord (S : BsData μ δ) (c : Fin 3) :
    ∫ x, ∫ z, |bsLs S x z c| ∂μ ∂μ ≤ 2 * (S.A * δ) := by
  have hpt : ∀ x, ∫ z, |bsLs S x z c| ∂μ ≤ 2 * (S.A * δ) := fun x =>
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _) (bsLs_integrable S x).norm
      (Filter.Eventually.of_forall fun z => by
        have h := PiLp.norm_apply_le (bsLs S x z) c
        rwa [Real.norm_eq_abs] at h)).trans (bsLs_row_norm_le S x)
  calc ∫ x, ∫ z, |bsLs S x z c| ∂μ ∂μ ≤ ∫ _x, 2 * (S.A * δ) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => integral_nonneg fun z => abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hpt)
    _ = 2 * (S.A * δ) := by simp

theorem bs_Tc_coord (S : BsData μ δ) (N : ℕ) (c : Fin 3) :
    ∫ ω, |bsTcC S N c ω| ∂(Measure.pi fun _ : Fin N => μ)
      ≤ (N : ℝ) ^ 2 * (S.Cg * Real.sqrt N * (2 * (S.A * δ))) := by
  have hgb : ∀ x y, |S.g x y c| ≤ S.Cg := fun x y => by
    have h := PiLp.norm_apply_le (S.g x y) c
    rw [Real.norm_eq_abs] at h
    exact h.trans (S.hgB x y)
  have hcomp := bs_comp_triple_L1 (μ := μ) (N := N) (gc := fun x y => S.g x y c)
    (Lc := fun x z => bsLs S x z c) S.hCg0 ((bs_coord_meas c).comp S.hmeas_g) hgb
    (bs_g_coord_cent S c) ((bs_coord_meas c).comp (bsLs_meas_pair S)) (bs_Lc_pair_int S c)
  have h0 : 0 ≤ S.Cg * Real.sqrt N := mul_nonneg S.hCg0 (Real.sqrt_nonneg _)
  exact hcomp.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bs_Tc_ccoord S c) h0) (sq_nonneg _))

/-- Generic: a sum of three coordinate functions has `L¹` norm at most `3 B` if each has at most `B`. -/
theorem bs_fin3_abs_int_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (F : Ω → ℝ)
    (f : Fin 3 → Ω → ℝ) (hsplit : ∀ ω, F ω = ∑ c : Fin 3, f c ω)
    (hint : ∀ c, Integrable (fun ω => |f c ω|) P) {B : ℝ} (hb : ∀ c, ∫ ω, |f c ω| ∂P ≤ B) :
    ∫ ω, |F ω| ∂P ≤ 3 * B := by
  have hA : ∫ ω, |F ω| ∂P ≤ ∫ ω, ∑ c : Fin 3, |f c ω| ∂P :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _)
      (integrable_finsetSum _ fun c _ => hint c)
      (Filter.Eventually.of_forall fun ω => by
        show |F ω| ≤ ∑ c : Fin 3, |f c ω|
        rw [hsplit ω]
        exact Finset.abs_sum_le_sum_abs _ _)
  have hB : ∫ ω, ∑ c : Fin 3, |f c ω| ∂P = ∑ c : Fin 3, ∫ ω, |f c ω| ∂P :=
    integral_finsetSum _ fun c _ => hint c
  have hC : ∑ c : Fin 3, ∫ ω, |f c ω| ∂P ≤ ∑ _c : Fin 3, B := Finset.sum_le_sum fun c _ => hb c
  have hD : ∑ _c : Fin 3, B = 3 * B := by simp
  linarith

/-- `E|Tc| ≤ N² · 3 Cg √N · 2 A δ`: the short-range triple sum after the coordinate split. -/
theorem bs_Tc_bound (S : BsData μ δ) (N : ℕ) :
    ∫ ω : Fin N → X, |bsTcF S N ω| ∂(Measure.pi fun _ : Fin N => μ)
      ≤ 3 * ((N : ℝ) ^ 2 * (S.Cg * Real.sqrt N * (2 * (S.A * δ)))) :=
  bs_fin3_abs_int_le (P := Measure.pi fun _ : Fin N => μ) (bsTcF S N) (bsTcC S N) (bs_Tc_split S N)
    (fun c => (bs_Tc_int S N c).abs) (fun c => bs_Tc_coord S N c)

end RieszChaos.Proofs
