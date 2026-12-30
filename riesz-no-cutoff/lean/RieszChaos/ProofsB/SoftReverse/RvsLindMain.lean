module

public import RieszChaos.ProofsB.SoftReverse.RvsLindHolder
public import RieszChaos.ProofsB.SoftReverse.RvsLindOne
public import RieszChaos.ProofsB.SoftReverse.RvsLindTele

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset

namespace RieszChaos.ProofsB

/-- Fourth-moment constant `D1 = 3(K+1) + K^2 + K + 1`, `K = gaussFourth`. -/
noncomputable def rvsC4 : ℝ :=
  3 * (Wiener.gaussFourth + 1) + Wiener.gaussFourth ^ 2 + Wiener.gaussFourth + 1

/-- Quantity `n⁻² R⁴ + n⁻³ R² L²`. -/
noncomputable def rvsQ (n : ℕ) (R L : ℝ) : ℝ :=
  ((n : ℝ)⁻¹) ^ 2 * R ^ 4 + ((n : ℝ)⁻¹) ^ 3 * R ^ 2 * L ^ 2

/-- The per-coordinate Lindeberg bound `(s⁴ · D1 · Q)^{3/4}`. -/
noncomputable def rvsLindBound (s n : ℕ) (R L : ℝ) : ℝ :=
  ((s : ℝ) ^ 4 * (rvsC4 * rvsQ n R L)) ^ ((3 : ℝ) / 4)

lemma rvsC4_nonneg : 0 ≤ rvsC4 := by
  have := Wiener.gaussFourth_nonneg
  unfold rvsC4
  positivity

lemma rvsQ_nonneg (n : ℕ) (R L : ℝ) : 0 ≤ rvsQ n R L := by
  unfold rvsQ
  positivity

lemma rvs_pow3_le (t : ℝ) (ht : 0 ≤ t) : t ^ 3 ≤ 1 + t ^ 4 := by
  rcases le_total t 1 with h1 | h1
  · have : t ^ 3 ≤ 1 := pow_le_one₀ ht h1
    nlinarith [pow_nonneg ht 4]
  · have : t ^ 3 ≤ t ^ 4 := by
      have e : t ^ 4 = t ^ 3 * t := by ring
      rw [e]
      nlinarith [pow_nonneg ht 3]
    nlinarith

lemma rvsForm_cont {m N : ℕ} (h : RvsV m →L[ℝ] RvsV m) (S : Finset (Fin N)) :
    Continuous (fun x : Fin N → RvsV m => rvsForm h S x) := by
  unfold rvsForm
  fun_prop

lemma rvsB_cont {m N : ℕ} (h : RvsV m →L[ℝ] RvsV m) (S : Finset (Fin N)) (k : Fin N) :
    Continuous (fun z : (Fin N → RvsV m) × RvsV m => inner ℝ (rvsB h S k z.1) z.2) := by
  by_cases hk : k ∈ S
  · simp only [rvsB, if_pos hk]
    fun_prop
  · simp only [rvsB, if_neg hk, inner_zero_left]
    exact continuous_const

/-- Fourth-moment bound for the normalised form `rvsB` on the product `pi ρ ⊗ ν`. -/
lemma rvs_B4_bound {m N : ℕ} {P : Measure (RvsV m)} [IsProbabilityMeasure P] (hP : RvsMom P)
    (h : RvsV m →L[ℝ] RvsV m) (hs : h.IsSymmetric) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hPR : ∀ᵐ x ∂P, ‖h x‖ ≤ R) (hPL : ∀ᵐ z ∂(P.prod P), |inner ℝ z.1 (h z.2)| ≤ L)
    (hHS : ∑ a : Fin m, ‖h (EuclideanSpace.single a 1)‖ ^ 2 ≤ R ^ 2)
    (ρ : Fin N → Measure (RvsV m)) [∀ j, IsProbabilityMeasure (ρ j)]
    (hρ : ∀ j, ρ j = P ∨ ρ j = rvsGamma m)
    (ν : Measure (RvsV m)) [IsProbabilityMeasure ν] (hν : ν = P ∨ ν = rvsGamma m)
    (S : Finset (Fin N)) (k : Fin N) {n : ℕ} (hn : 1 ≤ n) (hnS : n ≤ S.card) :
    ∫ z, inner ℝ (rvsB h S k z.1) z.2 ^ 4 ∂((Measure.pi ρ).prod ν) ≤ rvsC4 * rvsQ n R L := by
  have hρm : ∀ j, RvsMom (ρ j) := fun j => rvsMom_of hP (hρ j)
  have hνm : RvsMom ν := rvsMom_of hP hν
  rw [integral_prod_symm _ (rvsB_int4 hρm hνm h S k)]
  by_cases hk : k ∈ S
  · have hcc : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨k, hk⟩
    have hFc : ((S.erase k).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_erase_le
    have hnc : (n : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hnS
    have e : ∀ (x : Fin N → RvsV m) (y : RvsV m),
        inner ℝ (rvsB h S k x) y ^ 4
          = inner ℝ ((S.card : ℝ)⁻¹ • ∑ j ∈ S.erase k, h (x j)) y ^ 4 := by
      intro x y
      simp only [rvsB, if_pos hk]
    simp only [e]
    exact rvs_four_main hP h hs hR hL hPR hPL hHS ρ hρ ν hν (S.erase k) hcc hFc hn hnc
  · have e : ∀ (x : Fin N → RvsV m) (y : RvsV m), inner ℝ (rvsB h S k x) y ^ 4 = 0 := by
      intro x y
      simp only [rvsB, if_neg hk, inner_zero_left]
      norm_num
    simp only [e, integral_zero]
    exact mul_nonneg rvsC4_nonneg (rvsQ_nonneg n R L)

/-- Integrability and the Hölder bound for `g = Σ_r |⟪rvsB_r(x), y⟫|` on `pi ρ ⊗ ν`. -/
lemma rvs_g_moment {m N s n : ℕ} {P : Measure (RvsV m)} [IsProbabilityMeasure P] (hP : RvsMom P)
    (h : Fin s → (RvsV m →L[ℝ] RvsV m)) (hs : ∀ r, (h r).IsSymmetric) {R L : ℝ}
    (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hPR : ∀ r, ∀ᵐ x ∂P, ‖h r x‖ ≤ R) (hPL : ∀ r, ∀ᵐ z ∂(P.prod P), |inner ℝ z.1 (h r z.2)| ≤ L)
    (hHS : ∀ r, ∑ a : Fin m, ‖h r (EuclideanSpace.single a 1)‖ ^ 2 ≤ R ^ 2)
    (S : Fin s → Finset (Fin N)) (hn : 1 ≤ n) (hnS : ∀ r, n ≤ (S r).card)
    (ρ : Fin N → Measure (RvsV m)) [∀ j, IsProbabilityMeasure (ρ j)]
    (hρ : ∀ j, ρ j = P ∨ ρ j = rvsGamma m) (k : Fin N)
    (ν : Measure (RvsV m)) [IsProbabilityMeasure ν] (hν : ν = P ∨ ν = rvsGamma m) :
    Integrable (fun z : (Fin N → RvsV m) × RvsV m => (∑ r, |inner ℝ (rvsB (h r) (S r) k z.1) z.2|) ^ 3)
        ((Measure.pi ρ).prod ν) ∧
      ∫ z, (∑ r, |inner ℝ (rvsB (h r) (S r) k z.1) z.2|) ^ 3 ∂((Measure.pi ρ).prod ν)
        ≤ rvsLindBound s n R L := by
  have hρm : ∀ j, RvsMom (ρ j) := fun j => rvsMom_of hP (hρ j)
  have hνm : RvsMom ν := rvsMom_of hP hν
  have hgc : Continuous (fun z : (Fin N → RvsV m) × RvsV m =>
      ∑ r, |inner ℝ (rvsB (h r) (S r) k z.1) z.2|) :=
    continuous_finsetSum _ fun r _ => (rvsB_cont (h r) (S r) k).abs
  have hg0 : ∀ z : (Fin N → RvsV m) × RvsV m, 0 ≤ ∑ r, |inner ℝ (rvsB (h r) (S r) k z.1) z.2| :=
    fun z => Finset.sum_nonneg fun r _ => abs_nonneg _
  have hpt : ∀ z : (Fin N → RvsV m) × RvsV m, (∑ r, |inner ℝ (rvsB (h r) (S r) k z.1) z.2|) ^ 4
      ≤ (s : ℝ) ^ 3 * ∑ r, inner ℝ (rvsB (h r) (S r) k z.1) z.2 ^ 4 := by
    intro z
    have hp := rvs_powmean4 Finset.univ (fun r => |inner ℝ (rvsB (h r) (S r) k z.1) z.2|)
      (fun r => abs_nonneg _)
    have e4 : ∀ t : ℝ, |t| ^ 4 = t ^ 4 := fun t => Even.pow_abs ⟨2, rfl⟩ t
    simp only [Finset.card_univ, Fintype.card_fin, e4] at hp
    exact hp
  have hI : Integrable (fun z : (Fin N → RvsV m) × RvsV m =>
      (s : ℝ) ^ 3 * ∑ r, inner ℝ (rvsB (h r) (S r) k z.1) z.2 ^ 4) ((Measure.pi ρ).prod ν) :=
    (integrable_finsetSum _ fun r _ => rvsB_int4 hρm hνm (h r) (S r) k).const_mul _
  have hg4 : Integrable (fun z : (Fin N → RvsV m) × RvsV m =>
      (∑ r, |inner ℝ (rvsB (h r) (S r) k z.1) z.2|) ^ 4) ((Measure.pi ρ).prod ν) :=
    hI.mono' (hgc.pow 4).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hg0 z) 4)]
      exact hpt z)
  have hg3 : Integrable (fun z : (Fin N → RvsV m) × RvsV m =>
      (∑ r, |inner ℝ (rvsB (h r) (S r) k z.1) z.2|) ^ 3) ((Measure.pi ρ).prod ν) := by
    refine ((integrable_const (1 : ℝ)).add hg4).mono' (hgc.pow 3).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hg0 z) 3)]
    simp only [Pi.add_apply]
    exact rvs_pow3_le _ (hg0 z)
  refine ⟨hg3, ?_⟩
  have hpair : ∀ r, ∫ z, inner ℝ (rvsB (h r) (S r) k z.1) z.2 ^ 4 ∂((Measure.pi ρ).prod ν)
      ≤ rvsC4 * rvsQ n R L := fun r =>
    rvs_B4_bound hP (h r) (hs r) hR hL (hPR r) (hPL r) (hHS r) ρ hρ ν hν (S r) k hn (hnS r)
  have hint4 : ∫ z, (∑ r, |inner ℝ (rvsB (h r) (S r) k z.1) z.2|) ^ 4 ∂((Measure.pi ρ).prod ν)
      ≤ (s : ℝ) ^ 4 * (rvsC4 * rvsQ n R L) := by
    calc ∫ z, (∑ r, |inner ℝ (rvsB (h r) (S r) k z.1) z.2|) ^ 4 ∂((Measure.pi ρ).prod ν)
        ≤ ∫ z, (s : ℝ) ^ 3 * ∑ r, inner ℝ (rvsB (h r) (S r) k z.1) z.2 ^ 4
            ∂((Measure.pi ρ).prod ν) := integral_mono hg4 hI fun z => hpt z
      _ = (s : ℝ) ^ 3 * ∑ r, ∫ z, inner ℝ (rvsB (h r) (S r) k z.1) z.2 ^ 4
            ∂((Measure.pi ρ).prod ν) := by
          rw [integral_const_mul, integral_finsetSum _ fun r _ => rvsB_int4 hρm hνm (h r) (S r) k]
      _ ≤ (s : ℝ) ^ 3 * ∑ _r : Fin s, rvsC4 * rvsQ n R L :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hpair r) (by positivity)
      _ = (s : ℝ) ^ 4 * (rvsC4 * rvsQ n R L) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hfin := rvs_holder34 ((Measure.pi ρ).prod ν) (fun z =>
      ∑ r, |inner ℝ (rvsB (h r) (S r) k z.1) z.2|) hgc.measurable hg0 hg4
  exact hfin.trans (Real.rpow_le_rpow (integral_nonneg fun z => pow_nonneg (hg0 z) 4) hint4
    (by norm_num))

/-- One coordinate of the Lindeberg telescoping sum. -/
lemma rvs_coord_bound {m N s n : ℕ} {P : Measure (RvsV m)} [IsProbabilityMeasure P]
    (hP : RvsMom P) (h : Fin s → (RvsV m →L[ℝ] RvsV m)) (hs : ∀ r, (h r).IsSymmetric)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hPR : ∀ r, ∀ᵐ x ∂P, ‖h r x‖ ≤ R) (hPL : ∀ r, ∀ᵐ z ∂(P.prod P), |inner ℝ z.1 (h r z.2)| ≤ L)
    (hHS : ∀ r, ∑ a : Fin m, ‖h r (EuclideanSpace.single a 1)‖ ^ 2 ≤ R ^ 2)
    (S : Fin s → Finset (Fin N)) (hn : 1 ≤ n) (hnS : ∀ r, n ≤ (S r).card)
    (φ : (Fin s → ℝ) → ℝ) (hφ : ContDiff ℝ 3 φ) (B : ℝ) (hB : ∀ z, |φ z| ≤ B) (M : ℝ)
    (hM : ∀ z, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ M)
    (ρ : Fin N → Measure (RvsV m)) [∀ j, IsProbabilityMeasure (ρ j)]
    (hρ : ∀ j, ρ j = P ∨ ρ j = rvsGamma m) (k : Fin N) :
    ∫ x, |∫ y, φ (fun r => rvsForm (h r) (S r) (Function.update x k y)) ∂(rvsGamma m)
        - ∫ y, φ (fun r => rvsForm (h r) (S r) (Function.update x k y)) ∂P| ∂(Measure.pi ρ)
      ≤ 2 * M * rvsLindBound s n R L := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hm1 : ∀ c : RvsV m, ∫ y, inner ℝ c y ∂P = ∫ y, inner ℝ c y ∂(rvsGamma m) := fun c => by
    rw [hP.1 c, (rvsMom_gamma m).1 c]
  have hm2 : ∀ c d : RvsV m, ∫ y, inner ℝ c y * inner ℝ d y ∂P
      = ∫ y, inner ℝ c y * inner ℝ d y ∂(rvsGamma m) := fun c d => by
    rw [hP.2.1 c d, (rvsMom_gamma m).2.1 c d]
  have key : ∀ x : Fin N → RvsV m,
      |∫ y, φ (fun r => rvsForm (h r) (S r) (Function.update x k y)) ∂(rvsGamma m)
        - ∫ y, φ (fun r => rvsForm (h r) (S r) (Function.update x k y)) ∂P|
      ≤ M * ∫ y, (∑ r, |inner ℝ (rvsB (h r) (S r) k x) y|) ^ 3 ∂P
        + M * ∫ y, (∑ r, |inner ℝ (rvsB (h r) (S r) k x) y|) ^ 3 ∂(rvsGamma m) := by
    intro x
    have e : ∀ (x : Fin N → RvsV m) (y : RvsV m),
        φ (fun r => rvsForm (h r) (S r) (Function.update x k y))
          = φ (fun r => rvsForm (h r) (S r) (Function.update x k 0)
              + inner ℝ (rvsB (h r) (S r) k x) y) := by
      intro x y
      congr 1
      funext r
      exact rvsForm_update_affine (h r) (hs r) (S r) k x y
    simp only [e]
    rw [abs_sub_comm]
    exact rvs_lind_one P (rvsGamma m) hm1 hm2 (fun c => hP.2.2 c) (fun c => (rvsMom_gamma m).2.2 c)
      φ hφ B hB M hM _ _
  have hgP := rvs_g_moment hP h hs hR hL hPR hPL hHS S hn hnS ρ hρ k P (Or.inl rfl)
  have hgG := rvs_g_moment hP h hs hR hL hPR hPL hHS S hn hnS ρ hρ k (rvsGamma m) (Or.inr rfl)
  have hFint : Integrable (fun x : Fin N → RvsV m =>
      M * ∫ y, (∑ r, |inner ℝ (rvsB (h r) (S r) k x) y|) ^ 3 ∂P
        + M * ∫ y, (∑ r, |inner ℝ (rvsB (h r) (S r) k x) y|) ^ 3 ∂(rvsGamma m)) (Measure.pi ρ) :=
    ((hgP.1.integral_prod_left).const_mul M).add ((hgG.1.integral_prod_left).const_mul M)
  calc ∫ x, |∫ y, φ (fun r => rvsForm (h r) (S r) (Function.update x k y)) ∂(rvsGamma m)
        - ∫ y, φ (fun r => rvsForm (h r) (S r) (Function.update x k y)) ∂P| ∂(Measure.pi ρ)
      ≤ ∫ x, (M * ∫ y, (∑ r, |inner ℝ (rvsB (h r) (S r) k x) y|) ^ 3 ∂P
          + M * ∫ y, (∑ r, |inner ℝ (rvsB (h r) (S r) k x) y|) ^ 3 ∂(rvsGamma m)) ∂(Measure.pi ρ) :=
        integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) hFint (ae_of_all _ key)
    _ = M * ∫ z, (∑ r, |inner ℝ (rvsB (h r) (S r) k z.1) z.2|) ^ 3 ∂((Measure.pi ρ).prod P)
          + M * ∫ z, (∑ r, |inner ℝ (rvsB (h r) (S r) k z.1) z.2|) ^ 3
              ∂((Measure.pi ρ).prod (rvsGamma m)) := by
        rw [integral_add ((hgP.1.integral_prod_left).const_mul M)
          ((hgG.1.integral_prod_left).const_mul M), integral_const_mul, integral_const_mul,
          integral_prod _ hgP.1, integral_prod _ hgG.1]
    _ ≤ 2 * M * rvsLindBound s n R L := by
        have h1 := mul_le_mul_of_nonneg_left hgP.2 hM0
        have h2 := mul_le_mul_of_nonneg_left hgG.2 hM0
        linarith

/-- **Lindeberg bound for the Riesz-type forms.** Replacing the i.i.d. law `P` of the
coordinates by the standard Gaussian `γ` changes `E φ((rvsForm (h r) (S r) x)_r)` by at most
`2 · M · N · (s⁴ · D1 · (n⁻² R⁴ + n⁻³ R² L²))^{3/4}`. -/
theorem rvs_lindeberg {m N s n : ℕ} {P : Measure (RvsV m)} [IsProbabilityMeasure P]
    (hP : RvsMom P) (h : Fin s → (RvsV m →L[ℝ] RvsV m)) (hs : ∀ r, (h r).IsSymmetric)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hPR : ∀ r, ∀ᵐ x ∂P, ‖h r x‖ ≤ R) (hPL : ∀ r, ∀ᵐ z ∂(P.prod P), |inner ℝ z.1 (h r z.2)| ≤ L)
    (hHS : ∀ r, ∑ a : Fin m, ‖h r (EuclideanSpace.single a 1)‖ ^ 2 ≤ R ^ 2)
    (S : Fin s → Finset (Fin N)) (hn : 1 ≤ n) (hnS : ∀ r, n ≤ (S r).card)
    (φ : (Fin s → ℝ) → ℝ) (hφ : ContDiff ℝ 3 φ) (B : ℝ) (hB : ∀ z, |φ z| ≤ B) (M : ℝ)
    (hM : ∀ z, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ M) :
    |∫ x, φ (fun r => rvsForm (h r) (S r) x) ∂(Measure.pi fun _ : Fin N => P)
      - ∫ x, φ (fun r => rvsForm (h r) (S r) x) ∂(Measure.pi fun _ : Fin N => rvsGamma m)|
      ≤ 2 * M * N * rvsLindBound s n R L := by
  have hGc : Continuous (fun x : Fin N → RvsV m => φ (fun r => rvsForm (h r) (S r) x)) :=
    hφ.continuous.comp (continuous_pi fun r => rvsForm_cont (h r) (S r))
  have hT := rvs_tele (fun _ : Fin N => P) (fun _ : Fin N => rvsGamma m)
    (fun x : Fin N → RvsV m => φ (fun r => rvsForm (h r) (S r) x)) hGc.measurable B
    (fun x => hB _)
  refine le_trans hT (le_trans (Finset.sum_le_sum (g := fun _ : Fin N => 2 * M * rvsLindBound s n R L)
    fun k _ => ?_) (le_of_eq ?_))
  · have := rvsHyb_prob (fun _ : Fin N => P) (fun _ : Fin N => rvsGamma m) k
    exact rvs_coord_bound hP h hs hR hL hPR hPL hHS S hn hnS φ hφ B hB M hM
      (rvsHyb (fun _ : Fin N => P) (fun _ : Fin N => rvsGamma m) k)
      (fun j => by simp only [rvsHyb]; split_ifs <;> simp) k
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

end RieszChaos.ProofsB
