module
public import ChaosF.Section4.Proofs.TrpMeanAlg
public import ChaosF.Section4.Proofs.TrpMeanKer

/-! # `trp_mean_stmt`: the mean part of `triple_sum_test` (assembly)

Decomposition of the mean sum into the two-mark kernel sum `∑_i ∑_{k≠i} 𝒦(Z i, Z k)` (to which `trp_mean`
applies) and three remainders, each bounded by the sizes of `m_D`, `P_i`, `P_ik` and `|D|`. -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- The time integrand of the pair `(i,k)`: the linear form `trpD` of the mean field applied to the impulse of `k` on `i`. -/
noncomputable def trpB {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (K : Pos → Pos) (back : Bool)
    (g : Phase → Phase → ℝ) (Z : Config N) (i k : Fin N) (t : ℝ) : ℝ :=
  trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t (Z i) (trpPK I E χ back t (Z i) (Z k))

/-- The mean-field sum over `i ∈ G` and `j ∈ G ∖ {i}` splits into the full-kernel sum and the remainders. -/
theorem trp_mean_split {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (K : Pos → Pos) (back : Bool)
    (g : Phase → Phase → ℝ) (Z : Config N) (D : Finset (Fin N))
    (hadd : ∀ (t : ℝ) (i : Fin N) (S : Finset (Fin N)),
      trpP I E χ back S Z t i = ∑ k ∈ S.erase i, trpP I E χ back {k} Z t i)
    (hint : ∀ i k : Fin N, k ≠ i → Integrable (fun t => trpB I E χ K back g Z i k t) (trpNu I)) :
    trpMeanSum I E χ K back g Z Dᶜ
      = ∑ i, ∑ k ∈ univ.erase i, trpKer I E χ K back g (Z i) (Z k)
        + I.h * ∫ t, (-(N : ℝ) * ∑ i ∈ D, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t
            - ((D.card : ℝ) + 2) * ∑ i ∈ Dᶜ, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t
            + ∑ i ∈ Dᶜ, ∑ k ∈ D, trpB I E χ K back g Z i k t) ∂(trpNu I) := by
  classical
  set ν := trpNu I with hν
  -- the integrability of the finite sums of the pair integrands
  have hsum : ∀ (s : Finset (Fin N)) (u : Fin N → Finset (Fin N)), (∀ i ∈ s, ∀ k ∈ u i, k ≠ i) →
      Integrable (fun t => ∑ i ∈ s, ∑ k ∈ u i, trpB I E χ K back g Z i k t) ν := by
    intro s u hu
    exact integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun k hk => hint i k (hu i hi k hk)
  -- pointwise identity for the mean-field integrand of the pair `(i,j)`
  have hpt : ∀ (t : ℝ) (i j : Fin N), j ∈ Dᶜ.erase i →
      trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t (Z i)
          (trpP I E χ back ((univ.erase i).erase j) Z t i)
        = ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t - trpB I E χ K back g Z i j t := by
    intro t i j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hi' : i ∉ (univ.erase i).erase j := by simp
    have hjmem : j ∈ univ.erase i := Finset.mem_erase.2 ⟨hji, mem_univ j⟩
    rw [hadd t i ((univ.erase i).erase j), Finset.erase_eq_of_notMem hi', map_sum,
      Finset.sum_erase_eq_sub hjmem]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      rw [trpP_single_eq I E χ back Z t (Finset.ne_of_mem_erase hk)]
      rfl
    · rw [trpP_single_eq I E χ back Z t hji]
      rfl
  -- the summand of `trpMeanSum` as a sum of time integrals
  have hmain : trpMeanSum I E χ K back g Z Dᶜ = I.h * ∫ t, ∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ.erase i,
      (∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t - trpB I E χ K back g Z i j t) ∂ν := by
    have hI : ∀ i ∈ Dᶜ, ∀ j ∈ Dᶜ.erase i, Integrable
        (fun t => ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t - trpB I E χ K back g Z i j t) ν := by
      intro i _ j hj
      exact (integrable_finsetSum _ fun k hk => hint i k (Finset.ne_of_mem_erase hk)).sub
        (hint i j (Finset.ne_of_mem_erase hj))
    unfold trpMeanSum trpT
    rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ fun j hj => hI i hi j hj),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum _ (fun j hj => hI i hi j hj), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    exact integral_congr_ae (ae_of_all _ fun t => hpt t i j hj)
  -- card of the complement, as a real identity
  have hcard : ((Dᶜ).card : ℝ) = (N : ℝ) - D.card := by
    have h := Finset.card_add_card_compl D
    rw [Fintype.card_fin] at h
    have h' : ((D.card + (Dᶜ).card : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  -- pointwise algebra (`trp_alg`) for the integrand
  have hG : ∀ t, ∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ.erase i, (∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t
        - trpB I E χ K back g Z i j t)
      = ((N : ℝ) - D.card - 2) * (∑ i ∈ Dᶜ, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)
        + ∑ i ∈ Dᶜ, ∑ k ∈ D, trpB I E χ K back g Z i k t := by
    intro t
    have h := trp_alg Dᶜ (fun i k => trpB I E χ K back g Z i k t)
    simp only [compl_compl] at h
    rw [hcard] at h
    linear_combination h
  -- integrability of the pieces
  have hSG : Integrable (fun t => ∑ i ∈ Dᶜ, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t) ν :=
    hsum Dᶜ (fun i => univ.erase i) (fun i _ k hk => Finset.ne_of_mem_erase hk)
  have hSD : Integrable (fun t => ∑ i ∈ D, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t) ν :=
    hsum D (fun i => univ.erase i) (fun i _ k hk => Finset.ne_of_mem_erase hk)
  have hSall : Integrable (fun t => ∑ i, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t) ν :=
    hsum univ (fun i => univ.erase i) (fun i _ k hk => Finset.ne_of_mem_erase hk)
  have hT : Integrable (fun t => ∑ i ∈ Dᶜ, ∑ k ∈ D, trpB I E χ K back g Z i k t) ν :=
    hsum Dᶜ (fun _ => D) (fun i hi k hk h => (Finset.mem_compl.1 hi) (h ▸ hk))
  have hR : Integrable (fun t => -(N : ℝ) * (∑ i ∈ D, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)
      - ((D.card : ℝ) + 2) * (∑ i ∈ Dᶜ, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)
      + ∑ i ∈ Dᶜ, ∑ k ∈ D, trpB I E χ K back g Z i k t) ν :=
    ((hSD.const_mul (-(N : ℝ))).sub (hSG.const_mul ((D.card : ℝ) + 2))).add hT
  -- the full-kernel sum as an integral
  have hK : ∑ i, ∑ k ∈ univ.erase i, trpKer I E χ K back g (Z i) (Z k)
      = (N : ℝ) * I.h * ∫ t, ∑ i, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t ∂ν := by
    have e1 : ∫ t, ∑ i, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t ∂ν
        = ∑ i, ∑ k ∈ univ.erase i, ∫ t, trpB I E χ K back g Z i k t ∂ν := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun k hk =>
        hint i k (Finset.ne_of_mem_erase hk))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum _ (fun k hk => hint i k (Finset.ne_of_mem_erase hk))
    rw [e1, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    rfl
  -- the algebra of the remainders, under the integral
  have hsplit : ∀ t, ∑ i, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t
      = (∑ i ∈ Dᶜ, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)
        + ∑ i ∈ D, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t := by
    intro t
    have h := Finset.sum_compl_add_sum D (fun i => ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)
    linarith
  calc trpMeanSum I E χ K back g Z Dᶜ
      = I.h * ∫ t, ((N : ℝ) - D.card - 2) * (∑ i ∈ Dᶜ, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)
          + ∑ i ∈ Dᶜ, ∑ k ∈ D, trpB I E χ K back g Z i k t ∂ν := by
        rw [hmain]
        congr 1
        exact integral_congr_ae (ae_of_all _ hG)
    _ = I.h * ∫ t, ((N : ℝ) * (∑ i, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)
          + (-(N : ℝ) * (∑ i ∈ D, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)
            - ((D.card : ℝ) + 2) * (∑ i ∈ Dᶜ, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)
            + ∑ i ∈ Dᶜ, ∑ k ∈ D, trpB I E χ K back g Z i k t)) ∂ν := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only
        rw [hsplit t]
        ring
    _ = I.h * ((N : ℝ) * ∫ t, ∑ i, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t ∂ν
          + ∫ t, (-(N : ℝ) * (∑ i ∈ D, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)
            - ((D.card : ℝ) + 2) * (∑ i ∈ Dᶜ, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)
            + ∑ i ∈ Dᶜ, ∑ k ∈ D, trpB I E χ K back g Z i k t) ∂ν) := by
        rw [integral_add (hSall.const_mul _) hR, integral_const_mul]
    _ = (∑ i, ∑ k ∈ univ.erase i, trpKer I E χ K back g (Z i) (Z k))
          + I.h * ∫ t, (-(N : ℝ) * (∑ i ∈ D, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)
            - ((D.card : ℝ) + 2) * (∑ i ∈ Dᶜ, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)
            + ∑ i ∈ Dᶜ, ∑ k ∈ D, trpB I E χ K back g Z i k t) ∂ν := by
        rw [hK]
        ring

/-- The remainder of the decomposition: with `|m_D| ≤ c0`, `|P_i| ≤ s_i` on the step and `|P_ik| ≤ c1`. -/
theorem trp_rem_bound {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (K : Pos → Pos) (back : Bool)
    (g : Phase → Phase → ℝ) (Z : Config N) (D : Finset (Fin N)) (c0 c1 : ℝ) (s : Fin N → ℝ)
    (hA : ∀ t i, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t
      = trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t (Z i)
          (trpP I E χ back univ Z t i))
    (hD : ∀ t z, ‖trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t z‖ ≤ c0)
    (hP : ∀ t ∈ Ioc I.a I.b, ∀ i, ‖trpP I E χ back univ Z t i‖ ≤ s i)
    (hPK : ∀ t i k, k ≠ i → ‖trpPK I E χ back t (Z i) (Z k)‖ ≤ c1)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hh : 0 ≤ I.h) (hlen : I.b - I.a ≤ I.h)
    (hs : ∀ i, 0 ≤ s i) (hint : ∀ i k : Fin N, k ≠ i → Integrable (fun t => trpB I E χ K back g Z i k t) (trpNu I)) :
    ‖I.h * ∫ t, (-(N : ℝ) * (∑ i ∈ D, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)
        - ((D.card : ℝ) + 2) * (∑ i ∈ Dᶜ, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)
        + ∑ i ∈ Dᶜ, ∑ k ∈ D, trpB I E χ K back g Z i k t) ∂(trpNu I)‖
      ≤ I.h * I.h * ((N : ℝ) * c0 * ∑ i ∈ D, s i + ((D.card : ℝ) + 2) * c0 * ∑ i ∈ Dᶜ, s i
          + (N : ℝ) * D.card * c0 * c1) := by
  have hpt : ∀ t ∈ Ioc I.a I.b, ‖(-(N : ℝ) * (∑ i ∈ D, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)
        - ((D.card : ℝ) + 2) * (∑ i ∈ Dᶜ, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)
        + ∑ i ∈ Dᶜ, ∑ k ∈ D, trpB I E χ K back g Z i k t)‖
      ≤ (N : ℝ) * c0 * ∑ i ∈ D, s i + ((D.card : ℝ) + 2) * c0 * ∑ i ∈ Dᶜ, s i
          + (N : ℝ) * D.card * c0 * c1 := by
    intro t ht
    -- the mean-field sums over `i`: `|∑_{k} b_ik| = |m_i(P_i)| ≤ c0 s_i`
    have hAb : ∀ i, ‖∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t‖ ≤ c0 * s i := by
      intro i
      rw [hA t i]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hD t (Z i)) (hP t ht i) (norm_nonneg _) hc0)
    have hD' : ‖∑ i ∈ D, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t‖ ≤ c0 * ∑ i ∈ D, s i := by
      rw [Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hAb i)
    have hG' : ‖∑ i ∈ Dᶜ, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t‖ ≤ c0 * ∑ i ∈ Dᶜ, s i := by
      rw [Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hAb i)
    have hT' : ‖∑ i ∈ Dᶜ, ∑ k ∈ D, trpB I E χ K back g Z i k t‖ ≤ (N : ℝ) * D.card * c0 * c1 := by
      have hpair : ∀ i ∈ Dᶜ, ‖∑ k ∈ D, trpB I E χ K back g Z i k t‖ ≤ D.card * (c0 * c1) := by
        intro i hi
        refine (norm_sum_le _ _).trans ?_
        have : ∀ k ∈ D, ‖trpB I E χ K back g Z i k t‖ ≤ c0 * c1 := by
          intro k hk
          have hki : k ≠ i := fun h => (Finset.mem_compl.1 hi) (h ▸ hk)
          unfold trpB
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hD t (Z i)) (hPK t i k hki) (norm_nonneg _) hc0)
        refine (Finset.sum_le_sum this).trans ?_
        simp [mul_comm]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpair).trans ?_)
      have hcN : ((Dᶜ).card : ℝ) ≤ N := by
        exact_mod_cast (Finset.card_le_univ _).trans (by simp)
      have hnn : (0 : ℝ) ≤ D.card * (c0 * c1) := by positivity
      simp only [Finset.sum_const, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hcN hnn]
    have hNc : ‖(-(N : ℝ) * (∑ i ∈ D, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t))‖
        ≤ (N : ℝ) * (c0 * ∑ i ∈ D, s i) := by
      rw [norm_mul, norm_neg, Real.norm_natCast]
      exact mul_le_mul_of_nonneg_left hD' (by positivity)
    have hGc : ‖((D.card : ℝ) + 2) * (∑ i ∈ Dᶜ, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)‖
        ≤ ((D.card : ℝ) + 2) * (c0 * ∑ i ∈ Dᶜ, s i) := by
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hG' (by positivity)
    calc _ ≤ ‖(-(N : ℝ) * (∑ i ∈ D, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)
          - ((D.card : ℝ) + 2) * (∑ i ∈ Dᶜ, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t))‖
          + ‖∑ i ∈ Dᶜ, ∑ k ∈ D, trpB I E χ K back g Z i k t‖ := norm_add_le _ _
      _ ≤ ‖(-(N : ℝ) * (∑ i ∈ D, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t))‖
          + ‖((D.card : ℝ) + 2) * (∑ i ∈ Dᶜ, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t)‖
          + ‖∑ i ∈ Dᶜ, ∑ k ∈ D, trpB I E χ K back g Z i k t‖ := by
            gcongr
            exact norm_sub_le _ _
      _ ≤ _ := by linarith
  have hmu : (trpNu I).real Set.univ ≤ I.h := by
    rw [Measure.real, trpNu, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
    exact ENNReal.toReal_le_of_le_ofReal hh (ENNReal.ofReal_le_ofReal hlen)
  have hint' := norm_integral_le_of_norm_le_const (μ := trpNu I) (C := (N : ℝ) * c0 * ∑ i ∈ D, s i
      + ((D.card : ℝ) + 2) * c0 * ∑ i ∈ Dᶜ, s i + (N : ℝ) * D.card * c0 * c1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hpt t ht)
  have hC : 0 ≤ (N : ℝ) * c0 * ∑ i ∈ D, s i + ((D.card : ℝ) + 2) * c0 * ∑ i ∈ Dᶜ, s i
      + (N : ℝ) * D.card * c0 * c1 := by
    have h1 : 0 ≤ ∑ i ∈ D, s i := Finset.sum_nonneg fun i _ => hs i
    have h2 : 0 ≤ ∑ i ∈ Dᶜ, s i := Finset.sum_nonneg fun i _ => hs i
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hd : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
    have e1 := mul_nonneg (mul_nonneg hN hc0) h1
    have e2 := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (D.card : ℝ) + 2) hc0) h2
    have e3 := mul_nonneg (mul_nonneg (mul_nonneg hN hd) hc0) hc1
    linarith
  rw [norm_mul, Real.norm_of_nonneg hh]
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmu hC) hh
  exact (mul_le_mul_of_nonneg_left hint' hh).trans (le_trans h4 (le_of_eq (by ring)))

end ChaosF.Proofs
