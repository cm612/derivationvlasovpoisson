module

public import RieszChaos.ProofsB.VarConc.VarConcK5

/-! # W1: products of one-particle test functions under a permutation-invariant law

For a probability measure `P` on `Config N` invariant under all relabellings, the expectation
of a product of `k` one-particle test functions is close to the product of their means, up to
the empirical fluctuations `∫ |concMean φ_i - m_i|` and the error `2 i / N` (the averaging over
the transpositions). -/

@[expose] public section
open MeasureTheory Filter Set Finset
open scoped Topology ENNReal BoundedContinuousFunction

namespace RieszChaos.ProofsB

open RieszChaos

lemma concw_abs_le_one {ψ : Phase →ᵇ ℝ} (hψ : ‖ψ‖ ≤ 1) (z : Phase) : |ψ z| ≤ 1 := by
  have h := (ψ.norm_coe_le_norm z).trans hψ
  rwa [Real.norm_eq_abs] at h

lemma concw_mean_cont {N : ℕ} (ψ : Phase →ᵇ ℝ) :
    Continuous (fun Z : Config N => concMean ψ Z) := by
  unfold concMean
  exact continuous_const.mul
    (continuous_finsetSum _ fun i _ => ψ.continuous.comp (continuous_apply i))

lemma concw_mean_abs_le {N : ℕ} (hN : 0 < N) {ψ : Phase →ᵇ ℝ} (hψ : ‖ψ‖ ≤ 1) (Z : Config N) :
    |concMean ψ Z| ≤ 1 := by
  unfold concMean
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hsum : |∑ i, ψ (Z i)| ≤ N := by
    calc |∑ i, ψ (Z i)| ≤ ∑ i, |ψ (Z i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => concw_abs_le_one hψ _
      _ = N := by simp
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
  calc (N : ℝ)⁻¹ * |∑ i, ψ (Z i)| ≤ (N : ℝ)⁻¹ * N :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hNr

lemma concw_integrable {N : ℕ} (P : Measure (Config N)) [IsFiniteMeasure P] {f : Config N → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ Z, |f Z| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun Z => by
    rw [Real.norm_eq_abs]; exact hC Z)

/-- One step of the averaging argument: the expectation of `G(Z) ψ(Z_k)` is close to
`m ∫ G`, when `G` is invariant under the permutations fixing the first `k` particles. -/
lemma concw_step {N : ℕ} (hN : 0 < N) (P : Measure (Config N)) [IsProbabilityMeasure P]
    (hinv : ∀ σ : Equiv.Perm (Fin N), P.map (concPerm σ) = P)
    {k : ℕ} (hk : k < N) (G : Config N → ℝ) (hGc : Continuous G) (hG : ∀ Z, |G Z| ≤ 1)
    (hGsym : ∀ σ : Equiv.Perm (Fin N), (∀ i : Fin N, (i : ℕ) < k → σ i = i) →
      ∀ Z, G (concPerm σ Z) = G Z)
    {ψ : Phase →ᵇ ℝ} (hψ : ‖ψ‖ ≤ 1) {m : ℝ} (hm : |m| ≤ 1) :
    |(∫ Z, G Z * ψ (Z ⟨k, hk⟩) ∂P) - m * ∫ Z, G Z ∂P|
      ≤ 2 * (k : ℝ) / (N : ℝ) + ∫ Z, |concMean ψ Z - m| ∂P := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hψc : ∀ l : Fin N, Continuous (fun Z : Config N => ψ (Z l)) := fun l =>
    ψ.continuous.comp (continuous_apply l)
  have hGψ : ∀ l : Fin N, Continuous (fun Z : Config N => G Z * ψ (Z l)) := fun l =>
    hGc.mul (hψc l)
  have hbdd : ∀ l : Fin N, ∀ Z : Config N, |G Z * ψ (Z l)| ≤ 1 := fun l Z => by
    rw [abs_mul]
    calc |G Z| * |ψ (Z l)| ≤ 1 * 1 :=
          mul_le_mul (hG Z) (concw_abs_le_one hψ _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hperm : ∀ σ : Equiv.Perm (Fin N), ∀ H : Config N → ℝ, Continuous H →
      ∫ Z, H (concPerm σ Z) ∂P = ∫ Z, H Z ∂P := by
    intro σ H hH
    calc ∫ Z, H (concPerm σ Z) ∂P = ∫ y, H y ∂(P.map (concPerm σ)) :=
          (integral_map (conc_perm_measurable σ).aemeasurable hH.aestronglyMeasurable).symm
      _ = ∫ Z, H Z ∂P := by rw [hinv σ]
  -- the averages over the particles with index `≥ k` all equal `F`
  have hB : ∀ l : Fin N, k ≤ (l : ℕ) →
      ∫ Z, G Z * ψ (Z l) ∂P = ∫ Z, G Z * ψ (Z ⟨k, hk⟩) ∂P := by
    intro l hl
    have hfix : ∀ i : Fin N, (i : ℕ) < k → Equiv.swap (⟨k, hk⟩ : Fin N) l i = i := by
      intro i hi
      have h1 : i ≠ (⟨k, hk⟩ : Fin N) := by
        intro h; rw [h] at hi; simp at hi
      have h2 : i ≠ l := by
        intro h; rw [h] at hi; omega
      exact Equiv.swap_apply_of_ne_of_ne h1 h2
    have hH : Continuous (fun Z : Config N => G Z * ψ (Z ⟨k, hk⟩)) :=
      hGc.mul (hψc _)
    calc ∫ Z, G Z * ψ (Z l) ∂P
        = ∫ Z, (fun Z : Config N => G Z * ψ (Z ⟨k, hk⟩)) (concPerm (Equiv.swap (⟨k, hk⟩ : Fin N) l) Z) ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
          show G Z * ψ (Z l) = G (concPerm _ Z) * ψ (Z (Equiv.swap (⟨k, hk⟩ : Fin N) l ⟨k, hk⟩))
          rw [hGsym _ hfix Z, Equiv.swap_apply_left]
      _ = ∫ Z, G Z * ψ (Z ⟨k, hk⟩) ∂P := hperm _ _ hH
  -- each difference with `F` is at most `2` and vanishes for `l ≥ k`
  have hterm : ∀ l : Fin N, |(∫ Z, G Z * ψ (Z l) ∂P) - ∫ Z, G Z * ψ (Z ⟨k, hk⟩) ∂P|
      ≤ if (l : ℕ) < k then (2 : ℝ) else 0 := by
    intro l
    split_ifs with hl
    · have hi := concw_integrable P (hGψ l) (hbdd l)
      have hj := concw_integrable P (hGψ ⟨k, hk⟩) (hbdd ⟨k, hk⟩)
      rw [← integral_sub hi hj]
      have hd : ∀ Z : Config N, ‖G Z * ψ (Z l) - G Z * ψ (Z ⟨k, hk⟩)‖ ≤ 2 := fun Z => by
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
        have h1 := hG Z
        have h2 := concw_abs_le_one hψ (Z l)
        have h3 := concw_abs_le_one hψ (Z ⟨k, hk⟩)
        have h4 : |ψ (Z l) - ψ (Z ⟨k, hk⟩)| ≤ 2 := by
          have := abs_sub (ψ (Z l)) (ψ (Z ⟨k, hk⟩))
          linarith
        calc |G Z| * |ψ (Z l) - ψ (Z ⟨k, hk⟩)| ≤ 1 * 2 :=
              mul_le_mul h1 h4 (abs_nonneg _) zero_le_one
          _ = 2 := one_mul 2
      have hb := norm_integral_le_of_norm_le_const (μ := P) (Eventually.of_forall hd)
      simpa [Real.norm_eq_abs] using hb
    · rw [hB l (not_lt.1 hl), sub_self, abs_zero]
  -- summing over the particles
  have hsum : ∑ l : Fin N, ∫ Z, G Z * ψ (Z l) ∂P = N * ∫ Z, G Z * concMean ψ Z ∂P := by
    rw [← integral_finsetSum _ (fun l _ => concw_integrable P (hGψ l) (hbdd l))]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
    have hmean : (N : ℝ) * concMean ψ Z = ∑ l, ψ (Z l) := by
      unfold concMean
      rw [← mul_assoc, mul_inv_cancel₀ hNr, one_mul]
    calc ∑ l, G Z * ψ (Z l) = G Z * ∑ l, ψ (Z l) := by rw [Finset.mul_sum]
      _ = N * (G Z * concMean ψ Z) := by rw [← hmean]; ring
  have hcard : (Finset.univ.filter fun l : Fin N => (l : ℕ) < k).card ≤ k := by
    have h := Finset.card_le_card_of_injOn (fun l : Fin N => (l : ℕ))
      (t := Finset.range k) (s := Finset.univ.filter fun l : Fin N => (l : ℕ) < k) ?_ ?_
    · simpa using h
    · intro l hl
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hl
      simp only [Finset.coe_range, Set.mem_Iio]
      exact hl
    · intro a _ b _ hab
      exact Fin.ext hab
  have hsumbound : |∑ l : Fin N, ((∫ Z, G Z * ψ (Z l) ∂P) - ∫ Z, G Z * ψ (Z ⟨k, hk⟩) ∂P)|
      ≤ 2 * (k : ℝ) := by
    calc |∑ l : Fin N, ((∫ Z, G Z * ψ (Z l) ∂P) - ∫ Z, G Z * ψ (Z ⟨k, hk⟩) ∂P)|
        ≤ ∑ l : Fin N, |(∫ Z, G Z * ψ (Z l) ∂P) - ∫ Z, G Z * ψ (Z ⟨k, hk⟩) ∂P| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : Fin N, (if (l : ℕ) < k then (2 : ℝ) else 0) :=
          Finset.sum_le_sum fun l _ => hterm l
      _ ≤ 2 * (k : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hc : ((Finset.univ.filter fun l : Fin N => (l : ℕ) < k).card : ℝ) ≤ k := by
            exact_mod_cast hcard
          linarith
  have hav : (∫ Z, G Z * concMean ψ Z ∂P) - ∫ Z, G Z * ψ (Z ⟨k, hk⟩) ∂P
      = (N : ℝ)⁻¹ * ∑ l : Fin N, ((∫ Z, G Z * ψ (Z l) ∂P) - ∫ Z, G Z * ψ (Z ⟨k, hk⟩) ∂P) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have h1 : |(∫ Z, G Z * ψ (Z ⟨k, hk⟩) ∂P) - ∫ Z, G Z * concMean ψ Z ∂P| ≤ 2 * (k : ℝ) / N := by
    rw [abs_sub_comm, hav, abs_mul, abs_of_pos (inv_pos.2 hNpos)]
    calc (N : ℝ)⁻¹ * |∑ l : Fin N, ((∫ Z, G Z * ψ (Z l) ∂P) - ∫ Z, G Z * ψ (Z ⟨k, hk⟩) ∂P)|
        ≤ (N : ℝ)⁻¹ * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left hsumbound (by positivity)
      _ = 2 * (k : ℝ) / N := by ring
  -- replace the conditional mean by `m`
  have hint1 : Integrable (fun Z : Config N => G Z * concMean ψ Z) P :=
    concw_integrable P (hGc.mul (concw_mean_cont ψ)) (C := 1) fun Z => by
      rw [abs_mul]
      exact mul_le_one₀ (hG Z) (abs_nonneg _) (concw_mean_abs_le hN hψ Z)
  have hint2 : Integrable (fun Z : Config N => G Z * (concMean ψ Z - m)) P :=
    concw_integrable P (hGc.mul ((concw_mean_cont ψ).sub continuous_const)) (C := 2) fun Z => by
      rw [abs_mul]
      have h2 : |concMean ψ Z - m| ≤ 2 := by
        have := abs_sub (concMean ψ Z) m
        linarith [concw_mean_abs_le hN hψ Z]
      calc |G Z| * |concMean ψ Z - m| ≤ 1 * 2 :=
            mul_le_mul (hG Z) h2 (abs_nonneg _) zero_le_one
        _ = 2 := one_mul 2
  have hint3 : Integrable (fun Z : Config N => |concMean ψ Z - m|) P :=
    (concw_integrable P ((concw_mean_cont ψ).sub continuous_const) (C := 2) fun Z => by
      have h1 := abs_sub (concMean ψ Z) m
      have h2 := concw_mean_abs_le hN hψ Z
      show |concMean ψ Z - m| ≤ 2
      linarith).abs
  have hint4 : Integrable (fun Z : Config N => m * G Z) P :=
    concw_integrable P (hGc.const_mul m) (C := 1) fun Z => by
      rw [abs_mul]
      exact mul_le_one₀ hm (abs_nonneg _) (hG Z)
  have h2 : |(∫ Z, G Z * concMean ψ Z ∂P) - m * ∫ Z, G Z ∂P| ≤ ∫ Z, |concMean ψ Z - m| ∂P := by
    have e : (∫ Z, G Z * concMean ψ Z ∂P) - m * ∫ Z, G Z ∂P
        = ∫ Z, G Z * (concMean ψ Z - m) ∂P := by
      rw [← integral_const_mul, ← integral_sub hint1 hint4]
      congr 1
      funext Z
      ring
    rw [e]
    calc |∫ Z, G Z * (concMean ψ Z - m) ∂P| ≤ ∫ Z, |G Z * (concMean ψ Z - m)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ Z, |concMean ψ Z - m| ∂P := by
          refine integral_mono hint2.abs hint3 fun Z => ?_
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hG Z)
  calc |(∫ Z, G Z * ψ (Z ⟨k, hk⟩) ∂P) - m * ∫ Z, G Z ∂P|
      = |((∫ Z, G Z * ψ (Z ⟨k, hk⟩) ∂P) - ∫ Z, G Z * concMean ψ Z ∂P)
          + ((∫ Z, G Z * concMean ψ Z ∂P) - m * ∫ Z, G Z ∂P)| := by ring_nf
    _ ≤ |(∫ Z, G Z * ψ (Z ⟨k, hk⟩) ∂P) - ∫ Z, G Z * concMean ψ Z ∂P|
          + |(∫ Z, G Z * concMean ψ Z ∂P) - m * ∫ Z, G Z ∂P| := abs_add_le _ _
    _ ≤ 2 * (k : ℝ) / N + ∫ Z, |concMean ψ Z - m| ∂P := add_le_add h1 h2


/-- Products of one-particle test functions under a permutation-invariant probability law:
the expectation of `∏_{i<k} φ_i(Z_i)` is within `∑_{i<k} (2 i / N + ∫ |concMean φ_i - m_i|)`
of `∏_{i<k} m_i`. -/
theorem concw_products_bound {N : ℕ} (hN : 0 < N) (P : Measure (Config N))
    [IsProbabilityMeasure P] (hinv : ∀ σ : Equiv.Perm (Fin N), P.map (concPerm σ) = P)
    (φ : ℕ → Phase →ᵇ ℝ) (hφ : ∀ i, ‖φ i‖ ≤ 1) (m : ℕ → ℝ) (hm : ∀ i, |m i| ≤ 1) (k : ℕ) :
    ∀ hk : k ≤ N,
      |(∫ Z, ∏ i : Fin k, φ (i : ℕ) (Z (Fin.castLE hk i)) ∂P) - ∏ i : Fin k, m (i : ℕ)|
        ≤ ∑ i : Fin k, (2 * ((i : ℕ) : ℝ) / (N : ℝ) + ∫ Z, |concMean (φ (i : ℕ)) Z - m (i : ℕ)| ∂P) := by
  induction k with
  | zero => intro hk; simp
  | succ k ih =>
    intro hk
    have hk0 : k ≤ N := Nat.le_of_succ_le hk
    have hkN : k < N := hk
    let G : Config N → ℝ := fun Z => ∏ i : Fin k, φ (i : ℕ) (Z (Fin.castLE hk0 i))
    have hGc : Continuous G := continuous_finsetProd _ fun i _ =>
      (φ (i : ℕ)).continuous.comp (continuous_apply _)
    have hGb : ∀ Z, |G Z| ≤ 1 := fun Z => by
      show |∏ i : Fin k, φ (i : ℕ) (Z (Fin.castLE hk0 i))| ≤ 1
      rw [Finset.abs_prod]
      calc ∏ i : Fin k, |φ (i : ℕ) (Z (Fin.castLE hk0 i))|
          ≤ ∏ _i : Fin k, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
              (fun i _ => concw_abs_le_one (hφ _) _)
        _ = 1 := by simp
    have hGsym : ∀ σ : Equiv.Perm (Fin N), (∀ i : Fin N, (i : ℕ) < k → σ i = i) →
        ∀ Z, G (concPerm σ Z) = G Z := by
      intro σ hσ Z
      show (∏ i : Fin k, φ (i : ℕ) (concPerm σ Z (Fin.castLE hk0 i)))
        = ∏ i : Fin k, φ (i : ℕ) (Z (Fin.castLE hk0 i))
      refine Finset.prod_congr rfl fun i _ => ?_
      have hfix : σ (Fin.castLE hk0 i) = Fin.castLE hk0 i :=
        hσ _ (by rw [Fin.val_castLE]; exact i.isLt)
      show φ (i : ℕ) (Z (σ (Fin.castLE hk0 i))) = φ (i : ℕ) (Z (Fin.castLE hk0 i))
      rw [hfix]
    have hstep := concw_step hN P hinv hkN G hGc hGb hGsym (hφ k) (hm k)
    have hsplit : ∀ Z : Config N, ∏ i : Fin (k + 1), φ (i : ℕ) (Z (Fin.castLE hk i))
        = G Z * φ k (Z ⟨k, hkN⟩) := by
      intro Z
      rw [Fin.prod_univ_castSucc]
      rfl
    have hA : (∫ Z, ∏ i : Fin (k + 1), φ (i : ℕ) (Z (Fin.castLE hk i)) ∂P)
        = ∫ Z, G Z * φ k (Z ⟨k, hkN⟩) ∂P :=
      integral_congr_ae (Eventually.of_forall fun Z => hsplit Z)
    have hprod : ∏ i : Fin (k + 1), m (i : ℕ) = (∏ i : Fin k, m (i : ℕ)) * m k := by
      rw [Fin.prod_univ_castSucc]
      rfl
    have ih' := ih hk0
    have hsum : ∑ i : Fin (k + 1), (2 * ((i : ℕ) : ℝ) / (N : ℝ)
        + ∫ Z, |concMean (φ (i : ℕ)) Z - m (i : ℕ)| ∂P)
        = (∑ i : Fin k, (2 * ((i : ℕ) : ℝ) / (N : ℝ)
            + ∫ Z, |concMean (φ (i : ℕ)) Z - m (i : ℕ)| ∂P))
          + (2 * (k : ℝ) / (N : ℝ) + ∫ Z, |concMean (φ k) Z - m k| ∂P) := by
      rw [Fin.sum_univ_castSucc]
      simp
    rw [hsum, hA, hprod]
    set X := ∫ Z, G Z * φ k (Z ⟨k, hkN⟩) ∂P with hX
    set A := ∫ Z, G Z ∂P with hAdef
    set Pm := ∏ i : Fin k, m (i : ℕ) with hPm
    have hmk : |m k| ≤ 1 := hm k
    have hkey : X - Pm * m k = (X - m k * A) + m k * (A - Pm) := by ring
    have hmain : |X - Pm * m k| ≤ |X - m k * A| + |A - Pm| := by
      rw [hkey]
      calc |(X - m k * A) + m k * (A - Pm)| ≤ |X - m k * A| + |m k * (A - Pm)| := abs_add_le _ _
        _ = |X - m k * A| + |m k| * |A - Pm| := by rw [abs_mul]
        _ ≤ |X - m k * A| + |A - Pm| := by
          have := mul_le_of_le_one_left (abs_nonneg (A - Pm)) hmk
          linarith
    have hfin : |A - Pm| ≤ ∑ i : Fin k, (2 * ((i : ℕ) : ℝ) / (N : ℝ)
        + ∫ Z, |concMean (φ (i : ℕ)) Z - m (i : ℕ)| ∂P) := ih'
    have hst : |X - m k * A| ≤ 2 * (k : ℝ) / (N : ℝ) + ∫ Z, |concMean (φ k) Z - m k| ∂P := hstep
    calc |X - Pm * m k| ≤ |X - m k * A| + |A - Pm| := hmain
      _ ≤ (2 * (k : ℝ) / (N : ℝ) + ∫ Z, |concMean (φ k) Z - m k| ∂P)
          + ∑ i : Fin k, (2 * ((i : ℕ) : ℝ) / (N : ℝ)
            + ∫ Z, |concMean (φ (i : ℕ)) Z - m (i : ℕ)| ∂P) := add_le_add hst hfin
      _ = _ := by ring

end RieszChaos.ProofsB
