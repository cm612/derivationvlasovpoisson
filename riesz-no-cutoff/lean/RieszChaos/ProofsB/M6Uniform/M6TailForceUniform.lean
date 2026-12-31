module

public import RieszChaos.ProofsB.S11.M2.M2TailForce
public import RieszChaos.ProofsB.M6Uniform.M6KernelUniform
public import RieszChaos.ProofsB.M6Uniform.M6RowSumsUniform

/-!
# m6: uniform-in-`s` mean-row tail estimates for a single-mark bare force

Uniform-in-`s` form of `m2_integral_forceTail_le`, using the uniform
`wbpKPair` and `tailOne` bounds.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11M6

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.S11.M2

/-- The bare force vector directed at a fixed mark `r`. -/
noncomputable def m2ForceDirected (α : ℝ) (N : ℕ) (r : Fin N)
    (Z : Config N) : Fin N → ℝ :=
  fun p => (1 / (N : ℝ)) * wbpKPair α (Z p) (Z r)

lemma m2ForceVI_eq_directed (α : ℝ) (N : ℕ) (i : Fin N) (Z : Config N) :
    m2ForceVI α N i Z = m2ForceDirected α N i Z := rfl

lemma m2ForceVJ_eq_directed (α : ℝ) (N : ℕ) (j : Fin N) (Z : Config N) :
    m2ForceVJ α N j Z = m2ForceDirected α N j Z := rfl

lemma m2_B1B0pow_basis_indep_of_not_mem
    {N : ℕ} (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ)
    (I : Finset (Fin N)) (t : ℕ) {r : Fin N} (hr : r ∉ I)
    (W : Config N) (z : Phase) {k p : Fin N} (hk : k ∈ I) (hp : p ∈ I) :
    predictionBStar
        (predictionJMatrix row N (signBPrime row N) Φ s (Function.update W r z)) I
        (predictionBStarPow
          (predictionJMatrix row N (signB row N) Φ s (Function.update W r z)) I
          t (fun q => if q = p then (1 : ℝ) else 0)) k =
      predictionBStar
        (predictionJMatrix row N (signBPrime row N) Φ s W) I
        (predictionBStarPow
          (predictionJMatrix row N (signB row N) Φ s W) I
          t (fun q => if q = p then (1 : ℝ) else 0)) k := by
  classical
  set J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z a b => predictionJMatrix row N (signB row N) Φ s Z a b
  set J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z a b => predictionJMatrix row N (signBPrime row N) Φ s Z a b
  have hJ0 : ∀ a b, a ∈ I → b ∈ I → J0 (Function.update W r z) a b = J0 W a b := by
    intro a b ha hb
    exact m2_predictionJMatrix_update_of_ne row (signB row N) Φ s r W z
      (fun h => hr (h ▸ ha)) (fun h => hr (h ▸ hb))
  have hJ1 : ∀ a b, a ∈ I → b ∈ I → J1 (Function.update W r z) a b = J1 W a b := by
    intro a b ha hb
    exact m2_predictionJMatrix_update_of_ne row (signBPrime row N) Φ s r W z
      (fun h => hr (h ▸ ha)) (fun h => hr (h ▸ hb))
  let vC : Config N → Fin N → ℝ := fun _ q => if q = p then (1 : ℝ) else 0
  have hv : ∀ q, q ∈ I → vC (Function.update W r z) q = vC W q := fun _ _ => rfl
  let vPow : Config N → Fin N → ℝ := fun Z q =>
    predictionBStarPow (J0 Z) I t (vC Z) q
  have hvPow : ∀ q, q ∈ I → vPow (Function.update W r z) q = vPow W q :=
    fun q hq => m2_predictionBStarPow_update_of_ne W z hJ0 hv t q hq
  exact m2_predictionBStar_update_of_ne (I := I) (j := r) W z hJ1 hvPow hk

lemma m2_tailOne_indep_of_not_mem
    {N : ℕ} (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ)
    (I : Finset (Fin N)) (t : ℕ) {r : Fin N} (hr : r ∉ I)
    (W : Config N) (z : Phase) :
    (∑ k ∈ I, predictionBStar
        (predictionJMatrix row N (signBPrime row N) Φ s (Function.update W r z)) I
        (predictionBStarPow
          (predictionJMatrix row N (signB row N) Φ s (Function.update W r z)) I
          t (fun _ => (1 : ℝ))) k) =
      ∑ k ∈ I, predictionBStar
        (predictionJMatrix row N (signBPrime row N) Φ s W) I
        (predictionBStarPow
          (predictionJMatrix row N (signB row N) Φ s W) I
          t (fun _ => (1 : ℝ))) k := by
  classical
  set J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z a b => predictionJMatrix row N (signB row N) Φ s Z a b
  set J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z a b => predictionJMatrix row N (signBPrime row N) Φ s Z a b
  have hJ0 : ∀ a b, a ∈ I → b ∈ I → J0 (Function.update W r z) a b = J0 W a b := by
    intro a b ha hb
    exact m2_predictionJMatrix_update_of_ne row (signB row N) Φ s r W z
      (fun h => hr (h ▸ ha)) (fun h => hr (h ▸ hb))
  have hJ1 : ∀ a b, a ∈ I → b ∈ I → J1 (Function.update W r z) a b = J1 W a b := by
    intro a b ha hb
    exact m2_predictionJMatrix_update_of_ne row (signBPrime row N) Φ s r W z
      (fun h => hr (h ▸ ha)) (fun h => hr (h ▸ hb))
  let vC : Config N → Fin N → ℝ := fun _ _ => (1 : ℝ)
  have hv : ∀ q, q ∈ I → vC (Function.update W r z) q = vC W q := fun _ _ => rfl
  let vPow : Config N → Fin N → ℝ := fun Z q =>
    predictionBStarPow (J0 Z) I t (vC Z) q
  have hvPow : ∀ q, q ∈ I → vPow (Function.update W r z) q = vPow W q :=
    fun q hq => m2_predictionBStarPow_update_of_ne W z hJ0 hv t q hq
  refine Finset.sum_congr rfl fun k hk => ?_
  exact m2_predictionBStar_update_of_ne (I := I) (j := r) W z hJ1 hvPow hk

/-- Generic tail mean bound for the bare force directed at a mark `r` outside
the row index set `I`. -/
theorem m6_integral_forceTail_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ}
    (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (a b r : Fin N), a ≠ b → r ∉ predictionIndexSet a b →
        Integrable (fun Z : Config N =>
            predictionRowMean (predictionIndexSet a b)
              (fun k => predictionBStar
                (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
                (predictionIndexSet a b)
                (predictionBStarPow
                  (predictionJMatrix row N (signB row N) flow.Φ s Z)
                  (predictionIndexSet a b) (n - 1)
                  (m2ForceDirected α N r Z)) k))
          (productLaw f s N) ∧
        (∫ Z : Config N,
            predictionRowMean (predictionIndexSet a b)
              (fun k => predictionBStar
                (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
                (predictionIndexSet a b)
                (predictionBStarPow
                  (predictionJMatrix row N (signB row N) flow.Φ s Z)
                  (predictionIndexSet a b) (n - 1)
                  (m2ForceDirected α N r Z)) k)
          ∂(productLaw f s N)) ≤
          C * (N : ℝ) ^ η * (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ) := by
  intro η hη
  obtain ⟨Kr, hKr0, hKr⟩ := m6_integral_wbpKPair_bound (T := T) hbase hα
  obtain ⟨Ctail, hCtail0, hevTail⟩ :=
    m6_integral_tailOne_le (T := T) hbase hframe hχ hrow hα hd
  refine ⟨Kr * Ctail, mul_nonneg hKr0 hCtail0, ?_⟩
  filter_upwards [hevTail, eventually_ge_atTop (1 : ℕ)] with N hTailN hN
  intro s hs a b r hab hrI
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hμprob : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
    isProbabilityMeasure_oneParticleMeasure_of_base hbase hframe hs
  have hprob : IsProbabilityMeasure (productLaw f s N) := by
    haveI : IsProbabilityMeasure (vlasovMeasure f s) := by
      simpa [vlasovMeasure, oneParticleMeasure] using hμprob
    rw [productLaw_eq_pi]; infer_instance
  set I := predictionIndexSet a b
  set J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z
  set J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let htail : Config N → ℝ := fun Z =>
    ∑ k ∈ I, predictionBStar (J1 Z) I
      (predictionBStarPow (J0 Z) I (n - 1) (fun _ => (1 : ℝ))) k
  let F : Config N → ℝ := fun Z =>
    predictionRowMean I (fun k => predictionBStar (J1 Z) I
      (predictionBStarPow (J0 Z) I (n - 1) (m2ForceDirected α N r Z)) k)
  have htail_meas : Measurable htail := by
    have hJ0meas : ∀ u v, Measurable (fun Z : Config N => J0 Z u v) := fun u v =>
      measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) u v
    have hJ1meas : ∀ u v, Measurable (fun Z : Config N => J1 Z u v) := fun u v =>
      measurable_predictionJMatrix_entry flow s row N hN (signBPrime_pos' row hN) u v
    have hpowMeas : ∀ q, Measurable (fun Z : Config N =>
        predictionBStarPow (J0 Z) I (n - 1) (fun _ => (1 : ℝ)) q) :=
      m2_measurable_BStarPow (I := I) (J := J0) (v := fun _ _ => (1 : ℝ))
        hJ0meas (fun _ => measurable_const) (n - 1)
    refine Finset.measurable_sum _ fun k _ => ?_
    exact m2_measurable_BStar (I := I) (J := J1)
      (v := fun Z q => predictionBStarPow (J0 Z) I (n - 1) (fun _ => (1 : ℝ)) q)
      hJ1meas hpowMeas k
  have htail_ind : ∀ W z, htail (Function.update W r z) = htail W := by
    intro W z
    exact m2_tailOne_indep_of_not_mem row flow.Φ s I (n - 1) hrI W z
  have htail_nn : ∀ Z, 0 ≤ htail Z := by
    intro Z
    refine Finset.sum_nonneg fun k hk => ?_
    have hJ0nn : ∀ u v, u ∈ I → v ∈ I → 0 ≤ J0 Z u v := fun u v _ _ =>
      RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s u v Z
    have hJ1nn : ∀ u v, u ∈ I → v ∈ I → 0 ≤ J1 Z u v := fun u v _ _ =>
      RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s u v Z
    exact predictionBStar_nonneg hJ1nn
      (fun p hp => predictionBStarPow_nonneg hJ0nn (fun q _ => zero_le_one) (n - 1) p hp) k hk
  have htail_data := hTailN s hs a b hab
  have htail_int : Integrable htail (productLaw f s N) := htail_data.1
  have htail_bound : (∫ Z : Config N, htail Z ∂(productLaw f s N)) ≤
      Ctail * (N : ℝ) ^ (1 + predictionA1 row + predictionKappa) := htail_data.2
  -- measurability of the force vector
  have hforce_meas : ∀ p : Fin N, Measurable (fun Z : Config N =>
      m2ForceDirected α N r Z p) := by
    intro p
    have hpair : Measurable (fun Z : Config N => (Z p, Z r)) :=
      (measurable_pi_apply p).prodMk (measurable_pi_apply r)
    have hK := (measurable_wbpKPair_uncurry α).comp hpair
    exact measurable_const.mul hK
  have hJ0meas : ∀ u v, Measurable (fun Z : Config N => J0 Z u v) := fun u v =>
    measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) u v
  have hJ1meas : ∀ u v, Measurable (fun Z : Config N => J1 Z u v) := fun u v =>
    measurable_predictionJMatrix_entry flow s row N hN (signBPrime_pos' row hN) u v
  have hpowF_meas : ∀ q, Measurable (fun Z : Config N =>
      predictionBStarPow (J0 Z) I (n - 1) (m2ForceDirected α N r Z) q) :=
    m2_measurable_BStarPow (I := I) (J := J0) (v := fun Z p => m2ForceDirected α N r Z p)
      hJ0meas hforce_meas (n - 1)
  have hF_meas : Measurable F := by
    have hB1 : ∀ k, Measurable (fun Z : Config N =>
        predictionBStar (J1 Z) I
          (predictionBStarPow (J0 Z) I (n - 1) (m2ForceDirected α N r Z)) k) := fun k =>
      m2_measurable_BStar (I := I) (J := J1)
        (v := fun Z q => predictionBStarPow (J0 Z) I (n - 1) (m2ForceDirected α N r Z) q)
        hJ1meas hpowF_meas k
    have hsum := Finset.measurable_sum I fun k _ => hB1 k
    exact measurable_const.mul hsum
  have hF_nn : ∀ Z, 0 ≤ F Z := by
    intro Z
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk => ?_)
    have hJ0nn : ∀ u v, u ∈ I → v ∈ I → 0 ≤ J0 Z u v := fun u v _ _ =>
      RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s u v Z
    have hJ1nn : ∀ u v, u ∈ I → v ∈ I → 0 ≤ J1 Z u v := fun u v _ _ =>
      RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s u v Z
    have hfnn : ∀ p, 0 ≤ m2ForceDirected α N r Z p := fun p => by
      unfold m2ForceDirected wbpKPair; positivity
    exact predictionBStar_nonneg hJ1nn
      (fun p hp => predictionBStarPow_nonneg hJ0nn (fun q _ => hfnn q) (n - 1) p hp) k hk
  -- coefficient matrix of `B_1^*(B_0^*)^{n-1}`
  let A : Config N → Fin N → Fin N → ℝ := fun Z k p =>
    predictionBStar (J1 Z) I (predictionBStarPow (J0 Z) I (n - 1)
      (fun q => if q = p then (1 : ℝ) else 0)) k
  have hA_nn : ∀ W k p, k ∈ I → p ∈ I → 0 ≤ A W k p := by
    intro W k p hk hp
    have hJ0nn : ∀ u v, u ∈ I → v ∈ I → 0 ≤ J0 W u v := fun u v _ _ =>
      RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s u v W
    have hJ1nn : ∀ u v, u ∈ I → v ∈ I → 0 ≤ J1 W u v := fun u v _ _ =>
      RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s u v W
    exact predictionBStar_nonneg hJ1nn
      (fun q hq => predictionBStarPow_nonneg hJ0nn
        (fun u hu => by split_ifs <;> norm_num) (n - 1) q hq) k hk
  have hF_update_eq : ∀ (W : Config N) (z : Phase),
      F (Function.update W r z) =
        (1 / (N : ℝ) ^ 2) * ∑ k ∈ I, ∑ p ∈ I,
          A W k p * wbpKPair α (W p) z := by
    intro W z
    have hinner : ∀ k, k ∈ I →
        predictionBStar (J1 (Function.update W r z)) I
          (predictionBStarPow (J0 (Function.update W r z)) I (n - 1)
            (m2ForceDirected α N r (Function.update W r z))) k =
          (1 / (N : ℝ)) * ∑ p ∈ I,
            A W k p * wbpKPair α (W p) z := by
      intro k hk
      rw [m2_B1B0pow_basis_expand (J0 (Function.update W r z))
        (J1 (Function.update W r z)) I (n - 1)
        (m2ForceDirected α N r (Function.update W r z)) k]
      calc ∑ p : Fin N, m2ForceDirected α N r (Function.update W r z) p *
            predictionBStar (J1 (Function.update W r z)) I
              (predictionBStarPow (J0 (Function.update W r z)) I (n - 1)
                (fun q => if q = p then (1 : ℝ) else 0)) k
          = ∑ p ∈ I, m2ForceDirected α N r (Function.update W r z) p *
              predictionBStar (J1 (Function.update W r z)) I
                (predictionBStarPow (J0 (Function.update W r z)) I (n - 1)
                  (fun q => if q = p then (1 : ℝ) else 0)) k := by
            refine (Finset.sum_subset (Finset.subset_univ I) ?_).symm
            intro p _ hp
            rw [m2_B1B0pow_basis_zero_of_not_mem (J0 (Function.update W r z))
              (J1 (Function.update W r z)) I (n - 1) hp hk]
            ring
        _ = ∑ p ∈ I, ((1 / (N : ℝ)) * A W k p * wbpKPair α (W p) z) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpr : p ≠ r := fun h => hrI (h ▸ hp)
            have hforce : m2ForceDirected α N r (Function.update W r z) p =
                (1 / (N : ℝ)) * wbpKPair α (W p) z := by
              unfold m2ForceDirected
              rw [Function.update_of_ne hpr, Function.update_self]
            have hAeq := m2_B1B0pow_basis_indep_of_not_mem row flow.Φ s I (n - 1)
              hrI W z hk hp
            change m2ForceDirected α N r (Function.update W r z) p * A (Function.update W r z) k p = _
            rw [hforce]
            change ((1 / (N : ℝ)) * wbpKPair α (W p) z) *
              (predictionBStar (J1 (Function.update W r z)) I
                (predictionBStarPow (J0 (Function.update W r z)) I (n - 1)
                  (fun q => if q = p then (1 : ℝ) else 0)) k) = _
            rw [hAeq]
            ring
        _ = (1 / (N : ℝ)) * ∑ p ∈ I, A W k p * wbpKPair α (W p) z := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by ring
    unfold F predictionRowMean
    dsimp only
    calc (1 / (N : ℝ)) * ∑ k ∈ I,
          predictionBStar (J1 (Function.update W r z)) I
            (predictionBStarPow (J0 (Function.update W r z)) I (n - 1)
              (m2ForceDirected α N r (Function.update W r z))) k
        = (1 / (N : ℝ)) * ∑ k ∈ I, ((1 / (N : ℝ)) * ∑ p ∈ I,
            A W k p * wbpKPair α (W p) z) := by
          congr 1
          exact Finset.sum_congr rfl fun k hk => hinner k hk
      _ = (1 / (N : ℝ) ^ 2) * ∑ k ∈ I, ∑ p ∈ I,
            A W k p * wbpKPair α (W p) z := by
          rw [← Finset.mul_sum]
          have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
          field_simp [hNne]
  let κ : Config N → Phase → ℝ := fun W z => F (Function.update W r z)
  have hκ_eq : ∀ W z, κ W z = (1 / (N : ℝ) ^ 2) * ∑ k ∈ I, ∑ p ∈ I,
      A W k p * wbpKPair α (W p) z := fun W z => hF_update_eq W z
  have hκ_int : ∀ W, Integrable (κ W) (oneParticleMeasure (f s)) := by
    intro W
    have heq : (fun z : Phase => κ W z) = fun z => (1 / (N : ℝ) ^ 2) *
        ∑ k ∈ I, ∑ p ∈ I, A W k p * wbpKPair α (W p) z :=
      funext (hκ_eq W)
    change Integrable (fun z : Phase => κ W z) (oneParticleMeasure (f s))
    rw [heq]
    refine Integrable.const_mul ?_ _
    refine integrable_finset_sum' I fun k _ => ?_
    refine integrable_finset_sum' I fun p _ => ?_
    exact (hKr s hs (W p)).1.const_mul _
  have hκ_nn : ∀ W z, 0 ≤ κ W z := fun W z => hF_nn _
  have hκ_bound : ∀ W, (∫ z : Phase, κ W z ∂(oneParticleMeasure (f s))) ≤
      (Kr / (N : ℝ) ^ 2) * htail W := by
    intro W
    rw [show (fun z : Phase => κ W z) = fun z => (1 / (N : ℝ) ^ 2) *
        ∑ k ∈ I, ∑ p ∈ I, A W k p * wbpKPair α (W p) z from funext (hκ_eq W)]
    rw [integral_const_mul]
    have hint_kp : ∀ k ∈ I, Integrable (fun z : Phase =>
        ∑ p ∈ I, A W k p * wbpKPair α (W p) z) (oneParticleMeasure (f s)) := by
      intro k hk
      exact integrable_finset_sum' I fun p _ => (hKr s hs (W p)).1.const_mul _
    have hIntEq : (∫ z : Phase, ∑ k ∈ I, ∑ p ∈ I, A W k p * wbpKPair α (W p) z
          ∂(oneParticleMeasure (f s))) =
        ∑ k ∈ I, ∑ p ∈ I, A W k p * ∫ z : Phase, wbpKPair α (W p) z
          ∂(oneParticleMeasure (f s)) := by
      rw [integral_finsetSum I hint_kp]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [integral_finsetSum I (fun p _ => (hKr s hs (W p)).1.const_mul _)]
      refine Finset.sum_congr rfl fun p _ => ?_
      exact integral_const_mul _ _
    rw [hIntEq]
    have hInt_le : (∑ k ∈ I, ∑ p ∈ I, A W k p * ∫ z : Phase, wbpKPair α (W p) z
          ∂(oneParticleMeasure (f s))) ≤
        Kr * ∑ k ∈ I, ∑ p ∈ I, A W k p := by
      have h1 : ∀ k ∈ I, ∑ p ∈ I, A W k p * ∫ z : Phase, wbpKPair α (W p) z
            ∂(oneParticleMeasure (f s)) ≤
          Kr * ∑ p ∈ I, A W k p := by
        intro k hk
        calc ∑ p ∈ I, A W k p * ∫ z : Phase, wbpKPair α (W p) z
              ∂(oneParticleMeasure (f s))
            ≤ ∑ p ∈ I, A W k p * Kr := by
              refine Finset.sum_le_sum fun p hp => ?_
              exact mul_le_mul_of_nonneg_left (hKr s hs (W p)).2 (hA_nn W k p hk hp)
          _ = Kr * ∑ p ∈ I, A W k p := by rw [← Finset.sum_mul, mul_comm]
      calc ∑ k ∈ I, ∑ p ∈ I, A W k p * ∫ z : Phase, wbpKPair α (W p) z
            ∂(oneParticleMeasure (f s))
          ≤ ∑ k ∈ I, Kr * ∑ p ∈ I, A W k p := Finset.sum_le_sum h1
        _ = Kr * ∑ k ∈ I, ∑ p ∈ I, A W k p := by rw [Finset.mul_sum]
    have hA_sum : ∀ k, k ∈ I → ∑ p ∈ I, A W k p =
        predictionBStar (J1 W) I
          (predictionBStarPow (J0 W) I (n - 1) (fun _ => (1 : ℝ))) k := by
      intro k hk
      rw [m2_B1B0pow_basis_expand (J0 W) (J1 W) I (n - 1) (fun _ => (1 : ℝ)) k]
      have hdrop : (∑ p : Fin N, A W k p) = ∑ p ∈ I, A W k p := by
        refine Eq.symm ?_
        refine Finset.sum_subset (s₁ := I) (s₂ := Finset.univ)
          (f := fun p => A W k p) (Finset.subset_univ I) ?_
        intro p _ hp
        exact m2_B1B0pow_basis_zero_of_not_mem (J0 W) (J1 W) I (n - 1) hp hk
      simpa only [A, one_mul] using hdrop.symm
    have hdouble : ∑ k ∈ I, ∑ p ∈ I, A W k p = htail W := by
      dsimp [htail]
      exact Finset.sum_congr rfl fun k hk => hA_sum k hk
    calc (1 / (N : ℝ) ^ 2) * (∑ k ∈ I, ∑ p ∈ I, A W k p *
            ∫ z : Phase, wbpKPair α (W p) z ∂(oneParticleMeasure (f s)))
          ≤ (1 / (N : ℝ) ^ 2) * (Kr * ∑ k ∈ I, ∑ p ∈ I, A W k p) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact hInt_le
      _ = (Kr / (N : ℝ) ^ 2) * htail W := by
            rw [hdouble]
            have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
            field_simp [hNne]
  have hmain := fiber_bound_mul (i := r) hμprob
    (g := fun _ => (1 : ℝ)) (F := F) (κ := κ)
    (h := htail) (B := Kr / (N : ℝ) ^ 2)
    (by positivity) measurable_const (fun W z => rfl) (fun Z => zero_le_one)
    htail_meas htail_ind htail_nn (by simpa [mul_one] using htail_int)
    hF_meas hF_nn (fun W z => by dsimp [κ]; rw [mul_one])
    hκ_nn hκ_int hκ_bound
  refine ⟨hmain.1, ?_⟩
  have hle := hmain.2
  simp only [mul_one] at hle
  have hB : (Kr / (N : ℝ) ^ 2) * (∫ Z : Config N, htail Z ∂(productLaw f s N)) ≤
      Kr * Ctail * (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ) := by
    calc (Kr / (N : ℝ) ^ 2) * (∫ Z : Config N, htail Z ∂(productLaw f s N))
        ≤ (Kr / (N : ℝ) ^ 2) * (Ctail * (N : ℝ) ^ (1 + predictionA1 row + predictionKappa)) :=
          mul_le_mul_of_nonneg_left htail_bound (by positivity)
      _ = Kr * Ctail * (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ) := by
          have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
          have hsplit : (N : ℝ) ^ (1 + predictionA1 row + predictionKappa) =
              (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (predictionA1 row + predictionKappa) := by
            rw [show (1 : ℝ) + predictionA1 row + predictionKappa =
              1 + (predictionA1 row + predictionKappa) by ring, Real.rpow_add hNpos]
          rw [hsplit, Real.rpow_one]
          field_simp [hNne]
  have hNeta : (1 : ℝ) ≤ (N : ℝ) ^ η :=
    Real.one_le_rpow (by exact_mod_cast hN) hη.le
  have hbase_nn : 0 ≤ Kr * Ctail * (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ) := by
    have := Real.rpow_nonneg hNpos.le (predictionA1 row + predictionKappa)
    positivity
  calc (∫ Z : Config N, F Z ∂(productLaw f s N))
      ≤ (Kr / (N : ℝ) ^ 2) * (∫ Z : Config N, htail Z ∂(productLaw f s N)) := hle
    _ ≤ Kr * Ctail * (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ) := hB
    _ = (Kr * Ctail * (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ)) * 1 := by ring
    _ ≤ (Kr * Ctail * (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ)) * (N : ℝ) ^ η :=
        mul_le_mul_of_nonneg_left hNeta hbase_nn
    _ = Kr * Ctail * (N : ℝ) ^ η * (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ) := by
        ring

end RieszChaos.ProofsB.S11M6
