module

public import RieszChaos.ProofsB.Cut.PathTubeMarked
public import RieszChaos.ProofsB.Cut.TreeChargeRates
public import RieszChaos.ProofsB.Cut.TreeChargeIntegrated

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory Finset
open scoped ENNReal

set_option maxHeartbeats 750000 in
theorem cut_path_charge_marked_mass (D : CutTrial) (henv : cut_path_envelope_at D)
    (hloc : cut_path_local_at D)
    {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    ∀ f : Fin 64 → CutChargeIndex N,
      Pairwise (fun i j => Disjoint (cut_charge_marks (f i)) (cut_charge_marks (f j))) →
      (∫⁻ Z in cut_tri_good_marks D s N δ, ENNReal.ofReal (∏ t, cut_charge_piece D n s (f t) Z)
        ∂productLaw (D.F N) s N) ≤
      ENNReal.ofReal (C*(N:ℝ)^(η-192/100) * ∏ t, (((N:ℝ)^cut_charge_degree (f t))⁻¹)) := by
  classical
  let ε := η/320
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨δ,hδ,_,A,B,hA,hB,HM⟩ := cut_path_tube_marked D henv hloc hε hn 2
  let K := 1 + A.toReal + B.toReal
  let J : ℝ≥0∞ := (2*4^192)^(3*192)
  have hJ : J ≠ ⊤ := by unfold J; finiteness
  have hK : 1 ≤ K := le_add_of_nonneg_right ENNReal.toReal_nonneg |>.trans
    (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hKA : A ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_toReal hA]
    have hB₀ : 0 ≤ B.toReal := ENNReal.toReal_nonneg
    exact ENNReal.ofReal_le_ofReal (by dsimp [K]; linarith)
  have hKB : B ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_toReal hB]
    apply ENNReal.ofReal_le_ofReal
    have hA₀ : 0 ≤ A.toReal := ENNReal.toReal_nonneg
    dsimp [K]
    linarith
  refine ⟨δ,hδ,J.toReal*(5*K^5)^64,by positivity,?_⟩
  filter_upwards [HM,eventually_ge_atTop (1:ℕ)] with N HM hN
  intro s hs f hf
  let T := cut_charge_forest f hf
  let e := cut_charge_seed f
  let H := signH D.row N
  let R := signRstar D.row N
  let M := signM D.row N
  let G := cut_tri_good_marks D s N δ
  let μ := (productLaw (D.F N) s N).restrict G
  let X := ENNReal.ofReal ((N:ℝ)^ε)
  let Q (b : Bool) := if b then cut_tube_factor D.row N
    else ENNReal.ofReal (R^(1+(D.row.d:ℝ))) * ENNReal.ofReal M * ENNReal.ofReal M
  let tr (t : Fin 64) := decide ((f t).2.1.val.1 = (f t).2.2.val.1)
  let Z := ENNReal.ofReal (K^5) * X^5
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn0 : 0 < (N:ℝ) := zero_lt_one.trans_le hn'
  have hH : 0 ≤ H := (signH_pos D.row hN).le
  have hR : 0 ≤ R := (signRstar_pos D.row hN).le
  have hM : 0 ≤ M := by unfold M signM signm signB lengthScale; positivity
  have hX : 1 ≤ X := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hn' hε.le)
  have hE : Fintype.card (CutChargeEdges f) ≤ 192 := by
    have hL := Fintype.card_le_of_injective (Subtype.val : CutChargeLeaves f → Fin 64)
      Subtype.val_injective
    change Fintype.card (CutChargeLeaves f) ≤ 64 at hL
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  have hc := cut_tree_chart_uniform (CutChargeEdges f) (by norm_num : 2 ≤ 192) hE
  let : IsProbabilityMeasure (oneParticleMeasure (D.F N s)) :=
    D.prob N hN s (profileTimeInterval_subset hs)
  let : SFinite μ := by unfold μ productLaw productMeasure; infer_instance
  have hm (u : Fin 64 → ℝ) (hu : ∀ t, u t ∈ Ioc (20*signm D.row N) H) :
      (∫⁻ Z', cut_tube_active D n s T (cut_charge_time u) e Z' ∂μ) ≤
        J * ∏ t, Z * Q (tr t) := by
    have hu' (t : Fin 64) : u t ∈ Icc 0 H := ⟨(mul_nonneg (by norm_num)
      (signm_pos D.row hN).le).trans (hu t).1.le,(hu t).2⟩
    have htime (a : CutChargeEdges f) (t : ℝ) (ht : cut_charge_time u a = some t) :
        t ∈ Icc 0 H := by
      rcases a with ⟨b,c⟩|b
      · cases c
        · exact (Option.some.inj ht) ▸ hu' b
        · cases ht
      · cases ht
    refine (HM s hs (CutChargeEdges f) (CutChargeTriangle f) T (cut_charge_time u) htime e
      (fun t => cut_charge_root (f t)) (fun t => u t)
      (fun t => cut_charge_forest_root hf t) (cut_charge_seed_parent hf)
      (fun _ => rfl) (fun _ => rfl) (fun t => Ioc_subset_Icc_self (hu t))).trans ?_
    refine mul_le_mul' hc ?_
    have heB : (B * X^5 * cut_tube_factor D.row N)^Fintype.card (CutChargeTriangle f) =
        ∏ _ : CutChargeTriangle f, B * X^5 * cut_tube_factor D.row N := by simp
    rw [cut_charge_leaves_prod,heB,← Fintype.prod_subtype_mul_prod_subtype
      (fun t : Fin 64 => (f t).2.1.val.1 = (f t).2.2.val.1) (fun t => Z * Q (tr t))]
    conv_rhs => rw [mul_comm]
    apply mul_le_mul'
    · exact Finset.prod_le_prod fun t _ => by
        have ht : tr t = false := by simp [tr,t.property]
        simp only [cut_charge_time,cut_forest_rate,ht,Q,Bool.false_eq_true,ite_false]
        have hAX : A * X ≤ ENNReal.ofReal K * X := mul_le_mul' hKA le_rfl
        have hbase : 1 ≤ ENNReal.ofReal K * X :=
          one_le_mul_of_one_le_of_one_le (by simpa using ENNReal.ofReal_le_ofReal hK) hX
        have hPow : (A*X)^3 ≤ Z := by
          refine (pow_le_pow_left hAX 3).trans ((pow_le_pow_right₀ hbase (by norm_num : 3 ≤ 5)).trans_eq ?_)
          rw [mul_pow,← ENNReal.ofReal_pow hK0]
        refine le_trans (le_of_eq ?_) (mul_le_mul' hPow le_rfl)
        ring
    · apply Finset.prod_le_prod
      intro t _
      have ht : tr t = true := by simp [tr,t.property]
      simp only [ht,Q,ite_true,Z]
      exact mul_le_mul' (mul_le_mul' (hKB.trans (by
        rw [ENNReal.ofReal_pow hK0]
        simpa using pow_le_pow_right₀ (by simpa using ENNReal.ofReal_le_ofReal hK)
          (show 1 ≤ (5:ℕ) by norm_num))) le_rfl) le_rfl
  have hi := cut_charge_integrated D n N s hN hs f hf μ (J * ∏ t, Z * Q (tr t)) hm
  refine hi.trans ?_
  have he : ENNReal.ofReal ((N:ℝ)⁻¹)^64 *
      ((J * ∏ t, Z * Q (tr t)) * ENNReal.ofReal H^64) =
        J * ∏ t, Z * (ENNReal.ofReal ((N:ℝ)⁻¹) * ENNReal.ofReal H * Q (tr t)) := by
    simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    ac_rfl
  rw [he]
  have hp (t : Fin 64) : ENNReal.ofReal ((N:ℝ)⁻¹) * ENNReal.ofReal H * Q (tr t) ≤
      ENNReal.ofReal (5 * (N:ℝ)^(-3/100:ℝ) * (((N:ℝ)^cut_charge_degree (f t))⁻¹)) := by
    have hb := cut_charge_seed_rate D.row D.hrow hN (tr t)
    have htri : 0 ≤ cut_tri_scale D.row N := by
      have hb := signB_pos D.row hN
      have hm := signm_pos D.row hN
      have hθ := predictionTheta_pos D.row hN hb
      unfold cut_tri_scale
      positivity
    have hd : cut_charge_degree (f t) = if tr t then 3 else 4 := by
      unfold tr cut_charge_degree
      simp
    rw [hd]
    have hv := ENNReal.ofReal_le_ofReal hb
    cases ht : tr t <;>
      simpa (disch := positivity) [ht,Q,cut_tube_factor,ENNReal.ofReal_mul, H,R,M, htri,
        mul_assoc] using hv
  refine le_trans (mul_le_mul' le_rfl (Finset.prod_le_prod fun t _ => mul_le_mul' le_rfl (hp t))) ?_
  have heq (t : Fin 64) : Z * ENNReal.ofReal (5*(N:ℝ)^(-3/100:ℝ) *
      (((N:ℝ)^cut_charge_degree (f t))⁻¹)) =
      ENNReal.ofReal ((5*K^5)*((N:ℝ)^(ε-3/500))^5 *
        (((N:ℝ)^cut_charge_degree (f t))⁻¹)) := by
    have hpow : ((N:ℝ)^(ε-3/500))^5 = ((N:ℝ)^ε)^5*(N:ℝ)^(-3/100:ℝ) := by
      rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_mul_natCast hn0.le,← Real.rpow_add hn0]
      congr 1
      push_cast
      ring
    rw [hpow]
    dsimp only [Z,X]
    simp (disch := positivity) only [ENNReal.ofReal_mul,ENNReal.ofReal_pow]
    ring
  simp_rw [heq]
  conv_lhs =>
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
      ← ENNReal.ofReal_toReal hJ,← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hh : (((N:ℝ)^(ε-3/500))^5)^64 = (N:ℝ)^(η-192/100) := by
    rw [← pow_mul,← Real.rpow_mul_natCast hn0.le]
    congr 1
    dsimp [ε]
    push_cast
    ring
  rw [hh]
  simp only [mul_pow,mul_assoc,le_refl]

end RieszChaos.ProofsB
