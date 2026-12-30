module

public import RieszChaos.ProofsB.S5.Additive.AdditiveTrpred
public import RieszChaos.ProofsB.S10.AllR.S10AllRCoreCore
public import RieszChaos.ProofsB.S10.AllR.S10AllRMeas
public import RieszChaos.ProofsB.S10.S10RowWbpAux
public import RieszChaos.ProofsB.S4.S4GoodMeas
public import RieszChaos.ProofsB.S11Defs

/-!
# Downstream scale audit for the additive S5 remainders

This file records the deterministic and moment bounds which decide which
bounds on the initial remainders `Rdelta`, `Rtau` are sufficient for the
S10 row and S11 weighted estimates:

* on `PredictionGood`, the propagated background remainder
  `B_1^* (B_0^*)^{n-1} R` is at most
  `2 * (K C target_1) * (2 K C target_0)^{n-1} * ∑ R`;
* the velocity remainder `R_k = C (1 + |v_k|)` has a uniform `L¹`
  product-law moment `≤ M (N + ∑ |v_k|)` with `M` depending only on the
  profile, hence `∫ ∑ R ≤ M C N` (the crude `L¹` moment is enough);
* the tested remainder is `rowJ^n Rtau`, and under the existing tail
  condition `C0' rowJ^n ≤ N^{-100}` it is at most
  `(N^{-100} / C0') Rtau`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

/-! ## Deterministic propagation of the background remainder -/

/-- Row-sum propagation of a nonnegative remainder vector: if both
`B_0^*` and `B_1^*` have row sums at most `rho0`, `rho1`, then
`B_1^* (B_0^*)^r R ≤ 2 rho1 (2 rho0)^r ∑ R`. -/
lemma propagatedRemainder_le_sum
    {N : ℕ} {J0 J1 : Fin N → Fin N → ℝ} {I : Finset (Fin N)}
    (hJ0 : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J0 k p)
    (hJ1 : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J1 k p)
    {rho0 rho1 : ℝ} (hrho0 : 0 ≤ rho0) (_hrho1 : 0 ≤ rho1)
    (hrow0 : ∀ k ∈ I, predictionRowSum J0 I k ≤ rho0)
    (hrow1 : ∀ k ∈ I, predictionRowSum J1 I k ≤ rho1)
    {R : Fin N → ℝ} (hR : ∀ p ∈ I, 0 ≤ R p) (r : ℕ)
    {k : Fin N} (hk : k ∈ I) :
    predictionBStar J1 I (predictionBStarPow J0 I r R) k ≤
      2 * rho1 * (2 * rho0) ^ r * (∑ p ∈ I, R p) := by
  classical
  let S := ∑ p ∈ I, R p
  have hS0 : 0 ≤ S := Finset.sum_nonneg hR
  have hRle : ∀ p ∈ I, R p ≤ S := fun p hp =>
    Finset.single_le_sum (f := R) (fun q hq => hR q hq) hp
  have hpow := predictionBStarPow_sup_bound hJ0 hrho0 hS0 hrow0 hR hRle r
  have hstep : predictionBStar J1 I (predictionBStarPow J0 I r R) k ≤
      ∑ p ∈ I, J1 k p * (2 * ((2 * rho0) ^ r * S)) := by
    unfold predictionBStar
    refine Finset.sum_le_sum fun p hp => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hJ1 k p hk hp)
    have hk' := hpow k hk
    have hp' := hpow p hp
    linarith
  have hsum : ∑ p ∈ I, J1 k p * (2 * ((2 * rho0) ^ r * S)) =
      predictionRowSum J1 I k * (2 * ((2 * rho0) ^ r * S)) := by
    unfold predictionRowSum
    rw [Finset.sum_mul]
  have hrowb := mul_le_mul_of_nonneg_right (hrow1 k hk)
    (by positivity : 0 ≤ 2 * ((2 * rho0) ^ r * S))
  calc predictionBStar J1 I (predictionBStarPow J0 I r R) k
      ≤ ∑ p ∈ I, J1 k p * (2 * ((2 * rho0) ^ r * S)) := hstep
    _ = predictionRowSum J1 I k * (2 * ((2 * rho0) ^ r * S)) := hsum
    _ ≤ rho1 * (2 * ((2 * rho0) ^ r * S)) := hrowb
    _ = 2 * rho1 * (2 * rho0) ^ r * S := by ring

/-- Good-event deterministic bound for the propagated background remainder,
with the exact `eq:good` row constants.  Only `J^l ≤ K H^l` (`S9JInput`)
and `PredictionGood` are used; no velocity or `|Δ|` lower bound is assumed. -/
theorem propagatedRemainder_good_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N}
    {Z : Config N} {C K : ℝ} (hC : 0 ≤ C) (hK0 : 0 ≤ K)
    (hgood : PredictionGood C α T f χ flow s N Z)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (n : ℕ) (hn : 2 ≤ n)
    (hKH : ∀ (lval : ℝ), IsS2Radius row N lval → ∀ k p : Fin N,
      RieszChaos.ProofsB.S10.predictionJ row N lval flow.Φ s k p Z ≤
        K * predictionH row N lval flow.Φ s k p Z)
    (R : Fin N → ℝ) (hR : ∀ p ∈ predictionIndexSet i j, 0 ≤ R p)
    {k : Fin N} (hk : k ∈ predictionIndexSet i j) :
    predictionBStar
        (fun k p => RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s k p Z)
        (predictionIndexSet i j)
        (predictionBStarPow
          (fun k p => RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s k p Z)
          (predictionIndexSet i j) (n - 1) R) k ≤
      2 * (K * (C * predictionTarget row N 1)) *
        (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1) *
          (∑ p ∈ predictionIndexSet i j, R p) := by
  let I := predictionIndexSet i j
  have hrow0 : ∀ k ∈ I,
      predictionRowSum (fun k p => RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s k p Z) I k ≤
        K * (C * predictionTarget row N 0) := by
    rcases isSignScaleRow_iff_exists.mp hrow with ⟨r, rfl⟩
    have hKH0 : ∀ k p : Fin N,
        RieszChaos.ProofsB.S10.predictionJ (signRowOf r) N (predictionRadii (signRowOf r) N 0) flow.Φ s k p Z ≤
          K * predictionH (signRowOf r) N (predictionRadii (signRowOf r) N 0)
            flow.Φ s k p Z := by
      intro k' p'
      exact hKH (predictionRadii (signRowOf r) N 0)
        ((isS2Radius_iff_exists_fin2 _ N _).mpr ⟨0, rfl⟩) k' p'
    have h := predictionRowSum_J_le_good (Cg := C) (K := K) hC hK0 hgood hrow hN rfl 0 hKH0 i j
    intro k hk
    have hk' := h k hk
    simpa [I, predictionRadii_zero, predictionRowSum, predictionJMatrix] using hk'
  have hrow1 : ∀ k ∈ I,
      predictionRowSum (fun k p => RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s k p Z) I k ≤
        K * (C * predictionTarget row N 1) := by
    rcases isSignScaleRow_iff_exists.mp hrow with ⟨r, rfl⟩
    have hKH1 : ∀ k p : Fin N,
        RieszChaos.ProofsB.S10.predictionJ (signRowOf r) N (predictionRadii (signRowOf r) N 1) flow.Φ s k p Z ≤
          K * predictionH (signRowOf r) N (predictionRadii (signRowOf r) N 1)
            flow.Φ s k p Z := by
      intro k' p'
      exact hKH (predictionRadii (signRowOf r) N 1)
        ((isS2Radius_iff_exists_fin2 _ N _).mpr ⟨1, rfl⟩) k' p'
    have h := predictionRowSum_J_le_good (Cg := C) (K := K) hC hK0 hgood hrow hN rfl 1 hKH1 i j
    intro k hk
    have hk' := h k hk
    simpa [I, predictionRadii_one, predictionRowSum, predictionJMatrix] using hk'
  have hJ0nn : ∀ k p, k ∈ I → p ∈ I → 0 ≤
      RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s k p Z :=
    fun k p _ _ => RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s k p Z
  have hJ1nn : ∀ k p, k ∈ I → p ∈ I → 0 ≤
      RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s k p Z :=
    fun k p _ _ => RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s k p Z
  have hrho0 : 0 ≤ K * (C * predictionTarget row N 0) := by
    refine mul_nonneg hK0 (mul_nonneg hC ?_)
    exact (predictionTarget_pos row hrow hN 0).le
  have hrho1 : 0 ≤ K * (C * predictionTarget row N 1) := by
    refine mul_nonneg hK0 (mul_nonneg hC ?_)
    exact (predictionTarget_pos row hrow hN 1).le
  exact propagatedRemainder_le_sum hJ0nn hJ1nn hrho0 hrho1 hrow0 hrow1 hR (n - 1) hk

/-! ## Product-law velocity moment -/

/-- Uniform `L¹` moment of `1 + |v|` under the one-particle law `f_s dz`. -/
theorem exists_oneParticle_one_add_velocity_integral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T,
      (∫ z : Phase, (1 + ‖velocity z‖) ∂(vlasovMeasure f s)) ≤ M := by
  have hC2 : C2Profile α T f := hbase.toC2
  obtain ⟨CF, hCF0, hCF⟩ := RieszChaos.Proofs.pr_decay_value hC2
  have hI7 : Integrable (fun z : Phase => japaneseBracket z ^ (-(7 : ℝ))) :=
    RieszChaos.Proofs.pr_jb_rpow_integrable (r := 7) (by norm_num)
  let J7 : ℝ := ∫ z : Phase, japaneseBracket z ^ (-(7 : ℝ))
  have hJ70 : 0 ≤ J7 := by
    refine integral_nonneg fun z => Real.rpow_nonneg (japaneseBracket_pos z).le _
  refine ⟨2 * CF * J7, by positivity, fun s hs => ?_⟩
  have hg_cont : Continuous (fun z : Phase => 1 + ‖velocity z‖) := by
    have hv : Continuous fun z : Phase => velocity z := continuous_snd
    exact continuous_const.add hv.norm
  have hg_growth : ∀ z : Phase, ‖(1 + ‖velocity z‖)‖ ≤ 2 * japaneseBracket z := by
    intro z
    have hvn : ‖velocity z‖ ≤ ‖z‖ := norm_snd_le z
    have hjb := RieszChaos.Proofs.pr_jb_ge z
    have h1 : 0 ≤ 1 + ‖velocity z‖ := by positivity
    rw [Real.norm_of_nonneg h1]
    linarith
  have hfg_int : Integrable (fun z : Phase => (1 + ‖velocity z‖) * f s z) :=
    RieszChaos.Proofs.pr_int_coeff_value hC2 hs hg_cont (K := 2) (by norm_num) hg_growth
  have hInt : (∫ z : Phase, (1 + ‖velocity z‖) ∂(vlasovMeasure f s)) =
      ∫ z : Phase, (1 + ‖velocity z‖) * f s z := by
    rw [densityPackage_vlasov_integral hC2 hs (fun z : Phase => 1 + ‖velocity z‖)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [smul_eq_mul]
    ring
  rw [hInt]
  have hbound : ∀ z : Phase,
      (1 + ‖velocity z‖) * f s z ≤ 2 * CF * japaneseBracket z ^ (-(7 : ℝ)) := by
    intro z
    have hf := hCF s hs z
    have hf0 : 0 ≤ f s z := (hbase.positive s hs z).le
    have hf' : f s z ≤ CF * japaneseBracket z ^ (-(8 : ℝ)) := by
      simpa [Real.norm_of_nonneg hf0] using hf
    have hjb := japaneseBracket_pos z
    have hg := hg_growth z
    have hg' : 0 ≤ 1 + ‖velocity z‖ := by positivity
    rw [Real.norm_of_nonneg hg'] at hg
    calc (1 + ‖velocity z‖) * f s z
        ≤ (2 * japaneseBracket z) * (CF * japaneseBracket z ^ (-(8 : ℝ))) :=
          mul_le_mul hg hf' hf0 (by positivity)
      _ = 2 * CF * (japaneseBracket z ^ (1 : ℝ) * japaneseBracket z ^ (-(8 : ℝ))) := by
          rw [Real.rpow_one]; ring
      _ = 2 * CF * japaneseBracket z ^ (-(7 : ℝ)) := by
          rw [← Real.rpow_add hjb]
          norm_num
  have hdom_int : Integrable (fun z : Phase => 2 * CF * japaneseBracket z ^ (-(7 : ℝ))) :=
    hI7.const_mul (2 * CF)
  calc ∫ z : Phase, (1 + ‖velocity z‖) * f s z
      ≤ ∫ z : Phase, 2 * CF * japaneseBracket z ^ (-(7 : ℝ)) :=
        integral_mono hfg_int hdom_int hbound
    _ = 2 * CF * J7 := by rw [integral_const_mul]

/-- Product-law `L¹` moment of `∑_{p : Fin N} (1 + |v_p|)`: at most
`M * N`, uniformly in `s` and `N`. -/
theorem exists_productLaw_sum_one_add_velocity_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ∀ N : ℕ,
      (∫ Z : Config N, ∑ p : Fin N, (1 + ‖velocity (Z p)‖)
        ∂(productLaw f s N)) ≤ M * (N : ℝ) := by
  obtain ⟨M, hM0, hM⟩ := exists_oneParticle_one_add_velocity_integral_le hbase
  refine ⟨M, hM0, fun s hs N => ?_⟩
  have hμprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hs
  have hprod : IsProbabilityMeasure (productLaw f s N) := by
    haveI := hμprob
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => vlasovMeasure f s))
    infer_instance
  haveI := hμprob
  haveI := hprod
  have hC2 : C2Profile α T f := hbase.toC2
  have hg_cont : Continuous (fun z : Phase => 1 + ‖velocity z‖) := by
    have hv : Continuous fun z : Phase => velocity z := continuous_snd
    exact continuous_const.add hv.norm
  have hg_growth : ∀ z : Phase, ‖(1 + ‖velocity z‖)‖ ≤ 2 * japaneseBracket z := by
    intro z
    have hvn : ‖velocity z‖ ≤ ‖z‖ := norm_snd_le z
    have hjb := RieszChaos.Proofs.pr_jb_ge z
    have h1 : 0 ≤ 1 + ‖velocity z‖ := by positivity
    rw [Real.norm_of_nonneg h1]
    linarith
  have hg_int : Integrable (fun z : Phase => 1 + ‖velocity z‖) (vlasovMeasure f s) := by
    rw [densityPackage_vlasov_integrable_iff hC2 hs]
    have h := RieszChaos.Proofs.pr_int_coeff_value hC2 hs hg_cont (K := 2) (by norm_num) hg_growth
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul]
    ring
  have hg_int_prod : ∀ p : Fin N,
      Integrable (fun Z : Config N => 1 + ‖velocity (Z p)‖) (productLaw f s N) := by
    intro p
    change Integrable (fun Z : Fin N → Phase => (fun z : Phase => 1 + ‖velocity z‖) (Z p))
      (Measure.pi (fun _ : Fin N => vlasovMeasure f s))
    exact integrable_comp_eval (μ := fun _ : Fin N => vlasovMeasure f s)
      (f := fun z : Phase => 1 + ‖velocity z‖) hg_int
  have hint_sum : Integrable (fun Z : Config N => ∑ p : Fin N, (1 + ‖velocity (Z p)‖))
      (productLaw f s N) :=
    integrable_finsetSum Finset.univ (fun p _ => hg_int_prod p)
  calc (∫ Z : Config N, ∑ p : Fin N, (1 + ‖velocity (Z p)‖)
        ∂(productLaw f s N))
      = ∑ p : Fin N, ∫ Z : Config N, (1 + ‖velocity (Z p)‖)
          ∂(productLaw f s N) := by
        rw [MeasureTheory.integral_finsetSum _ (fun p _ => hg_int_prod p)]
    _ = ∑ p : Fin N, ∫ z : Phase, (1 + ‖velocity z‖) ∂(vlasovMeasure f s) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        exact integral_comp_eval (μ := fun _ : Fin N => vlasovMeasure f s) (i := p)
          (f := fun z : Phase => 1 + ‖velocity z‖) hg_int.aestronglyMeasurable
    _ = (N : ℝ) * ∫ z : Phase, (1 + ‖velocity z‖) ∂(vlasovMeasure f s) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * M := by
        gcongr
        exact hM s hs
    _ = M * (N : ℝ) := by ring


/-! ## A global bound for the S11 derivative factor -/

/-- For `l ≥ 2`, the truncated kernel is at most `signA^(-l+d)`
everywhere (the indicator is at most one and the base is at least
`signA`). -/
lemma truncKernel_le_signA_rpow
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {l : ℝ} (hl : 2 ≤ l) (Y : Pos) :
    truncKernel row N l Y ≤ (signA row N) ^ (-l + (row.d : ℝ)) := by
  have hd : (row.d : ℝ) < 1 := predictionRow_d_lt_one row hrow
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hApos : 0 < signA row N := by
    unfold signA lengthScale
    exact Real.rpow_pos_of_pos hNpos _
  have hge : signA row N ≤ signA row N + ‖Y‖ := by linarith [norm_nonneg Y]
  have hexp : -l + (row.d : ℝ) ≤ 0 := by linarith
  have hpow := Real.rpow_le_rpow_of_nonpos hApos hge hexp
  have hind_le : (if ‖Y‖ ≤ 2 * signRstar row N then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have hind_nn : 0 ≤ (if ‖Y‖ ≤ 2 * signRstar row N then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have hpow_nn : 0 ≤ (signA row N + ‖Y‖) ^ (-l + (row.d : ℝ)) :=
    Real.rpow_nonneg (by positivity) _
  unfold truncKernel
  calc (signA row N + ‖Y‖) ^ (-l + (row.d : ℝ)) *
        (if ‖Y‖ ≤ 2 * signRstar row N then (1 : ℝ) else 0)
      ≤ (signA row N) ^ (-l + (row.d : ℝ)) * 1 :=
        mul_le_mul hpow hind_le hind_nn (Real.rpow_nonneg hApos.le _)
    _ = (signA row N) ^ (-l + (row.d : ℝ)) := by ring

/-- Global bound `derivFactor ≤ h * signA^(-3+d) + signA^(-2+d)` on
`[0,h]`, uniform in `Z = (Y)` and in `u`. -/
lemma derivFactor_le_global
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) (Y : Pos) :
    derivFactor row N u Y ≤
      signH row N * (signA row N) ^ (-3 + (row.d : ℝ)) +
        (signA row N) ^ (-2 + (row.d : ℝ)) := by
  have hu0 : 0 ≤ u := hu.1
  have hule : u ≤ signH row N := hu.2
  have h3 := truncKernel_le_signA_rpow (row := row) hrow hN (l := 3)
    (by norm_num) Y
  have h2 := truncKernel_le_signA_rpow (row := row) hrow hN (l := 2)
    (by norm_num) Y
  have h3nn : 0 ≤ truncKernel row N 3 Y := truncKernel_nonneg hN 3 Y
  unfold derivFactor
  have h1 : u * truncKernel row N 3 Y ≤
      signH row N * (signA row N) ^ (-3 + (row.d : ℝ)) := by
    calc u * truncKernel row N 3 Y
        ≤ u * (signA row N) ^ (-3 + (row.d : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 hu0
      _ ≤ signH row N * (signA row N) ^ (-3 + (row.d : ℝ)) :=
          mul_le_mul_of_nonneg_right hule (Real.rpow_nonneg (by
            have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
            unfold signA lengthScale
            exact (Real.rpow_pos_of_pos hNpos _).le) _)
  linarith


end RieszChaos.ProofsB.S5Additive
