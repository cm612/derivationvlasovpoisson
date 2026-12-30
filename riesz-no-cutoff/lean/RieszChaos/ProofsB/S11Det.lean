module

public import RieszChaos.ProofsB.S11Inputs
public import RieszChaos.ProofsB.S1.CurlSupport

/-!
# S11: deterministic decomposition and the `u ≤ 40 m` support restriction

This file proves the deterministic parts of `eq:transcost`:

* `predictionW_eq_noJ_add`: the source vector `W^l_k` splits into its
  `j`-independent part `W^{l,-j}_k` and the bare force `|K(x_k - x_j)|/N`;
* `predictionDelta_eq_noJ_add`: the initial discrepancy `Δ_k` splits into
  the `j`-independent part and `|K(x_k - x_j)|/N`;
* `predictionVerr_le_soft_add_bare`: consequently the propagated error
  `V^{err}` is bounded componentwise by its soft part plus its bare-force
  part (the `Δ` component uses the triangle inequality);
* `trpredRHS_le_soft_add_bare`: the `eq:trpred` right hand side is bounded
  by `trpredSoft + trpredBare`;
* `rowSource_cutoff_eq_zero`: the support restriction of TeX 1691--1692:
  the first term of `eq:trpred`, multiplied by `1 - η(u) C^{ij}`, vanishes
  for `u ≥ 40 m`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Splitting `W^l` and `Δ` -/

lemma predictionW_eq_noJ_add (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (lval : ℝ) (i j k : Fin N) (Z : Config N) (hk : k ≠ j) :
    predictionW α χ row N lval i j k Z =
      predictionWNoJ α χ row N lval i j k Z +
        (1 / (N : ℝ)) * wbpKPair α (Z k) (Z j) := by
  unfold predictionW predictionWNoJ wbpKPair
  have hsum : (∑ p ∈ (predictionIndexSet i j).erase k,
      ‖rieszKernel α (position (Z k) - position (Z p)) -
        predictionQ α χ row N lval
          (position (Z k) - position (Z p))
          (velocity (Z k) - velocity (Z p))‖) =
      ∑ p ∈ (predictionIndexSet i j).erase k,
        ‖rieszKernel α (position (Z k) - position (Z p)) -
          predictionQ α χ row N lval
            (position (Z k) - position (Z p))
            (velocity (Z k) - velocity (Z p))‖ := rfl
  rw [hsum]
  ring

lemma predictionDelta_eq_noJ_add {α : ℝ} {f : ℝ → Phase → ℝ} (s : ℝ) (N : ℕ)
    (i j : Fin N) (Z : Config N) (k : Fin N) (hk : k ≠ j) :
    predictionDelta α f s N Z k =
      predictionDeltaNoJ α f s N j Z k +
        (1 / (N : ℝ)) • rieszKernel α (position (Z k) - position (Z j)) := by
  unfold predictionDelta predictionDeltaNoJ newtonAccelNoJ newtonAccel
  have hmem : j ∈ Finset.univ.erase k := by
    rw [Finset.mem_erase]
    exact ⟨hk.symm, Finset.mem_univ j⟩
  have hsplit : (∑ l ∈ Finset.univ.erase k,
        rieszKernel α (position (Z k) - position (Z l))) =
      rieszKernel α (position (Z k) - position (Z j)) +
        ∑ l ∈ (Finset.univ.erase k).erase j,
          rieszKernel α (position (Z k) - position (Z l)) := by
    rw [← Finset.add_sum_erase _ _ hmem]
  rw [hsplit, smul_add]
  abel

/-! ## Monotonicity of the powers of `B^*` -/

lemma predictionBStarPow_mono {N : ℕ} {J : Fin N → Fin N → ℝ} {I : Finset (Fin N)}
    (hJ : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J k p) {u v : Fin N → ℝ}
    (huv : ∀ p ∈ I, u p ≤ v p) (r : ℕ) :
    ∀ k ∈ I, predictionBStarPow J I r u k ≤ predictionBStarPow J I r v k := by
  induction r with
  | zero => intro k hk; simpa [predictionBStarPow] using huv k hk
  | succ r ih =>
      intro k hk
      exact predictionBStar_mono hJ (fun p hp => ih p hp) k hk

lemma predictionBStarPow_add_vec {N : ℕ} (J : Fin N → Fin N → ℝ) (I : Finset (Fin N))
    (u v : Fin N → ℝ) (r : ℕ) :
    predictionBStarPow J I r (fun k => u k + v k) =
      fun k => predictionBStarPow J I r u k + predictionBStarPow J I r v k := by
  induction r with
  | zero => rfl
  | succ r ih =>
      funext k
      show predictionBStar J I (predictionBStarPow J I r (fun k => u k + v k)) k = _
      rw [ih]
      exact congrFun (predictionBStar_add J I (predictionBStarPow J I r u)
        (predictionBStarPow J I r v)) k

/-! ## `Verr` soft plus bare -/

lemma predictionVerr_le_soft_add_bare
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hC0 : 0 ≤ C0)
    (hij : i ≠ j) :
    ∀ k ∈ predictionIndexSet i j,
      predictionVerr α f χ row N flow.Φ s n i j Z C0 k ≤
        predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k +
          predictionVerrBare α χ row N flow.Φ s n i j Z C0 k := by
  classical
  intro k hk
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ :=
    fun p q => predictionJ row N (signB row N) flow.Φ s p q Z
  let J1 : Fin N → Fin N → ℝ :=
    fun p q => predictionJ row N (signBPrime row N) flow.Φ s p q Z
  have hJ0nn : ∀ p q, p ∈ I → q ∈ I → 0 ≤ J0 p q := fun p q hp hq =>
    predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s p q Z
  have hJ1nn : ∀ p q, p ∈ I → q ∈ I → 0 ≤ J1 p q := fun p q hp hq =>
    predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s p q Z
  have hk_ne_j : k ≠ j := (mem_predictionIndexSet.mp hk).2
  have hWb : ∀ p ∈ I, predictionW α χ row N (signB row N) i j p Z =
      predictionWNoJ α χ row N (signB row N) i j p Z +
        (1 / (N : ℝ)) * wbpKPair α (Z p) (Z j) := fun p hp =>
    predictionW_eq_noJ_add α χ row N (signB row N) i j p Z (mem_predictionIndexSet.mp hp).2
  have hWbp : ∀ p ∈ I, predictionW α χ row N (signBPrime row N) i j p Z =
      predictionWNoJ α χ row N (signBPrime row N) i j p Z +
        (1 / (N : ℝ)) * wbpKPair α (Z p) (Z j) := fun p hp =>
    predictionW_eq_noJ_add α χ row N (signBPrime row N) i j p Z (mem_predictionIndexSet.mp hp).2
  have hDelta : ∀ p ∈ I,
      ‖predictionDelta α f s N Z p‖ ≤
        ‖predictionDeltaNoJ α f s N j Z p‖ +
          (1 / (N : ℝ)) * wbpKPair α (Z p) (Z j) := by
    intro p hp
    have hpne : p ≠ j := (mem_predictionIndexSet.mp hp).2
    rw [predictionDelta_eq_noJ_add s N i j Z p hpne]
    have hnorm : ‖(1 / (N : ℝ)) • rieszKernel α (position (Z p) - position (Z j))‖ =
        (1 / (N : ℝ)) * wbpKPair α (Z p) (Z j) := by
      unfold wbpKPair
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖predictionDeltaNoJ α f s N j Z p +
          (1 / (N : ℝ)) • rieszKernel α (position (Z p) - position (Z j))‖
        ≤ ‖predictionDeltaNoJ α f s N j Z p‖ +
            ‖(1 / (N : ℝ)) • rieszKernel α (position (Z p) - position (Z j))‖ :=
          norm_add_le _ _
      _ = ‖predictionDeltaNoJ α f s N j Z p‖ +
            (1 / (N : ℝ)) * wbpKPair α (Z p) (Z j) := by rw [hnorm]
  -- abbreviations
  let Wb := fun p => predictionW α χ row N (signB row N) i j p Z
  let Wbp := fun p => predictionW α χ row N (signBPrime row N) i j p Z
  let Wbs := fun p => predictionWNoJ α χ row N (signB row N) i j p Z
  let Wbps := fun p => predictionWNoJ α χ row N (signBPrime row N) i j p Z
  let v : Fin N → ℝ := fun p => (1 / (N : ℝ)) * wbpKPair α (Z p) (Z j)
  let Δ := fun p => ‖predictionDelta α f s N Z p‖
  let Δs := fun p => ‖predictionDeltaNoJ α f s N j Z p‖
  have hWb_le : ∀ p ∈ I, Wb p ≤ Wbs p + v p := fun p hp => by
    simpa [Wb, Wbs, v] using le_of_eq (hWb p hp)
  have hWbp_le : ∀ p ∈ I, Wbp p ≤ Wbps p + v p := fun p hp => by
    simpa [Wbp, Wbps, v] using le_of_eq (hWbp p hp)
  have hDelta_le : ∀ p ∈ I, Δ p ≤ Δs p + v p := hDelta
  have hWs_nonneg : ∀ p ∈ I, 0 ≤ Wbs p := by
    intro p hp; unfold Wbs predictionWNoJ; positivity
  have hWps_nonneg : ∀ p ∈ I, 0 ≤ Wbps p := by
    intro p hp; unfold Wbps predictionWNoJ; positivity
  have hv_nonneg : ∀ p ∈ I, 0 ≤ v p := by
    intro p hp; unfold v wbpKPair; positivity
  have hDs_nonneg : ∀ p ∈ I, 0 ≤ Δs p := fun p hp => norm_nonneg _
  have hpow_b : ∀ r : ℕ, ∀ p ∈ I,
      predictionBStarPow J0 I r Wb p ≤
        predictionBStarPow J0 I r Wbs p + predictionBStarPow J0 I r v p := by
    intro r p hp
    have h1 := predictionBStarPow_mono hJ0nn hWb_le r p hp
    have h2 : predictionBStarPow J0 I r (fun q => Wbs q + v q) p =
        predictionBStarPow J0 I r Wbs p + predictionBStarPow J0 I r v p := by
      have := predictionBStarPow_add_vec J0 I Wbs v r
      exact congrFun this p
    rwa [h2] at h1
  have hpow_d : ∀ r : ℕ, ∀ p ∈ I,
      predictionBStarPow J0 I r Δ p ≤
        predictionBStarPow J0 I r Δs p + predictionBStarPow J0 I r v p := by
    intro r p hp
    have h1 := predictionBStarPow_mono hJ0nn hDelta_le r p hp
    have h2 : predictionBStarPow J0 I r (fun q => Δs q + v q) p =
        predictionBStarPow J0 I r Δs p + predictionBStarPow J0 I r v p := by
      have := predictionBStarPow_add_vec J0 I Δs v r
      exact congrFun this p
    rwa [h2] at h1
  -- individual components
  have hterm1 : Wbp k ≤ Wbps k + v k := hWbp_le k hk
  -- sum over r of B0^r Wb
  have hsum : ∀ p ∈ I,
      (∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) ≤
        (∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wbs p) +
          (∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r v p) := by
    intro p hp
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun r _ => hpow_b r p hp
  have hterm2 := predictionBStar_mono hJ1nn hsum k hk
  have hterm2_split :
      predictionBStar J1 I (fun p => ∑ r ∈ Finset.range (n - 1),
          predictionBStarPow J0 I r Wb p) k ≤
        predictionBStar J1 I (fun p => ∑ r ∈ Finset.range (n - 1),
          predictionBStarPow J0 I r Wbs p) k +
        predictionBStar J1 I (fun p => ∑ r ∈ Finset.range (n - 1),
          predictionBStarPow J0 I r v p) k := by
    have := predictionBStar_mono hJ1nn hsum k hk
    have hadd := congrFun (predictionBStar_add J1 I
      (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wbs p)
      (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r v p)) k
    rw [hadd] at this
    exact this
  have hterm3 : predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k ≤
      predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δs) k +
      predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k := by
    have := predictionBStar_mono hJ1nn (hpow_d (n - 1)) k hk
    have hadd := congrFun (predictionBStar_add J1 I
      (predictionBStarPow J0 I (n - 1) Δs)
      (predictionBStarPow J0 I (n - 1) v)) k
    rw [hadd] at this
    exact this
  -- combine
  calc predictionVerr α f χ row N flow.Φ s n i j Z C0 k
      = Wbp k +
          predictionBStar J1 I (fun p => ∑ r ∈ Finset.range (n - 1),
            predictionBStarPow J0 I r Wb p) k +
          C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k := rfl
    _ ≤ (Wbps k + v k) +
          (predictionBStar J1 I (fun p => ∑ r ∈ Finset.range (n - 1),
            predictionBStarPow J0 I r Wbs p) k +
          predictionBStar J1 I (fun p => ∑ r ∈ Finset.range (n - 1),
            predictionBStarPow J0 I r v p) k) +
          C0 * (predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δs) k +
            predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k) := by
        gcongr
    _ = (Wbps k +
          predictionBStar J1 I (fun p => ∑ r ∈ Finset.range (n - 1),
            predictionBStarPow J0 I r Wbs p) k +
          C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δs) k) +
        (v k +
          predictionBStar J1 I (fun p => ∑ r ∈ Finset.range (n - 1),
            predictionBStarPow J0 I r v p) k +
          C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k) := by ring
    _ = predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k +
          predictionVerrBare α χ row N flow.Φ s n i j Z C0 k := rfl

/-! ## The `eq:trpred` RHS splits as soft plus bare -/

lemma trpredRHS_le_soft_add_bare
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hC0 : 0 ≤ C0) (hij : i ≠ j) :
    trpredRHS α T f χ row flow n s N i j Z C0 ≤
      trpredSoft α f χ row N flow.Φ s n i j Z C0 +
        trpredBare α f χ row N flow.Φ s n i j Z C0 := by
  classical
  unfold trpredRHS trpredSoft trpredBare predictionSource sourceRow sourceBare wbpQPair wbpKPair
  have hsum : (∑ k ∈ predictionIndexSet i j,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerr α f χ row N flow.Φ s n i j Z C0 k) ≤
      (∑ k ∈ predictionIndexSet i j,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k) +
      (∑ k ∈ predictionIndexSet i j,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerrBare α χ row N flow.Φ s n i j Z C0 k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hJnn : 0 ≤ predictionJ row N (signB row N) flow.Φ s i k Z :=
      predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z
    calc predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerr α f χ row N flow.Φ s n i j Z C0 k
        ≤ predictionJ row N (signB row N) flow.Φ s i k Z *
            (predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k +
              predictionVerrBare α χ row N flow.Φ s n i j Z C0 k) :=
          mul_le_mul_of_nonneg_left
            (predictionVerr_le_soft_add_bare hrow hN hC0 hij k hk) hJnn
      _ = _ := by ring
  linarith [hsum]

/-! ## The support restriction `u ≥ 40 m` -/

lemma rowSource_cutoff_eq_zero
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) (Z : Config N) {u : ℝ}
    (hu : 40 * signm row N ≤ u) :
    (1 - transEta χ row N u * switchCij χ row N i j Z) *
      sourceRow α χ row N i j Z = 0 := by
  classical
  have hη : transEta χ row N u = 1 := transEta_eq_one hχ row hN hu
  have hbpos : 0 < signB row N := signB_pos' row hN
  have hbh : signB row N ≤ signH row N :=
    (signBPrime_le_signB_le_signH row hrow hN).2
  have hd1 : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  -- if `C^{ij} = 1` the factor vanishes; otherwise every `C_{ik} ≠ 1`
  by_cases hCij : switchCij χ row N i j Z = 1
  · rw [hη, hCij]
    ring
  · have hsource : sourceRow α χ row N i j Z = 0 := by
      unfold sourceRow
      have hprod_ne : (∏ k ∈ predictionIndexSet i j,
          (1 - switchC χ row N (Z i) (Z k)) * (1 - switchC χ row N (Z j) (Z k))) ≠ 0 := by
        intro hzero
        apply hCij
        unfold switchCij
        rw [hzero]
        ring
      have hterm_zero : ∀ k ∈ predictionIndexSet i j,
          wbpQPair α χ row N (signB row N) (Z i) (Z k) = 0 := by
        intro k hk
        have hfac_ne : (1 - switchC χ row N (Z i) (Z k)) *
            (1 - switchC χ row N (Z j) (Z k)) ≠ 0 := by
          intro hf
          exact hprod_ne (Finset.prod_eq_zero hk hf)
        have hCi_ne : switchC χ row N (Z i) (Z k) ≠ 1 := by
          intro h1
          apply hfac_ne
          rw [h1]
          ring
        have hge : ¬ (‖position (Z i) - position (Z k)‖ ≤
            2 * predictionRadius row N (signB row N)
              (velocity (Z i) - velocity (Z k))) := by
          intro hle
          exact hCi_ne (switchC_eq_one_of_norm_le hχ row hN (Z i) (Z k) hle)
        have hgt : 2 * predictionRadius row N (signB row N)
            (velocity (Z i) - velocity (Z k)) <
              ‖position (Z i) - position (Z k)‖ := lt_of_not_ge hge
        unfold wbpQPair
        rw [predictionQ_eq_rieszKernel_of_two_mul_le (hχ := hχ) (row := row) (hN := hN)
          (hl := hbpos) (Y := position (Z i) - position (Z k))
          (W := velocity (Z i) - velocity (Z k)) hgt.le]
        simp
      have hsumzero : ∑ k ∈ predictionIndexSet i j,
          wbpQPair α χ row N (signB row N) (Z i) (Z k) = 0 :=
        Finset.sum_eq_zero hterm_zero
      rw [hsumzero, mul_zero]
    rw [hsource]
    ring

end RieszChaos.ProofsB.S11
