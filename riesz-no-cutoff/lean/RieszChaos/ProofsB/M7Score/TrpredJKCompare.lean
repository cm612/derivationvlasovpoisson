module

public import RieszChaos.ProofsB.S11Det
public import RieszChaos.ProofsB.S11Migrate.M7.M7Trpred
public import RieszChaos.ProofsB.S11Terms
public import RieszChaos.ProofsB.S11TermsBase
public import RieszChaos.ProofsB.S10.Corrected.Defs

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11Migrate.M7

lemma m7sc_BStar_const_mul {N : ℕ} (J : Fin N → Fin N → ℝ)
    (I : Finset (Fin N)) (K : ℝ) (v : Fin N → ℝ) :
    predictionBStar (fun k p => K * J k p) I v =
      fun k => K * predictionBStar J I v k := by
  funext k
  unfold predictionBStar
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

lemma m7sc_BStarPow_const_mul {N : ℕ} (J : Fin N → Fin N → ℝ)
    (I : Finset (Fin N)) (K : ℝ) (r : ℕ) (v : Fin N → ℝ) :
    predictionBStarPow (fun k p => K * J k p) I r v =
      fun k => K ^ r * predictionBStarPow J I r v k := by
  induction r generalizing v with
  | zero =>
      funext k; simp [predictionBStarPow]
  | succ r ih =>
      change predictionBStar (fun k p => K * J k p) I
          (predictionBStarPow (fun k p => K * J k p) I r v) = _
      rw [ih v, m7sc_BStar_const_mul, predictionBStar_smul]
      funext k
      change K * (K ^ r * predictionBStar J I (predictionBStarPow J I r v) k) =
        K ^ (r + 1) * predictionBStar J I (predictionBStarPow J I r v) k
      rw [pow_succ]
      ring

lemma m7sc_predictionSource_eq_sourceRow_add_sourceBare
    (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (i j : Fin N)
    (Z : Config N) :
    predictionSource α χ row N i j Z =
      sourceRow α χ row N i j Z + sourceBare α i j Z := by
  unfold predictionSource sourceRow sourceBare wbpQPair wbpKPair
  ring

/-- The `J^K`-propagated error with source constant `c` is bounded by a fixed
constant times the sum of the legacy soft and bare propagated errors. -/
lemma m7sc_predictionVerrJK_le_soft_add_bare
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 c K : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hC0 : 0 ≤ C0) (hij : i ≠ j) :
    ∀ k ∈ predictionIndexSet i j,
      m7PredictionVerrJK c K α f χ row N flow.Φ s n i j Z C0 k ≤
        (max 1 (max c K)) ^ (n + 1) *
          (predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k +
            predictionVerrBare α χ row N flow.Φ s n i j Z C0 k) := by
  classical
  intro k hk
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ :=
    fun p q => predictionJ row N (signB row N) flow.Φ s p q Z
  let J1 : Fin N → Fin N → ℝ :=
    fun p q => predictionJ row N (signBPrime row N) flow.Φ s p q Z
  let M : ℝ := max 1 (max c K)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := by linarith
  have hcM : c ≤ M := le_trans (le_max_left c K) (le_max_right 1 (max c K))
  have hKM : K ≤ M := le_trans (le_max_right c K) (le_max_right 1 (max c K))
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
  have hDelta_p : ∀ p ∈ I, ‖predictionDelta α f s N Z p‖ ≤
      ‖predictionDeltaNoJ α f s N j Z p‖ +
        (1 / (N : ℝ)) * wbpKPair α (Z p) (Z j) := by
    intro p hp
    have hpj : p ≠ j := (mem_predictionIndexSet.mp hp).2
    have hdeq := predictionDelta_eq_noJ_add (α := α) (f := f) s N i j Z p hpj
    have hsmul : (1 / (N : ℝ)) •
        rieszKernel α (position (Z p) - position (Z j)) =
        (1 / (N : ℝ)) • rieszKernel α (position (Z p) - position (Z j)) := rfl
    calc ‖predictionDelta α f s N Z p‖
        = ‖predictionDeltaNoJ α f s N j Z p +
            (1 / (N : ℝ)) • rieszKernel α (position (Z p) - position (Z j))‖ := by
            rw [hdeq]
      _ ≤ ‖predictionDeltaNoJ α f s N j Z p‖ +
            ‖(1 / (N : ℝ)) • rieszKernel α (position (Z p) - position (Z j))‖ :=
            norm_add_le _ _
      _ = ‖predictionDeltaNoJ α f s N j Z p‖ +
            (1 / (N : ℝ)) * wbpKPair α (Z p) (Z j) := by
            rw [norm_smul]
            unfold wbpKPair
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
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
  have hDelta_le : ∀ p ∈ I, Δ p ≤ Δs p + v p := fun p hp => by
    simpa [Δ, Δs, v] using hDelta_p p hp
  have hWs_nonneg : ∀ p ∈ I, 0 ≤ Wbs p := by
    intro p _; unfold Wbs predictionWNoJ; positivity
  have hWps_nonneg : ∀ p ∈ I, 0 ≤ Wbps p := by
    intro p _; unfold Wbps predictionWNoJ; positivity
  have hv_nonneg : ∀ p ∈ I, 0 ≤ v p := by
    intro p _; unfold v wbpKPair; positivity
  have hDs_nonneg : ∀ p ∈ I, 0 ≤ Δs p := fun p _ => norm_nonneg _
  have hBpow_scale0 : ∀ r, predictionBStarPow (fun a b => K * J0 a b) I r Wb =
      fun p => K ^ r * predictionBStarPow J0 I r Wb p :=
    fun r => m7sc_BStarPow_const_mul J0 I K r Wb
  have hBpow_b : ∀ r, ∀ p ∈ I,
      predictionBStarPow (fun a b => K * J0 a b) I r Wb p ≤
        K ^ r * (predictionBStarPow J0 I r Wbs p +
          predictionBStarPow J0 I r v p) := by
    intro r p hp
    rw [congrFun (hBpow_scale0 r) p]
    have h1 := predictionBStarPow_mono hJ0nn hWb_le r p hp
    have h2 := congrFun (predictionBStarPow_add_vec J0 I Wbs v r) p
    rw [h2] at h1
    exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hK r)
  have hBpow_d : ∀ r, ∀ p ∈ I,
      predictionBStarPow (fun a b => K * J0 a b) I r Δ p ≤
        K ^ r * (predictionBStarPow J0 I r Δs p +
          predictionBStarPow J0 I r v p) := by
    intro r p hp
    rw [congrFun (m7sc_BStarPow_const_mul J0 I K r Δ) p]
    have h1 := predictionBStarPow_mono hJ0nn hDelta_le r p hp
    have h2 := congrFun (predictionBStarPow_add_vec J0 I Δs v r) p
    rw [h2] at h1
    exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hK r)
  -- middle term bound
  let midJK := fun p => ∑ r ∈ Finset.range (n - 1),
    predictionBStarPow (fun a b => K * J0 a b) I r Wb p
  let midS := fun p => ∑ r ∈ Finset.range (n - 1),
    predictionBStarPow J0 I r Wbs p
  let midV := fun p => ∑ r ∈ Finset.range (n - 1),
    predictionBStarPow J0 I r v p
  have hmid_le : ∀ p ∈ I, midJK p ≤ M ^ (n - 1) * (midS p + midV p) := by
    intro p hp
    have hsum : midJK p ≤ ∑ r ∈ Finset.range (n - 1),
        K ^ r * (predictionBStarPow J0 I r Wbs p +
          predictionBStarPow J0 I r v p) := by
      refine Finset.sum_le_sum fun r _ => hBpow_b r p hp
    have hpow_le : ∀ r ∈ Finset.range (n - 1), K ^ r ≤ M ^ (n - 1) := by
      intro r hr
      have hrn : r < n - 1 := Finset.mem_range.mp hr
      have hKr : K ^ r ≤ M ^ r := pow_le_pow_left₀ hK hKM r
      have hMr : M ^ r ≤ M ^ (n - 1) := pow_le_pow_right₀ hM1 (by omega)
      exact hKr.trans hMr
    have hmidS_nn_p : 0 ≤ midS p := Finset.sum_nonneg fun r _ =>
      predictionBStarPow_nonneg hJ0nn (fun q hq => hWs_nonneg q hq) r p hp
    have hmidV_nn_p : 0 ≤ midV p := Finset.sum_nonneg fun r _ =>
      predictionBStarPow_nonneg hJ0nn (fun q hq => hv_nonneg q hq) r p hp
    calc midJK p
        ≤ ∑ r ∈ Finset.range (n - 1),
            K ^ r * (predictionBStarPow J0 I r Wbs p +
              predictionBStarPow J0 I r v p) := hsum
      _ ≤ ∑ r ∈ Finset.range (n - 1),
            M ^ (n - 1) * (predictionBStarPow J0 I r Wbs p +
              predictionBStarPow J0 I r v p) := by
          refine Finset.sum_le_sum fun r hr => ?_
          exact mul_le_mul_of_nonneg_right (hpow_le r hr)
            (add_nonneg
              (predictionBStarPow_nonneg hJ0nn (fun q hq => hWs_nonneg q hq) r p hp)
              (predictionBStarPow_nonneg hJ0nn (fun q hq => hv_nonneg q hq) r p hp))
      _ = M ^ (n - 1) * (midS p + midV p) := by
          dsimp [midS, midV]
          rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
  -- term 1: boundary
  have hterm1 : c * Wbp k ≤ M ^ (n + 1) * (Wbps k + v k) := by
    have h1 : Wbp k ≤ Wbps k + v k := hWbp_le k hk
    have h0 : 0 ≤ Wbps k + v k := add_nonneg (hWps_nonneg k hk) (hv_nonneg k hk)
    calc c * Wbp k ≤ c * (Wbps k + v k) := mul_le_mul_of_nonneg_left h1 hc
      _ ≤ M * (Wbps k + v k) := mul_le_mul_of_nonneg_right hcM h0
      _ ≤ M ^ (n + 1) * (Wbps k + v k) := by
          refine mul_le_mul_of_nonneg_right ?_ h0
          simpa using (pow_le_pow_right₀ hM1 (by omega : 1 ≤ n + 1) :
            M ^ 1 ≤ M ^ (n + 1))
  -- term 2: middle
  have hterm2 : c * predictionBStar (fun a b => K * J1 a b) I midJK k ≤
      M ^ (n + 1) *
        (predictionBStar J1 I midS k + predictionBStar J1 I midV k) := by
    have hscale : predictionBStar (fun a b => K * J1 a b) I midJK =
        fun p => K * predictionBStar J1 I midJK p :=
      m7sc_BStar_const_mul J1 I K midJK
    rw [congrFun hscale k]
    have hmono : predictionBStar J1 I midJK k ≤
        M ^ (n - 1) * predictionBStar J1 I (fun p => midS p + midV p) k := by
      have h1 := predictionBStar_mono hJ1nn hmid_le k hk
      calc predictionBStar J1 I midJK k
          ≤ predictionBStar J1 I (fun p => M ^ (n - 1) * (midS p + midV p)) k := h1
        _ = M ^ (n - 1) * predictionBStar J1 I (fun p => midS p + midV p) k := by
            rw [predictionBStar_smul]
    have hadd : predictionBStar J1 I (fun p => midS p + midV p) k =
        predictionBStar J1 I midS k + predictionBStar J1 I midV k := by
      exact congrFun (predictionBStar_add J1 I midS midV) k
    rw [hadd] at hmono
    have hB0 : 0 ≤ predictionBStar J1 I midS k + predictionBStar J1 I midV k :=
      add_nonneg (predictionBStar_nonneg hJ1nn
        (fun p hp => Finset.sum_nonneg fun r _ =>
          predictionBStarPow_nonneg hJ0nn (fun q hq => hWs_nonneg q hq) r p hp) k hk)
        (predictionBStar_nonneg hJ1nn
        (fun p hp => Finset.sum_nonneg fun r _ =>
          predictionBStarPow_nonneg hJ0nn (fun q hq => hv_nonneg q hq) r p hp) k hk)
    calc c * (K * predictionBStar J1 I midJK k)
        = (c * K) * predictionBStar J1 I midJK k := by ring
      _ ≤ (c * K) * (M ^ (n - 1) *
            (predictionBStar J1 I midS k + predictionBStar J1 I midV k)) :=
          mul_le_mul_of_nonneg_left hmono (mul_nonneg hc hK)
      _ ≤ (M * M) * (M ^ (n - 1) *
            (predictionBStar J1 I midS k + predictionBStar J1 I midV k)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hM0 _) hB0)
          exact mul_le_mul hcM hKM hK hM0
      _ = (M * M * M ^ (n - 1)) *
            (predictionBStar J1 I midS k + predictionBStar J1 I midV k) := by ring
      _ = M ^ (n + 1) *
            (predictionBStar J1 I midS k + predictionBStar J1 I midV k) := by
          have hpow : M * M * M ^ (n - 1) = M ^ (n + 1) := by
            have h2 : (2 : ℕ) + (n - 1) = n + 1 := by omega
            calc M * M * M ^ (n - 1) = M ^ 2 * M ^ (n - 1) := by ring
              _ = M ^ (2 + (n - 1)) := by rw [pow_add]
              _ = M ^ (n + 1) := by rw [h2]
          rw [hpow]
  -- term 3: tail
  have hterm3 : C0 * predictionBStar (fun a b => K * J1 a b) I
        (predictionBStarPow (fun a b => K * J0 a b) I (n - 1) Δ) k ≤
      M ^ (n + 1) * (C0 * predictionBStar J1 I
        (predictionBStarPow J0 I (n - 1) Δs) k +
        C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k) := by
    have hscale1 : predictionBStar (fun a b => K * J1 a b) I
        (predictionBStarPow (fun a b => K * J0 a b) I (n - 1) Δ) =
        fun p => K * predictionBStar J1 I
          (fun q => K ^ (n - 1) * predictionBStarPow J0 I (n - 1) Δ q) p := by
      rw [m7sc_BStarPow_const_mul J0 I K (n - 1) Δ, m7sc_BStar_const_mul]
    rw [congrFun hscale1 k]
    have hmono0 : predictionBStar J1 I
        (fun q => K ^ (n - 1) * predictionBStarPow J0 I (n - 1) Δ q) k =
        K ^ (n - 1) * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k := by
      rw [predictionBStar_smul]
    rw [hmono0]
    have hΔpow : predictionBStarPow J0 I (n - 1) Δ k ≤
        predictionBStarPow J0 I (n - 1) (fun p => Δs p + v p) k :=
      predictionBStarPow_mono hJ0nn hDelta_le (n - 1) k hk
    have hadd := congrFun (predictionBStarPow_add_vec J0 I Δs v (n - 1)) k
    rw [hadd] at hΔpow
    have hmonoB : predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k ≤
        predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δs) k +
          predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k := by
      have h1 := predictionBStar_mono hJ1nn
        (fun p hp =>
          (predictionBStarPow_mono hJ0nn hDelta_le (n - 1) p hp).trans_eq
            (congrFun (predictionBStarPow_add_vec J0 I Δs v (n - 1)) p))
        k hk
      have hadd2 := congrFun (predictionBStar_add J1 I
        (predictionBStarPow J0 I (n - 1) Δs)
        (predictionBStarPow J0 I (n - 1) v)) k
      rwa [hadd2] at h1
    have hBsum_nn : 0 ≤ predictionBStar J1 I
          (predictionBStarPow J0 I (n - 1) Δs) k +
        predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k :=
      add_nonneg
        (predictionBStar_nonneg hJ1nn
          (fun p hp => predictionBStarPow_nonneg hJ0nn
            (fun q hq => hDs_nonneg q hq) (n - 1) p hp) k hk)
        (predictionBStar_nonneg hJ1nn
          (fun p hp => predictionBStarPow_nonneg hJ0nn
            (fun q hq => hv_nonneg q hq) (n - 1) p hp) k hk)
    have hcoef : C0 * (K * K ^ (n - 1)) ≤ C0 * M ^ (n + 1) := by
      have hKpow : K * K ^ (n - 1) = K ^ n := by
        rw [← pow_succ']; congr 1; omega
      rw [hKpow]
      have hKnM : K ^ n ≤ M ^ (n + 1) :=
        (pow_le_pow_left₀ hK hKM n).trans (pow_le_pow_right₀ hM1 (by omega))
      exact mul_le_mul_of_nonneg_left hKnM hC0
    calc C0 * (K * (K ^ (n - 1) * predictionBStar J1 I
          (predictionBStarPow J0 I (n - 1) Δ) k))
        = (C0 * (K * K ^ (n - 1))) * predictionBStar J1 I
          (predictionBStarPow J0 I (n - 1) Δ) k := by ring
      _ ≤ (C0 * (K * K ^ (n - 1))) *
          (predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δs) k +
            predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k) :=
          mul_le_mul_of_nonneg_left hmonoB (mul_nonneg hC0 (mul_nonneg hK (pow_nonneg hK _)))
      _ ≤ (C0 * M ^ (n + 1)) *
          (predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δs) k +
            predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k) :=
          mul_le_mul_of_nonneg_right hcoef hBsum_nn
      _ = M ^ (n + 1) * (C0 * predictionBStar J1 I
            (predictionBStarPow J0 I (n - 1) Δs) k +
          C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k) := by
          ring
  -- combine
  have hsoft_eq : predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k =
      Wbps k + predictionBStar J1 I midS k +
        C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δs) k := by
    unfold predictionVerrSoft
    dsimp only
  have hbare_eq : predictionVerrBare α χ row N flow.Φ s n i j Z C0 k =
      v k + predictionBStar J1 I midV k +
        C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k := by
    unfold predictionVerrBare
    dsimp only
  have hJK_eq : m7PredictionVerrJK c K α f χ row N flow.Φ s n i j Z C0 k =
      c * (Wbp k + predictionBStar (fun a b => K * J1 a b) I midJK k) +
        C0 * predictionBStar (fun a b => K * J1 a b) I
          (predictionBStarPow (fun a b => K * J0 a b) I (n - 1) Δ) k := by
    unfold m7PredictionVerrJK
    dsimp only
    rfl
  rw [hJK_eq, hsoft_eq, hbare_eq]
  have hsum_nn : 0 ≤ (Wbps k + v k) +
      (predictionBStar J1 I midS k + predictionBStar J1 I midV k) +
      (C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δs) k +
        C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k) := by
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact add_nonneg (hWps_nonneg k hk) (hv_nonneg k hk)
    · exact add_nonneg (predictionBStar_nonneg hJ1nn
        (fun p hp => Finset.sum_nonneg fun r _ =>
          predictionBStarPow_nonneg hJ0nn (fun q hq => hWs_nonneg q hq) r p hp) k hk)
        (predictionBStar_nonneg hJ1nn
        (fun p hp => Finset.sum_nonneg fun r _ =>
          predictionBStarPow_nonneg hJ0nn (fun q hq => hv_nonneg q hq) r p hp) k hk)
    · exact add_nonneg
        (mul_nonneg hC0 (predictionBStar_nonneg hJ1nn
          (fun p hp => predictionBStarPow_nonneg hJ0nn
            (fun q hq => hDs_nonneg q hq) (n - 1) p hp) k hk))
        (mul_nonneg hC0 (predictionBStar_nonneg hJ1nn
          (fun p hp => predictionBStarPow_nonneg hJ0nn
            (fun q hq => hv_nonneg q hq) (n - 1) p hp) k hk))
  have hcombine : c * (Wbp k + predictionBStar (fun a b => K * J1 a b) I midJK k) +
        C0 * predictionBStar (fun a b => K * J1 a b) I
          (predictionBStarPow (fun a b => K * J0 a b) I (n - 1) Δ) k ≤
      M ^ (n + 1) *
        ((Wbps k + v k) +
          (predictionBStar J1 I midS k + predictionBStar J1 I midV k) +
          (C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δs) k +
            C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k)) := by
    have h2 := hterm2
    have h3 := hterm3
    nlinarith [hterm1, h2, h3, hsum_nn]
  refine hcombine.trans ?_
  exact mul_le_mul_of_nonneg_left (le_of_eq (by ring)) (pow_nonneg hM0 _)

end RieszChaos.ProofsB.S11
