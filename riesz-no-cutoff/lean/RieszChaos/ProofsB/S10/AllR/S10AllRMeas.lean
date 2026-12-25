module

public import RieszChaos.ProofsB.S10.AllR.S10AllR
public import RieszChaos.ProofsB.S9.MicJExpect

/-!
# S10: measurability and integrability of the `r ≥ 2` row expressions

Joint measurability of `predictionJBracket`/`predictionJKernel` in both
phase arguments, measurability of `predictionJMatrix` and
`predictionWNoJ` as functions of the configuration, and integrability of
`allRPowMean` from the integrability of `allRWbMean`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S10

open RieszChaos

lemma measurable_predictionJBracket_pair {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (s : ℝ) {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) :
    Measurable (fun p : ℝ × (Phase × Phase) =>
      predictionJBracket row N lval flow.Φ s p.2.1 p.2.2 p.1) := by
  have hmap1 : Measurable (fun p : ℝ × (Phase × Phase) => ((s + p.1, s), p.2.1)) :=
    (((measurable_const.add measurable_fst).prodMk measurable_const).prodMk
      (measurable_fst.comp measurable_snd))
  have hmap2 : Measurable (fun p : ℝ × (Phase × Phase) => ((s + p.1, s), p.2.2)) :=
    (((measurable_const.add measurable_fst).prodMk measurable_const).prodMk
      (measurable_snd.comp measurable_snd))
  have hψ1 : Measurable (fun p : ℝ × (Phase × Phase) => flow.Φ (s + p.1) s p.2.1) :=
    flow.measurable.comp hmap1
  have hψ2 : Measurable (fun p : ℝ × (Phase × Phase) => flow.Φ (s + p.1) s p.2.2) :=
    flow.measurable.comp hmap2
  have hrel : Measurable (fun p : ℝ × (Phase × Phase) =>
      independentRel flow.Φ s p.1 p.2.1 p.2.2) := hψ1.sub hψ2
  have hY : Measurable (fun p : ℝ × (Phase × Phase) =>
      position (independentRel flow.Φ s p.1 p.2.1 p.2.2)) := measurable_fst.comp hrel
  have hW : Measurable (fun p : ℝ × (Phase × Phase) =>
      velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2)) := measurable_snd.comp hrel
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hB : Measurable (fun p : ℝ × (Phase × Phase) =>
      predictionRadius row N lval
        (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))) :=
    (contDiff_predictionRadius row N lval hθ).continuous.measurable.comp hW
  have hρ : Measurable (fun p : ℝ × (Phase × Phase) =>
      predictionRho row N lval
        (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))) :=
    (contDiff_predictionRho row N lval hθ).continuous.measurable.comp hW
  have hM : Measurable (fun p : ℝ × (Phase × Phase) =>
      predictionM row N lval
        (position (independentRel flow.Φ s p.1 p.2.1 p.2.2))
        (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))) := by
    have hpair : Measurable (fun p : ℝ × (Phase × Phase) =>
        (position (independentRel flow.Φ s p.1 p.2.1 p.2.2),
         velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))) := hY.prodMk hW
    exact (measurable_predictionM row N lval).comp hpair
  have h3B : Measurable (fun p : ℝ × (Phase × Phase) =>
      (3 : ℝ) * predictionRadius row N lval
        (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))) :=
    measurable_const.mul hB
  have hset : MeasurableSet {p : ℝ × (Phase × Phase) |
      ‖position (independentRel flow.Φ s p.1 p.2.1 p.2.2)‖ ≤
        3 * predictionRadius row N lval
          (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))} :=
    measurableSet_le hY.norm h3B
  have hind : Measurable (fun p : ℝ × (Phase × Phase) =>
      (if ‖position (independentRel flow.Φ s p.1 p.2.1 p.2.2)‖ ≤
          3 * predictionRadius row N lval
            (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))
        then (1 : ℝ) else 0)) :=
    Measurable.ite hset measurable_const measurable_const
  have hpow : Measurable (fun p : ℝ × (Phase × Phase) =>
      predictionRadius row N lval
        (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2)) ^ (2 - (row.d : ℝ))) :=
    hB.pow_const _
  have hden : Measurable (fun p : ℝ × (Phase × Phase) =>
      predictionRho row N lval
          (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2)) *
        predictionRadius row N lval
          (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2)) ^ (2 - (row.d : ℝ))) :=
    hρ.mul hpow
  have hterm : Measurable (fun p : ℝ × (Phase × Phase) =>
      (if ‖position (independentRel flow.Φ s p.1 p.2.1 p.2.2)‖ ≤
          3 * predictionRadius row N lval
            (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))
        then (1 : ℝ) else 0) /
        (predictionRho row N lval
            (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2)) *
          predictionRadius row N lval
            (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2)) ^ (2 - (row.d : ℝ)))) :=
    hind.div hden
  have hmul : Measurable (fun p : ℝ × (Phase × Phase) =>
      p.1 * predictionM row N lval
        (position (independentRel flow.Φ s p.1 p.2.1 p.2.2))
        (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))) :=
    measurable_fst.mul hM
  have hsum : Measurable (fun p : ℝ × (Phase × Phase) =>
      p.1 * predictionM row N lval
        (position (independentRel flow.Φ s p.1 p.2.1 p.2.2))
        (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2)) +
      (if ‖position (independentRel flow.Φ s p.1 p.2.1 p.2.2)‖ ≤
          3 * predictionRadius row N lval
            (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))
        then (1 : ℝ) else 0) /
        (predictionRho row N lval
            (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2)) *
          predictionRadius row N lval
            (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2)) ^ (2 - (row.d : ℝ)))) := by
    convert hmul.add hterm using 1
  simpa [predictionJBracket] using hsum

lemma measurable_predictionJKernel_pair {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) {row : ScalesRow} {N : ℕ}
    (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) :
    Measurable (fun q : Phase × Phase => predictionJKernel row N lval flow.Φ s q.1 q.2) := by
  have hjoint := measurable_predictionJBracket_pair flow s (row := row) hN hl
  have hint := measurable_intervalIntegral_zero
    (f := fun (u : ℝ) (q : Phase × Phase) =>
      predictionJBracket row N lval flow.Φ s q.1 q.2 u) hjoint
  have hmap : Measurable (fun q : Phase × Phase => (signH row N, q)) :=
    measurable_const.prodMk measurable_id
  have hcomp := hint.comp hmap
  convert hcomp using 1
  funext q
  simp [predictionJKernel_eq_bracket_integral]

lemma measurable_predictionWNoJ {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) (i j k : Fin N) :
    Measurable (fun Z : Config N => predictionWNoJ α χ row N lval i j k Z) := by
  unfold predictionWNoJ
  have hpos : ∀ l : Fin N, Measurable (fun Z : Config N => position (Z l)) :=
    fun l => measurable_fst.comp (measurable_pi_apply l)
  have hvel : ∀ l : Fin N, Measurable (fun Z : Config N => velocity (Z l)) :=
    fun l => measurable_snd.comp (measurable_pi_apply l)
  have hK : ∀ l l' : Fin N, Measurable (fun Z : Config N =>
      rieszKernel α (position (Z l) - position (Z l'))) := by
    intro l l'
    exact (RieszChaos.Proofs.pr_rieszKernel_measurable α).comp
      ((hpos l).sub (hpos l'))
  have hQ : ∀ l l' : Fin N, Measurable (fun Z : Config N =>
      predictionQ α χ row N lval (position (Z l) - position (Z l'))
        (velocity (Z l) - velocity (Z l'))) := by
    intro l l'
    have hpair : Measurable (fun Z : Config N =>
        (position (Z l) - position (Z l'), velocity (Z l) - velocity (Z l'))) :=
      ((hpos l).sub (hpos l')).prodMk ((hvel l).sub (hvel l'))
    have hcomp := (measurable_predictionQ (α := α) (χ := χ) hχ row N lval).comp hpair
    simpa [Function.comp_def] using hcomp
  have hsum : Measurable (fun Z : Config N =>
      ∑ p ∈ (predictionIndexSet i j).erase k,
        ‖rieszKernel α (position (Z k) - position (Z p)) -
          predictionQ α χ row N lval (position (Z k) - position (Z p))
            (velocity (Z k) - velocity (Z p))‖) := by
    refine Finset.measurable_sum _ fun p _ => ?_
    exact ((hK k p).sub (hQ k p)).norm
  have hterm2 : Measurable (fun Z : Config N =>
      ‖rieszKernel α (position (Z k) - position (Z i))‖) :=
    (hK k i).norm
  have hadd : Measurable (fun Z : Config N =>
      (∑ p ∈ (predictionIndexSet i j).erase k,
        ‖rieszKernel α (position (Z k) - position (Z p)) -
          predictionQ α χ row N lval (position (Z k) - position (Z p))
            (velocity (Z k) - velocity (Z p))‖) +
      ‖rieszKernel α (position (Z k) - position (Z i))‖) := by
    convert hsum.add hterm2 using 1
  convert measurable_const.mul hadd using 1

lemma measurable_predictionJ_Z {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) {row : ScalesRow} {N : ℕ}
    (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (k p : Fin N) :
    Measurable (fun Z : Config N => predictionJ row N lval flow.Φ s k p Z) := by
  by_cases hkp : k = p
  · have hconst : (fun Z : Config N => predictionJ row N lval flow.Φ s k p Z) = fun _ => 0 := by
      funext Z
      simp [predictionJ, hkp]
    rw [hconst]
    exact measurable_const
  · have hfun : (fun Z : Config N => predictionJ row N lval flow.Φ s k p Z) =
        fun Z => (1 / (N : ℝ)) *
          predictionJKernel row N lval flow.Φ s (Z k) (Z p) := by
      funext Z
      simp [predictionJ, hkp]
    rw [hfun]
    have hpair : Measurable (fun Z : Config N => (Z k, Z p)) :=
      (measurable_pi_apply k).prodMk (measurable_pi_apply p)
    have hcomp := (measurable_predictionJKernel_pair (α := α) (T := T) (f := f)
      flow s (row := row) hN hl).comp hpair
    have hcomp' : Measurable (fun Z : Config N =>
        predictionJKernel row N lval flow.Φ s (Z k) (Z p)) := by
      simpa [Function.comp_def] using hcomp
    convert measurable_const.mul hcomp' using 1

lemma measurable_predictionJMatrix_Z {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) {row : ScalesRow} {N : ℕ}
    (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (k p : Fin N) :
    Measurable (fun Z : Config N => predictionJMatrix row N lval flow.Φ s Z k p) := by
  simpa [predictionJMatrix] using measurable_predictionJ_Z flow s hN hl k p

lemma measurable_predictionBStar_Z {N : ℕ} {I : Finset (Fin N)}
    {J : Config N → Fin N → Fin N → ℝ} {v : Config N → Fin N → ℝ}
    (hJ : ∀ k p : Fin N, Measurable (fun Z : Config N => J Z k p))
    (hv : ∀ k : Fin N, Measurable (fun Z : Config N => v Z k)) (k : Fin N) :
    Measurable (fun Z : Config N => predictionBStar (J Z) I (v Z) k) := by
  unfold predictionBStar
  refine Finset.measurable_sum I fun p _ => ?_
  exact (hJ k p).mul ((hv k).add (hv p))

lemma measurable_predictionBStarPow_Z {N : ℕ} {I : Finset (Fin N)}
    {J : Config N → Fin N → Fin N → ℝ} {v : Config N → Fin N → ℝ}
    (hJ : ∀ k p : Fin N, Measurable (fun Z : Config N => J Z k p))
    (hv : ∀ k : Fin N, Measurable (fun Z : Config N => v Z k)) (r : ℕ) :
    ∀ k : Fin N, Measurable (fun Z : Config N => predictionBStarPow (J Z) I r (v Z) k) := by
  induction r with
  | zero => intro k; simpa [predictionBStarPow] using hv k
  | succ r ih =>
      intro k
      have hfun : (fun Z : Config N => predictionBStarPow (J Z) I (r + 1) (v Z) k) =
          fun Z => predictionBStar (J Z) I
            (fun p => predictionBStarPow (J Z) I r (v Z) p) k := rfl
      rw [hfun]
      exact measurable_predictionBStar_Z hJ (fun p => ih p) k

lemma measurable_allRWbMean {α T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (i j : Fin N) :
    Measurable (fun Z : Config N => allRWbMean α χ row N flow s i j Z) := by
  unfold allRWbMean predictionRowMean
  refine measurable_const.mul (Finset.measurable_sum _ fun k _ => ?_)
  exact measurable_predictionWNoJ hχ row N (signB row N) i j k

lemma measurable_allRB0WMean {α T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (i j : Fin N) (hN : 1 ≤ N) :
    Measurable (fun Z : Config N => allRB0WMean α χ row N flow s i j Z) := by
  unfold allRB0WMean predictionRowMean
  refine measurable_const.mul (Finset.measurable_sum _ fun k _ => ?_)
  refine measurable_predictionBStar_Z ?_ ?_ k
  · intro k' p'
    exact measurable_predictionJMatrix_Z (α := α) (T := T) (f := f) flow s (row := row) hN (signB_pos' row hN) k' p'
  · intro p
    exact measurable_predictionWNoJ hχ row N (signB row N) i j p

lemma measurable_allRPowMean {α T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (i j : Fin N) (r : ℕ) (hN : 1 ≤ N) :
    Measurable (fun Z : Config N => allRPowMean α χ row N flow s i j r Z) := by
  unfold allRPowMean predictionRowMean
  refine measurable_const.mul (Finset.measurable_sum _ fun k _ => ?_)
  have hpow := measurable_predictionBStarPow_Z
    (I := predictionIndexSet i j)
    (J := fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z)
    (v := fun Z p => predictionWNoJ α χ row N (signB row N) i j p Z)
    (fun k' p' => measurable_predictionJMatrix_Z (α := α) (T := T) (f := f) flow s (row := row) hN (signB_pos' row hN) k' p')
    (fun p => measurable_predictionWNoJ hχ row N (signB row N) i j p) r
  refine measurable_predictionBStar_Z (I := predictionIndexSet i j) ?_ hpow k
  intro k' p'
  exact measurable_predictionJMatrix_Z (α := α) (T := T) (f := f) flow s (row := row) hN (signBPrime_pos' row hN) k' p'


lemma integrable_allRPowMean_of_Wb
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {r n : ℕ}
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hr2 : 2 ≤ r) (hrn : r ≤ n - 2)
    (hWb_int : Integrable (allRWbMean α χ row N flow s i j) (productLaw f s N)) :
    Integrable (allRPowMean α χ row N flow s i j r) (productLaw f s N) := by
  classical
  let I := predictionIndexSet i j
  let J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  have hmeas := measurable_allRPowMean χ hχ row flow s i j r hN
  have hcoeff0 : 0 ≤ (1 + 4 * 65 : ℝ) ^ (n - 1) *
      (N : ℝ) ^ (allRBadExp row * ((n - 1 : ℕ) : ℝ)) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
    have := Real.rpow_nonneg hNpos.le (allRBadExp row * ((n - 1 : ℕ) : ℝ))
    positivity
  have hdom : Integrable (fun Z => ((1 + 4 * 65 : ℝ) ^ (n - 1) *
      (N : ℝ) ^ (allRBadExp row * ((n - 1 : ℕ) : ℝ))) *
        allRWbMean α χ row N flow s i j Z) (productLaw f s N) :=
    hWb_int.const_mul _
  refine Integrable.mono' hdom hmeas.aestronglyMeasurable ?_
  filter_upwards with Z
  have hdet0 : ∀ k ∈ I,
      predictionRowSum (J0 Z) I k ≤
        65 * (signH row N) ^ 2 * (1 + (signB row N) ^ (-3 + (row.d : ℝ))) := by
    intro k hk
    exact predictionRowSum_J_le_det hrow hN (by norm_num : (0 : ℝ) ≤ 65)
      (signB_pos' row hN) (signB_le_signH row hrow hN)
      (fun k' p' => predictionJ_le_predictionH_65 (Z := Z) hframe hrow hN hs
        (Or.inl rfl) k' p') I k
  have hdet1 : ∀ k ∈ I,
      predictionRowSum (J1 Z) I k ≤
        65 * (signH row N) ^ 2 * (1 + (signBPrime row N) ^ (-3 + (row.d : ℝ))) := by
    intro k hk
    exact predictionRowSum_J_le_det hrow hN (by norm_num : (0 : ℝ) ≤ 65)
      (signBPrime_pos' row hN) (signBPrime_le_signH row hrow hN)
      (fun k' p' => predictionJ_le_predictionH_65 (Z := Z) hframe hrow hN hs
        (Or.inr rfl) k' p') I k
  have hbound := allRPowMean_le_bad (r := r) (n := n) χ row hrow hN hn hr2 hrn
    (by norm_num : (0 : ℝ) ≤ 65) (by simpa [I, J0] using hdet0)
    (by simpa [I, J1] using hdet1)
  have hnn := allRPowMean_nonneg χ row flow s i j r Z hrow hN
  have hWnn := allRWbMean_nonneg χ row flow s i j Z
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hbound


/-- Integrability field `int_pow` for `r ≥ 2`, from the `L^p` membership
of the mean row of `W^{b,-j}` (with `1 < p`). -/
theorem int_all_r_mean
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {p : ℝ}
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hp1 : 1 < p)
    (hWb_memLp : MemLp (allRWbMean α χ row N flow s i j)
        (ENNReal.ofReal p) (productLaw f s N))
    (hμ : IsProbabilityMeasure (productLaw f s N)) :
    ∀ r : ℕ, 2 ≤ r → r ≤ n - 2 →
      Integrable (allRPowMean α χ row N flow s i j r) (productLaw f s N) := by
  have hp_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    have h := ENNReal.ofReal_le_ofReal hp1.le
    simpa using h
  have hWb_int : Integrable (allRWbMean α χ row N flow s i j) (productLaw f s N) :=
    hWb_memLp.integrable hp_ge
  intro r hr2 hrn
  exact integrable_allRPowMean_of_Wb hframe hχ hrow hN hn hs hr2 hrn hWb_int


/-! ## Measurability of the discrepancy and the tail mean row -/

lemma measurable_newtonAccel {α : ℝ} (N : ℕ) (k : Fin N) :
    Measurable (fun Z : Config N => newtonAccel α N Z k) := by
  unfold newtonAccel
  have hpos : ∀ l : Fin N, Measurable (fun Z : Config N => position (Z l)) :=
    fun l => measurable_fst.comp (measurable_pi_apply l)
  have hterm : ∀ j : Fin N, Measurable (fun Z : Config N =>
      rieszKernel α (position (Z k) - position (Z j))) := by
    intro j
    exact (RieszChaos.Proofs.pr_rieszKernel_measurable α).comp ((hpos k).sub (hpos j))
  have hsum : Measurable (fun Z : Config N =>
      ∑ j ∈ Finset.univ.erase k, rieszKernel α (position (Z k) - position (Z j))) :=
    Finset.measurable_sum _ fun j _ => hterm j
  exact hsum.const_smul ((1 / (N : ℝ)) : ℝ)

lemma measurable_predictionDelta_norm {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (N : ℕ) (k : Fin N) :
    Measurable (fun Z : Config N => ‖predictionDelta α f s N Z k‖) := by
  have hTpos : 0 < T := hbase.hT
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hpos : Measurable (fun Z : Config N => position (Z k)) :=
    measurable_fst.comp (measurable_pi_apply k)
  have hfield : Measurable (fun Z : Config N => rieszField α f s (position (Z k))) :=
    (RieszChaos.Proofs.pr_field_measurable hbase.toC2 hsprof).comp hpos
  have hdelta : Measurable (fun Z : Config N => predictionDelta α f s N Z k) := by
    unfold predictionDelta
    exact (measurable_newtonAccel N k).sub hfield
  exact hdelta.norm


/-- `int_pow` for `r ≥ 2` with the `S10RowInputs.int_pow` expression
written out. -/
theorem int_pow_S10RowInputs_ge_two
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {p : ℝ}
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hp1 : 1 < p)
    (hWb_memLp : MemLp (allRWbMean α χ row N flow s i j)
        (ENNReal.ofReal p) (productLaw f s N))
    (hμ : IsProbabilityMeasure (productLaw f s N)) :
    ∀ r : ℕ, 2 ≤ r → r ≤ n - 2 →
      Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
            (predictionIndexSet i j) r
            (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k))
        (productLaw f s N) := by
  intro r hr2 hrn
  change Integrable (allRPowMean α χ row N flow s i j r) (productLaw f s N)
  exact int_all_r_mean hframe hχ hrow hN hn hs hp1 hWb_memLp hμ r hr2 hrn
