module

public import RieszChaos.ProofsB.SignCore.SgeWeightBlocks
public import RieszChaos.ProofsB.SignCore.SgeWeightFlow
public import RieszChaos.ProofsB.S5.S5Majorant
public import RieszChaos.ProofsB.S3.GoodMeasure

/-! # Comparability of edge weights on scaled neighbourhoods -/

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace RieszChaos.ProofsB

open G

private theorem sge_link_H_move {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcPath α T f) (flow : IndependentVlasovFlow α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Icc 0 T) {l : ℝ} (hl : IsS2Radius row N l)
    (Z W : Config N) (i j : Fin N) {ε : ℝ}
    (hε : ε * (predictionP row + 1) ≤ 1 / 2)
    (hclose : ∀ u ∈ Icc 0 (signH row N),
      ‖scalePhase (signBPrime row N) (signH row N) (independentRel flow.Φ s u (W i) (W j)) -
        scalePhase (signBPrime row N) (signH row N) (independentRel flow.Φ s u (Z i) (Z j))‖ ≤ ε) :
    predictionH row N l flow.Φ s i j W ≤ 9 * predictionH row N l flow.Φ s i j Z := by
  have hb := signBPrime_pos' row hN
  have hh := signH_pos' row hN
  have hsc := signBPrime_le_signB_le_signH row hrow hN
  have hhle := signH_le_one'' row hrow hN
  have hlp : 0 < l := hl.elim (fun e => e.symm ▸ signB_pos' row hN) (fun e => e.symm ▸ hb)
  have hlb : signBPrime row N ≤ l := hl.elim (fun e => e.symm ▸ hsc.1) (fun e => e.symm ▸ le_rfl)
  have hlh : l ≤ signH row N := hl.elim (fun e => e.symm ▸ hsc.2)
    (fun e => e.symm ▸ hsc.1.trans hsc.2)
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hε' : signBPrime row N * ε * (predictionP row + 1) ≤ l / 2 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hε hb.le).trans (by linarith)
  have hi (V : Config N) : IntervalIntegrable
      (fun u => predictionMAt row N l flow.Φ s u (V i) (V j)) volume 0 (signH row N) := by
    have hrel := (continuousOn_independentPath flow.characteristic hs hf.hT.le hhle (V i)).sub
      (continuousOn_independentPath flow.characteristic hs hf.hT.le hhle (V j))
    have hM : ContinuousOn (fun u => predictionMAt row N l flow.Φ s u (V i) (V j))
        (Icc 0 (signH row N)) := (continuous_predictionM row hN hlp).comp_continuousOn hrel
    exact hM.intervalIntegrable_of_Icc hh.le
  have hpoint := fun u hu => predictionMScaled_le_of_close row hd hrow hN hlp hlh (hclose u hu) hε'
  have hint := intervalIntegral.integral_mono_on hh.le (hi W) ((hi Z).const_mul 9)
    (fun u hu => by
      simpa only [predictionMScaled_scalePhase row N l (signBPrime row N) (signH row N)
        hb.ne' hh.ne', predictionMAt, position, velocity] using hpoint u hu)
  rw [intervalIntegral.integral_const_mul] at hint
  unfold predictionH
  exact (mul_le_mul_of_nonneg_left hint (div_nonneg hh.le (Nat.cast_nonneg _))).trans_eq (by ring)

/-- Edge weights at two configurations whose initial marks differ by a
uniformly small distance in the scaled coordinates. -/
theorem sge_label_weight_comparable {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcPath α T f) (flow : IndependentVlasovFlow α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ κ' : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 T, ∀ Z W : Config N,
      (∀ i, ‖scalePhase (signBPrime row N) (signH row N) (W i - Z i)‖ ≤ δ) →
      ∀ e, sgeLabelWeight κ' row N flow.Φ s W e ≤ 9 * sgeLabelWeight κ' row N flow.Φ s Z e := by
  obtain ⟨C, hC, hflow⟩ := sge_scaledFlow_lipschitz hf flow
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hp := predictionP_pos_s1 hd
  let δ := 1 / (4 * C * (predictionP row + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, fun κ' N hN s hs Z W hc e => ?_⟩
  induction e using Sym2.ind with
  | _ i j =>
    by_cases hij : i = j
    · simp [hij]
    have hb := signBPrime_pos' row hN
    have hh := signH_pos' row hN
    have hhle := signH_le_one'' row hrow hN
    let S := scalePhase (signBPrime row N) (signH row N)
    have hclose (u : ℝ) (hu : u ∈ Icc 0 (signH row N)) :
        ‖S (independentRel flow.Φ s u (W i) (W j)) -
          S (independentRel flow.Φ s u (Z i) (Z j))‖ ≤ 2 * C * δ := by
      have heq : S (independentRel flow.Φ s u (W i) (W j)) -
          S (independentRel flow.Φ s u (Z i) (Z j)) =
          S (independentRel flow.Φ s u (W i) (Z i)) -
          S (independentRel flow.Φ s u (W j) (Z j)) := by
        simp only [S, independentRel, scalePhase_sub]
        abel
      rw [heq]
      have hi := (hflow s hs _ _ hb hh hhle u hu (W i) (Z i)).trans
        (mul_le_mul_of_nonneg_left (hc i) hC.le)
      have hj := (hflow s hs _ _ hb hh hhle u hu (W j) (Z j)).trans
        (mul_le_mul_of_nonneg_left (hc j) hC.le)
      exact (norm_sub_le _ _).trans ((add_le_add hi hj).trans_eq (by ring))
    have hε_eq : (2 * C * δ) * (predictionP row + 1) = 1 / 2 := by
      dsimp [δ]
      field_simp [hC.ne', show predictionP row + 1 ≠ 0 by positivity] <;> ring
    have hε := hε_eq.le
    have hc₁ := sge_link_H_move hf flow row hrow hN hs (Or.inl rfl) Z W i j hε hclose
    have hc₂ := sge_link_H_move hf flow row hrow hN hs (Or.inr rfl) Z W i j hε hclose
    simp only [sge_labelWeight_apply, ite_eq_right hij]
    rw [mul_left_comm (9 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hD := (linkD_pos row hN).le
    unfold linkWeight linkH linkHPrime
    calc
      _ ≤ 9 * predictionH row N (signB row N) flow.Φ s i j Z +
          (9 * predictionH row N (signBPrime row N) flow.Φ s i j Z) / linkD row N +
          linkD row N * (9 * predictionH row N (signB row N) flow.Φ s i j Z) :=
        add_le_add (add_le_add hc₁ (div_le_div_of_nonneg_right hc₂ hD))
          (mul_le_mul_of_nonneg_left hc₁ hD)
      _ = _ := by ring

theorem sge_collapse_comparable {N r : ℕ} (blocks : Fin r → SignBlock N)
    {ω ω' : Sym2 (Fin N) → ℝ} {A : ℝ} (h : ∀ e, ω' e ≤ A * ω e)
    (e : Sym2 (Fin r ⊕ SgeOther blocks)) :
    sgeCollapseWeight blocks ω' e ≤ A * sgeCollapseWeight blocks ω e := by
  induction e using Sym2.ind with
  | _ p q =>
    simp only [sge_collapse_apply]
    split_ifs
    · simp
    · simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h _

/-- The contracted weights remain small on a fixed scaled neighbourhood
of the one-row good event. -/
theorem sge_block_edge_near {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hf : SgcPath α T f) (flow : IndependentVlasovFlow α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {κ' : ℝ} (hκ : κ' < predictionKappa) {C : ℝ} (hC : 0 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ Z W : Config N,
      SgeRowsGood C α T f χ row flow s N Z →
      (∀ i, ‖scalePhase (signBPrime row N) (signH row N) (W i - Z i)‖ ≤ δ) →
      ∀ {r : ℕ} {blocks : Fin r → SignBlock N}, SignBlocksDisjoint blocks →
        SgwEdge (sgeBlockWeight κ' row N flow.Φ s W blocks)
          ((N : ℝ) ^ (-(predictionKappa - κ') / 4)) := by
  obtain ⟨δ, hδ, hcomp⟩ := sge_label_weight_comparable hf flow row hrow
  let c := (predictionKappa - κ') / 4
  have hc : 0 < c := by dsimp [c]; linarith
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (-c)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht' : Tendsto (fun N : ℕ => 9 * (N : ℝ) ^ (-c)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (9 : ℝ)
  have hsmall := ht'.eventually_lt_const (by norm_num : (0:ℝ) < 1)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [sge_label_row_decay (flow := flow) (χ := χ) hrow hκ hC,
    eventually_ge_atTop (1 : ℕ), hsmall] with N hrowN hN hsmallN s hs Z W hg hW r blocks hd
  let ω := sgeLabelWeight κ' row N flow.Φ s W
  have hω : ∀ e, 0 ≤ ω e := sge_labelWeight_nonneg κ' row hN flow.Φ s W
  have hp : (N : ℝ) ^ (-c) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (neg_nonpos.mpr hc.le)
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [neg_div]
  apply sge_edge_of_row (sge_collapse_nonneg blocks hω) (fun p => by simp [sgeBlockWeight]) hp
  apply sge_collapse_row hd hω (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  intro i
  have ha := hrowN s Z hg i
  have hpow : (N : ℝ) ^ (-(predictionKappa - κ') / 2) =
      (N : ℝ) ^ (-c) * (N : ℝ) ^ (-c) := by
    rw [← Real.rpow_add hNp]
    congr 1
    dsimp [c]
    ring
  rw [hpow] at ha
  change _ ≤ (N : ℝ) ^ (-c) / 3
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, 9 * sgeLabelWeight κ' row N flow.Φ s Z s(i,j) :=
      Finset.sum_le_sum (fun j _ => hcomp κ' N hN s hs Z W hW s(i,j))
    _ = 9 * ∑ j ∈ Finset.univ.erase i, sgeLabelWeight κ' row N flow.Φ s Z s(i,j) := by
      rw [Finset.mul_sum]
    _ ≤ 9 * ((N : ℝ) ^ (-c) * (N : ℝ) ^ (-c) / 3) :=
      mul_le_mul_of_nonneg_left ha (by norm_num)
    _ = (9 * (N : ℝ) ^ (-c)) * ((N : ℝ) ^ (-c) / 3) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hsmallN.le

#print axioms sge_collapse_comparable
#print axioms sge_block_edge_near
#print axioms sge_link_H_move
#print axioms sge_label_weight_comparable

end RieszChaos.ProofsB
