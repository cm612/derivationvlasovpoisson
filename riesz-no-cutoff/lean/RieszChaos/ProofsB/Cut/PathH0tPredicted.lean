module

public import RieszChaos.ProofsB.Cut.PathH0tForce
public import RieszChaos.ProofsB.Cut.PathH0tPicardStep
public import RieszChaos.ProofsB.Cut.MovingPaths

@[expose] public section
namespace RieszChaos.ProofsB

open Set

/-- Linear growth of a phase path and its full first jet on a unit
offset window. -/
def cut_path_linear_jet {N : ℕ} (P : ℝ × ℝ × Config N → Phase) : Prop :=
  ∃ C ≥ 0, ∀ t ∈ Icc 0 1, ∀ x : ℝ × Config N, ‖P (t,x)‖ ≤ C*(1+‖x.2‖) ∧
    ‖fderiv ℝ P (t,x)‖ ≤ C*(1+‖x.2‖)

theorem cut_path_slice_jet {N : ℕ} {P : ℝ × ℝ × Config N → Phase}
    (hP : ContDiff ℝ 1 P) (t : ℝ) (x : ℝ × Config N) :
    ‖fderiv ℝ (fun y => P (t,y)) x‖ ≤ ‖fderiv ℝ P (t,x)‖ := by
  let L := ContinuousLinearMap.inr ℝ ℝ (ℝ × Config N)
  have h₁ : HasFDerivAt (fun y : ℝ × Config N => (t,y)) L x := by
    exact (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hd : HasFDerivAt (fun y => P (t,y)) _ x :=
    (hP.differentiable (by norm_num) (t,x)).hasFDerivAt.comp x h₁
  rw [hd.fderiv]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  change max ‖(0:ℝ)‖ ‖y‖ ≤ 1*‖y‖
  simp

/-- The finite force-sum update preserves linear growth of the
phase paths and full parameter jets. -/
theorem cut_path_label_update (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) {l : ℝ}
    (hl : 0 < l) (hlh : l ≤ signH D.row N) (S : Finset (Fin N)) (k : Fin N)
    (P : ℝ × ℝ × Config N → Phase) (R : Fin N → ℝ × ℝ × Config N → Phase)
    (hP : ContDiff ℝ 1 P) (hR : ∀ a, ContDiff ℝ 1 (R a))
    (hPj : cut_path_linear_jet P) (hRj : ∀ a, cut_path_linear_jet (R a)) :
    cut_path_linear_jet (fun p : ℝ × ℝ × Config N =>
      integralUpdate (fun t => (N:ℝ)⁻¹ • ∑ a ∈ S,
        predictionQ D.α D.χ D.row N l (position (P (t,p.2) - R a (t,p.2)))
          (velocity (P (t,p.2) - R a (t,p.2)))) (p.2.2 k) p.1) := by
  classical
  obtain ⟨C,hC,HC⟩ := hPj
  choose B hB HB using hRj
  obtain ⟨K,hK,HK⟩ := cut_path_force_jet D hN hl hlh
  let M := C + ∑ a, B a
  have hsum : 0 ≤ ∑ a, B a := Finset.sum_nonneg fun a _ => hB a
  have hM : 0 ≤ M := add_nonneg hC hsum
  let F (p : Phase) := predictionQ D.α D.χ D.row N l p.1 p.2
  have hF : ContDiff ℝ 1 F :=
    (contDiff_predictionQ' (α := D.α) D.hχ D.row hN hl).of_le (by norm_cast)
  let z (x : ℝ × Config N) := x.2 k
  let W (x : ℝ × Config N) := 1 + ‖x.2‖
  have hz : ContDiff ℝ 1 z :=
    (contDiff_apply ℝ (fun _ : Fin N => Phase) k).comp contDiff_snd
  have hW (x) : 1 ≤ W x := le_add_of_nonneg_right (norm_nonneg _)
  have hz₀ (x) : ‖z x‖ ≤ (1:ℝ)*W x :=
    (norm_le_pi_norm x.2 k).trans (by unfold W; linarith)
  have hz₁ (x) : ‖fderiv ℝ z x‖ ≤ (1:ℝ)*W x := by
    let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) k).comp
      (ContinuousLinearMap.snd ℝ ℝ (Config N))
    have hd : HasFDerivAt z L x := L.hasFDerivAt
    rw [hd.fderiv]
    apply ((ContinuousLinearMap.opNorm_le_bound L zero_le_one) ?_).trans
      (by simpa using hW x)
    intro y
    change ‖y.2 k‖ ≤ 1*max ‖y.1‖ ‖y.2‖
    simpa only [one_mul] using (norm_le_pi_norm y.2 k).trans (le_max_right ..)
  refine cut_path_picard_step S (N:ℝ)⁻¹ F hF hK HK P R hP hR z hz W hW hM
    zero_le_one hz₀ hz₁ (fun t ht x => ?_) (fun a t ht x => ?_)
  · exact (cut_path_slice_jet hP t x).trans ((HC t ht x).2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsum) (zero_le_one.trans (hW x))))
  · have hb' : B a ≤ M := (Finset.single_le_sum (fun a _ => hB a)
      (Finset.mem_univ a)).trans (le_add_of_nonneg_left hC)
    exact (cut_path_slice_jet (hR a) t x).trans ((HB a t ht x).2.trans
      (mul_le_mul_of_nonneg_right hb' (zero_le_one.trans (hW x))))

/-- The sole flow-growth input for the Picard paths is the independent
trajectory at depth zero. -/
def cut_path_independent_jet_at (D : CutTrial) : Prop :=
  ∀ N (k : Fin N), cut_path_linear_jet
    (fun p => independentPath D.flow.Φ p.2.1 p.1 (p.2.2 k))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
theorem cut_path_background_jet (D : CutTrial) (hf : cut_flow_smooth D)
    (hbase : cut_path_independent_jet_at D) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N) (m : ℕ) (k : Fin N) :
    cut_path_linear_jet (fun p =>
      backgroundPath D.α D.χ D.row D.flow.Φ n p.2.1 N i j m k p.1 p.2.2) := by
  induction m generalizing k with
  | zero => exact hbase N k
  | succ m ih =>
    by_cases hk : k = i ∨ k = j
    · simpa only [backgroundPath,dite_eq_left hk] using hbase N k
    simp only [backgroundPath,dite_eq_right hk]
    let l := if m + 1 = n then signBPrime D.row N else signB D.row N
    have hl : 0 < l := by
      unfold l
      split
      · exact signBPrime_pos' D.row hN
      · exact signB_pos' D.row hN
    have hlh : l ≤ signH D.row N := by
      unfold l
      split
      · exact signBPrime_le_signH D.row D.hrow hN
      · exact signB_le_signH D.row D.hrow hN
    let R (a : Fin N) (p : ℝ × ℝ × Config N) :=
      backgroundPath D.α D.χ D.row D.flow.Φ n p.2.1 N i j m a p.1 p.2.2
    exact cut_path_label_update D hN hl hlh ((predictionIndexSet i j).erase k) k (R k) R
      (cut_moving_background D hf n hN i j m k)
      (cut_moving_background D hf n hN i j m) (ih k) ih

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
theorem cut_path_tested_jet (D : CutTrial) (hf : cut_flow_smooth D)
    (hbase : cut_path_independent_jet_at D) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (i j k : Fin N) (m : ℕ) :
    cut_path_linear_jet (fun p =>
      testedPath D.α D.χ D.row D.flow.Φ n p.2.1 N i j k m p.1 p.2.2) := by
  induction m with
  | zero => exact hbase N k
  | succ m ih =>
    simp only [testedPath]
    let R (a : Fin N) (p : ℝ × ℝ × Config N) :=
      backgroundPath D.α D.χ D.row D.flow.Φ n p.2.1 N i j n a p.1 p.2.2
    let P (p : ℝ × ℝ × Config N) :=
      testedPath D.α D.χ D.row D.flow.Φ n p.2.1 N i j k m p.1 p.2.2
    exact cut_path_label_update D hN (signB_pos' D.row hN) (signB_le_signH D.row D.hrow hN)
      (predictionIndexSet i j) k P R (cut_moving_tested D hf n hN i j k m)
      (cut_moving_background D hf n hN i j n) ih (cut_path_background_jet D hf hbase n hN i j n)

theorem cut_path_predicted_jet (D : CutTrial) (hf : cut_flow_smooth D)
    (hbase : cut_path_independent_jet_at D) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (i j k : Fin N) :
    cut_path_linear_jet (fun p =>
      predictedPath D.α D.χ D.row D.flow.Φ n p.2.1 N i j k p.1 p.2.2) := by
  unfold predictedPath
  by_cases h : i ≠ j
  · simp only [dite_eq_left h]
    by_cases hi : k = i
    · simp only [dite_eq_left hi]
      exact cut_path_tested_jet D hf hbase n hN i j i n
    simp only [dite_eq_right hi]
    by_cases hj : k = j
    · simp only [dite_eq_left hj]
      exact cut_path_tested_jet D hf hbase n hN i j j n
    simp only [dite_eq_right hj]
    exact cut_path_background_jet D hf hbase n hN i j n k
  simp only [dite_eq_right h]
  exact hbase N k

end RieszChaos.ProofsB
