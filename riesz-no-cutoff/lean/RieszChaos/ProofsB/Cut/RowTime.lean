module

public import RieszChaos.ProofsB.Cut.RowBlock
public import RieszChaos.ProofsB.Cut.RowJoint
public import RieszChaos.ProofsB.Cut.TreeImpulseTail

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Function

noncomputable def cut_row_piece (D : CutTrial) (n : ℕ) {N : ℕ} (s : ℝ)
    (w : ℝ → ℝ) (a : CutTreeBlock N) (Z : Config N) : ℝ :=
  ∫ t in Ioc 0 (signH D.row N), w t * (cut_raw D n N s a.i a.j t Z * cut_row_coeff D a Z)

def cut_row_moments (D : CutTrial) (n N : ℕ) (s : ℝ) : Prop :=
  ∀ i j : Fin N, i ≠ j → Integrable (fun Z => cut_triple_abs_visit D n N s i j Z ^ 64)
    (productLaw (D.F N) s N)

theorem cut_row_moments_ordinary (D : CutTrial) (hD : cut_forest_ordinary D) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n → cut_row_moments D n N s := by
  obtain ⟨_,_,H⟩ := cut_tree_impulse_tail D hD (show (0:ℝ) < 1 by norm_num) 32 1
  filter_upwards [H] with N H
  exact fun s hs n hn i j hij => (H s hs n hn i j hij).1

set_option maxHeartbeats 550000 in
theorem cut_row_time (D : CutTrial) (hsign : cut_signed_at D) :
    cut_uniform D (fun N => (signRstar D.row N ^ (2 + (D.row.d : ℝ)))^64)
      fun n N s B => cut_row_moments D n N s →
      ∀ a : Fin 64 → CutTreeBlock N,
      Pairwise (fun i j => Disjoint (cut_tree_block_marks (a i)) (cut_tree_block_marks (a j))) →
      ∀ w : ℝ → ℝ, Measurable w → (∀ t ∈ Icc 0 (signH D.row N), |w t| ≤ 1) →
      let X := fun Z => ∏ e, cut_row_piece D n s w (a e) Z
      Integrable X (productLaw (D.F N) s N) ∧
        |∫ Z, X Z ∂productLaw (D.F N) s N| ≤
          B * signM D.row N ^ signTripleCount (fun e => cut_row_block D (a e)) := by
  unfold cut_uniform
  filter_upwards [hsign 64 le_rfl] with n hn
  intro η hη
  obtain ⟨C,hC,H⟩ := hn η hη
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N H hN
  intro s hs hm a ha w hw hw'
  let μ := productLaw (D.F N) s N
  let : SFinite μ := by unfold μ productLaw productMeasure; infer_instance
  let L := fun i => cut_raw D n N s (a i).i (a i).j
  let A := fun i => cut_row_coeff D (a i)
  let F := fun i t Z => L i t Z * A i Z
  let b := fun e => cut_row_block D (a e)
  have hd : SignBlocksDisjoint b := by
    intro i j hij
    rw [show (b i).indices = _ from (cut_row_indices D (a i)).1,
      show (b j).indices = _ from (cut_row_indices D (a j)).1]
    exact ha hij
  let h := signH D.row N
  have hh := signH_pos D.row hN
  have hi : Integrable (fun q : Config N × (Fin 64 → ℝ) =>
      ∏ e, w (q.2 e) * F e (q.2 e) q.1) (μ.prod (cut_timeLaw h 64)) := by
    refine cut_row_joint L w A (fun e => cut_triple_raw_measurable D n N s hN
      (cut_triple_symbol_continuous D N hN).measurable _ _) hw
      (fun e => (cut_row_valid D hN _).2) hw' (fun e Z => (cut_row_dom D _ Z).2) ?_ ?_
    · intro e Z
      have hc := (cut_triple_raw_continuousOn D n N hN s hs _ _ (a e).pred_ne Z
        (cut_triple_symbol_continuous D N hN)).abs
      exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · intro e
      have hm' := hm _ _ (a e).pred_ne
      simpa only [cut_triple_abs_visit,intervalIntegral.integral_of_le hh.le] using hm'
  have ht (u : Fin 64 → ℝ) (hu : ∀ e, u e ∈ Icc 0 h) :
      |∫ Z, ∏ i, F i (u i) Z ∂μ| ≤ C * (N:ℝ)^η *
      (signRstar D.row N ^ (2+(D.row.d:ℝ)) / h)^64 * signM D.row N ^ signTripleCount b := by
    have hx := (H s hs b hd (fun i => (cut_row_valid D hN _).1)
      (fun i => cut_row_unit D _) u hu).2
    simp only [b, cut_row_value] at hx
    exact hx
  obtain ⟨hI,hB⟩ := cut_sign_time_conditional hh.le F (fun _ => w) (fun _ => hw') hi ht
  refine ⟨hI,hB.trans_eq ?_⟩
  dsimp only [h,b]
  rw [mul_right_comm _ (signM D.row N ^ _),mul_assoc _ ((_ / _) ^ 64) _,
    ← mul_pow,div_mul_cancel₀ _ hh.ne']

end RieszChaos.ProofsB
