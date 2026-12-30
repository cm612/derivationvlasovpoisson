module

public import RieszChaos.ProofsB.Cut.RowBudget
public import RieszChaos.ProofsB.Cut.RowTime
public import RieszChaos.ProofsB.Cut.PackNormalized

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Function

noncomputable def cut_row_term (D : CutTrial) (n : ℕ) {N : ℕ} (s : ℝ)
    (w : ℝ → ℝ) (a : CutTreeBlock N) (Z : Config N) : ℝ :=
  (N:ℝ)⁻¹ * cut_row_piece D n s w a Z

def cut_row_card {N : ℕ} {ι : Type} [Fintype ι] (a : ι → CutTreeBlock N) (tr : Bool) : Prop :=
  (∀ i, (a i).k.isSome = tr) ∧
    (Fintype.card ι : ℝ) ≤ ((N:ℝ) * (if tr then (N:ℝ) else 1)) * N

theorem cut_row_pack (D : CutTrial) (hsign : cut_signed_at D) :
    cut_uniform D (fun N => (N:ℝ)^(-192/100:ℝ)) fun n N s B =>
      cut_row_moments D n N s →
      ∀ (ι : Type) [Fintype ι] (a : ι → CutTreeBlock N) (tr : Bool), cut_row_card a tr →
      ∀ w : ℝ → ℝ, Measurable w → (∀ t ∈ Icc 0 (signH D.row N), |w t| ≤ 1) →
      let P := fun Z => cut_pack (fun i => cut_row_term D n s w (a i) Z)
        (fun i => cut_tree_block_marks (a i)) 64 Finset.univ
      Integrable P (productLaw (D.F N) s N) ∧ |∫ Z, P Z ∂productLaw (D.F N) s N| ≤ B := by
  unfold cut_uniform
  filter_upwards [cut_row_time D hsign] with n hn
  intro η hη
  obtain ⟨C,hC,H⟩ := hn η hη
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N H hN
  intro s hs hm ι _ a tr hcard w hw hwi
  let R := signRstar D.row N ^ (2+(D.row.d:ℝ))
  let M := if tr then signM D.row N else 1
  have hc : 0 ≤ C * (N:ℝ)^η := by positivity
  have hd : 0 ≤ R * M := by
    have := signm_pos D.row hN
    have := signRstar_pos D.row hN
    unfold R M signM
    split <;> positivity
  let μ := productLaw (D.F N) s N
  have hf (f : Fin 64 → ι) (hf : Pairwise (fun i j =>
      Disjoint (cut_tree_block_marks (a (f i))) (cut_tree_block_marks (a (f j))))) :
      let X := fun Z => ∏ i, cut_row_piece D n s w (a (f i)) Z
      Integrable X μ ∧ |∫ Z, X Z ∂μ| ≤ C * (N:ℝ)^η * (R*M)^64 := by
    obtain ⟨hi,hb⟩ := H s hs hm (a ∘ f) hf w hw hwi
    refine ⟨hi,hb.trans_eq ?_⟩
    rw [cut_row_count D (a ∘ f) tr (fun i => hcard.1 _),mul_pow,mul_assoc]
  obtain ⟨hi,hb⟩ := cut_pack_normalized (μ := μ) (r := 64) hN
    (fun i => cut_row_piece D n s w (a i)) (fun i => cut_tree_block_marks (a i)) hc hd
    hcard.2 hf
  exact ⟨hi,hb.trans (mul_le_mul_of_nonneg_left (cut_row_budget D.hrow hN tr) hc)⟩

end RieszChaos.ProofsB
