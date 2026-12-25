module
public import ChaosF.Section4.Proofs.PackingRow

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- The point-in-time packing estimate is the zero-length tube test.
Only the retained trajectories need to be close to their free flights. -/
theorem contact_ball_from_tube {N : ℕ} (Z : Config N) (Del S : Finset (Fin N))
    (r u H M : ℝ) (hr : 0<r) (hH : 0<H) (hu : u∈Set.Icc (-1:ℝ) 1) (hM : 0≤M)
    (hbox : ∀ i,‖(Z i).1‖≤(N:ℝ)^3)
    (hslow : ∀ i∈S,i∉Del ∧ ‖(Z i).2‖≤logScale N^2)
    (hbox' : |u| *logScale N^2+2*r≤(N:ℝ)^3)
    (hTube : ∀ x v : Pos,‖x‖≤2*(N:ℝ)^3→‖v‖≤2*(N:ℝ)^3 →
      ∀ u₀∈Set.Icc (-1:ℝ) 1,∀ l∈Set.Icc (0:ℝ) (10*H*logScale N^2/(logScale N^2+‖v‖)),
      ((Delᶜ.filter fun i=>‖(Z i).2‖≤logScale N^2 ∧
        ∃ t∈Set.Icc u₀ (u₀+l),‖x+(t-u₀)•v-((Z i).1+t•(Z i).2)‖≤20*r).card:ℝ)≤M)
    (Y : Fin N→Pos) (hY : ∀ i∈S,‖Y i-((Z i).1+u•(Z i).2)‖≤r) (x : Pos) :
    ((S.filter fun i=>‖Y i-x‖≤r).card:ℝ)≤M := by
  let A := S.filter (fun i=>‖Y i-x‖≤r)
  change (A.card:ℝ)≤M
  by_cases hA : A.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]; simpa using hM
  obtain ⟨i,hi⟩ := hA
  obtain ⟨hiS,hdist⟩ := Finset.mem_filter.mp hi
  have hfree : ‖(Z i).1+u•(Z i).2‖≤(N:ℝ)^3+|u| *logScale N^2 := by
    refine (norm_add_le _ _).trans (add_le_add (hbox i) ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hslow i hiS).2 (abs_nonneg _)
  have hx : ‖x‖≤2*(N:ℝ)^3 := by
    have he : x=((Z i).1+u•(Z i).2)+(Y i-((Z i).1+u•(Z i).2))+(x-Y i) := by abel
    calc
      ‖x‖ = ‖((Z i).1+u•(Z i).2)+(Y i-((Z i).1+u•(Z i).2))+(x-Y i)‖ := congrArg (fun z : Pos=>‖z‖) he
      _ ≤ ‖((Z i).1+u•(Z i).2)+(Y i-((Z i).1+u•(Z i).2))‖+‖x-Y i‖ := norm_add_le _ _
      _ ≤ ((N:ℝ)^3+|u| *logScale N^2+r)+r := add_le_add ( (norm_add_le _ _).trans (add_le_add hfree (hY i hiS))) (by rwa [norm_sub_rev])
      _ ≤ _ := by linarith
  have hsub : A⊆Delᶜ.filter (fun i=>‖(Z i).2‖≤logScale N^2 ∧ ∃ t∈Set.Icc u (u+0),‖x+(t-u)•(0:Pos)-((Z i).1+t•(Z i).2)‖≤20*r) := by
    intro j hj
    obtain ⟨hjS,hjdist⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (hslow j hjS).1,(hslow j hjS).2,u,⟨le_rfl,by simp⟩,?_⟩
    simp only [smul_zero,add_zero]
    have he := norm_sub_le_norm_sub_add_norm_sub x (Y j) ((Z j).1+u•(Z j).2)
    rw [norm_sub_rev x (Y j)] at he
    linarith [hY j hjS]
  exact (by exact_mod_cast Finset.card_le_card hsub : (A.card:ℝ)≤_).trans
    (hTube x 0 hx (by simp) u hu 0 ⟨le_rfl,by positivity⟩)
end ChaosF.Proofs
