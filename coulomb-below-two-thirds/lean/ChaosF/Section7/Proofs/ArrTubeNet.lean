module

public import ChaosF.Section4.Proofs.CappedGrid
public import ChaosF.Section4.Proofs.TubeGrid
public import ChaosF.Section7.Proofs.OutFarSpeed
public import ChaosF.Section7.RestartDefs

/-! # Short-time reference tubes and finite grids -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical

theorem arr_tube_flow {E : Env} {pad Cf cf s t : ℝ}
    (hE : E.Good pad Cf cf) (hs : s ∈ Icc 0 E.T) (ht : t ∈ Icc 0 E.T)
    {τ : ℝ} (hτ : (1+Cf)*τ ≤ 1/2) (hl : |t-s| ≤ τ) (w w' : Phase) :
    ‖E.φ t s w - E.φ t s w'‖ ≤ 2*‖w-w'‖ := by
  rcases le_total s t with h|h
  · let I : Step 2 := ⟨s,t,τ,0,∅,0⟩
    have hi : I.InTime E.T := ⟨hs.1,h,ht.2,(le_abs_self _).trans hl⟩
    exact capped_reference_lip I E hE hi hτ false w w' t ⟨h,le_rfl⟩
  · let I : Step 2 := ⟨t,s,τ,0,∅,0⟩
    have hi : I.InTime E.T := ⟨ht.1,h,hs.2,by
      change s-t ≤ τ
      rw [abs_sub_comm] at hl
      exact (le_abs_self _).trans hl⟩
    exact capped_reference_lip I E hE hi hτ true w w' t ⟨le_rfl,h⟩

theorem arr_tube_code {N : ℕ} (hN : 2≤N) (x v : Pos) (l : ℝ)
    (hx : ‖x‖ ≤ 4*(N:ℝ)^3) (hv : ‖v‖ ≤ 4*(N:ℝ)^3) (hl : |l| ≤ 4*(N:ℝ)^3) :
    ∃ g ∈ tubeGrid N,
      ‖x - tubeGridPos (tubeMesh N) g.1.1‖ ≤ tubeMesh N ∧
      ‖v - tubeGridPos (tubeMesh N) g.1.2‖ ≤ tubeMesh N ∧
      |l - tubeMesh N * g.2| ≤ tubeMesh N := by
  obtain ⟨i,hi,he⟩ := tube_round_vec N hN x hx
  obtain ⟨j,hj,hf⟩ := tube_round_vec N hN v hv
  have hk := tube_round_coord N hN l hl
  refine ⟨((i,j),_),Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hk⟩,he,hf,?_⟩
  have hp := tube_mesh_pos N hN
  have h := tube_floor_round_abs (l / tubeMesh N)
  have heq := mul_le_mul_of_nonneg_left h hp.le
  rw [← abs_of_pos hp,← abs_mul] at heq
  rw [abs_of_pos hp,mul_sub,mul_div_cancel₀ _ hp.ne'] at heq
  exact heq.trans (by linarith)

def arr_TubeClose {N : ℕ} (x v : Pos) (l : ℝ) (g : TubeIndex) : Prop :=
  ‖x - tubeGridPos (tubeMesh N) g.1.1‖ ≤ tubeMesh N ∧
  ‖v - tubeGridPos (tubeMesh N) g.1.2‖ ≤ tubeMesh N ∧
  |l - tubeMesh N * g.2| ≤ tubeMesh N

theorem arr_tube_close {N : ℕ} {x v x' v' : Pos} {l l' : ℝ} {g : TubeIndex}
    (h : arr_TubeClose (N:=N) x v l g) (h' : arr_TubeClose (N:=N) x' v' l' g) :
    ‖x-x'‖ ≤ 2*tubeMesh N ∧ ‖v-v'‖ ≤ 2*tubeMesh N ∧ |l-l'| ≤ 2*tubeMesh N := by
  rw [two_mul]
  exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h.1 ((norm_sub_rev _ _).le.trans h'.1)),
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h.2.1 ((norm_sub_rev _ _).le.trans h'.2.1)),
    (abs_sub_le _ _ _).trans (add_le_add h.2.2 ((abs_sub_comm _ _).le.trans h'.2.2))⟩

end ChaosF.Proofs
