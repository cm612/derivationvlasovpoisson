module
public import ChaosF.Section4.Proofs.TubeGrid
public import ChaosF.Section5.MidDefs

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S5

/-- Polynomial spatial grid contained in the frozen posGrid. The
radius of its ambient box is deliberately smaller than N^4. -/
noncomputable def lightMesh (N : ℕ) : ℝ := (N:ℝ)^(-10:ℝ)

noncomputable def lightGrid (N : ℕ) : Finset Pos :=
  (Fintype.piFinset (fun _ : Fin 3=>Finset.Icc (-(N^13:ℕ):ℤ) (N^13:ℕ))).image (tubeGridPos (lightMesh N))

theorem light_mesh_pos (N : ℕ) (hN : 2 ≤ N) : 0 < lightMesh N :=
  Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _

theorem light_mesh_eq (N : ℕ) (hN : 2 ≤ N) : lightMesh N=((N:ℝ)^10)⁻¹ := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold lightMesh
  rw [Real.rpow_neg hn.le]
  norm_num

theorem light_grid_subset (N : ℕ) (hN : 2 ≤ N) : (lightGrid N : Set Pos)⊆posGrid N := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have he : ∀ i : Fin 3,|(u i:ℝ)| ≤ (N:ℝ)^13 := by
    intro i
    have h := Fintype.mem_piFinset.mp hu i
    rw [Finset.mem_Icc] at h
    exact abs_le.mpr ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
  have hcoord (i : Fin 3) : |tubeGridPos (lightMesh N) u i| ≤ (N:ℝ)^3 := by
    have hh := mul_le_mul_of_nonneg_left (he i) (light_mesh_pos N hN).le
    have heq : lightMesh N*(N:ℝ)^13=(N:ℝ)^3 := by
      rw [light_mesh_eq N hN,show (13:ℕ)=10+3 by norm_num,pow_add,←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
    have hu' : tubeGridPos (lightMesh N) u i=lightMesh N*(u i:ℝ) := by
      fin_cases i <;> simp [tubeGridPos]
    rw [hu',abs_mul,abs_of_pos (light_mesh_pos N hN)]
    exact hh.trans_eq heq
  refine ⟨?_,?_⟩
  · have hs : ‖tubeGridPos (lightMesh N) u‖^2 ≤ 3*((N:ℝ)^3)^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three,Real.norm_eq_abs]
      nlinarith only [pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2,pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2,pow_le_pow_left₀ (abs_nonneg _) (hcoord 2) 2]
    have hN3 : 0 ≤ (N:ℝ)^3 := by positivity
    have hN4 : 4 ≤ (N:ℝ)^2 := by nlinarith
    have h4 : 3*((N:ℝ)^3)^2 ≤ ((N:ℝ)^4)^2 := by
      have he := mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ (N:ℝ)^2 by linarith) (sq_nonneg ((N:ℝ)^3))
      nlinarith only [he]
    have he := hs.trans h4
    nlinarith [norm_nonneg (tubeGridPos (lightMesh N) u),show 0 ≤ (N:ℝ)^4 by positivity]
  · intro i
    refine ⟨u i,?_⟩
    fin_cases i <;> simp [tubeGridPos,lightMesh,mul_comm]

theorem light_grid_card (N : ℕ) (hN : 2 ≤ N) : ((lightGrid N).card:ℝ) ≤ (N:ℝ)^45 := by
  let B := N^13
  let Q := Finset.Icc (-(B:ℤ)) (B:ℤ)
  have hQ : Q.card=2*B+1 := by simp [Q,Int.card_Icc]; omega
  have he : ((lightGrid N).card:ℝ) ≤ (Fintype.piFinset (fun _ : Fin 3=>Q)).card := by
    exact_mod_cast card_image_le
  rw [Fintype.card_piFinset] at he
  simp only [prod_const,card_univ,Fintype.card_fin,hQ,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at he
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hB : 1 ≤ (B:ℝ) := by exact_mod_cast (show 1 ≤ B by unfold B; exact Nat.one_le_pow 13 N (by omega))
  have he' : 2*(B:ℝ)+1 ≤ (N:ℝ)^15 := by
    calc
      _ ≤ 4*(B:ℝ) := by linarith
      _ ≤ (N:ℝ)^2*B := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by unfold B; push_cast; ring
  exact he.trans ((pow_le_pow_left₀ (by positivity) he' 3).trans_eq (by ring))

theorem light_grid_cover (N : ℕ) (hN : 2 ≤ N) (x : Pos) (hx : ‖x‖ ≤ (N:ℝ)^2) :
    ∃ y∈lightGrid N,‖x-y‖ ≤ lightMesh N := by
  let u := fun i : Fin 3=>⌊x i/lightMesh N+1/2⌋
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hm := light_mesh_pos N hN
  have hu : u∈Fintype.piFinset (fun _ : Fin 3=>Finset.Icc (-(N^13:ℕ):ℤ) (N^13:ℕ)) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    have hxi : |x i| ≤ (N:ℝ)^2 := (show |x i|≤‖x‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i).trans hx
    have h := tube_floor_round_abs (x i/lightMesh N)
    have hbound : |x i/lightMesh N| ≤ (N:ℝ)^12 := by
      rw [abs_div,abs_of_pos hm,light_mesh_eq N hN,div_inv_eq_mul]
      exact (mul_le_mul_of_nonneg_right hxi (by positivity : 0 ≤ (N:ℝ)^10)).trans_eq (by ring)
    have hB : (N:ℝ)^12+1 ≤ (N:ℝ)^13 := by
      have h1 : (1:ℝ) ≤ (N:ℝ)^12 := one_le_pow₀ (by linarith)
      have he := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (N:ℝ)^12)
      rw [show (N:ℝ)*(N:ℝ)^12=(N:ℝ)^13 by ring] at he
      linarith
    rw [Finset.mem_Icc]
    constructor
    · exact_mod_cast (show -((N:ℝ)^13) ≤ (u i:ℝ) by unfold u; linarith [(abs_le.mp h).2,(abs_le.mp hbound).1])
    · exact_mod_cast (show (u i:ℝ) ≤ (N:ℝ)^13 by unfold u; linarith [(abs_le.mp h).1,(abs_le.mp hbound).2])
  refine ⟨tubeGridPos (lightMesh N) u,mem_image.mpr ⟨u,hu,rfl⟩,?_⟩
  exact (tube_grid_round hm x).trans (by linarith)

end ChaosF.Proofs
