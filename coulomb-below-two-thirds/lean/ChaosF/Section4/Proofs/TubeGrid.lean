module
public import ChaosF.Section4.Proofs.TubeSelection

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-! Euclidean lattice rounding reused from Part E launch grids. -/
noncomputable def tubeGridPos (r : ℝ) (k : Fin 3 → ℤ) : Pos :=
  !₂[r * (k 0 : ℝ), r * (k 1 : ℝ), r * (k 2 : ℝ)]

lemma tube_floor_round_abs (y : ℝ) : |y - (⌊y + 1/2⌋ : ℝ)| ≤ 1/2 := by
  have h1 := Int.floor_le (y + 1/2)
  have h2 := Int.lt_floor_add_one (y + 1/2)
  rw [abs_le]
  constructor <;> linarith

/-- Nearest lattice point: the rounding error is at most `7/8 r` in `ℝ³`. -/
lemma tube_grid_round {r : ℝ} (hr : 0 < r) (x : Pos) :
    ‖x - tubeGridPos r (fun j => ⌊x j / r + 1/2⌋)‖ ≤ 7/8 * r := by
  have hc : ∀ j : Fin 3, (x j - r * (⌊x j / r + 1/2⌋ : ℝ))^2 ≤ (r/2)^2 := by
    intro j
    have h := tube_floor_round_abs (x j / r)
    have e : x j - r * (⌊x j / r + 1/2⌋ : ℝ) = r * (x j / r - (⌊x j / r + 1/2⌋ : ℝ)) := by
      field_simp
    rw [e, mul_pow]
    have h2 : (x j / r - (⌊x j / r + 1/2⌋ : ℝ))^2 ≤ (1/2)^2 := by
      have := sq_abs (x j / r - (⌊x j / r + 1/2⌋ : ℝ))
      nlinarith [abs_nonneg (x j / r - (⌊x j / r + 1/2⌋ : ℝ))]
    nlinarith [sq_nonneg r]
  have hsum : ‖x - tubeGridPos r (fun j => ⌊x j / r + 1/2⌋)‖^2 ≤ (7/8 * r)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    simp [tubeGridPos]
    nlinarith [hc 0, hc 1, hc 2, sq_nonneg r]
  have hnn : 0 ≤ ‖x - tubeGridPos r (fun j => ⌊x j / r + 1/2⌋)‖ := norm_nonneg _
  nlinarith [hsum, hnn, hr]


abbrev TubeIndex := ((Fin 3 → ℤ) × (Fin 3 → ℤ)) × ℤ

noncomputable def tubeMesh (N : ℕ) : ℝ := 1/(N:ℝ)^6

noncomputable def tubeGrid (N : ℕ) : Finset TubeIndex :=
  let P := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(N^12:ℕ):ℤ) (N^12:ℕ))
  (P ×ˢ P) ×ˢ Finset.Icc (-(N^12:ℕ):ℤ) (N^12:ℕ)

theorem tube_grid_card (N : ℕ) (hN : 2≤N) : ((tubeGrid N).card:ℝ)≤(N:ℝ)^98 := by
  let B := N^12
  let Q := Finset.Icc (-(B:ℤ)) (B:ℤ)
  have hQ : Q.card=2*B+1 := by simp [Q,Int.card_Icc]; omega
  unfold tubeGrid
  change (((Fintype.piFinset (fun _ : Fin 3 => Q) ×ˢ Fintype.piFinset (fun _ : Fin 3 => Q)) ×ˢ Q).card:ℝ)≤_
  rw [Finset.card_product,Finset.card_product,Fintype.card_piFinset]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,hQ,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have hn : (2:ℝ)≤N := by exact_mod_cast hN
  have hh : 2*(B:ℝ)+1≤(N:ℝ)^14 := by
    have hb : (1:ℝ)≤(B:ℝ) := by exact_mod_cast (show 1≤B by unfold B; exact Nat.one_le_pow 12 N (by omega))
    have hn2 : 4≤(N:ℝ)^2 := by nlinarith
    calc
      _ ≤ 4*(B:ℝ) := by linarith
      _ ≤ (N:ℝ)^2*(B:ℝ) := mul_le_mul_of_nonneg_right hn2 (by positivity)
      _ = _ := by unfold B; push_cast; ring
  have hpow := pow_le_pow_left₀ (by positivity : 0≤2*(B:ℝ)+1) hh 7
  convert hpow using 1 <;> ring

theorem tube_mesh_pos (N : ℕ) (hN : 2≤N) : 0<tubeMesh N := by
  unfold tubeMesh
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  positivity

theorem tube_round_coord (N : ℕ) (hN : 2≤N) (y : ℝ) (hy : |y|≤4*(N:ℝ)^3) :
    ⌊y/tubeMesh N+1/2⌋ ∈ Finset.Icc (-(N^12:ℕ):ℤ) (N^12:ℕ) := by
  have hn : (2:ℝ)≤N := by exact_mod_cast hN
  have hm := tube_mesh_pos N hN
  have hbound : |y/tubeMesh N| ≤ 4*(N:ℝ)^9 := by
    rw [abs_div,abs_of_nonneg hm.le,tubeMesh,div_div_eq_mul_div,mul_comm _ ((N:ℝ)^6),div_one]
    calc
      _ ≤ (N:ℝ)^6*(4*(N:ℝ)^3) := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = _ := by ring
  have hN9 : 1≤(N:ℝ)^9 := one_le_pow₀ (by linarith)
  have hN3 : 8≤(N:ℝ)^3 := by simpa only [show (2:ℝ)^3=8 by norm_num] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hn 3
  have hbig : 4*(N:ℝ)^9+1≤(N:ℝ)^12 := by
    calc
      _ ≤ 8*(N:ℝ)^9 := by linarith
      _ ≤ (N:ℝ)^3*(N:ℝ)^9 := mul_le_mul_of_nonneg_right hN3 (by positivity)
      _ = _ := by ring
  have hf := tube_floor_round_abs (y/tubeMesh N)
  rw [Finset.mem_Icc]
  constructor
  · exact_mod_cast (show -((N:ℝ)^12)≤(⌊y/tubeMesh N+1/2⌋:ℝ) by
      have h1 := (abs_le.mp hbound).1
      have h2 := (abs_le.mp hf).2
      linarith)
  · exact_mod_cast (show (⌊y/tubeMesh N+1/2⌋:ℝ)≤(N:ℝ)^12 by
      have h1 := (abs_le.mp hbound).2
      have h2 := (abs_le.mp hf).1
      linarith)

theorem tube_round_vec (N : ℕ) (hN : 2≤N) (y : Pos) (hy : ‖y‖≤4*(N:ℝ)^3) :
    ∃ k∈Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(N^12:ℕ):ℤ) (N^12:ℕ)),
      ‖y-tubeGridPos (tubeMesh N) k‖≤tubeMesh N := by
  let k := fun j : Fin 3 => ⌊y j/tubeMesh N+1/2⌋
  refine ⟨k,Fintype.mem_piFinset.mpr (fun j => tube_round_coord N hN _ ?_),?_⟩
  · have h := PiLp.norm_apply_le y j
    rw [Real.norm_eq_abs] at h
    exact h.trans hy
  · exact (tube_grid_round (tube_mesh_pos N hN) y).trans (by linarith [tube_mesh_pos N hN])

end ChaosF.Proofs
