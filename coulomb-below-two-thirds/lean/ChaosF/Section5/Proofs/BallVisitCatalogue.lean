module
public import ChaosF.Section5.Proofs.LightGrid
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Finset.Powerset

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S5

/-- Polynomial enumeration that contains the entire frozen posGrid,
not only the smaller grid used for the light-row cover. -/
noncomputable def ballVisitGrid (N : ℕ) : Finset Pos :=
  (Fintype.piFinset (fun _ : Fin 3=>Finset.Icc (-(N^14:ℕ):ℤ) (N^14:ℕ))).image (tubeGridPos (lightMesh N))

theorem ball_visit_grid_contains (N : ℕ) (hN : 2≤N) : posGrid N⊆(ballVisitGrid N : Set Pos) := by
  intro x hx
  choose k hk using hx.2
  have hm := light_mesh_pos N hN
  have hcoord (i : Fin 3) : |(k i:ℝ)|≤(N:ℝ)^14 := by
    have hxi : |x i|≤(N:ℝ)^4 := (show |x i|≤‖x‖ from by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i).trans hx.1
    rw [hk i,abs_mul] at hxi
    change |(k i:ℝ)| * |lightMesh N|≤(N:ℝ)^4 at hxi
    rw [abs_of_pos hm] at hxi
    rw [light_mesh_eq N hN] at hxi
    have he : |(k i:ℝ)| / (N:ℝ)^10≤(N:ℝ)^4 := by rwa [div_eq_mul_inv]
    exact ((div_le_iff₀ (by positivity : 0<(N:ℝ)^10)).mp he).trans_eq (by rw [←pow_add])
  have hk' : k∈Fintype.piFinset (fun _ : Fin 3=>Finset.Icc (-(N^14:ℕ):ℤ) (N^14:ℕ)) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    rw [Finset.mem_Icc]
    exact ⟨by exact_mod_cast (abs_le.mp (hcoord i)).1,by exact_mod_cast (abs_le.mp (hcoord i)).2⟩
  refine Finset.mem_image.mpr ⟨k,hk',?_⟩
  ext i
  fin_cases i <;> simp [tubeGridPos,lightMesh,hk,mul_comm]

theorem ball_visit_grid_card (N : ℕ) (hN : 2≤N) : ((ballVisitGrid N).card:ℝ)≤(N:ℝ)^48 := by
  let B := N^14
  let Q := Finset.Icc (-(B:ℤ)) (B:ℤ)
  have hQ : Q.card=2*B+1 := by simp [Q,Int.card_Icc]; omega
  have he : ((ballVisitGrid N).card:ℝ)≤(Fintype.piFinset (fun _ : Fin 3=>Q)).card := by exact_mod_cast card_image_le
  rw [Fintype.card_piFinset] at he
  simp only [prod_const,card_univ,Fintype.card_fin,hQ,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at he
  have hn : (2:ℝ)≤N := by exact_mod_cast hN
  have hB : 1≤(B:ℝ) := by exact_mod_cast (show 1≤B by unfold B; exact Nat.one_le_pow 14 N (by omega))
  have he' : 2*(B:ℝ)+1≤(N:ℝ)^16 := by
    calc _ ≤ 4*(B:ℝ) := by linarith
      _ ≤ (N:ℝ)^2*B := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by unfold B; push_cast; ring
  exact he.trans ((pow_le_pow_left₀ (by positivity) he' 3).trans_eq (by ring))

/-- The finite catalogue of all sets of at most K prescribed centres. -/
noncomputable def ballVisitCatalogue (N K : ℕ) : Finset (Finset Pos) :=
  (Finset.range (K+1)).biUnion (fun k=>(ballVisitGrid N).powersetCard k)

theorem ball_visit_catalogue_mem (N K : ℕ) (hN : 2≤N) (Cs : Finset Pos)
    (hCs : (Cs:Set Pos)⊆posGrid N) (hK : Cs.card≤K) : Cs∈ballVisitCatalogue N K := by
  exact Finset.mem_biUnion.mpr ⟨Cs.card,Finset.mem_range.mpr (by omega),
    Finset.mem_powersetCard.mpr ⟨hCs.trans (ball_visit_grid_contains N hN),rfl⟩⟩

theorem ball_visit_catalogue_card (N K : ℕ) (hN : 2≤N) :
    ((ballVisitCatalogue N K).card:ℝ)≤(K+1:ℝ)*(N:ℝ)^(48*K) := by
  have hn : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hgrid := ball_visit_grid_card N hN
  calc
    _ ≤ ∑ k∈Finset.range (K+1),(((ballVisitGrid N).powersetCard k).card:ℝ) := by
      exact_mod_cast Finset.card_biUnion_le (s:=Finset.range (K+1)) (t:=fun k=>(ballVisitGrid N).powersetCard k)
    _ ≤ ∑ _k∈Finset.range (K+1),(N:ℝ)^(48*K) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.card_powersetCard]
      have h := Nat.choose_le_pow (ballVisitGrid N).card k
      calc _ ≤ ((ballVisitGrid N).card:ℝ)^k := by exact_mod_cast h
        _ ≤ ((N:ℝ)^48)^k := pow_le_pow_left₀ (by positivity) hgrid _
        _ ≤ _ := by rw [←pow_mul]; exact pow_le_pow_right₀ hn (by have := Finset.mem_range.mp hk; omega)
    _ = _ := by simp [nsmul_eq_mul]

end ChaosF.Proofs
