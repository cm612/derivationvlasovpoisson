module
public import ChaosF.Section5.Proofs.LightPath
public import ChaosF.Section5.Proofs.LightScales

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S5

/-- Sampling a path with spatial Lipschitz bound H produces at
most H+2 samples and spatial error h. Only samples in the
polynomial box are rounded to the spatial grid. -/
theorem light_path_cover (N : ℕ) (hN : 2 ≤ N) (F : ℝ→Pos) (b h H : ℝ) (hh : 0 < h) (hH : 0 ≤ H)
    (hLip : ∀ u∈Icc (b-h) b,∀ v∈Icc (b-h) b,‖F u-F v‖ ≤ H*|u-v|) :
    ∃ Cs : Finset Pos,(Cs : Set Pos)⊆posGrid N ∧
      (Cs.card:ℝ) ≤ H+2 ∧
      ∀ u∈Icc (b-h) b,‖F u‖ ≤ (N:ℝ)^2-h→
        ∃ y∈Cs,‖F u-y‖ ≤ h+lightMesh N := by
  classical
  let m := max 1 ⌈H⌉₊
  have hm : 1 ≤ m := le_max_left _ _
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hHm : H ≤ (m:ℝ) := (Nat.le_ceil H).trans (by exact_mod_cast le_max_right 1 ⌈H⌉₊)
  have hm' : (m:ℝ) ≤ H+1 := by
    unfold m
    rw [Nat.cast_max]
    apply max_le
    · simp; linarith
    · exact (Nat.ceil_lt_add_one hH).le
  let t := fun j : ℕ=>b-h+h*(j:ℝ)/m
  let J := (range (m+1)).filter (fun j=>‖F (t j)‖ ≤ (N:ℝ)^2)
  let C := fun j : ℕ=> if hJ : j∈J then Classical.choose (light_grid_cover N hN (F (t j)) (mem_filter.mp hJ).2) else 0
  have hC (j : ℕ) (hj : j∈J) : C j∈lightGrid N ∧ ‖F (t j)-C j‖ ≤ lightMesh N := by
    unfold C
    rw [dif_pos hj]
    exact Classical.choose_spec (light_grid_cover N hN (F (t j)) (mem_filter.mp hj).2)
  let Cs := J.image C
  refine ⟨Cs,?_,?_,?_⟩
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact light_grid_subset N hN (hC j hj).1
  · have he : (Cs.card:ℝ) ≤ (J.card:ℝ) := by exact_mod_cast card_image_le
    have hj' : J.card ≤ m+1 := (Finset.card_le_card (filter_subset _ _)).trans_eq (card_range _)
    have hj : (J.card:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hj' 
    linarith
  · intro u hu hbox
    let r := (u-(b-h))*m/h
    have hr0 : 0 ≤ r := by unfold r; exact div_nonneg (mul_nonneg (sub_nonneg.mpr hu.1) hmR.le) hh.le
    have hrm : r ≤ (m:ℝ) := by unfold r; apply (div_le_iff₀ hh).2; nlinarith [mul_le_mul_of_nonneg_right (show u-(b-h) ≤ h by linarith [hu.2]) hmR.le]
    let j := ⌊r⌋₊
    have hjr : (j:ℝ) ≤ r := Nat.floor_le hr0
    have hrj : r < (j:ℝ)+1 := Nat.lt_floor_add_one r
    have hjm : j ≤ m := by exact_mod_cast hjr.trans hrm
    have hjmem : j∈range (m+1) := mem_range.mpr (by omega)
    have htu : t j ≤ u := by
      have he := mul_le_mul_of_nonneg_left hjr (show 0 ≤ h/(m:ℝ) by positivity)
      have hrEq : h/(m:ℝ)*r=u-(b-h) := by unfold r; field_simp
      rw [hrEq] at he
      unfold t
      ring_nf at he ⊢
      linarith
    have hut : u-t j ≤ h/m := by
      have he := mul_le_mul_of_nonneg_left hrj.le (show 0 ≤ h/(m:ℝ) by positivity)
      have hrEq : h/(m:ℝ)*r=u-(b-h) := by unfold r; field_simp
      rw [hrEq] at he
      unfold t
      ring_nf at he ⊢
      linarith
    have htj : t j∈Icc (b-h) b := ⟨by unfold t; linarith [show 0 ≤ h*(j:ℝ)/m by positivity],htu.trans hu.2⟩
    have hf : ‖F u-F (t j)‖ ≤ h := by
      have he := hLip u hu (t j) htj
      rw [abs_of_nonneg (sub_nonneg.mpr htu)] at he
      refine he.trans ((mul_le_mul_of_nonneg_left hut hH).trans ?_)
      calc
        _ ≤ (m:ℝ)*(h/m) := mul_le_mul_of_nonneg_right hHm (by positivity)
        _ = _ := by field_simp
    have htbox : ‖F (t j)‖ ≤ (N:ℝ)^2 := by linarith [norm_sub_norm_le (F (t j)) (F u),norm_sub_rev (F (t j)) (F u)]
    have hjJ : j∈J := mem_filter.mpr ⟨hjmem,htbox⟩
    refine ⟨C j,mem_image.mpr ⟨j,hjJ,rfl⟩,?_⟩
    have he : F u-C j=(F u-F (t j))+(F (t j)-C j) := by abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add hf (hC j hjJ).2)

end ChaosF.Proofs
